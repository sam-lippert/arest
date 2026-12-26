"""Measure a generated app over loopback. Run after building readings-census and the Java host.

Each operation spans one HTTP request from client serialization through JSON
decoding. Setup, discovery of the guarded offer and correctness checks are
outside the measurements. This is a timing sample, with no scheduling bound.

Use --profile-only 32 256 to check write scopes without timing. Use
--sizes 32 256 --profile to do both with one compile, on separate store
copies. Add --trace for complete ordered SQL statements in each profile.
"""

import argparse
from collections import Counter, defaultdict
from contextlib import closing
from http.client import HTTPConnection
import json
from math import ceil
import os
import re
import shutil
import sqlite3
from statistics import median
import subprocess
import sys
import threading
from time import perf_counter_ns

from effects import CENSUS, JAVA
from streams import compile_desk


GUARD = """
Guard 'assignment title' guards Transition 'Assign case'.
Guard 'assignment title' references Fact Type 'SupportCaseHasCaseTitle'.
"""
CONTROLS = ["render:" + name for name in
            ("button", "listview", "sectionheader", "richcontentcell", "label", "textbox", "alert")]


def require(ok, name):
    if not ok:
        raise RuntimeError(f"unexpected {name}")


def seed(root, env, size):
    store = root / f"rows-{size}"
    shutil.copytree(root / "registry", store)
    rows = [["SupportCaseHasCasePriority", "untitled", "Normal"]]
    for i in range(size):
        rows.extend([["MemoCardHasMemoText", f"card-{i:05}", "initial"],
                     ["SupportCaseHasCaseTitle", f"case-{i:05}", "ready"]])
    request = {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {
        "name": "assert", "arguments": {"args": [rows]}}}
    seed = subprocess.run([*JAVA, "Host", store], cwd=root, env=env, capture_output=True, timeout=300,
                          input=json.dumps(request) + "\n", encoding="utf-8", check=True)
    reply = json.loads(seed.stdout)["result"]
    require(not reply["isError"] and json.loads(reply["content"][0]["text"])[0] == "committed", "seed")
    return store


def command(doc, op, value=""):
    choices = [dict(c) for c in doc["commands"] if dict(c)["operation"] == op]
    require(len(choices) == 1 and choices[0]["submit"][0] == "submit", op + " offer")
    fields = [[key, "draft" if key == "id" else value] for key, *_ in choices[0]["fields"]]
    return [*choices[0]["submit"][1:], fields]


# Core.Sql.Projection.selectCols quotes identifiers and puts its role
# binding first. Match every mapped source, including union branches.
# A placeholder in a different branch does not bind this relation.
# One value is bound as it is, and several as one JSON array (Core.Publication.roleSetRows).
IDENTIFIER = r'"(?:[^"]|"")*"'
SOURCE = re.compile(rf'\bFROM (?:main\.)?{IDENTIFIER}'
                    rf'( WHERE (?:{IDENTIFIER} IS NOT NULL AND )?{IDENTIFIER}'
                    rf'(?: = \?1| IN \(SELECT value FROM json_each\(\?1\)\))'
                    rf'(?: AND {IDENTIFIER} IS NOT NULL)?(?=$|\)| UNION ALL ))?')
CARD_LIST = 'SELECT "MemoCard" FROM "MemoCard" ORDER BY '
POLICY = "SELECT 'T' WHERE EXISTS (SELECT 1 FROM main."


def check_scope(label, reads, size):
    """Regression limits for this desk fixture. Count reads independently of timing."""
    listing = None
    rows = 0
    for line in reads:
        sql = line.split(" rows: ", 1)[1]
        count = int(line.split()[3])
        if label == "update":
            require(not any(f'"{role}"' in sql for role in (
                "ObjectTypeHasWorldAssumption", "ObjectTypeIsOfObjectKind",
                "StateMachineDefinitionIsForObjectType")), f"unchanged membership probe: {sql}")
        # Only the delete destination needs the collection of identifiers.
        # The create offer can be checked without reading the entire list.
        if label == "delete" and sql.startswith(CARD_LIST):
            require(listing is None and count == size and sql.count(" FROM ") == 1,
                    f"{label} list read: {line}")
            listing = count
            continue
        rows += count
        if sql.startswith(POLICY) and count <= 1 and " UNION " not in sql:
            continue
        # The actor check joins the requested transitions to their roles.
        # Its correlated lookups are covered by the plan check below.
        if label == "guarded_transition" and sql.startswith(
                "SELECT json_extract(v.value,'$[0]') FROM json_each(?1) AS v WHERE EXISTS "):
            continue
        # An empty result still counts as a whole relation read.
        sources = SOURCE.findall(sql)
        require(sources and all(sources), f"{label} unbound role read: {sql}")
    limit = 112 if label == "guarded_transition" else 48
    require(0 < len(reads) <= limit, f"{label} query count {len(reads)} (limit {limit})")
    limit = 80 if label == "guarded_transition" else 32
    require(rows <= limit, f"{label} returned {rows} rows excluding the list (limit {limit})")


def explain(store, counts):
    """Check the generated store's indexes with Python SQLite, outside JVM timings."""
    uri = (store / "store.db").resolve().as_uri() + "?mode=ro"
    plans, scans, unbound = [], [], []
    with closing(sqlite3.connect(uri, uri=True)) as db:
        db.execute("PRAGMA automatic_index=OFF")
        for sql, calls in counts.items():
            if sql.startswith((POLICY, CARD_LIST)):
                continue
            # Numbered parameters may recur in several branches of the same probe.
            arity = max((int(n) for n in re.findall(r"\?(\d+)", sql)), default=0)
            steps = [r[3] for r in db.execute("EXPLAIN QUERY PLAN " + sql, ("[]",) * arity)]
            plans.append({"sql": sql, "calls": calls, "plan": steps})
            if not arity:
                unbound.append(sql)
                continue
            # SQLite also calls iteration over the request's json_each input,
            # constant rows and the output of a union a scan. These are not
            # persistent relations. A SCAN USING INDEX still reads all keys.
            # A view worked out beside the query is a step of its own with
            # the steps of its arms after it, so an arm that scans is found.
            apart = {step.split(" ", 1)[1] for step in steps if step.startswith(("CO-ROUTINE ", "MATERIALIZE "))}
            for step in steps:
                if not step.startswith("SCAN ") or step.startswith(
                        ("SCAN CONSTANT ROW", "SCAN (subquery-", "SCAN SUBQUERY ")) or step[5:] in apart:
                    continue
                if " VIRTUAL TABLE INDEX " in step and "json_each(" in sql:
                    continue
                scans.append({"sql": sql, "calls": calls, "scan": step})
    return plans, scans, unbound


def profile(root, env, store, trace=False):
    """Profile one judged submission per JVM. Keep tracing out of the timing loop."""
    checks = []
    footprints = {}
    # Check the complete query even when the human-readable summary is short.
    instrumented = dict(env, AREST_PROFILE="1", AREST_PROFILE_READ_MS="0",
                        AREST_PROFILE_STEP_MS="0", AREST_PROFILE_STEP_CHARS=str(2**31 - 1))

    def call(verb, args, label=None):
        p = subprocess.run([*JAVA, "Host", store, "--call", verb, json.dumps(args)], cwd=root,
                           env=instrumented if label else env, capture_output=True, timeout=240, check=True,
                           encoding="utf-8", errors="replace")
        doc = dict(json.loads(p.stdout))
        require(doc["status"] == "200", verb + " status")
        if label:
            require(doc["outcome"] == "committed", label)
            lines = p.stderr.splitlines()
            reads = [s for s in lines if s.startswith("read ")]
            counts = Counter(s.split(" rows: ", 1)[1] for s in reads)
            plans, scans, unbound = explain(store, counts)
            stack = lines.index("-- inclusive")
            named = [s.strip() for s in lines[stack + 1:] if "%" in s and "app:f" not in s]
            largest = sorted(reads, key=lambda s: -int(s.split()[3]))[:3]
            report = {"size": size, "operation": label, "queries": len(reads),
                      "returned_rows": sum(int(s.split()[3]) for s in reads),
                      "collection_rows": sum(int(s.split()[3]) for s in reads if CARD_LIST in s),
                      "explain_sqlite": sqlite3.sqlite_version, "keyed_scans": scans,
                      "unbound_reads": unbound,
                      "largest_reads": [s[:240] for s in largest],
                      "most_frequent": [(sql[:220], count) for sql, count in counts.most_common(5)],
                      "profile": [s for s in lines if s.startswith(("profile:", "host: submit "))],
                      "inclusive": named[:10]}
            if trace:
                report["trace"] = [s for s in lines if s.startswith(("read ", "program step "))]
                report["explain"] = plans
            print(json.dumps(report), flush=True)
            footprints[label] = (len(reads), report["returned_rows"] - report["collection_rows"])
            checks.append((label, reads, scans))
        return doc

    cards = call("resource", [["MemoCard"]])
    size = len(cards["links"])
    created = call("submit", command(cards, "create", "initial"), "create")
    changed = call("submit", command(created, "update", "changed"), "update")
    call("submit", command(changed, "delete"), "delete")
    case = call("resource", [["SupportCase", "SC-1042"]])
    link = next(dict(a)["submit"] for a in case["actions"] if dict(a)["transition"] == "Assign case")
    call("submit", [*link[1:], []], "guarded_transition")
    # Collect all four traces even when a scope regression occurs on create.
    for label, reads, scans in checks:
        check_scope(label, reads, size)
        require(not scans, f"{label} scans on bound roles: {scans}")
    return footprints


def measure(conn, size, samples, warmups):
    times, lengths = defaultdict(list), defaultdict(list)

    def call(name, url, payload=None):
        start = perf_counter_ns()
        if payload is None:
            conn.request("GET", url, headers={"Accept": "application/json"})
        else:
            conn.request("POST", url, json.dumps(payload), {"Content-Type": "application/json"})
        response = conn.getresponse()
        body = response.read()
        result = json.loads(body)
        duration = (perf_counter_ns() - start) / 1e6
        require(response.status == 200, f"{url} status {response.status}")
        if url == "/submit":
            require(result.get("outcome") == "committed", name)
        if name and i >= warmups:
            times[name].append(duration)
            lengths[name].append(len(body))
        return result

    # Verify a missing witness prevents the very action that will be timed.
    blocked = call(None, "/SupportCase/untitled")
    require(blocked["state"] == "New" and
            all(dict(a)["transition"] != "Assign case" for a in blocked["actions"]), "guard")
    for i in range(warmups + samples):
        suffix = f"{i * size // (warmups + samples):05}"
        collection = call("list", "/MemoCard")
        require(len(collection["links"]) == size, "list cardinality")
        item = call("read", "/MemoCard/card-" + suffix)
        require(item["path"] == ["MemoCard", "card-" + suffix], "read")
        for op, widths in [("navigate", [["master", 400]]),
                           ("navigate_split", [["master", 320], ["detail", 640]])]:
            frame = call(op, "/navigate", [[], item["path"], widths, CONTROLS, [], []])
            require(len(frame[2]) == len(widths) and not frame[3], op)
        created = call("create", "/submit", command(collection, "create", "initial"))
        require(created["path"] == ["MemoCard", "draft"], "create destination")
        changed = call("update", "/submit", command(created, "update", "changed"))
        require(dict(changed["facts"])["MemoCardHasMemoText"] == [["draft", "changed"]], "update")
        removed = call("delete", "/submit", command(changed, "delete"))
        require(len(removed["links"]) == size, "delete")
        case = call(None, "/SupportCase/case-" + suffix)
        actions = [dict(a)["submit"] for a in case["actions"] if dict(a)["transition"] == "Assign case"]
        require(case["state"] == "New" and len(actions) == 1, "guarded offer")
        assigned = call("guarded_transition", "/submit", [*actions[0][1:], []])
        require(assigned["state"] == "Assigned", "transition destination")
        if i >= warmups:
            print(json.dumps({"size": size, "round": i - warmups + 1,
                              "ms": {name: round(ts[-1], 3) for name, ts in times.items()}}), flush=True)
    return {name: {"median_ms": round(median(ts), 3),
                   "p95_ms": round(sorted(ts)[ceil(0.95 * samples) - 1], 3),
                   "max_ms": round(max(ts), 3), "median_bytes": int(median(lengths[name]))}
            for name, ts in times.items()}


def benchmark(root, env, size, samples, warmups, store=None):
    if store is None:
        store = seed(root, env, size)
    host = subprocess.Popen([*JAVA, "Host", store, "--http", "0"], cwd=root, env=env,
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, encoding="utf-8", errors="replace")
    timeout = threading.Timer(600, host.kill)
    timeout.start()
    try:
        port = next((int(line.rsplit(":", 1)[1]) for line in host.stderr if "HTTP on 127.0.0.1:" in line), None)
        require(port is not None, "host startup")
        with closing(HTTPConnection("127.0.0.1", port, timeout=90)) as conn:
            return measure(conn, size, samples, warmups)
    finally:
        timeout.cancel()
        if host.poll() is None:
            host.terminate()
        host.communicate(timeout=20)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sizes", type=int, nargs="+", default=(32, 256), metavar="SIZE",
                      help="one or more populations to time (default 32 256)")
    mode.add_argument("--profile-only", type=int, nargs="+", metavar="SIZE",
                      help="profile and check each write at these sizes, skipping timings")
    parser.add_argument("--profile", action="store_true",
                        help="also profile and check writes on a fresh copy at each size")
    parser.add_argument("--trace", action="store_true",
                        help="include complete SQL reads and program steps in profile output (implies --profile)")
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--warmups", type=int, default=1)
    args = parser.parse_args()
    sizes = args.profile_only or args.sizes
    timed = args.profile_only is None
    profiled = not timed or args.profile or args.trace
    if min(sizes) < 1 or len(set(sizes)) != len(sizes):
        parser.error("need distinct positive sizes")
    if timed and (args.samples < 1 or args.warmups < 0 or min(sizes) < args.samples + args.warmups):
        parser.error("need one fresh case for each warmup and timed round")
    root = CENSUS.parent.parent.resolve() / ("latency-" + os.urandom(12).hex())
    root.mkdir()
    try:
        env = compile_desk(root, GUARD)
        if timed:
            print(json.dumps({"transport": "loopback HTTP/1.1", "samples": args.samples, "warmups": args.warmups,
                              "java": subprocess.run(["java", "-version"], capture_output=True, env=env,
                                                     text=True, check=True).stderr.splitlines()[0]}), flush=True)
        previous = None
        for n in sizes:
            print(f"Seeding {n} memo cards and {n} guarded cases", file=sys.stderr, flush=True)
            store = seed(root, env, n)
            copy = shutil.copytree(store, root / f"profile-{n}") if timed and profiled else store
            if timed:
                results = benchmark(root, env, n, args.samples, args.warmups, store)
                print(json.dumps({"size": n, "operations": results}), flush=True)
            if profiled:
                current = profile(root, env, copy, args.trace)
                require(previous is None or previous == current,
                        f"unrelated records changed the work of a write: {previous} vs {current}")
                previous = current
    finally:
        if root.resolve().parent == CENSUS.parent.parent.resolve() and not root.is_symlink():
            shutil.rmtree(root)


if __name__ == "__main__":
    main()
