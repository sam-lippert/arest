"""A store as the statements a Worker's import takes (worker.js, POST /_arest/import), in parts of at most
--part-mb megabytes each. A part is a JSON array of statements, each [sql, value, ...]: the values are bound, never
written into the SQL, so no statement passes the platform's 100 KB, and an insert carries at most 100 of them, its
limit of bound values (developers.cloudflare.com/durable-objects/platform/limits). A blob is {"blob": hex}. Tables
come first, then their rows, then indexes, views and triggers; the planner statistics (sqlite_stat*) are left out, as
the platform keeps its own.

    python -I tools/workers-host/dump.py <store directory> <out-dir> [--part-mb N]

The core (lambda/base), the driver of the store (lambda/sqlite) and the app's program (app.lam) go with the database, in a
table of their own: a DEF's name and its body's text, in rows of at most a megabyte.

writes <out-dir>/part-0001.json, ... and prints how many parts and statements. A table past the platform's 100
columns is named and nothing is written, since the platform cannot hold it.
"""
import json
import os
import re
import sqlite3
import sys

BOUND = 100
COLUMNS = 100


# characters of a definition to a row: under the platform's 2 MB for a value even where each takes two bytes or more
ROW = 500000


def definitions(path):
    """Each DEF of a file, its name and its body's text. A text holds no line break, so a line that starts with DEF or
    DOC starts a statement."""
    head = re.compile(r'DEF\(("(?:[^"\\]|\\.)*"),\s*(.*)\Z', re.S)
    held = []

    def one():
        m = head.match("".join(held).rstrip()) if held and held[0].startswith("DEF(") else None
        if m:
            yield json.loads(m[1]), m[2].removesuffix(");")

    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.startswith(("DEF(", "DOC(")):
                yield from one()
                held = []
            held.append(line)
    yield from one()


def value(v):
    if isinstance(v, bytes):
        return {"blob": v.hex()}
    return v


def main():
    args = sys.argv[1:]
    part_mb = 8
    if "--part-mb" in args:
        i = args.index("--part-mb")
        part_mb = int(args[i + 1])
        del args[i:i + 2]
    store, out = args
    c = sqlite3.connect("file:" + os.path.join(store, "store.db") + "?mode=ro", uri=True)
    objects = c.execute(
        "select type, name, sql from sqlite_master where sql is not null and name not like 'sqlite_%' order by rowid"
    ).fetchall()
    tables = [(n, s) for t, n, s in objects if t == "table"]
    wide = []
    widths = {}
    for n, _ in tables:
        q = '"' + n.replace('"', '""') + '"'
        widths[n] = len(c.execute("pragma table_info(" + q + ")").fetchall())
        if widths[n] > COLUMNS:
            wide.append((n, widths[n]))
    if wide:
        print("not written: %d table(s) past the platform's %d columns: %s" % (len(wide), COLUMNS, ", ".join("%s (%d)" % w for w in wide)))
        sys.exit(1)
    os.makedirs(out, exist_ok=True)
    statements = [[s] for _, s in tables]
    for n, _ in tables:
        q = '"' + n.replace('"', '""') + '"'
        w = widths[n]
        per = max(1, BOUND // w)
        row_sql = "(" + ",".join("?" * w) + ")"
        batch = []
        for row in c.execute("select * from " + q):
            batch.append(row)
            if len(batch) == per:
                statements.append(["insert into " + q + " values " + ",".join([row_sql] * len(batch))] + [value(v) for r in batch for v in r])
                batch = []
        if batch:
            statements.append(["insert into " + q + " values " + ",".join([row_sql] * len(batch))] + [value(v) for r in batch for v in r])
    for want in ("index", "view", "trigger"):
        for t, n, s in objects:
            if t == want:
                statements.append([s])
    statements.append(["create table _arest_program (name text, part integer, text text, primary key (name, part)) without rowid"])
    core = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lambda")
    for path in (os.path.join(core, "base"), os.path.join(core, "sqlite"), os.path.join(store, "app.lam")):
        for name, body in definitions(path):
            for i in range(0, len(body), ROW):
                statements.append(["insert into _arest_program values (?, ?, ?)", name, i // ROW, body[i:i + ROW]])
    limit = part_mb * 1024 * 1024
    parts, cur, size = [], [], 0
    for s in statements:
        n = len(json.dumps(s, ensure_ascii=False)) + 2
        if cur and size + n > limit:
            parts.append(cur)
            cur, size = [], 0
        cur.append(s)
        size += n
    if cur:
        parts.append(cur)
    for i, p in enumerate(parts, 1):
        with open(os.path.join(out, "part-%04d.json" % i), "w", encoding="utf-8", newline="") as f:
            json.dump(p, f, ensure_ascii=False)
    print("%d parts, %d statements" % (len(parts), len(statements)))


main()
