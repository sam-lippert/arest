"""A store's database as the statements a Worker's import takes (worker.js, POST /_arest/import), in parts of at most
--part-mb megabytes each. A part is a JSON array of statements, each [sql, value, ...]: the values are bound, never
written into the SQL, so no statement passes the platform's 100 KB, and an insert carries at most 100 of them, its
limit of bound values (developers.cloudflare.com/durable-objects/platform/limits). A blob is {"blob": hex}. Tables
come first, then their rows, then indexes, views and triggers; the planner statistics (sqlite_stat*) are left out, as
the platform keeps its own.

    python -I tools/workers-host/dump.py <store.db> <out-dir> [--part-mb N]

writes <out-dir>/part-0001.json, ... and prints how many parts and statements. A table past the platform's 100
columns is named and nothing is written, since the platform cannot hold it.
"""
import json
import os
import sqlite3
import sys

BOUND = 100
COLUMNS = 100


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
    db, out = args
    c = sqlite3.connect("file:" + db + "?mode=ro", uri=True)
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
