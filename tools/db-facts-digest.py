"""A digest of what a store's database holds: its schema and every row of every table, less SQLite's planner
statistics (the sqlite_stat tables, which the boot's PRAGMA optimize writes where a table was never measured).

    python tools/db-facts-digest.py <store.db>

Two databases with one digest hold the same facts, whatever their page layout or statistics. The database is opened
read only.
"""
import hashlib
import sqlite3
import sys


def digest(path):
    c = sqlite3.connect("file:" + path.replace("\\", "/") + "?mode=ro", uri=True)
    h = hashlib.sha256()
    rows = c.execute("SELECT type, name, sql FROM sqlite_master WHERE name NOT LIKE 'sqlite_stat%' "
                     "ORDER BY type, name").fetchall()
    for kind, name, sql in rows:
        h.update(repr((kind, name, sql)).encode("utf-8"))
        if kind == "table" and not name.startswith("sqlite_"):
            q = 'SELECT * FROM "%s"' % name.replace('"', '""')
            for r in sorted(repr(x) for x in c.execute(q)):
                h.update(r.encode("utf-8"))
    c.close()
    return h.hexdigest()[:16]


if __name__ == "__main__":
    print(digest(sys.argv[1]))
