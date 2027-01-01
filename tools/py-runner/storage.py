"""SQLite as the hosts ask it. Every value is the text SQLite gives it: an integer in decimal, a real as SQLite prints one
(%!.15g), a blob as UTF-8 and NULL as #.

The store a host serves keeps its writer open between its writes, since a connection reads the schema when it opens, and
so does the reader of each database. Any other database is opened for a write and closed after it.
"""

import contextlib
import itertools
import os
from pathlib import Path
import sqlite3
import time

from arest import Bottom, at, seq, show, text

# a statement waits this long for another process that writes to the store
WAIT = 30
# the reads of one call share a read transaction, for so long at the most, as a commit waits for its readers
SHARED = 0.1


def said(v):
    if v is None:
        return "#"
    if type(v) is float:
        s = "%.15g" % v
        if v != v or v in (float("inf"), float("-inf")):
            return "NaN" if v != v else "Inf" if v > 0 else "-Inf"
        whole, e, power = s.partition("e")
        return (whole if "." in whole else whole + ".0") + e + power
    return v.decode("utf-8", "replace") if type(v) is bytes else str(v)


def bound(given, null=True):
    """The values given to a statement, # among them as NULL where null says so."""
    for v in given:
        if type(v) is tuple:
            raise Bottom("a sequence where a value belongs")
    return [None if null and v == "#" else v for v in given]


def opened(path, reading=False):
    where = Path(path).absolute().as_uri() + "?mode=ro" if reading else path
    db = sqlite3.connect(where, timeout=WAIT, uri=reading, autocommit=True, cached_statements=1024)
    db.text_factory = lambda b: b.decode("utf-8", "replace")
    return db


def rows(db, statement, given, null):
    return tuple(tuple(map(said, r)) for r in db.execute(statement, bound(given, null)))


def execute(db, statement, given=(), null=True):
    db.execute(statement, bound(given, null)) if given else db.executescript(statement)


@contextlib.contextmanager
def transaction(db, begin="begin"):
    if begin:
        db.execute(begin)
    try:
        yield db
    except BaseException:
        if db.in_transaction:
            db.execute("rollback")
        raise
    db.execute("commit")


class Store:
    def __init__(self, kept):
        self.kept, self.writer, self.held, self.calls = kept, None, False, 0
        self.readers, self.begun = {}, {}

    def reader(self, path):
        if path not in self.readers:
            self.readers[path] = opened(path, reading=True)
        db = self.readers[path]
        if self.calls:
            if path in self.begun and time.monotonic() - self.begun[path] > SHARED:
                self.release()
            if path not in self.begun:
                db.execute("begin")
                self.begun[path] = time.monotonic()
        return db

    def release(self):
        for path in self.begun:
            self.readers[path].execute("commit")
        self.begun.clear()

    @contextlib.contextmanager
    def call(self, reserved=False):
        """A call, whose reads share a transaction. A reserved one holds the store's writer from before it reads until
        its write commits, so that no other process changes in between what it judges."""
        self.calls += 1
        try:
            if reserved:
                self.release()
                self.open_writer().execute("begin immediate")
                self.held = True
            yield
        finally:
            self.calls -= 1
            self.release()
            if self.held:
                self.held = False
                self.writer.execute("rollback")

    def open_writer(self):
        self.writer = self.writer or opened(self.kept)
        return self.writer

    @contextlib.contextmanager
    def write(self, path):
        """A connection whose work is one transaction: it commits whole or leaves the database as it was."""
        self.release()
        if path == self.kept:
            held, self.held = self.held, False
            with transaction(self.open_writer(), "" if held else "begin") as db:
                yield db
        else:
            with contextlib.closing(opened(path)) as db, transaction(db):
                yield db

    def unwatch(self, *paths):
        self.release()
        for path in paths:
            if path in self.readers:
                self.readers.pop(path).close()


class Unwritten(Exception):
    """What a program that does not commit found."""


def program(store, path, steps):
    """The steps of a program in order on one connection, each of them under its guard, a select, where it has one: exec,
    put (an exec whose values are stored as they are, # among them), rows, fix, refuse and deny."""
    try:
        with store.write(path) as db:
            answers, denied = [], []
            for n, step in enumerate(steps, 1):
                kind, statement = text(at(step, 0)), text(at(step, 1))
                given = seq(step[2]) if len(step) > 2 else ()
                guard = text(step[3]) if len(step) > 3 and kind != "fix" else ""
                try:
                    if guard and not rows(db, guard, (), True):
                        answers.append(())
                        continue
                    was = db.total_changes
                    if kind in ("exec", "put"):
                        execute(db, statement, given, kind == "exec")
                        answers.append(db.total_changes - was)
                    elif kind == "fix":
                        before = None
                        while before != db.total_changes:
                            before = db.total_changes
                            db.execute(statement, bound(given))
                        answers.append(db.total_changes - was)
                    elif kind in ("rows", "refuse", "deny"):
                        found = rows(db, statement, given, True)
                        if found and kind == "refuse":
                            raise Unwritten(("refused", n, found))
                        if found and kind == "deny":
                            denied.append((n, found))
                        answers.append(found)
                    else:
                        raise Bottom("no step of kind " + kind)
                except (sqlite3.Error, Bottom) as e:
                    raise Bottom(f"sqlite:program, step {n} ({kind}): {e} -- {statement[:300]}") from None
            if denied:
                raise Unwritten(("denied", tuple(denied)))
            return "committed", tuple(answers)
    except Unwritten as e:
        return e.args[0]


# ---- whole databases, as files --------------------------------------------------------------------------------------

def scratch(schema, statement, given):
    with contextlib.closing(opened(":memory:")) as db:
        execute(db, schema)
        return rows(db, statement, given, False)


UNIQUE = itertools.count()


def identity(file):
    """A store's identity, which every commit moves: its header's file change counter, or -1 where there is no store. In WAL
    mode no commit moves the counter, and the identity is one that never comes again."""
    file.seek(0) if file else None
    header = file.read(100) if file else b""
    if len(header) < 100:
        return "-1"
    if 2 in header[18:20]:
        return f"wal:{time.time_ns()}:{next(UNIQUE)}"
    return str(int.from_bytes(header[24:28]))


def header(path):
    return open(path, "rb", buffering=0) if os.path.isfile(path) else contextlib.nullcontext()


def commits(path):
    with header(path) as file:
        return identity(file)


def scratch_if(schema, path, wanted, rest, statement, given):
    """scratch, where schema ends by taking the lock, and rest and statement run only while the store's identity is the
    one given. The header is read through a file opened before the lock and closed after the connection, since closing a
    file on a POSIX system releases every lock the process holds on it."""
    with header(path) as file, contextlib.closing(opened(":memory:")) as db:
        execute(db, schema)
        if identity(file) != wanted:
            db.execute("rollback")
            return "#moved"
        execute(db, rest)
        return rows(db, statement, given, False)


def fresh(store, path):
    store.unwatch(path)
    for end in "", "-wal", "-shm", "-journal", ".commits":
        Path(path + end).unlink(missing_ok=True)
    return path


def install(store, build, path):
    if os.path.exists(path):
        raise Bottom(f"sqlite:install refuses: {path} exists; a store that exists is changed in place, never overwritten by a fresh build")
    store.unwatch(build, path)
    os.rename(build, path)
    return path


def copy(store, source, path):
    if source == path or not os.path.exists(source):
        raise Bottom(f"sqlite:copy refuses: nothing to copy from {source} to {path}")
    fresh(store, path)
    with contextlib.closing(opened(source, reading=True)) as db:
        db.execute("vacuum into ?", [path])
    return path


def replace(store, build, path):
    store.unwatch(build, path, path + ".prior")
    if os.path.exists(path):
        os.replace(path, path + ".prior")
    os.replace(build, path)
    return path
