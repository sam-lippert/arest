"""AREST in Python: what a host registers beside the shared file, and the turning of requests into answers."""
import os
import re
import sqlite3
import sys
import threading
import time

import fp

if not os.environ.get("AREST_PLAIN"):
    import shortcut  # noqa: F401


class Bottom(Exception):
    """No answer: the state and every store stay as they were."""


NUMERAL = re.compile(r"(0|-?[1-9][0-9]{0,17})|-?[0-9]+\.[0-9]+")


def value(x):
    """A numeral that reads back as it was written is stored as the number it says, so that numbers order as numbers."""
    if x == "\0":
        return None
    m = NUMERAL.fullmatch(x) if len(x) <= 24 else None
    if m and m[1]:
        return int(x)
    return float(x) if m and "%.15g" % float(x) == x else x


def shown(x):
    return x if type(x) is str else "\0" if x is None else str(x) if type(x) is int else "%.15g" % x


stores = {}


def side(path, old):
    if (path, old) not in stores:
        stores[path, old] = sqlite3.connect(path, timeout=5, isolation_level=None, cached_statements=1000, check_same_thread=False)
    return stores[path, old]


def sql(path, old, text, args):
    try:
        want = max((int(n) for n in re.findall(r"\?([0-9]+)", text)), default=text.count("?"))
        return [list(map(shown, r)) for r in side(path, old).execute(text, [value(x) for x in fp.items(args)[:want]])]
    except sqlite3.Error as e:
        raise Bottom(f"{e} in {text}")


def close(path, gone):
    for old in "FT":
        if (path, old) in stores:
            stores.pop((path, old)).close()
    if gone == "T":
        for p in (path, path + "-wal", path + "-shm"):
            if os.path.exists(p):
                os.remove(p)
    return []


def fail(why):
    raise Bottom(why)


CALLS = re.compile(r'(?:[ANKS]\(|PHI\(\)|"(?:[^"\\]|\\.)*"|[0-9]+|[),])*', re.S)


def object_(text):
    """The text of an app's definitions is calls of the shared file's functions, and nothing else is run."""
    if not CALLS.fullmatch(text):
        fail("no object")
    return eval(text, {"A": fp.A, "N": fp.N, "K": fp.K, "S": fp.S, "PHI": fp.PHI})


def file(path):
    try:
        with open(path, encoding="utf-8", newline="") as f:
            return [f.read()]
    except (OSError, UnicodeDecodeError):
        return []


def folder(path):
    try:
        with os.scandir(path) as es:
            return [[[e.name, "T" if e.is_dir() else "F"] for e in es]]
    except OSError:
        return []


def call(method, url, headers, body):
    from urllib.error import HTTPError
    from urllib.request import Request, urlopen
    try:
        q = Request(url, body.encode() or None, {fp.sel(h, 0): fp.sel(h, 1) for h in fp.items(headers)}, method=method)
        with urlopen(q, timeout=30) as r:
            return [r.status, r.read().decode()]
    except HTTPError as e:
        return [e.code, e.read().decode()]
    except (OSError, ValueError) as e:
        return [0, str(e)]


fp.registered.update(object=(1, object_), sql=(4, sql), close=(2, close), fail=(1, fail), clock=(0, lambda: time.time_ns() // 1000), file=(1, file), folder=(1, folder),
                     setting=(1, lambda n: os.environ.get(n, "")), call=(4, call))


class System:
    def __init__(self):
        self.state = fp.apply("start", [])

    def ask(self, *x):
        """The transition: a request gives an answer, and the state goes on."""
        try:
            reply, self.state = fp.items(fp.apply("system", [list(x), self.state]))
            return fp.items(reply)
        except Bottom as e:
            for db in stores.values():
                if db.in_transaction:
                    db.execute("ROLLBACK")
            return [str(e), 1, ""]


def main():
    fp.load(os.environ.get("AREST_LAMBDA") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../lambda/arest"))
    s = System()
    text, code, then = s.ask(*sys.argv[1:])
    if text:
        print(text)
    if then == "lines":
        for line in sys.stdin:
            answer = s.ask("line", line)[0]
            if answer:
                print(answer, flush=True)
    return code


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    sys.stdin.reconfigure(encoding="utf-8")
    # definitions call one another as deep as sentences nest
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 27)
    codes = []
    t = threading.Thread(target=lambda: codes.append(main()))
    t.start()
    t.join()
    sys.exit(codes[0] if codes else 1)
