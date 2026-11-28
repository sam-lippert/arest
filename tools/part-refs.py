"""Which names each part of lambda holds that a later part defines.

A layered lambda reads bottom up: each part names only what it or an earlier part defines. This reports where that
does not hold yet, part by part, as the list of work for the split: each entry is a helper to move down, a
registration (a name held as data, resolved later through DEFS, which may legitimately point upward), or a cycle to
cut. Nothing is gated; it reports.

    python tools/part-refs.py <entry>            the entry file and the parts its PART statements name, in order
    python tools/part-refs.py <file> <file> ...  files as parts, in the order given (either form)
    options: --names (list every upward name), --matrix (the part-by-part table of references)

No reader: Python runs a lambda file as written, so each part is executed with the vocabulary bound to functions
that build tuples. A reference is a definition's name held as an atom in another definition's body. One held under
CONST (K(x), or S(A("CONST"), x)) is DATA, a name in a table, as a registration is; any other is a CALL.
"""
import os
import sys
from collections import defaultdict

def load(files_or_entry):
    cells = []                      # (part, name, body)
    parts = []                      # part labels, in load order
    state = {"part": None, "entry_dir": None}

    def DEF(name, body):
        cells.append((state["part"], name, body))
        return name

    def PART(p):
        if state["part"] != state["entry"]:
            raise SystemExit("PART(%r) in a part: a part names no parts" % p)
        run(os.path.join(state["entry_dir"], p), p)
        state["part"] = state["entry"]

    env = {
        "DEF": DEF, "DOC": lambda t: None, "PART": PART,
        "A": lambda s: s, "N": lambda n: int(n), "K": lambda x: ("CONST", x),
        "PHI": lambda: (), "S": lambda *xs: tuple(xs), "LAMBDA": lambda *xs: xs,
    }

    def run(path, label):
        state["part"] = label
        parts.append(label)
        with open(path, encoding="utf-8") as f:
            exec(compile(f.read(), path, "exec"), dict(env))

    if len(files_or_entry) == 1:
        entry = files_or_entry[0]
        state["entry"] = os.path.basename(entry)
        state["entry_dir"] = os.path.dirname(os.path.abspath(entry))
        run(entry, state["entry"])
    else:
        for f in files_or_entry:
            state["entry"] = None
            run(f, os.path.basename(f))
    return parts, cells

def refs(body, defined, data=False, out=None):
    """Every atom in body that is a defined name, with whether it is held as data."""
    if out is None:
        out = []
    if isinstance(body, tuple):
        if len(body) == 2 and body[0] == "CONST":
            refs(body[1], defined, True, out)
        else:
            for x in body:
                refs(x, defined, data, out)
    elif isinstance(body, str) and body in defined:
        out.append((body, data))
    return out

def main(argv):
    show_names = "--names" in argv
    show_matrix = "--matrix" in argv
    files = [a for a in argv if not a.startswith("--")]
    if not files:
        raise SystemExit(__doc__)
    parts, cells = load(files)
    order = {p: i for i, p in enumerate(parts)}
    where = {}
    for part, name, _ in cells:
        where.setdefault(name, part)
    matrix = defaultdict(lambda: [0, 0])                    # (from, to) -> [calls, data]
    upward = defaultdict(lambda: defaultdict(list))         # from -> kind -> [(holder, name, to)]
    for part, name, body in cells:
        for ref, data in refs(body, where):
            to = where[ref]
            matrix[(part, to)][1 if data else 0] += 1
            if order[to] > order[part]:
                upward[part]["data" if data else "call"].append((name, ref, to))
    print("%-28s %6s %8s %8s" % ("part", "defs", "up-call", "up-data"))
    for p in parts:
        n = sum(1 for c in cells if c[0] == p)
        print("%-28s %6d %8d %8d" % (p, n, len(upward[p]["call"]), len(upward[p]["data"])))
    if show_matrix:
        print("\nreferences, row names column (calls+data):")
        print("%-14s" % "" + "".join("%10s" % p[:9] for p in parts))
        for a in parts:
            print("%-14s" % a[:13] + "".join("%10s" % ("%d+%d" % tuple(matrix[(a, b)]) if matrix[(a, b)] != [0, 0] else ".") for b in parts))
    if show_names:
        for p in parts:
            for kind in ("call", "data"):
                for holder, ref, to in sorted(upward[p][kind]):
                    print("%s\t%s\t%s -> %s (%s)" % (p, kind, holder, ref, to))

if __name__ == "__main__":
    main(sys.argv[1:])
