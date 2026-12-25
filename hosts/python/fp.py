"""AREST's evaluator in Python (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N, K, S,
PHI and DEF below, so it runs here as it stands. An atom is a string, or a number where it is a numeral; truth is the atoms
"T" and "F"; a sequence is a list, or a Seq where it grows or is taken apart; a store of cells is a Cells."""
import re

# ---- sequences ----


class Seq:  # n members of b from o on, or h before t
    __slots__ = ("b", "o", "n", "h", "t")

    def __init__(self, b, o, n, h=None, t=None):
        self.b, self.o, self.n, self.h, self.t = b, o, n, h, t


def flat(s):
    if type(s) is Cells:
        b = [["CELL", k, x] for k, x in root(s).items()]
        return Seq(b, 0, len(b))
    if s.b is None:
        b, x = [], s
        while type(x) is Seq and x.b is None:
            b.append(x.h)
            x = x.t
        b.extend(items(x))
        s.b, s.o, s.h, s.t = b, 0, None, None
    return s


def items(x):
    if type(x) is list:
        return x
    x = flat(x)
    return x.b if x.o == 0 and x.n == len(x.b) else x.b[x.o:x.o + x.n]


def is_seq(x):
    return type(x) is not str and type(x) is not int


def size_of(x):
    return len(x) if type(x) is list else x.n if type(x) is Seq else len(root(x))


def at(none, x, i):
    if type(x) is list:
        return x[i] if i < len(x) else none
    if i == 0 and type(x) is Seq and x.b is None:
        return x.h
    x = flat(x)
    return x.b[x.o + i] if i < x.n else none


def sel(x, i):
    return at([], x, i)


def tl(x):
    if type(x) is list:
        return x[1:] if len(x) <= 8 else Seq(x, 1, len(x) - 1)
    if type(x) is Seq and x.b is None:
        return x.t
    x = flat(x)
    return Seq(x.b, x.o + 1, x.n - 1)


def apndl(y, x):
    n = size_of(x)
    return Seq(None, 0, n + 1, y, x) if n > 8 else [y, *items(x)]


def apndr(x, y):
    if type(x) is list:
        b = [*x, y]
        return b if len(b) <= 8 else Seq(b, 0, len(b))
    x = flat(x)
    b, o = (x.b, x.o) if x.o + x.n == len(x.b) else (x.b[x.o:x.o + x.n], 0)
    b.append(y)
    return Seq(b, o, x.n + 1)


def cat(x, y):
    n, m = size_of(x), size_of(y)
    if m == 0:
        return x
    if n == 0:
        return y
    if type(x) is Seq and flat(x).o + n == len(x.b):
        x.b.extend(list(items(y)))
        return Seq(x.b, x.o, n + m)
    b = items(x) + items(y)
    return b if len(b) <= 8 else Seq(b, 0, len(b))


def extract(x, i, j):
    k = min(j, size_of(x))
    if i >= k:
        return []
    if type(x) is list:
        return x[i:k]
    x = flat(x)
    return Seq(x.b, x.o + i, k - i)


def set_(x, i, y):
    if i >= size_of(x):
        return x
    b = list(items(x))
    b[i] = y
    return b


def eq(x, y):
    if is_seq(x) and is_seq(y):
        return size_of(x) == size_of(y) and all(map(eq, items(x), items(y)))
    return x == y if type(x) is type(y) else not is_seq(x) and not is_seq(y) and str(x) == str(y)


# ---- stores of cells: the newest has the map, and each before it says how it differs, so a change costs the same however
# many cells there are ----


class Cells:
    __slots__ = ("m", "k", "x", "next")

    def __init__(self, m):
        self.m, self.k, self.x, self.next = m, None, None, None


def root(s):
    if type(s) is not Cells:
        m = {}
        for c in items(s):
            m.setdefault(key(sel(c, 1)), sel(c, 2))
        return m
    if s.m is not None:
        return s.m
    chain = []
    while s.m is None:
        chain.append(s)
        s = s.next
    m = s.m
    while chain:
        p = chain.pop()
        now = m.get(p.k)
        if p.x is None:
            m.pop(p.k, None)
        else:
            m[p.k] = p.x
        s.k, s.x, s.next, s.m = p.k, now, p, None
        p.m, p.next = m, None
        s = p
    return m


NUMERAL = re.compile("0|[1-9][0-9]{0,14}")


def key(k):
    return int(k) if type(k) is str and NUMERAL.fullmatch(k) else k


def store(s, k, x):
    m, k = root(s), key(k)
    r = Cells(m)
    if type(s) is Cells:
        s.k, s.x, s.next, s.m = k, m.get(k), r, None
    m[k] = x
    return r


def fetch(none, s, k):
    x = root(s).get(key(k))
    return none if x is None else x


def has(s, k):
    return key(k) in root(s)


def values(s):
    return list(root(s).values())


# ---- the primitives: what is given, and the functions of its own that this host has for definitions of the file ----


def truth(b):
    return "T" if b else "F"


def codes(s):
    return list(map(ord, str(s)))


def ofcodes(cs):
    return "".join(map(chr, map(int, items(cs))))


def implode(sep, xs):
    return str(sep).join(map(str, items(xs)))


ONE = {
    "id": lambda x: x, "tl": tl, "null": lambda x: truth(is_seq(x) and size_of(x) == 0), "atom": lambda x: truth(not is_seq(x) or size_of(x) == 0),
    "chars": lambda x: list(str(x)), "text": lambda x: "".join(map(str, items(x))), "code": lambda c: ord(str(c)), "char": lambda n: chr(int(n)),
    "length": size_of, "not": lambda x: "F" if x == "T" else "T", "reverse": lambda x: items(x)[::-1], "size": lambda x: len(str(x)),
    "codes": codes, "ofcodes": ofcodes, "values": values,
}
MANY = {
    "apndl": apndl, "eq": lambda x, y: truth(eq(x, y)), "apply": lambda f, x: apply(f, x),
    "+": lambda x, y: int(x) + int(y), "*": lambda x, y: int(x) * int(y), "monus": lambda x, y: max(int(x) - int(y), 0),
    "/": lambda x, y: int(x) // int(y) if int(y) else 0, "mod": lambda x, y: int(x) % int(y) if int(y) else x, "lt": lambda x, y: truth(int(x) < int(y)),
    "less": lambda x, y: truth(str(x) < str(y)), "apndr": apndr, "cat": cat, "at": lambda none, x, i: at(none, x, int(i)),
    "extract": lambda x, i, j: extract(x, int(i), int(j)), "set": lambda x, i, y: set_(x, int(i), y), "implode": implode,
    "sub": lambda s, i, j: str(s)[int(i):int(j)], "split": lambda s, sep: str(s).split(str(sep)), "fetch": fetch, "has": lambda s, k: truth(has(s, k)),
    "store": store,
}
registered = {}  # what a host registers: how many parts of its operand it takes, or the operand itself where that is 1

# ---- the shared file ----

defs = {}


def A(s):
    return s


def N(n):
    return n


def PHI():
    return []


def K(x):
    return ["CONST", x]


def S(*v):
    return list(v)


def DEF(n, x):
    defs[n] = x


def load(path):
    """Runs the shared file. Python keeps what it made of it beside it, so the next start is quick."""
    from importlib.machinery import SourceFileLoader
    from importlib.util import module_from_spec, spec_from_loader
    loader = SourceFileLoader("arest_lambda", path)
    module = module_from_spec(spec_from_loader("arest_lambda", loader))
    module.__dict__.update(A=A, N=N, K=K, S=S, PHI=PHI, DEF=DEF)
    loader.exec_module(module)


# ---- the forms, as functions of functions ----
# What a definition ends in is applied after it and not within it, so a loop of definitions needs no stack.
LAST = object()
after = [None, None]


def comp(o, last):
    f = rho(o[1], last) if len(o) > 1 else ONE["id"]
    gs = [rho(g) for g in o[:1:-1]]
    if len(gs) == 1:
        g, = gs
        return lambda x: f(g(x))

    def run(x):
        for g in gs:
            x = g(x)
        return f(x)
    return run


def cons(o, last):
    fs = [rho(f) for f in o[1:]]
    if len(fs) == 2:
        f, g = fs
        return lambda x: [f(x), g(x)]
    return lambda x: [f(x) for f in fs]


def cond(o, last):
    p, f, g = rho(o[1]), rho(o[2], last), rho(o[3], last)
    return lambda x: f(x) if p(x) == "T" else g(x)


def let(o, last):  # defined in the file, as `= let`
    e, f = rho(o[1]), rho(o[2], last)
    return lambda x: f([e(x), *items(x)])


def pap(o, last):  # defined in the file, as `= pap`
    f = rho(o[1])
    return lambda x: f([*o[2:], *items(x)])


def const(o, last):
    k = o[1]
    return lambda x: k


FORMS = {"COMP": comp, "CONS": cons, "COND": cond, "CONST": const, "let": let, "pap": pap}
functions = {}


def named(n):
    """A definition, made when it is first applied: as it is applied, and as what another ends in."""
    if n not in functions:
        body = []

        def start(x):
            if not body:
                body.append(rho(defs[n], True))
            return body[0](x)

        def whole(x):
            r = start(x)
            while r is LAST:
                r = after[0](after[1])
            return r

        def end(x):
            after[0], after[1] = start, x
            return LAST
        functions[n] = whole, end
    return functions[n]


def select(i):
    def of(x):
        try:
            return x[i]
        except (TypeError, IndexError):
            return at([], x, i)
    return of


def rho(o, last=False):
    """The function that an object stands for (13.3.2), and with `last` one that may leave what it ends in to be applied."""
    if type(o) is int:
        return select(o - 1)
    if type(o) is str:
        if o in ONE:
            return ONE[o]
        n, f = (0, MANY[o]) if o in MANY else registered.get(o, (0, None))
        if f:
            return f if n == 1 else lambda x: f(*items(x))
        n = o if o in defs else "= " + o
        if n not in defs:
            raise NameError("nothing is defined as " + o)
        return named(n)[last]
    o = items(o)
    if type(o[0]) is str and o[0] in FORMS:
        return FORMS[o[0]](o, last)
    f = rho(o[0], last)
    return lambda x: f([o, x])


def apply(f, x):
    return rho(f)(x)
