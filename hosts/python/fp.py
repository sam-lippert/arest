"""AREST's evaluator in Python (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N, K, S,
PHI and DEF below, so it runs here as it stands. An atom is a string or a number, truth is the atoms "T" and "F", a
sequence is a list, or a Seq where it grows or is taken apart, and a store of cells is a Cells.

A definition is made a function of this language the first time it is applied. Its forms are applied to the names of its
arguments in place of their values, and what comes of that is the function's text: `COMP` puts one after the other, `CONS`
keeps the parts apart, a selector takes its part, and only what a primitive has to do is left to be done."""

# ---- objects ----


class Seq:  # n members of b from o on, or h before t
    __slots__ = ("b", "o", "n", "h", "t")

    def __init__(self, b, o, n, h=None, t=None):
        self.b, self.o, self.n, self.h, self.t = b, o, n, h, t


def flat(s):
    if s.b is None:
        b, x = [], s
        while type(x) is Seq and x.b is None:
            b.append(x.h)
            x = x.t
        b.extend(x if type(x) is list else x.b[x.o:x.o + x.n])
        s.b, s.o, s.h, s.t = b, 0, None, None
    return s


def items(x):
    if type(x) is list:
        return x
    flat(x)
    return x.b if x.o == 0 and x.n == len(x.b) else x.b[x.o:x.o + x.n]


def sel(x, i):
    if type(x) is list:
        return x[i]
    return x.h if i == 0 and x.b is None else flat(x).b[x.o + i]


def size_of(x):
    return len(x) if type(x) is list else x.n


def at(none, x, i):
    return sel(x, i) if i < size_of(x) else none


def tl(x):
    if type(x) is list:
        return x[1:] if len(x) <= 8 else Seq(x, 1, len(x) - 1)
    return x.t if x.b is None else Seq(x.b, x.o + 1, x.n - 1)


def apndl(y, x):
    n = size_of(x)
    return Seq(None, 0, n + 1, y, x) if n > 8 else [y, *items(x)]


def apndr(x, y):
    if type(x) is list:
        b = [*x, y]
        return b if len(b) <= 8 else Seq(b, 0, len(b))
    flat(x)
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
    n = size_of(x)
    k = min(j, n)
    if i >= k:
        return []
    if i == 0 and k == n:
        return x
    return x[i:k] if type(x) is list else Seq(flat(x).b, x.o + i, k - i)


def set_(x, i, y):
    if i >= size_of(x):
        return x
    b = list(items(x))
    b[i] = y
    return b


def atom(x):
    return type(x) in (str, int) or size_of(x) == 0


def eq(x, y):
    if type(x) is Seq or type(y) is Seq or type(x) is list and type(y) is list:
        if type(x) not in (list, Seq) or type(y) not in (list, Seq) or size_of(x) != size_of(y):
            return False
        return all(eq(a, b) for a, b in zip(items(x), items(y)))
    return type(x) is type(y) and x == y


class Cells:
    """A store of cells. The newest one has the map, and each before it says how it differs, so a change costs the same
    however many cells there are."""
    __slots__ = ("m", "k", "x", "next")

    def __init__(self, m):
        self.m, self.k, self.x, self.next = m, None, None, None


def root(s):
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


def store(s, k, x):
    m = root(s)
    if not m:
        return Cells({k: x})  # the empty store stands at many beginnings
    r = Cells(m)
    s.k, s.x, s.next, s.m = k, m.get(k), r, None
    m[k] = x
    return r


def fetch(none, s, k):
    x = root(s).get(k)
    return none if x is None else x


def has(s, k):
    return k in root(s)


def remove(s, k):
    m = dict(root(s))
    m.pop(k, None)
    return Cells(m)


def values(s):
    return list(root(s).values())


# ---- texts: their characters are those of Unicode ----


def codes(s):
    return list(map(ord, s))


def ofcodes(cs):
    return "".join(map(chr, items(cs)))


def implode(sep, xs):
    return sep.join(map(str, items(xs)))


def bytes_(s):
    return list(s.encode())


def ofbytes(bs):
    try:
        return bytes(items(bs)).decode()
    except (UnicodeDecodeError, ValueError):
        return ""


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


# ---- functions made of definitions ----


class V:
    """What stands for a value: `c` is a text of this language that gives it, `b` one that gives true or false, `k` a
    constant, `s` a sequence of such. `n` says that it is a number."""
    __slots__ = ("c", "b", "k", "s", "n")

    def __init__(self, c=None, b=None, k=None, s=None, n=False):
        self.c, self.b, self.k, self.s, self.n = c, b, k, s, n or type(k) is int

    def text(self):
        if self.c is not None:
            return self.c
        if self.b is not None:
            return f'("T" if {self.b} else "F")'
        return repr(self.k) if self.k is not None else f"[{','.join(v.text() for v in self.s)}]"

    def test(self):
        return self.b if self.b is not None else str(self.k == "T") if self.k is not None else f'{self.text()}=="T"'

    def truth(self):
        return self.b is not None or self.k in ("T", "F")


def known(k):
    return V(s=[known(x) for x in k]) if type(k) is list else V(k=k)


class Writer:
    """The statements of one function."""

    def __init__(self, home, depth):
        self.home, self.depth, self.out = home, depth, []

    def say(self, line):
        self.out.append(" " * self.depth + line)

    def name(self):
        self.home.count += 1
        return f"v{self.home.count}"

    def hold(self, code, n=False):
        c = self.name()
        self.say(f"{c}={code}")
        return V(c=c, n=n)

    def truth(self, code):
        c = self.name()
        self.say(f"{c}={code}")
        return V(b=c)

    def inner(self):
        return Writer(self.home, self.depth + 1)


def part(v, i, w):
    if v.s is not None:
        return v.s[i] if i < len(v.s) else V(s=[])
    return V(s=[]) if v.k is not None else w.hold(f"sel({v.c},{i})")


def call(f, n=False):
    return lambda w, *a: w.hold(f"{f}({','.join(v.text() for v in a)})", n)


def infix(op, n=True):
    return lambda w, a, b: w.hold(f"{a.text()}{op}{b.text()}", n)


def equal(w, a, b):
    simple = a.k is not None or b.k is not None or a.n or b.n
    return w.truth(f"{a.text()}=={b.text()}" if simple else f"eq({a.text()},{b.text()})")


# The primitives: how each is written, of its operand or of the parts of it.
ONE = {
    "id": lambda w, a: a,
    "length": lambda w, a: V(k=len(a.s)) if a.s is not None else w.hold(f"size_of({a.text()})", True),
    "null": lambda w, a: V(k="F" if a.s else "T") if a.s is not None else w.truth(f"size_of({a.text()})==0"),
    "atom": lambda w, a: w.truth(f"atom({a.text()})"),
    "not": lambda w, a: V(b=f"(not {a.test()})"),
    "tl": lambda w, a: V(s=a.s[1:]) if a.s is not None else call("tl")(w, a),
    "reverse": lambda w, a: V(s=a.s[::-1]) if a.s is not None else w.hold(f"items({a.text()})[::-1]"),
    "size": call("len", True), "codes": call("codes"), "ofcodes": call("ofcodes"), "bytes": call("bytes_"),
    "ofbytes": call("ofbytes"), "cells": lambda w, a: w.hold("Cells({})"), "values": call("values"),
}
MANY = {
    "+": (2, infix("+")), "*": (2, infix("*")),
    "monus": (2, lambda w, a, b: w.hold(f"max({a.text()}-{b.text()},0)", True)),
    "/": (2, lambda w, a, b: w.hold(f"{a.text()}//{b.text()} if {b.text()} else 0", True)),
    "mod": (2, lambda w, a, b: w.hold(f"{a.text()}%{b.text()} if {b.text()} else {a.text()}", True)),
    "eq": (2, equal),
    "lt": (2, lambda w, a, b: w.truth(f"{a.text()}<{b.text()}")), "le": (2, lambda w, a, b: w.truth(f"{a.text()}<={b.text()}")),
    "apndl": (2, lambda w, a, b: V(s=[a, *b.s]) if b.s is not None else call("apndl")(w, a, b)),
    "apndr": (2, lambda w, a, b: V(s=[*a.s, b]) if a.s is not None else call("apndr")(w, a, b)),
    "cat": (2, lambda w, a, b: V(s=a.s + b.s) if a.s is not None and b.s is not None else call("cat")(w, a, b)),
    "at": (3, call("at")), "extract": (3, call("extract")), "set": (3, call("set_")),
    "implode": (2, lambda w, a, b: w.hold(f"""f"{''.join('{' + v.text() + '}' for v in b.s)}\"""") if a.k == "" and b.s is not None else call("implode")(w, a, b)),
    "sub": (3, lambda w, s, a, b: w.hold(f"{s.text()}[{a.text()}:{b.text()}]")),
    "split": (2, lambda w, s, a: w.hold(f"{s.text()}.split({a.text()})")),
    "fetch": (3, call("fetch")), "has": (2, lambda w, a, b: w.truth(f"has({a.text()},{b.text()})")),
    "store": (3, call("store")), "remove": (2, call("remove")), "apply": (2, call("apply")),
}
registered = {}


def joined(w, a, b, x, y):
    """One name for what two ways of an expression give, or one for each part where both give as many."""
    if x.s is not None and y.s is not None and len(x.s) == len(y.s):
        return V(s=[joined(w, a, b, p, q) for p, q in zip(x.s, y.s)])
    c = w.name()
    if x.truth() and y.truth():
        a.say(f"{c}={x.test()}")
        b.say(f"{c}={y.test()}")
        return V(b=c)
    a.say(f"{c}={x.text()}")
    b.say(f"{c}={y.text()}")
    return V(c=c, n=x.n and y.n)


def branch(w, c, a, b):
    w.say(f"if {c.test()}:")
    w.out.extend(a.out or [" " * a.depth + "pass"])
    if b.out:
        w.say("else:")
        w.out.extend(b.out)


def parts(x, n, w):
    return x.s if x.s is not None else [part(x, i, w) for i in range(n)]


def gen(o, x, w):
    if type(o) is int:
        return part(x, o - 1, w)
    if type(o) is str:
        if o in ONE:
            return ONE[o](w, x)
        if o in MANY:
            n, f = MANY[o]
            return f(w, *parts(x, n, w))
        if o in registered:
            n = registered[o][0]
            return w.hold(f"registered[{o!r}][1]({','.join(v.text() for v in ([x] if n == 1 else parts(x, n, w)))})")
        if o in defs:
            if x.s is None:
                raise TypeError(f"{o} is applied to what is not known to be a sequence, in {w.home.name}")
            f = w.home.batch.ref(o, len(x.s))
            return w.hold(f"{f}({','.join(v.text() for v in x.s)})" if x.s else f)
        raise NameError(f"nothing is defined as {o}, in {w.home.name}")
    form = o[0]
    if form == "CONST":
        return w.home.batch.constant(o[1]) if type(o[1]) is list and o[1] else known(o[1])
    if form == "COMP":
        for f in reversed(o[1:]):
            x = gen(f, x, w)
        return x
    if form == "CONS":
        return V(s=[gen(f, x, w) for f in o[1:]])
    if form == "let":
        return gen(o[2], V(s=[gen(o[1], x, w), *x.s]), w)
    if form == "COND":
        c = gen(o[1], x, w)
        if c.k is not None:
            return gen(o[2] if c.k == "T" else o[3], x, w)
        a, b = w.inner(), w.inner()
        r = joined(w, a, b, gen(o[2], x, a), gen(o[3], x, b))
        branch(w, c, a, b)
        return r
    raise TypeError(f"no form {form}")


def last(o, x, w):
    """What comes last in a function. A definition there is gone on with in place, where it is the function itself or a
    part of it, so a loop of definitions needs no stack."""
    if type(o) is str and o in defs and x.s is not None:
        h = w.home
        k = 0 if o == h.name else h.state(o, len(x.s)) if o.startswith(h.name + "/") else -1
        if k == 0 and len(x.s) == h.arity or k > 0:
            ps = h.states[o][1] if k else h.params
            moved = [(p, v.text()) for p, v in zip(ps, x.s) if p != v.text()]
            if moved:
                w.say(f"{','.join(p for p, _ in moved)}={','.join(v for _, v in moved)}")
            h.loops = True
            w.say(f"pc={k}")
            w.say("continue")
            return
    if type(o) is list:
        if o[0] == "COMP":
            for f in reversed(o[2:]):
                x = gen(f, x, w)
            return last(o[1], x, w)
        if o[0] == "let":
            return last(o[2], V(s=[gen(o[1], x, w), *x.s]), w)
        if o[0] == "COND":
            c = gen(o[1], x, w)
            if c.k is not None:
                return last(o[2] if c.k == "T" else o[3], x, w)
            a, b = w.inner(), w.inner()
            last(o[2], x, a)
            last(o[3], x, b)
            return branch(w, c, a, b)
    w.say(f"return {gen(o, x, w).text()}")


class Home:
    """One function that is being written."""

    def __init__(self, name, arity, batch):
        self.name, self.arity, self.batch, self.count, self.states, self.loops = name, arity, batch, 0, {}, False
        self.params = [f"p{i}" for i in range(arity)]

    def state(self, o, n):
        if o not in self.states:
            k = len(self.states) + 1
            self.states[o] = (k, [f"q{k}_{i}" for i in range(n)])
        return self.states[o][0]

    def code(self, name):
        def args(ps):
            return V(s=[V(c=p) for p in ps])
        w = Writer(self, 3)
        # a primitive's function is one that applies it
        last(defs.get(self.name, self.name), V(c="p0") if self.arity == 1 and self.name in ONE else args(self.params), w)
        cases = [w.out]
        seen = 0
        while seen < len(self.states):
            o, (_, ps) = list(self.states.items())[seen]
            w = Writer(self, 3)
            last(defs[o], args(ps), w)
            cases.append(w.out)
            seen += 1
        head = f"def {name}({','.join(self.params)}):"
        if not self.loops:
            return "\n".join([head, " if True:", "  if True:", *cases[0]])
        body = [head, " pc=0", " while True:"]
        for k, c in enumerate(cases):
            body += [f"  if pc=={k}:", *c]
        return "\n".join(body)


made = {}  # each function that is made, by its name and how many arguments it takes
names = {}
space = {}  # what the functions that are made see
kept = {}


def once(f):
    """What takes no arguments is a value, found once."""
    if f not in kept:
        kept[f] = f()
    return kept[f]


class Batch:
    def __init__(self):
        self.todo = []

    def ref(self, name, arity):
        key = (name, arity)
        if key not in names:
            names[key] = f"f{len(names)}"
            self.todo.append((name, arity, names[key]))
        return names[key] if arity else f"once({names[key]})"

    def constant(self, k):
        name = f"k{len(space)}"
        space[name] = k
        return V(c=name)


def function_of(name, arity):
    key = (name, arity)
    if key not in made:
        if name not in defs and name not in ONE and name not in MANY:
            raise NameError("nothing is defined as " + name)
        batch, code, new = Batch(), [], []
        names.pop(key, None)
        batch.ref(name, arity)
        while batch.todo:
            n, a, f = batch.todo.pop()
            code.append(Home(n, a, batch).code(f))
            new.append((n, a, f))
        exec("\n".join(code), space)
        for n, a, f in new:
            made[n, a] = space[f]
    return made[key]


def apply(f, x):
    """f:x, for a function that is an object: a definition or a primitive by its name, a selector, or one that waits for
    the rest of its arguments."""
    if type(f) is str:
        v = items(x)
        return function_of(f, len(v))(*v)
    if type(f) is int:
        return sel(x, f - 1)
    o = items(f)
    if o[0] == "pap":
        v = o[2:] + items(x)
        return function_of(o[1], len(v))(*v)
    raise TypeError("no function: " + repr(o)[:80])


space.update(sel=sel, size_of=size_of, at=at, tl=tl, apndl=apndl, apndr=apndr, cat=cat, extract=extract, set_=set_, eq=eq, atom=atom, items=items,
             Cells=Cells, store=store, fetch=fetch, has=has, remove=remove, values=values, codes=codes, ofcodes=ofcodes, implode=implode,
             bytes_=bytes_, ofbytes=ofbytes, registered=registered, once=once, apply=apply)
