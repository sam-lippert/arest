"""A shortcut of the Python host, which has no compiler of its own for functions of functions: a definition is written as a
function of this language. Its forms are applied to the names of its arguments in place of their values, and what comes of
that is the function's text: `COMP` puts one after the other, `CONS` keeps the parts apart, a selector takes its part, and
only what a primitive has to do is left to be done. It changes no answer: `check.sh` runs the host with it and without."""
import fp
from fp import defs, items, registered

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


def infix(op):
    return lambda w, a, b: w.hold(f"{a.text()}{op}{b.text()}", True)


def equal(w, a, b):
    simple = a.k is not None or b.k is not None or a.n or b.n
    return w.truth(f"{a.text()}=={b.text()}" if simple else f"eq({a.text()},{b.text()})")


# How each primitive is written, of its operand or of the parts of it.
ONE = {
    "id": lambda w, a: a, "tl": lambda w, a: V(s=a.s[1:]) if a.s is not None else call("tl")(w, a),
    "null": lambda w, a: V(k="F" if a.s else "T") if a.s is not None else w.truth(f"size_of({a.text()})==0"),
    "atom": lambda w, a: w.truth(f"not is_seq({a.text()}) or size_of({a.text()})==0"),
    "chars": call("list"), "code": call("ord"), "char": call("chr"),
    "text": lambda w, a: w.hold(f"""f"{''.join('{' + v.text() + '}' for v in a.s)}\"""") if a.s is not None else call("text")(w, a),
    "length": lambda w, a: V(k=len(a.s)) if a.s is not None else call("size_of", True)(w, a),
    "not": lambda w, a: V(b=f"(not {a.test()})"),
    "reverse": lambda w, a: V(s=a.s[::-1]) if a.s is not None else w.hold(f"items({a.text()})[::-1]"),
    "size": call("len", True), "codes": call("codes"), "ofcodes": call("ofcodes"), "values": call("values"),
}
MANY = {
    "apndl": (2, lambda w, a, b: V(s=[a, *b.s]) if b.s is not None else call("apndl")(w, a, b)), "eq": (2, equal), "apply": (2, call("apply")),
    "+": (2, infix("+")), "*": (2, infix("*")), "monus": (2, lambda w, a, b: w.hold(f"max({a.text()}-{b.text()},0)", True)),
    "/": (2, lambda w, a, b: w.hold(f"{a.text()}//{b.text()} if {b.text()} else 0", True)),
    "mod": (2, lambda w, a, b: w.hold(f"{a.text()}%{b.text()} if {b.text()} else {a.text()}", True)),
    "lt": (2, lambda w, a, b: w.truth(f"{a.text()}<{b.text()}")), "less": (2, lambda w, a, b: w.truth(f"{a.text()}<{b.text()}")),
    "apndr": (2, lambda w, a, b: V(s=[*a.s, b]) if a.s is not None else call("apndr")(w, a, b)),
    "cat": (2, lambda w, a, b: V(s=a.s + b.s) if a.s is not None and b.s is not None else call("cat")(w, a, b)),
    "at": (3, call("at")), "extract": (3, call("extract")), "set": (3, call("set_")), "implode": (2, call("implode")),
    "sub": (3, lambda w, s, a, b: w.hold(f"{s.text()}[{a.text()}:{b.text()}]")), "split": (2, lambda w, s, a: w.hold(f"{s.text()}.split({a.text()})")),
    "fetch": (3, call("fetch")), "has": (2, lambda w, a, b: w.truth(f"has({a.text()},{b.text()})")), "store": (3, call("store")),
}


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
        last(defs[self.name], args(self.params), w)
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
space = {**vars(fp), "text": fp.ONE["text"]}  # what the functions that are made see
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


def named(n):
    if n.startswith("= ") or n.startswith("Native."):
        return plain(n)

    def whole(x):
        v = items(x)
        return function_of(n, len(v))(*v)
    return whole, whole


plain, fp.named = fp.named, named
space["once"] = once
