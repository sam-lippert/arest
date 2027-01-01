"""The vocabulary and the strict mu, a peer of tools/java-runner/Arest.java.

A selector on an atom is bottom, and so are a second DEF of a name, a comparison across kinds of atoms and a selection out
of range. Booleans are the atoms "T" and "F", a number is an int held to 64 bits, a text is a str and a sequence a tuple.
No meaning lives here and no speed: what a host does in a way of its own every other host must do too. The laws are
lambda's.

A file of definitions is read as it is written, DEF(name, body); and DOC(text); to a line. A name is found where its line
starts, and its body is read when it is first applied.
"""

import os
import re
import sys

# mu recurs as deep as a form is nested, and a call of Python from Python takes no room on the machine's stack
sys.setrecursionlimit(10 ** 8)

DEFS, PRIMS = {}, {}
# the bytes of each file read, by the path it was read from (module:text answers lambda's)
LOADED = {}
MIN, MAX = -2 ** 63, 2 ** 63 - 1


class Bottom(Exception):
    """No answer, with why, and the definitions it arose in, the innermost first."""

    def __init__(self, why, *names):
        super().__init__(why)
        self.why, self.names = why, list(names)

    def __str__(self):
        return self.why + (" -- in " + " < ".join(self.names) if self.names else "")


def show(x):
    return "<" + ", ".join(map(show, x)) + ">" if type(x) is tuple else str(x)


def seq(x):
    if type(x) is not tuple:
        raise Bottom("expected sequence, got atom: " + show(x))
    return x


def at(x, i):
    if not 0 <= i < len(seq(x)):
        raise Bottom(f"index {i} out of {len(x)}")
    return x[i]


def pair(x):
    """The first two members of a sequence, which a function of two values reads."""
    if len(seq(x)) < 2:
        raise Bottom("a pair expected: " + show(x))
    return x[0], x[1]


def text(x):
    if type(x) is tuple:
        raise Bottom("a sequence where a text belongs")
    return str(x)


def num(n):
    if not MIN <= n <= MAX:
        raise Bottom(f"a number past 64 bits: {n}")
    return n


def truth(b):
    return "T" if b else "F"


def numbers(x):
    a, b = pair(x)
    for n in a, b:
        if type(n) is not int:
            raise Bottom("a number expected: " + show(n))
    return a, b


def ordered(x):
    """Two numbers, or two texts, which stand in the order of their characters."""
    a, b = pair(x)
    if type(a) is not type(b) or type(a) is tuple:
        raise Bottom("compare across atom kinds: " + show(a) + " vs " + show(b))
    return a, b


def some(x, name):
    if not seq(x):
        raise Bottom(name + " of <>")
    return x


def quotient(x):
    a, b = numbers(x)
    if b == 0:
        raise Bottom("division by zero")
    return num(abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1))


def transposed(x):
    return tuple(tuple(at(row, i) for row in x) for i in range(len(seq(x[0])))) if seq(x) else ()


def imploded(x):
    between, parts = pair(x)

    def word(e):
        if type(e) is tuple:
            raise Bottom("implode on sequence")
        return str(e)
    return word(between).join(map(word, seq(parts)))


def characters(x):
    if type(x) is not str:
        raise Bottom("chars of a non-text")
    return tuple(x)


def lexed(x):
    """The words of a text, ten fields to each as metamodel/resolution.md says them: the word, without the marks around it,
    without its closing digits, those digits, in small letters, what of it is quoted, whether a capital opens it, without
    the hyphen that binds it, whether it is quoted, and by which quotation."""
    if type(x) is not str:
        raise Bottom("lex of a non-text")
    quoted, words = [m.span() for m in re.finditer(r"'[^']*'", x)], []
    for m in re.finditer(r"[^ \t\n\x0b\f\r]+", x):
        word, (start, end) = m[0], m.span()
        k = next((k for k, (a, b) in enumerate(quoted, 1) if start < b and a < end), 0)
        inside = x[max(start, quoted[k - 1][0] + 1):min(end, quoted[k - 1][1] - 1)] if k else ""
        bare = word.strip(".;:,")
        base = bare.rstrip("0123456789")
        bound = word
        if len(word) > 1 and word.endswith("-"):
            bound = word[:-1]
        elif len(word) > 1 and word.startswith("-"):
            bound = word[1:]
        small = re.sub("[A-Z]+", lambda m: m[0].lower(), word)
        words.append((word, bare, base, bare[len(base):], small, inside, truth("A" <= base[:1] <= "Z"), bound, truth(k), k))
    return tuple(words)


# Backus's primitives (11.2.3), each as Arest.java defines it
PRIMS.update({
    "id": lambda x: x,
    "tl": lambda x: some(x, "tl")[1:],
    "tlr": lambda x: some(x, "tlr")[:-1],
    "1r": lambda x: some(x, "1r")[-1],
    "atom": lambda x: truth(type(x) is not tuple),
    "null": lambda x: truth(x == ()),
    "not": lambda x: truth(x != "T"),
    "length": lambda x: len(seq(x)),
    "reverse": lambda x: seq(x)[::-1],
    "trans": transposed,
    "implode": imploded,
    "chars": characters,
    "lex": lexed,
    "/": quotient,
    "+": lambda x: num(sum(numbers(x))),
    "apply": lambda x: Ev(*pair(x)),
})
for name, f in {
    "apndl": lambda a, s: (a, *seq(s)),
    "apndr": lambda s, a: (*seq(s), a),
    "distl": lambda a, s: tuple((a, e) for e in seq(s)),
    "distr": lambda s, a: tuple((e, a) for e in seq(s)),
    "cat": lambda a, b: seq(a) + seq(b),
    "eq": lambda a, b: truth(a == b),
    "and": lambda a, b: truth(a == "T" and b == "T"),
}.items():
    PRIMS[name] = lambda x, f=f: f(*pair(x))
for name, f in {"-": lambda a, b: a - b, "*": lambda a, b: a * b}.items():
    PRIMS[name] = lambda x, f=f: num(f(*numbers(x)))
for name, f in {"lt": lambda a, b: a < b, "le": lambda a, b: a <= b, "ge": lambda a, b: a >= b, "gt": lambda a, b: a > b}.items():
    PRIMS[name] = lambda x, f=f: truth(f(*ordered(x)))


def register(name, f):
    """Into the surface of DEFS: a registered function is found by its name after any DEF of it."""
    if name in PRIMS:
        raise Bottom("duplicate registration: " + name)
    PRIMS[name] = f


def of_kind(body):
    """An object of a kind, <MADE, m, o>, does what the function that m makes of o does (lambda/base; Core.Made: Den_made).
    Neither changes, so the function is made when the object is first applied, and kept in its place."""
    return Ev(body[1], body[2]) if type(body) is tuple and len(body) == 3 and body[0] == "MADE" else body


def Ev(f, x):
    """The value of a form applied to an object (Backus 13.3.2)."""
    if type(f) is int:
        if type(x) is not tuple:
            raise Bottom(f"selector {f} on atom: {show(x)}")
        if not 1 <= f <= len(x):
            raise Bottom(f"selector {f} out of range {len(x)}")
        return x[f - 1]
    if type(f) is str:
        body = DEFS.get(f)
        if body is None:
            if f not in PRIMS:
                raise Bottom("unresolved atom: " + f)
            return PRIMS[f](x)
        if type(body) is Later:
            body = DEFS[f] = of_kind(body.read())
        try:
            return Ev(body, x)
        except Exception as e:
            e = e if isinstance(e, Bottom) else Bottom(f"{e}")
            if len(e.names) < 24:
                e.names.append(f)
            raise e from None
    head = at(f, 0)
    # a form that lambda defines is lambda's (metacomposition); construction and the constant are applied as what they
    # are proved to be (Algebra: Den_cons, Den_const)
    if head == "CONS":
        return tuple([Ev(g, x) for g in f[1:]])
    if head == "CONST":
        return at(f, 1)
    if type(head) is not str or head in DEFS:
        return Ev(head, (f, x))
    if head == "COMP":
        for g in f[:0:-1]:
            x = Ev(g, x)
        return x
    if head == "COND":
        return Ev(f[2] if Ev(f[1], x) == "T" else f[3], x)
    if head == "ALPHA":
        return tuple([Ev(f[1], e) for e in seq(x)])
    if head == "INSERT":
        if not seq(x):
            raise Bottom("INSERT on empty")
        # cat is associative, so n sequences are joined in one pass (Core.Bridge: insL_cat)
        if len(x) > 2 and f[1] == "cat" and "cat" not in DEFS:
            return tuple([e for s in x for e in seq(s)])
        out = x[-1]
        for e in x[-2::-1]:
            out = Ev(f[1], (e, out))
        return out
    if head == "WHILE":
        while Ev(f[1], x) == "T":
            x = Ev(f[2], x)
        return x
    raise Bottom("unknown form: " + head)


# ---- the reader -----------------------------------------------------------------------------------------------------

WORD = re.compile(r'\s*(?://[^\n]*\s*)*(?:([A-Z]+)\(|"((?:[^"\\]|\\.)*)"|(-?[0-9]+)|([,);]))', re.S)
ESCAPE = re.compile(r"\\(?:x([0-9a-fA-F]{2})|u([0-9a-fA-F]{4})|(.))", re.S)
ESCAPED = {"n": "\n", "r": "\r", "t": "\t", "b": "\b", "f": "\f", "0": "\0"}


def unescaped(s):
    if "\\" in s:
        s = ESCAPE.sub(lambda m: chr(int(m[1] or m[2], 16)) if m[1] or m[2] else ESCAPED.get(m[3], m[3]), s)
        # a character past 16 bits is written as the two halves of it
        s = s.encode("utf-16", "surrogatepass").decode("utf-16", "surrogatepass")
    # a text that stands in many places is held once
    return sys.intern(s)


def made(word, given):
    """What a word of the vocabulary makes of what stands in its parentheses, or None."""
    if word == "S" or word == "PHI" and not given:
        return tuple(given)
    if len(given) == 1:
        x = given[0]
        if word == "K" and type(x) is not Plain:
            return "CONST", x
        if word == "N" and type(x) is Plain and type(x.value) is int and MIN <= x.value <= MAX:
            return x.value
        if word == "A" and type(x) is Plain and type(x.value) is str:
            return x.value
    return None


class Plain:
    """A text or a numeral as it is written, which A or N makes an object of."""

    def __init__(self, value):
        self.value = value


def statements(source, where):
    """Each statement of a text: DEF with a name and a body, or DOC with a text."""
    i, stack, last = 0, [], ";"

    def refused():
        return Bottom(f"lambda reader: {where} at {i}: {source[i:i + 40]!r}")
    while (m := WORD.match(source, i)) is not None:
        word, string, number, mark = m.groups()
        # an element stands after a word or a comma, and a mark after an element
        if mark == ")" and not (stack and last != ",") or mark == "," and not (stack and last == ")") \
                or mark == ";" and (stack or last != ")") or mark is None and last not in (("(", ",") if stack else ";"):
            raise refused()
        last = mark or ("(" if word else ")")
        if word:
            stack.append((word, []))
        elif mark is None:
            stack[-1][1].append(Plain(int(number) if string is None else unescaped(string)))
        elif mark == ")":
            word, given = stack.pop()
            if stack:
                x = made(word, given)
                if x is None or stack[-1][0] not in ("S", "K", "DEF"):
                    raise refused()
                stack[-1][1].append(x)
            elif word == "DEF" and len(given) == 2 and type(given[0]) is Plain and type(given[1]) is not Plain:
                yield word, given[0].value, given[1]
            elif word == "DOC" and len(given) == 1 and type(given[0]) is Plain:
                yield word, given[0].value, None
            else:
                raise refused()
        i = m.end()
    if stack or last != ";" or source[i:].strip():
        raise refused()


class Later:
    """The body of a DEF, read when it is first applied."""

    def __init__(self, source, name, where):
        self.source, self.name, self.where = source, name, where

    def read(self):
        for _, name, body in statements(self.source.decode("utf-8"), f"{self.where}, DEF {self.name}"):
            if name == self.name:
                return body
        raise Bottom(f"lambda reader: {self.where}: the name of DEF {self.name} is not plain text")


OPENS = b'DEF("'


def load_defs(path):
    """The definitions of a file, each kept as its bytes. A DEF starts its line, and a text holds no line's end."""
    try:
        with open(path, "rb") as file:
            source = LOADED[path] = file.read()
    except OSError as e:
        raise Bottom(f"lambda reader: cannot read {path}: {e.strerror}") from None
    start = 0 if source.startswith(OPENS) else source.find(b"\n" + OPENS) + 1
    while source.startswith(OPENS, start):
        after = source.find(b"\n" + OPENS, start) + 1
        name = source[start + len(OPENS):source.index(b'"', start + len(OPENS))].decode("utf-8")
        if name in DEFS:
            raise Bottom("duplicate DEF: " + name)
        body = Later(source[start:after or len(source)], name, path)
        # a file that was cut short ends inside its last DEF
        DEFS[name] = body if after else body.read()
        if not after:
            return
        start = after


def setting(name, default=""):
    return os.environ.get(name) or default
