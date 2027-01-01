"""JSON as the core's objects, and back.

An array, or an object's members in order, is a sequence, a member being <key, value>. A string is an atom, a number is its
numeral as text, as the store holds every value, true and false are T and F, and null is the empty sequence. An answer is
written as JSON: a sequence as an array, a text as a string and a number of the core's own as a number.
"""

import json
import re

NUMERAL = re.compile(r"(-?)([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?")


def plain(numeral):
    """A numeral without exponent or trailing zeros after the point: 1.50 is 1.5 and 1e3 is 1000."""
    sign, whole, part, power = NUMERAL.fullmatch(numeral).groups()
    digits, point = whole + (part or ""), len(whole) + int(power or 0)
    if abs(int(power or 0)) > 10000:
        raise ValueError("a number out of range: " + numeral[:40])
    digits = "0" * (1 - point) + digits
    point = max(point, 1)
    digits = digits.ljust(point, "0")
    front, back = digits[:point].lstrip("0") or "0", digits[point:].rstrip("0")
    n = front + ("." + back if back else "")
    return n if n == "0" else sign + n


def made(x):
    if type(x) is list:
        return tuple(map(made, x))
    if x is None:
        return ()
    return x if type(x) is not bool else "T" if x else "F"


def parse(source):
    def refused(word):
        raise ValueError("JSON: " + word)
    return made(json.loads(source, parse_int=plain, parse_float=plain, parse_constant=refused,
                           object_pairs_hook=lambda members: [[k, v] for k, v in members]))


def write(x):
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"))


def member(o, name, default=None):
    """An object's member of that name, where the object is read as its members in order."""
    if type(o) is tuple:
        for m in o:
            if type(m) is tuple and len(m) == 2 and m[0] == name:
                return m[1]
    return default
