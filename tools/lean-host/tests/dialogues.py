"""Hold the worked examples of the literature against the answers that they print.

Run python -B tests/dialogues.py after building readings-census and the Java host. AREST_TEST_HOST names another host.
Each folder of examples that has a dialogue is an app: its readings, and a conversation with it. The lines of a dialogue:

  add: S.   del: S.      a fact is added or taken back, one step each; T 'x' exists says an object alone
  begin ... end          one step of several
  Person 'Ann' has what Child Count?
                         a question about one fact type: the values that fill each what
  next T 'x'             the transitions that the object may take: each with what it states and the Status it leads to
  do t T 'x' U 'y'       the object takes the transition t, with y for the role that another object fills
  as User 'u'            who speaks from there on, and as no one ends it
  = ...                  the answer: accepted, rejected with each sentence that is broken, a warning, or the values
  ! ...                  what the program does not do yet: it gives another answer than the one above, which stands
  waits for: ...         what the program must do before the dialogue can go on: what stands below is not asked yet
  app: name.md           another app, empty
  read: S                sentences that the app gets too: a compile over the same store
  tables                 the tables of the app, with a star at what is in the key
"""

from contextlib import closing
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import unittest

import defaults
import effects
import toolbox


EXAMPLES = effects.ROOT / "tools/lean-host/examples"
# what a sentence that names its fact type in other words is a fact of
NAMED = {"AcademicTeachesSubject": "Teaching", "OrderIsCurrentlyInStatus": "ObjectTypeInstanceIsCurrentlyInStatus",
         "CustomerPlacesOrder": "OrderIsPlacedByCustomer"}


# what a compile calls a sentence that it does not read in full
SHORT = ("  is not read: ", "  holds nothing: ", "  derives nothing: ", "  holds in part: ")

def quoted(said):
    """A sentence with each number in quotes, as each other value is."""
    return re.sub(r"(?<= )(-?\d+(?:\.\d+)?)(?=[ .?])", r"'\1'", said)


def fact(said):
    """The fact that a sentence says. An objectified fact type is named by the entity type that objectifies it."""
    alone = re.fullmatch(r"(.*?) '([^']*)' exists\.?", said)
    if alone:
        return ["ObjectTypeInstanceIsInstanceOfObjectType", alone[2], alone[1]]
    name, *values = toolbox.fact(quoted(said).replace("- ", " "))
    return [NAMED.get(name, name), *values]


def turns(text):
    """Each line that says something, with the answers under it and whether the program gives them."""
    turn = None
    for line in filter(str.strip, text.splitlines()):
        if line.startswith("waits for: "):
            break
        if line.startswith("="):
            turn[1].append(line[1:].strip())
        elif line.startswith("!"):
            turn[2] = False
        elif not line.startswith("#"):
            if turn:
                yield turn
            turn = [line.strip(), [], True]
    if turn:
        yield turn


def broken(answers):
    """The sentences that a step is refused for, or warns of, without the instances in brackets."""
    said = [re.sub(r" \([^()]*\)$", "", a.split(": ", 1)[1]) for a in answers if a.startswith(("rejected", "warning"))]
    return sorted(set(said))


class Dialogues(unittest.TestCase):
    rpc, call, stop_host = effects.Effects.rpc, effects.Effects.call, effects.Effects.stop_host
    packaged, said = toolbox.Toolbox.packaged, toolbox.Toolbox.said

    def step(self, lines):
        """The answer to one step: the facts that come, and those that go or give their place to them."""
        adds = [fact(s) for add, s in lines if add]
        gone = [[[s.split(" '")[0], fact(s)[1]], [fact(s)[0], *fact(s)[2:]]] for add, s in lines if not add]
        if not gone:
            return self.call("assert", adds)
        if not adds:
            return self.call("retract", *gone)
        collection = gone[0][0]
        return self.call("replace", [collection, *[[f[0], *f[2:]] for f in adds if f[1] == collection[1]]])

    def recipe(self, question):
        """What query takes for a question about one fact type, and the value at each role, none where it asks what."""
        parts, roles = "", []
        for part in re.findall(r"what (?:[A-Z][\w]*(?: (?=[A-Z]))?)+|'[^']*'|[^' ]+", quoted(question).rstrip("?")):
            if part.startswith("'"):
                roles.append(part[1:-1])
            elif part.startswith("what "):
                roles.append(None)
                parts += part[5:].replace(" ", "")
            else:
                parts += part[0].upper() + part[1:]
        recipe = NAMED.get(parts, parts)
        for at, value in enumerate(roles, 1):
            if value is not None:
                recipe = ["sel", recipe, at, value]
        return recipe, roles

    def values(self, question):
        """The values that fill each what of a question."""
        recipe, roles = self.recipe(question)
        rows = self.call("query", recipe)
        return sorted({", ".join(v for v, r in zip(row, roles) if r is None) for row in rows})

    def offered(self, item):
        """The transitions that an object may take, each as it is said: its name, its fact type and where it leads."""
        moves = map(dict, self.call("actions", item))
        return sorted((m["transition"], m["fact type"], m["to"]) for m in moves if "transition" in m)

    def act(self, line):
        """Whether an object took a transition."""
        kind, item, *others = re.split(r" ?'([^']*)' ?", line.split(" ", 2)[2])
        given = dict(zip(others[::2], others[1::2]))
        moves = [dict(m) for m in self.call("actions", item)]
        fields = next((m["fields"] for m in moves if m.get("transition") == line.split()[1]), [])
        answer = dict(self.call("submit", kind, item, line.split()[1], [[role, given[t]] for role, t in fields if t in given]))
        return "accepted" if answer["status"] == "200" else "rejected"

    def read(self, readings):
        """Whether the store took the readings, and what a refusal or the list of sentences not read in full says."""
        if getattr(self, "host", None):
            self.stop_host()
        if getattr(self, "store", None) is None:
            self.packaged(readings)
        (type(self).root / "package/toolbox.md").write_text(readings, encoding="utf-8")
        built = subprocess.run([*effects.JAVA, "Compile", type(self).root / "package", self.store], cwd=type(self).root,
                               env=type(self).env, timeout=240, capture_output=True, encoding="utf-8", errors="replace")
        short = [line for line in built.stdout.splitlines() if line.startswith(SHORT)]
        if built.returncode or short:
            return "rejected", built.stderr + built.stdout
        self.readings = readings
        return "accepted", ""

    def tables(self, names):
        """The tables of these names, as the store has them."""
        said = []
        with closing(sqlite3.connect(Path(self.store) / "store.db")) as db:
            for name in names:
                columns = db.execute(f'PRAGMA table_info("{name.removeprefix("view ")}")').fetchall()
                words = [("*" if c[5] else "") + (c[1].removeprefix(name) or c[1]) for c in columns]
                said.append(f"{name}(" + ", ".join(re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", w) for w in words) + ")")
        return said

    def speak(self, name):
        self.stop_host()
        self.env.pop("AREST_LOGIN", None)
        if name:
            self.env["AREST_LOGIN"] = name

    def answer(self, line, answers, step):
        """The answer that a line should have, and the one it has."""
        first, _, rest = line.partition(" ")
        refused = answers[0].startswith("rejected")
        if first in ("app:", "read:"):
            app = rest.removesuffix(".md")
            if first == "app:":
                self.store = None
            readings = (EXAMPLES / app / (app + ".md")).read_text(encoding="utf-8") if first == "app:" else self.readings + "\n" + rest
            taken, why = self.read(readings)
            named = [s for s in broken(answers) if refused and s.rstrip(".") not in why]
            return ("rejected" if refused else "accepted", []), (taken, named)
        if first in ("add:", "del:", "end"):
            got = self.step(step)
            stopped = got[0] == "refused"
            said = self.said(got[1]) if stopped else [v[0] for t, vs in got[4:] if t == "warnings" for v in vs]
            return (("rejected" if refused else "accepted", broken(answers)),
                    ("rejected" if stopped else "accepted", sorted(set(said))))
        if first == "next":
            return [] if answers == ["none"] else sorted(
                (a.split(":")[0], fact(re.split(r"[:.] ", a)[1])[0], a.rstrip(".").rsplit(" To ")[1]) for a in answers
            ), self.offered(line.split("'")[1])
        if first == "do":
            return answers[0].split(":")[0], self.act(line)
        if first == "tables":
            return answers, self.tables(a.split("(")[0] for a in answers)
        if refused:
            reply = self.rpc("tools/call", {"name": "query", "arguments": {"args": [self.recipe(line)[0]]}})
            return True, reply["isError"]
        if not re.search(r"\bwhat [A-Z]", line):
            return answers, ["yes" if fact(line.rstrip("?")) in self.held(line) else "no"]
        return [] if answers[0].startswith("No ") else sorted(answers[0].split(", ")), self.values(line)

    def held(self, question):
        name, *values = fact(question.rstrip("?"))
        return [[name, *row] for row in self.call("query", ["sel", name, 1, values[0]])]

    def converse(self, name):
        """Each line of a dialogue that says or asks something, with whether the program answers it as it should, that
        answer and the one it gives."""
        lines = None
        for line, answers, open_ in turns((EXAMPLES / name / (name + ".dialogue")).read_text(encoding="utf-8")):
            first = line.split(" ", 1)[0]
            if first == "as":
                self.speak(line.split("'")[1] if "'" in line else None)
            elif first == "begin":
                lines = []
            elif first in ("add:", "del:") and lines is not None:
                lines.append((first == "add:", line[5:]))
            else:
                step, lines = lines or [(first == "add:", line[5:])], None
                yield (line, open_, *self.answer(line, answers or ["accepted"], step))


def conversation(name):
    said = (EXAMPLES / name / (name + ".dialogue")).read_text(encoding="utf-8")
    waits = re.search(r"^waits for: (.*)$", said, re.MULTILINE)

    def test(self):
        asked = 0
        for asked, (line, given, wanted, got) in enumerate(self.converse(name), 1):
            with self.subTest(line=line):
                (self.assertEqual if given else self.assertNotEqual)(got, wanted)
        if not asked:
            self.skipTest("it waits for " + waits[1])
    return test


for name in sorted(p.parent.name for p in EXAMPLES.glob("*/*.dialogue")):
    setattr(Dialogues, "test_" + name.replace("-", "_"), conversation(name))


if __name__ == "__main__":
    unittest.main()
