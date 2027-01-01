"""Hold the worked examples of the literature against the answers that they print.

Run python -B tests/dialogues.py after building readings-census and the Java host. AREST_TEST_HOST names another host.
Each folder of examples that has a dialogue is an app: its readings, and a conversation with it. The lines of a dialogue:

  add: S.   del: S.      a fact is added or taken back, one step each; T 'x' exists says an object alone
  begin ... end          one step of several
  Person 'Ann' has what Child Count?
                         a question in the words of the readings: the values that fill each what, a line for each row of
                         more than one, or yes or no where it says no what
  next T 'x'             the transitions that the object may take: each with what it states and the Status it leads to
  links T 'x'            what the one who speaks may do from the object: its transitions, what else may be done with it, and
                         the objects and collections that its page leads to
  do t T 'x' U 'y'       the object takes the transition t, with y for the role that another object fills
  as User 'u'            who speaks from there on, and as no one ends it
  = ...                  the answer: accepted, rejected with each sentence that is broken, a warning, or the values
  ! ...                  what the program does not do yet: it gives another answer than the one above, which stands
  waits for: ...         what the program must do before the dialogue can go on: what stands below is not asked yet
  app: name.md           another app, empty
  read: S                sentences that the app gets too: a compile over the same store
  cell n                 a cell of the store that is spoken to, for a whole store of its own; cells names those it has
  in n: ...              a line said to the cell n, and in n/m: to the cell m of that one
  tables                 the tables of the app, with a star at what is in the key
"""

from contextlib import closing
import json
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

# what a compile calls a sentence that it does not read in full
SHORT = ("  is not read: ", "  holds nothing: ", "  derives nothing: ", "  holds in part: ")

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

    def read_as(self, how, words):
        """What the program reads words as, by what its last compile left."""
        program = next(at / "app.lam" for at in [Path(self.store), *Path(self.store).parents] if (at / "app.lam").exists())
        read = subprocess.run([effects.CENSUS, how, program], input=words, capture_output=True, encoding="utf-8", timeout=60)
        self.assertEqual(read.returncode, 0, read.stderr)
        return json.loads(read.stdout)

    def step(self, lines):
        """The answer to one step: the facts that come and those that go, judged together."""
        reply = self.read_as("--say", json.dumps([said for _, said in lines]))
        if "none" in reply:
            return ["refused", [[reply["none"], []]]]
        facts = list(zip(lines, reply["facts"], reply["who"]))
        come = [f for (add, _), fact, who in facts if add for f in [fact, *who]]
        return self.call("assert", come, [fact for (add, _), fact, _ in facts if not add])

    def asked(self, question):
        """What a question is answered: the rows, or what is said to it."""
        reply = self.read_as("--ask", question)
        if "none" in reply:
            return reply["none"]
        if "values" in reply:
            return [[value] for value in reply["values"]]
        rows = self.call("query", reply["query"])
        if rows[:1] == ["refused"]:
            return "refused"
        return [["yes" if rows else "no"]] if reply["whether"] else rows

    def offered(self, item):
        """The transitions that an object may take: of each its name, the readings of its fact type, and where it leads."""
        moves = [m for m in map(dict, self.call("actions", item)) if "transition" in m]
        return [(m["transition"], [said for _, said in dict(self.call("describe", m["fact type"]))["ReadingHasText"]], m["to"])
                for m in moves]

    def links(self, line):
        """What an object's page offers the one who speaks."""
        kind, item = re.fullmatch(r"links (.*) '([^']*)'", line).groups()
        page = dict(self.call("resource", [kind, item]))
        if page["status"] != "200":
            return []
        return sorted([dict(a)["transition"] for a in page["actions"] if "transition" in dict(a)]
                      + [dict(c)["operation"] for c in page["commands"]]
                      + [f"{path[0]} '{path[1]}'" if path[1:] else f"every {path[0]}" for _, path in page["references"]])

    def act(self, line):
        """Whether an object took a transition."""
        kind, item, *others = re.split(r" ?'([^']*)' ?", line.split(" ", 2)[2])
        given = dict(zip(others[::2], others[1::2]))
        moves = [dict(m) for m in self.call("actions", item)]
        fields = next((m["fields"] for m in moves if m.get("transition") == line.split()[1]), [])
        answer = dict(self.call("submit", kind, item, line.split()[1], [[role, given[t]] for role, t in fields if t in given]))
        return "accepted" if answer["status"] == "200" else "rejected"

    def at(self, place):
        """The store of the app, or that of a cell in it, is the one that is spoken to from here on; whether there is one."""
        if place != self.place:
            self.stop_host()
            self.place, self.store = "", self.whole
            for cell in filter(None, place.split("/")):
                if cell not in self.cells():
                    return False
                self.stop_host()
                self.place, self.store = f"{self.place}/{cell}".strip("/"), Path(self.store) / "cells" / cell
        return True

    def cells(self):
        held = [row[:2] for row in self.call("query", "DomainIsContainedInDomain")]
        return sorted(cell for cell, place in held if place not in dict(held))

    def read(self, readings):
        """Whether the store took the readings, and what a refusal or the list of sentences not read in full says."""
        if getattr(self, "host", None):
            self.stop_host()
        if getattr(self, "store", None) is None:
            self.packaged(readings)
            self.whole, self.place, self.readings = self.store, "", {}
        (type(self).root / "package/toolbox.md").write_text(readings, encoding="utf-8")
        built = subprocess.run([*effects.JAVA, "Compile", type(self).root / "package", self.store], cwd=type(self).root,
                               env=type(self).env, timeout=240, capture_output=True, encoding="utf-8", errors="replace")
        short = [line for line in built.stdout.splitlines() if line.startswith(SHORT)]
        if built.returncode or short:
            return "rejected", built.stderr + built.stdout
        self.readings[self.place] = readings
        return "accepted", built.stdout

    def had(self):
        """The readings of the store that is spoken to: its own, or those of the store that it is a cell of."""
        place = self.place
        while place not in self.readings:
            place = place.rpartition("/")[0]
        return self.readings[place]

    def tables(self, names):
        """The tables of these names, as the store has them."""
        said = []
        with closing(sqlite3.connect(Path(self.store) / "store.db")) as db:
            for name in names:
                columns = db.execute(f'PRAGMA table_info("{name.removeprefix("view ")}")').fetchall()
                words = [("*" if c[5] else "") + (c[1].removeprefix(name) or c[1]) for c in columns]
                said.append(f"{name}(" + ", ".join(re.sub(r"(?<=[a-z0-9])(?=[A-Z])", " ", w) for w in words) + ")")
        return said

    def again(self):
        """Whether each sentence of the readings and of the metamodel, said as the program says it, is read as it was."""
        said = type(self).root / "again.md"
        said.write_text(self.had(), encoding="utf-8")
        read = subprocess.run([effects.CENSUS, "--audit-readings", *sorted((effects.ROOT / "metamodel").glob("*.md")), said],
                              env=type(self).env, capture_output=True, encoding="utf-8", timeout=60)
        return "every sentence is read as it was" if " 0 refused, 0 outside the round trip, " in read.stdout else (
            read.stdout[-500:] + read.stderr[-500:])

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
            readings = (EXAMPLES / app / (app + ".md")).read_text(encoding="utf-8") if first == "app:" else self.had() + "\n" + rest
            taken, why = self.read(readings)
            named = [s for s in broken(answers) if s.rstrip(".") not in why]
            return ("rejected" if refused else "accepted", []), (taken, named)
        if first in ("add:", "del:", "end"):
            got = self.step(step)
            stopped = got[0] == "refused"
            said = self.said(got[1]) if stopped else [v[0] for t, vs in got[4:] if t == "warnings" for v in vs]
            return (("rejected" if refused else "accepted", broken(answers)),
                    ("rejected" if stopped else "accepted", sorted(set(said))))
        if first == "next":
            due = [] if answers == ["none"] else sorted(tuple(re.split(r"(?:: |\. To )", a.rstrip("."))) for a in answers)
            return due, sorted((name, next((said for _, said, _ in due if said in readings), readings[0]), to)
                               for name, readings, to in self.offered(line.split("'")[1]))
        if first == "links":
            return [] if answers == ["none"] else sorted(answers), self.links(line)
        if first == "do":
            return answers[0].split(":")[0], self.act(line)
        if first == "tables":
            return answers, self.tables(a.split("(")[0] for a in answers)
        if first == "cells":
            return answers[0].split(", "), self.cells() or ["none"]
        if first == "cell":
            if rest in self.cells():
                return answers[0], f"rejected: There is a cell '{rest}' already."
            self.call("assert", [["DomainIsContainedInDomain", rest, self.place.rpartition("/")[2] or "toolbox"]])
            return answers[0], "accepted" if rest in self.cells() else "rejected"
        if line == "read back":
            return answers[0], self.again()
        got = self.asked(line)
        if isinstance(got, str):
            return answers[0].removeprefix("rejected: "), got
        if answers[0].startswith("No "):
            return [], got
        # a question that asks for one thing is answered on one line, and any other with a line for each row
        several = line.count("what ") > 1
        return sorted(answers if several else answers[0].split(", ")), sorted(", ".join(row) for row in got)

    def converse(self, name):
        """Each line of a dialogue that says or asks something, with whether the program answers it as it should, that
        answer and the one it gives."""
        lines = None
        for line, answers, open_ in turns((EXAMPLES / name / (name + ".dialogue")).read_text(encoding="utf-8")):
            place = []
            while line.startswith("in "):
                cell, line = line.removeprefix("in ").split(": ", 1)
                place.append(cell)
            place = "/".join(place)
            first = line.split(" ", 1)[0]
            if not first == "app:" and not self.at(place):
                yield line, open_, answers[0], f"rejected: There is no cell '{place}'."
            elif first == "as":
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
