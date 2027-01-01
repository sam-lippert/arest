"""Take the tutor's lessons in their order, as one learner would, and hold each against its check.

Run python -B tests/lessons.py after building readings-census and the Java host. AREST_TEST_HOST names another host.
tutor/lessons/_format.md says what the blocks of a lesson mean. The tutor's own readings are compiled too.
"""

import json
import re
import shutil
import subprocess
import unittest

import dialogues
import effects


TUTOR = effects.ROOT / "tutor"
BLOCK = re.compile(r"^~~~ (\w+)( refused)?\n(.*?)^~~~$", re.MULTILINE | re.DOTALL)


class Lessons(unittest.TestCase):
    """What a dialogue does with a line, a lesson does with a block."""

    for name in ("rpc", "call", "stop_host", "packaged", "said", "read_as", "step", "asked", "offered", "links", "act", "at",
                 "cells", "read", "had", "tables", "again", "speak", "answer"):
        locals()[name] = getattr(dialogues.Dialogues, name)

    def done(self, word, args):
        """The answer of a verb. A sentence that stands for a fact is read first, and a question is asked, as the router
        does both."""
        said = [arg for arg in args if isinstance(arg, str)]
        if word == "query" and said:
            return self.asked(*said)
        if word == "assert" and said:
            return self.step([("add:", sentence) for sentence in said])
        return self.call(word, *args)

    def test_lessons(self):
        self.store, self.readings = None, {"": ""}
        index = (TUTOR / "lessons/README.md").read_text(encoding="utf-8")
        lessons = re.findall(r"^- \[(\w+): [^\]]*\]\((.*?)\)", index, re.MULTILINE)
        self.assertEqual(sorted(path for _, path in lessons),
                         sorted(f"{p.parent.name}/{p.name}" for p in (TUTOR / "lessons").glob("*/*.md")))
        for number, path in lessons:
            lesson = (TUTOR / "lessons" / path).read_text(encoding="utf-8")
            words = []
            for word, refused, body in BLOCK.findall(lesson):
                words.append(word)
                with self.subTest(lesson=number, block=body):
                    if word == "expect":
                        for line, answers, _ in dialogues.turns(body):
                            wanted, got = self.answer(line, answers, None)
                            self.assertEqual(got, wanted, line)
                    elif word == "readings":
                        taken, why = self.read(self.readings[""] + "\n" + body)
                        self.assertEqual(taken, "rejected" if refused else "accepted", why)
                    else:
                        answer = self.done(word, json.loads(body))
                        self.assertEqual(answer[:1] == ["refused"], bool(refused), answer)
                        if word == "submit":
                            self.assertEqual(dict(answer)["status"], "200", answer)
            self.assertEqual(words[-1:], ["expect"], number)

    def test_readings(self):
        """Every sentence of the larger apps is read, and holds what it says."""
        self.packaged("")
        package = type(self).root / "package"
        (package / "toolbox.md").unlink()
        shutil.copytree(TUTOR / "readings", package / "readings")
        built = subprocess.run([*effects.JAVA, "Compile", package, self.store], cwd=type(self).root, env=type(self).env,
                               timeout=300, capture_output=True, encoding="utf-8", errors="replace")
        self.assertEqual(built.returncode, 0, built.stderr[-3000:])
        self.assertEqual([line for line in built.stdout.splitlines() if line.startswith(dialogues.SHORT)], [])


if __name__ == "__main__":
    unittest.main()
