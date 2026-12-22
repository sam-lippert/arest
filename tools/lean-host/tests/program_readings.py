"""Exercise the FORML document boundary, with no metamodel directory on read.

Run with python -B tests/program_readings.py after lake build readings-census.
"""
import json
import os
from pathlib import Path
import re
import subprocess
from uuid import uuid4
import unittest

HOST = Path(__file__).resolve().parents[1]
BUILD = HOST / ".lake" / "build"
EXE = BUILD / "bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
ENV = {k: v for k, v in os.environ.items() if not k.startswith("CENSUS_")}


# A sentence that states a rule, a value range or the place of a check carries a number that depends on every rule
# before it. The two producers say one rule differently, which role_parity.py compares in full.
NUMBERED = re.compile(r"'(?:path|value\.range)\.\d+|^Constraint '[^']*' occurs at Declaration Order ")


def split(lines):
    return [s for s in lines if not NUMBERED.search(s)], [s for s in lines if NUMBERED.search(s)]


def run(*args, source=None, env=ENV, check=True):
    return subprocess.run([EXE, *args], input=source, capture_output=True, cwd=BUILD,
                          encoding="utf-8", env=env, check=check)


class ProgramReadings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.doc = run("--program-readings", HOST.parents[1] / "metamodel").stdout

    def replace_once(self, old, new):
        self.assertEqual(self.doc.count(old), 1)
        return self.doc.replace(old, new)

    def test_lambda_program(self):
        # Neither producer can inspect the other's rows. A multiset comparison
        # preserves repeated facts while permitting arbitrary storage order.
        lam = subprocess.run(["node", HOST.parent / "js-runner" / "cold.js",
                              HOST.parents[1] / "metamodel", "--", "forml"],
                             cwd=BUILD, env=ENV, encoding="utf-8", capture_output=True, check=True)
        self.assertCountEqual(split(lam.stdout.splitlines())[0], split(self.doc.splitlines())[0])
        read, expected = (json.loads(run("--from-forml", source=text).stdout) for text in (lam.stdout, self.doc))
        self.assertEqual((read["program"].pop("rules"), expected["program"].pop("rules")), (123, 79))
        self.assertEqual(read, expected)

    def test_lambda_application(self):
        # Match the publisher's declaration order, then deliberately reverse
        # the *population*. The policy, actual machine and view design still
        # come from a trusted publication. Structural facts come from lambda.
        from write_replay import MODEL, GRANTS
        folder = BUILD / ("program-" + uuid4().hex)
        folder.mkdir()
        self.addCleanup(folder.rmdir)
        for name, contents in (("package.json", "{}"), ("gate.md", MODEL + GRANTS)):
            path = folder / name
            path.write_text(contents, encoding="utf-8")
            self.addCleanup(path.unlink)
        meta = HOST.parents[1] / "metamodel"
        env = dict(ENV, CENSUS_METAMODEL=str(meta))
        src = [folder / "gate.md", meta]
        lam = subprocess.run(["node", HOST.parent / "js-runner" / "cold.js", *src, "--", "forml"],
                             cwd=BUILD, env=env, encoding="utf-8", capture_output=True, check=True)
        cold = lam.stdout.splitlines()
        expected = run("--program-readings", *src, env=env).stdout.splitlines()
        self.assertCountEqual(split(cold)[0], split(expected)[0])
        document = run("--service-readings", folder, env=env).stdout
        lines = document.splitlines()
        self.assertCountEqual(lines[:len(expected)], expected)
        supplement = lines[len(expected):]
        self.assertIn("Function 'submit' can commit locally.", supplement)
        self.assertTrue(any(" is powered" in line and " has Text " in line for line in supplement))
        restored = "\n".join(reversed(split(cold)[0] + split(expected)[1] + supplement))
        self.assertEqual(run("--from-forml", "--write-server", source=restored).stdout,
                         run("--from-forml", "--write-server", source=document).stdout)

    def test_reverse_and_alternates(self):
        text = self.replace_once(
            "Role 'RoleHasPositionInReading.3' has Position '1' in Reading 'RoleHasPositionInReading.alt.1'.",
            "Reading 'RoleHasPositionInReading.alt.1' has Role 'RoleHasPositionInReading.3' at Position '1'.")
        before = "Constraint 'ObjectTypeIsOfObjectKind.uc.1' spans Role 'ObjectTypeIsOfObjectKind.1'."
        after = "Role 'ObjectTypeIsOfObjectKind.1' is spanned by Constraint 'ObjectTypeIsOfObjectKind.uc.1'."
        self.assertIn(before, text)
        reordered = "\n".join(reversed(text.replace(before, after).splitlines()))
        pop = BUILD / f"program-rows-{uuid4().hex}.json"
        try:
            env = dict(ENV, CENSUS_POPULATION=str(pop))
            original = run("--from-forml", source=self.doc, env=env)
            expected = json.loads(pop.read_text(encoding="utf-8"))
            pop.unlink()
            restored = run("--from-forml", source=reordered, env=env)
            actual = json.loads(pop.read_text(encoding="utf-8"))
            self.assertEqual(actual, expected[::-1])
            self.assertEqual(json.loads(original.stdout), json.loads(restored.stdout))
        finally:
            pop.unlink(missing_ok=True)

    def test_changed_literal_reaches_the_generated_validator(self):
        # Value-range ordinals move when other declarations are added.
        [old] = [s for s in self.doc.splitlines() if s.startswith("Bound 'value.range.")
                 and s.endswith(".bound' has Lexical Value 'Alethic'.")]
        edited = self.replace_once(old, old.replace("Alethic", "EditedModality"))
        definitions = run("--from-forml", "--read-server", source=edited).stdout
        self.assertIn("verb:validate", definitions)
        self.assertIn("EditedModality", definitions)

    def reject(self, text):
        r = run("--from-forml", source=text, check=False)
        self.assertNotEqual(r.returncode, 0)
        self.assertTrue(r.stderr.strip())
        self.assertFalse(r.stdout.strip())

    def test_missing_occurrence(self):
        self.reject(self.replace_once(
            "Constraint 'ObjectTypeIsOfObjectKind.uc.1' occurs at Declaration Order '1'.", ""))

    def test_role_collision(self):
        self.reject(self.replace_once(
            "Role 'RoleHasPositionInReading.3' has Position '1' in Reading 'RoleHasPositionInReading.alt.1'.",
            "Role 'RoleHasPositionInReading.3' has Position '2' in Reading 'RoleHasPositionInReading.alt.1'."))

    def test_orphan_provenance(self):
        self.reject(self.doc + "\nDerivation Rule 'unrelated' produces Fact Type 'ObjectTypeIsOfObjectKind'.\n")

    def test_unsupported_or_damaged_sentence(self):
        self.reject(self.doc + "\nObject Type 'unclosed has Value Range 'example'.\n")
        self.reject(self.doc + "\nA phrase without a predicate.\n")


if __name__ == "__main__":
    unittest.main(verbosity=2)

