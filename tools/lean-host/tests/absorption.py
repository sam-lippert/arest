"""Check authored subtype storage choices with the built readings-census executable."""

import json
import os
from pathlib import Path
import subprocess
import unittest
from uuid import uuid4


HOST = Path(__file__).resolve().parents[1]
BUILD = HOST / ".lake" / "build"
CENSUS = BUILD / "bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
METAMODEL = HOST.parents[1] / "metamodel"
EDGE = "UserIsASubtypeOfObjectTypeInstance"
CHOICE = "FactTypeHasAssimilationAbsorptionChoice"


class AuthoredAbsorption(unittest.TestCase):
    def read_choices(self, *modes, rejected=None):
        # Inherit the build directory's permissions for the census subprocess.
        base = BUILD / f"absorption-{uuid4().hex}"
        source, population = base.with_suffix(".md"), base.with_suffix(".json")
        self.addCleanup(source.unlink, missing_ok=True)
        self.addCleanup(population.unlink, missing_ok=True)
        source.write_text("".join(
            f"Fact Type '{EDGE}' has Assimilation Absorption Choice '{mode}'.\n"
            for mode in modes), encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if not k.startswith("CENSUS_")}
        env["CENSUS_POPULATION"] = str(population)
        result = subprocess.run([CENSUS, "--meanings", METAMODEL, source], cwd=HOST, env=env,
                                capture_output=True, encoding="utf-8", timeout=120)
        output = result.stdout + result.stderr
        if rejected is not None:
            self.assertNotEqual(result.returncode, 0, output)
            self.assertIn(rejected, output)
            self.assertFalse(population.exists())
            return
        self.assertEqual(result.returncode, 0, output)
        rows = json.loads(population.read_text(encoding="utf-8"))
        return [row for name, row in rows if name == CHOICE and row[0] == EDGE]

    def test_separate(self):
        self.assertEqual(self.read_choices("Separate"), [[EDGE, "Separate"]])

    def test_repeated_sentence_is_one_fact(self):
        self.assertEqual(self.read_choices("Separate", "Separate"), [[EDGE, "Separate"]])

    def test_conflicting_choices(self):
        self.read_choices("Separate", "Absorb", rejected="multiple assimilation absorption choices")


if __name__ == "__main__":
    unittest.main(verbosity=2)
