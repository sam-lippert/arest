"""Check the contracts generated from readings against the ones in contracts/.

Run python -B tools/lean-host/tests/solidity.py after building readings-census and the Java host. AREST_TEST_HOST names
another host, as in effects.py.
"""

import json
import os
import re
import shutil
import subprocess
import unittest
from uuid import uuid4

import effects

ROOT = effects.TOOLS.parent
CONTRACTS = ROOT / "contracts"
EXE = effects.CENSUS.with_suffix(effects.EXE)


def text(path):
    return path.read_text(encoding="utf-8").rstrip("\n")


class Solidity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = ROOT / f"tools/lean-host/.lake/build/solidity-{uuid4().hex}"
        cls.addClassCleanup(shutil.rmtree, folder, ignore_errors=True)
        shutil.copytree(CONTRACTS / "readings", folder / "package/readings")
        (folder / "package/package.json").write_text("{}", encoding="utf-8")
        cls.store = folder / "store"
        env = dict(os.environ, AREST_CENSUS=str(EXE), CENSUS_METAMODEL=str(ROOT / "metamodel"))
        subprocess.run([*effects.JAVA, "Compile", str(folder / "package"), str(cls.store)], check=True, env=env,
                       capture_output=True)

    def ask(self, verb, *names):
        env = dict(os.environ, AREST_BASE=str(ROOT / "lambda/solidity"))
        out = subprocess.run([*effects.HOSTS[effects.HOST], str(self.store), "--call", verb, json.dumps({"args": names})],
                             check=True, env=env, capture_output=True, encoding="utf-8")
        return json.loads(out.stdout).rstrip("\n")

    def test_contract(self):
        """Every part but those of the deontic uniqueness, which is the next case."""
        expected = re.sub(r"\n[^\n]*(?:orderHasNote|event OrderHasNote|event Violation)[^\n]*;", "",
                          re.sub(r"\n\n    function assertOrderHasNote.*?\n    }", "", text(CONTRACTS / "src/Generated.sol"),
                                 flags=re.S))
        self.assertNotIn("Note", expected)
        self.assertEqual(self.ask("solidity", "Order"), expected)

    @unittest.expectedFailure
    def test_deontic(self):
        """The core judges a deontic uniqueness but doesn't declare it as a fact, so the generator can't read it."""
        self.assertEqual(self.ask("solidity", "Order"), text(CONTRACTS / "src/Generated.sol"))

    def test_deploy(self):
        self.assertEqual(self.ask("solidity-deploy", "Order"), text(CONTRACTS / "script/Deploy.s.sol"))

    def test_every_machine(self):
        """With no object type named, each state machine is a contract, the metamodel's own included."""
        contracts = re.findall(r"^contract (\w+) {", self.ask("solidity"), flags=re.M)
        self.assertIn("Order", contracts)
        self.assertIn("SchemaDesign", contracts)


if __name__ == "__main__":
    unittest.main(verbosity=2)
