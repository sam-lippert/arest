"""Check that each host evaluates the core's compiled forms as the proofs' evaluator does.

Run python -B tools/lean-host/tests/evaluator.py after building the hosts hosts.py names. AREST_TEST_HOSTS lists some of
them, as in java,js. LambdaHost/Core/EmitTests.lean writes the cases: the forms of small schemas over every population
of a few facts, each with the answer evF gives. AREST_CORE_TESTS_DIR names a folder that already holds them, as
app.lam, for a machine without Lean.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import unittest
from uuid import uuid4

from effects import HOSTS, TOOLS, durable

LEAN = TOOLS / "lean-host"
NAMES = os.environ.get("AREST_TEST_HOSTS", "java,js,cs,rust,wasm").split(",")


class Evaluator(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.store = LEAN / f".lake/build/evaluator-{uuid4().hex}"
        cls.store.mkdir()
        cls.addClassCleanup(shutil.rmtree, cls.store, ignore_errors=True)
        written = os.environ.get("AREST_CORE_TESTS_DIR")
        if written:
            shutil.copy(Path(written) / "app.lam", cls.store)
        else:
            subprocess.run(["lake", "env", "lean", "LambdaHost/Core/EmitTests.lean"], cwd=LEAN, check=True,
                           env=dict(os.environ, AREST_CORE_TESTS=str(cls.store / "app.lam")), capture_output=True)
        (cls.store / "store.db").touch()

    def ask(self, name, verbs):
        """The answer to each verb, from one process of a host."""
        calls = [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": verb, "arguments": {}}}
                 for i, verb in enumerate(verbs)]
        out = subprocess.run([*HOSTS[name], str(self.store)], input="".join(json.dumps(c) + "\n" for c in calls), check=True,
                             env=dict(os.environ, **durable(name, self.store)), capture_output=True, encoding="utf-8")
        replies = {r["id"]: r["result"]["content"][0]["text"] for r in map(json.loads, out.stdout.splitlines())}
        return {verb: json.loads(replies[i]) for i, verb in enumerate(verbs)}

    def test_kinds(self):
        for name in NAMES:
            kinds = self.ask(name, ["core_kinds"])["core_kinds"]
            self.assertGreater(len(kinds), 40)
            for kind, answer in self.ask(name, kinds).items():
                with self.subTest(host=name, kind=kind):
                    self.assertEqual(answer, "T")


if __name__ == "__main__":
    unittest.main(verbosity=2)
