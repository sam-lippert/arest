"""Check that each host evaluates the core's compiled forms as the proofs' evaluator does.

Run python -B tools/lean-host/tests/evaluator.py after building the hosts hosts.py names. AREST_TEST_HOSTS lists some of
them, as in java,js. LambdaHost/Core/EmitTests.lean writes the cases: the forms of small schemas over every population
of a few facts, each with the answer evF gives. AREST_CORE_TESTS_DIR names a folder that already holds them, as
app.lam, for a machine without Lean. primitives.lam holds the edges of the primitives, and needs no Lean.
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


def ask(store, name, verbs):
    """What a host says to each verb, from one process: whether it is a refusal, and the text."""
    calls = [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": verb, "arguments": {}}}
             for i, verb in enumerate(verbs)]
    out = subprocess.run([*HOSTS[name], str(store)], input="".join(json.dumps(c) + "\n" for c in calls), check=True,
                         env=dict(os.environ, **durable(name, store)), capture_output=True, encoding="utf-8")
    replies = {r["id"]: r["result"] for r in map(json.loads, out.stdout.splitlines())}
    return {verb: (replies[i]["isError"], replies[i]["content"][0]["text"]) for i, verb in enumerate(verbs)}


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

    def test_kinds(self):
        for name in NAMES:
            kinds = json.loads(ask(self.store, name, ["core_kinds"])["core_kinds"][1])
            self.assertGreater(len(kinds), 40)
            for kind, answer in ask(self.store, name, kinds).items():
                with self.subTest(host=name, kind=kind):
                    self.assertEqual(answer, (False, '"T"'))


class Primitives(unittest.TestCase):
    """What the primitives answer at their edges, as primitives.lam says it."""

    def test_edges(self):
        store = LEAN / f".lake/build/primitives-{uuid4().hex}"
        store.mkdir()
        self.addCleanup(shutil.rmtree, store, ignore_errors=True)
        shutil.copy(LEAN / "tests/primitives.lam", store / "app.lam")
        (store / "store.db").touch()
        for name in NAMES:
            cases, refused = (json.loads(text) for _, text in ask(store, name, ["cases", "refused"]).values())
            self.assertEqual((len(cases), len(refused)), (96, 15))
            for case, answer in ask(store, name, cases + refused).items():
                with self.subTest(host=name, case=case):
                    if case in cases:
                        self.assertEqual(answer, (False, '"T"'))
                    else:
                        self.assertTrue(answer[0])
                        # by the primitive, not for a name the file misspells. The text "2" is no selector, but a name
                        self.assertEqual("unresolved" in answer[1], case == "sel-str", answer[1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
