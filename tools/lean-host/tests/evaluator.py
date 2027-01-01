"""Check that each host evaluates the core's compiled forms as the proofs' evaluator does.

Run python -B tools/lean-host/tests/evaluator.py after building the hosts hosts.py names. AREST_TEST_HOSTS lists some of
them, as in java,js. LambdaHost/Core/EmitTests.lean writes the cases: the forms of small schemas over every population
of a few facts, each with the answer evF gives. AREST_CORE_TESTS_DIR names a folder that already holds them, as app.lam,
for a machine without Lean. LambdaHost/ConformanceTests.lean writes a case of each rule of the evaluator, of each
primitive and of each function the platform registers; AREST_CONFORMANCE_DIR names a folder that already holds those, as
app.lam and cases.json. primitives.lam holds the edges of the primitives, fetch.lam a call to a service that quotes its
credential and signatures.lam the check of a signature, and none of them needs Lean.
"""

from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import shutil
import subprocess
import threading
import unittest
import unittest.mock
from uuid import uuid4

from effects import BUN, HOSTS, TOOLS, durable

LEAN = TOOLS / "lean-host"
NAMES = os.environ.get("AREST_TEST_HOSTS", "java,js,cs,rust,wasm,py").split(",")


def ask(store, name, verbs, *args):
    """What a host says to each verb, from one process: whether it is a refusal, and the text."""
    given = {"args": list(args)} if args else {}
    calls = [{"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": {"name": verb, "arguments": given}}
             for i, verb in enumerate(verbs)]
    out = subprocess.run([*HOSTS[name], str(store)], input="".join(json.dumps(c) + "\n" for c in calls), check=True,
                         env=dict(os.environ, **durable(name, store)), capture_output=True, encoding="utf-8")
    # an answer may hold a character that splitlines takes for the end of a line, as U+2028
    replies = {r["id"]: r["result"] for r in map(json.loads, out.stdout.strip().split("\n"))}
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


class Conformance(unittest.TestCase):
    """Each rule of the evaluator (LambdaHost/Rules.lean), each primitive and each registered function, with the answer
    LambdaHost/ConformanceTests.lean gives of each case, or a refusal where it says there is none."""

    def test_rules(self):
        store = LEAN / f".lake/build/conformance-{uuid4().hex}"
        store.mkdir(parents=True)
        self.addCleanup(shutil.rmtree, store, ignore_errors=True)
        written = os.environ.get("AREST_CONFORMANCE_DIR")
        if written:
            shutil.copy(Path(written) / "app.lam", store)
        else:
            subprocess.run(["lake", "env", "lean", "LambdaHost/ConformanceTests.lean"], cwd=LEAN, check=True,
                           env=dict(os.environ, AREST_CONFORMANCE=store.as_posix()), capture_output=True)
        cases = json.loads((Path(written or store) / "cases.json").read_text(encoding="utf-8"))
        (store / "store.db").touch()
        for name in NAMES:
            said = ask(store, name, [f"case_{i}" for i in range(len(cases))]).values()
            wrong = {rule: [] for rule, _, _ in cases}
            for (rule, case, answer), (refused, text) in zip(cases, said, strict=True):
                # a host without the function a case is of refuses it for its name, which is no answer of the function's
                known = f"unresolved atom: {rule}" not in text
                if not (answer == [] and known if refused else answer == [json.loads(text)]):
                    wrong[rule].append((case, answer, text))
            for rule, differs in wrong.items():
                with self.subTest(host=name, rule=rule):
                    self.assertEqual(differs[:20], [], len(differs))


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


class Mirror(BaseHTTPRequestHandler):
    """A service that answers with the headers it was sent."""

    def do_GET(self):
        body = json.dumps([self.headers["Authorization"], "Basic YTpi", "s3cret-word"]).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_):
        pass


class Fetch(unittest.TestCase):
    """What fetch answers of a credential that a service quotes, as fetch.lam asks it."""

    def test_a_quoted_credential(self):
        store = LEAN / f".lake/build/fetch-{uuid4().hex}"
        store.mkdir()
        self.addCleanup(shutil.rmtree, store, ignore_errors=True)
        shutil.copy(LEAN / "tests/fetch.lam", store / "app.lam")
        (store / "store.db").touch()
        server = HTTPServer(("127.0.0.1", 0), Mirror)
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        request = json.dumps({"address": f"http://127.0.0.1:{server.server_port}/", "headers": [["Authorization", "Basic"]]})
        with unittest.mock.patch.dict(os.environ, AREST_MASTER_KEY="only a test's key"):
            for name in NAMES:
                for encoding in "#", "base64":
                    with self.subTest(host=name, encoding=encoding):
                        refused, text = ask(store, name, ["quoted"], request, encoding, "s3cret-word")["quoted"]
                        self.assertFalse(refused, text)
                        sealed, (status, said, _) = json.loads(text)
                        self.assertEqual((status, json.loads(said)), ("200", ["Basic " + sealed, "Basic YTpi", sealed]))


def signatures():
    """The cases of signatures.js: those crypt:verify answers, and those it is bottom for."""
    made = subprocess.run([BUN, LEAN / "tests/signatures.js"], check=True, capture_output=True, encoding="utf-8")
    return json.loads(made.stdout).values()


class Signatures(unittest.TestCase):
    """What crypt:verify answers, the same on every host, of signatures under keys made for this run."""

    def test_signatures(self):
        store = LEAN / f".lake/build/signatures-{uuid4().hex}"
        store.mkdir(parents=True)
        self.addCleanup(shutil.rmtree, store, ignore_errors=True)
        shutil.copy(LEAN / "tests/signatures.lam", store / "app.lam")
        (store / "store.db").touch()
        answered, refused = signatures()
        for name in NAMES:
            with self.subTest(host=name):
                wrong, text = ask(store, name, ["verified"], *[operand for _, operand, _ in answered])["verified"]
                self.assertFalse(wrong, text)
                for (case, _, expected), said in zip(answered, json.loads(text), strict=True):
                    with self.subTest(case=case):
                        self.assertEqual(said, expected)
            for case, operand in refused:
                with self.subTest(host=name, case=case):
                    wrong, text = ask(store, name, ["verified"], operand)["verified"]
                    self.assertTrue(wrong, text)
                    self.assertNotIn("unresolved", text)


if __name__ == "__main__":
    unittest.main(verbosity=2)
