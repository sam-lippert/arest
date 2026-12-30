"""Replay the same hypermedia edits in a compiled app and two reopened copies.

Run python -B tools/lean-host/tests/write_replay.py after building readings-census
and the Java host. The fixture has no connectors or registered effects.
"""

import filecmp
import json
import os
import re
import shutil
import subprocess
import unittest

import effects


EXE = effects.CENSUS.with_suffix(".exe") if os.name == "nt" else effects.CENSUS
MODEL = """
Domain 'turnstiles' has Description 'A local turnstile.'.

App is an entity type.
Form Factor is a value type.
App has Form Factor.
  Each App has at most one Form Factor.
App 'reader' has Form Factor 'fullscreen'.

Piece is an entity type.
Piece Text is a value type.
Piece Rank is a value type.
Piece has Piece Text.
  Each Piece has at most one Piece Text.
Piece has Piece Rank.
  Each Piece has at most one Piece Rank.

Turnstile(.id) is an entity type.
Turnstile is independent.
Turnstile is powered.
Turnstile is active. *
* Turnstile is active if that Turnstile is powered.
Turnstile is stopped.
State Machine Definition 'entry' is for Object Type 'Turnstile'.
Status 'latched' is initial in State Machine Definition 'entry'.
Transition 'stop turnstile' is defined in State Machine Definition 'entry'.
Transition 'stop turnstile' is from Status 'latched'.
Transition 'stop turnstile' is to Status 'halted'.
Transition 'stop turnstile' is triggered by Event Type 'Turnstile is stopped'.
Guard 'power check' guards Transition 'stop turnstile'.
Guard 'power check' references Fact Type 'TurnstileIsActive'.
"""

GRANTS = """
User 'Ada' is authenticated.
User 'Ada' is authorized for Permission 'list' on Function 'Piece'.
User 'Ada' is authorized for Permission 'read' on Function 'Piece'.
User 'Ada' is authorized for Permission 'create' on Function 'Piece'.
User 'Ada' is authorized for Permission 'update' on Function 'Piece'.
User 'Ada' is authorized for Permission 'delete' on Function 'Piece'.
User 'Ada' is authorized for Permission 'read' on Function 'Turnstile'.
User 'Ada' is authorized for Permission 'create' on Function 'Turnstile'.
User 'Ada' is authorized for Permission 'update' on Function 'Turnstile'.
User 'Bo' is authenticated.
User 'Bo' is authorized for Permission 'list' on Function 'Piece'.
User 'Bo' is authorized for Permission 'read' on Function 'Turnstile'.
"""


def menu(resource):
    return {dict(c)["operation"]: dict(c) for c in resource["commands"]}


class WriteReplay(unittest.TestCase):
    # Reuse the public MCP and one-call profiling transport without inheriting
    # the federation suite or running its fixture.
    rpc = effects.Effects.rpc
    call = effects.Effects.call
    stop_host = effects.Effects.stop_host
    profiled_submit = effects.Effects.profiled_submit

    def setUp(self):
        self.root = EXE.parent.parent.resolve() / ("replay-" + os.urandom(12).hex())
        self.root.mkdir()
        self.addCleanup(shutil.rmtree, self.root)
        self.host = None
        self.addCleanup(self.stop_host)
        self.clean = {k: os.environ[k] for k in ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
                      if k in os.environ}
        self.env = dict(self.clean, AREST_BASE=str(effects.ROOT / "lambda/base"), AREST_LOGIN="Ada")

    def generate(self, args, cwd, env, text=None):
        result = subprocess.run(args, cwd=cwd, env=env, input=text, encoding="utf-8",
                                capture_output=True, timeout=240)
        self.assertEqual(result.returncode, 0, result.stderr[-2400:])
        return result.stdout

    def copies(self, readings):
        package = self.root / "package"
        package.mkdir()
        (package / "package.json").write_text("{}", encoding="utf-8")
        (package / "gate.md").write_text(readings, encoding="utf-8")
        build = dict(self.env, AREST_CENSUS=str(EXE), CENSUS_METAMODEL=str(effects.ROOT / "metamodel"),
                     AREST_MASTER_KEY=os.urandom(32).hex())
        source = self.store = self.root / "source"
        self.generate([*effects.JAVA, "Compile", package, source], self.root, build)
        cells = self.call("declarations")
        writable = dict(cells)["FunctionAcceptsInputForFactType"]
        self.assertIn(["submit", "TurnstileIsPowered"], writable)
        self.assertNotIn(["submit", "TurnstileIsActive"], writable)
        self.assertNotIn(["submit", "TurnstileIsStopped"], writable)
        [[rule, sentence]] = dict(cells)["DerivationRuleHasText"]
        self.assertIn("Turnstile is active if that Turnstile is powered", sentence)
        self.stop_host()
        english = self.generate([EXE, "--service-readings", package], self.root, build)
        self.assertIn("Derivation Rule '" + rule + "' has Text '", english)
        self.assertIn("Derivation Rule '" + rule + "' produces Fact Type 'TurnstileIsActive'.", english)
        # Reverse relation order and every population independently of the
        # declaration ordinals. The English program is also a set of facts.
        inputs = {"facts": json.dumps([[k, rows[::-1]] for k, rows in cells[::-1]]),
                  "forml": "\n".join(reversed(english.splitlines()))}
        stores = {"source": source}
        for kind, text in inputs.items():
            folder = stores[kind] = self.root / kind
            folder.mkdir()
            lam = self.generate([EXE, "--from-" + kind, "--write-server"], folder, self.clean, text)
            self.assertNotIn('DEF("app:init"', lam)
            allowed = {"resource", "navigate", "panes", "actions", "submit"}
            verbs = set(re.findall(r'DEF\("verb:([^"]+)"', lam))
            self.assertEqual(verbs - {"declarations"}, allowed)
            (folder / "app.lam").write_text(lam, encoding="utf-8")
            shutil.copyfile(source / "store.db", folder / "store.db")
        self.assertTrue(filecmp.cmp(stores["facts"] / "app.lam", stores["forml"] / "app.lam", shallow=False),
                        "The two publications generated different executable forms")
        return stores, inputs

    def refuse(self, kind, text, reason):
        with self.subTest(program=kind, refusal=reason):
            p = subprocess.run([EXE, "--from-" + kind, "--write-server"], cwd=self.root, env=self.clean,
                               input=text, encoding="utf-8", capture_output=True, timeout=120)
            self.assertNotEqual(p.returncode, 0)
            self.assertIn(reason, p.stderr)
            self.assertFalse(p.stdout.strip(), "A refused service still emitted definitions")

    def login(self, name):
        self.stop_host()
        self.env["AREST_LOGIN"] = name

    def exercise(self, recovered):
        self.login("Ada")
        if recovered:
            tools = {t["name"] for t in self.rpc("tools/list", {})["tools"]}
            self.assertEqual(tools - {"declarations"}, {"resource", "navigate", "panes", "actions", "submit"})
            # Host dispatches by name even when the verb is absent from tools/list.
            for name in ("assert", "get"):
                result = self.rpc("tools/call", {"name": name, "arguments": {"args": [[]]}})
                self.assertTrue(result["isError"], result)
                self.assertIn("unresolved atom: verb:" + name, result["content"][0]["text"])

        trace = []

        def record(doc, status="200"):
            self.assertEqual(doc["status"], status, doc)
            # Explanations must survive both recoveries, including suppression by grants.
            trace.append(doc)
            return doc

        def read(path, status="200"):
            return record(dict(self.call("resource", path)), status)

        def submit(link, fields, status="200"):
            return record(dict(self.call(*link, fields)), status)

        def edit(command, values=None, status="200"):
            fields = [[k, (values or {}).get(k, v)] for k, _, v, _ in command["fields"]]
            return submit(command["submit"], fields, status)

        paths = dict(read([])["links"])
        self.assertEqual(set(paths), {"Piece", "Turnstile"})
        create = menu(read(paths["Piece"]))["create"]
        key, text = "p1", "PieceHasPieceText"
        data = {"id": key, text: "one", "PieceHasPieceRank": "1"}
        piece = edit(create, data)
        self.assertEqual(piece["path"], ["Piece", key])
        edit(create, data, "409")
        update, delete = menu(piece)["update"], menu(piece)["delete"]
        submit(update["submit"], [["unoffered", "two"]], "422")
        saved = edit(update, {text: "two", "PieceHasPieceRank": ""})
        self.assertEqual(saved["facts"], [[text, [[key, "two"]]]])
        edit(update, status="409")
        edit(delete, status="409")

        power = "TurnstileIsPowered"
        create = menu(read(paths["Turnstile"]))["create"]
        self.assertEqual([f[0] for f in create["fields"]], ["id", power])
        gate = edit(create, {"id": "gate-1"})
        self.assertEqual((gate["state"], gate["actions"]), ("latched", []))
        on = edit(menu(gate)["update"], {power: "T"})
        self.assertIn("TurnstileIsActive", dict(on["facts"]))
        self.assertEqual(on["explanations"], [])
        self.assertEqual(self.call("actions", "gate-1"), on["actions"])
        [action] = on["actions"]
        link = dict(action)["submit"]
        self.assertEqual(link, ["submit", "Turnstile", "gate-1", "stop turnstile"])
        # Removing the optional role leaves the independent identifier.
        # Neither the broad type inventory nor other gates are evidence.
        def toggle(doc, value):
            answer, reads = self.profiled_submit(menu(doc)["update"]["submit"], [[power, value]])
            self.assertLessEqual(sum(int(line.split()[3]) for line in reads), 512)
            for statement in reads:
                for table in ("ObjectTypePlaysRole", "PathStepHasArity", "ObjectTypeIsOfObjectKind",
                              "TurnstileIsPowered", "TurnstileIsActive"):
                    if table in statement:
                        self.assertIn("?", statement, statement)
            return record(answer)

        off = toggle(on, "")
        self.assertEqual(off["state"], "latched")
        self.assertNotIn("TurnstileIsActive", dict(off["facts"]))
        self.assertEqual(off["actions"], [])
        submit(link, [], "409")
        self.assertEqual(toggle(off, "T")["actions"], on["actions"])
        frame = self.call("navigate", [], gate["path"], [["master", "480"]], [], [], [])
        self.assertEqual(frame[1], [["FormFactor", "fullscreen"]])
        wide = self.call("navigate", [], gate["path"], [["master", "480"], ["detail", "640"]], [], [], [])
        self.assertEqual([k for k, _ in wide[2]], ["master"])

        # Bo can enumerate Pieces and read a Turnstile. Ada's saved links
        # confer neither permission to read an item nor permission to write.
        self.login("Bo")
        self.assertEqual(read(paths["Piece"])["links"], [[key, []]])
        read(saved["path"], "403")
        edit(menu(saved)["delete"], status="409")
        self.assertEqual(read(gate["path"])["actions"], [])
        self.assertEqual(self.call("actions", "gate-1"), [])
        submit(link, [], "409")

        self.login("Ada")
        edit(menu(saved)["delete"])
        read(saved["path"], "404")
        self.assertEqual(read(paths["Piece"])["links"], [])
        answer, reads = self.profiled_submit(link, [])
        self.assertEqual(record(answer)["state"], "halted")
        self.assertLessEqual(len(reads), 192)
        self.assertLessEqual(sum(int(line.split()[3]) for line in reads), 512)
        # The profiled host exited. A fresh host must see the persisted result.
        halted = read(gate["path"])
        self.assertEqual((halted["state"], halted["actions"]), ("halted", []))
        self.assertIn("TurnstileIsStopped", dict(halted["facts"]))
        submit(link, [], "409")
        self.stop_host()
        return trace

    def test_writes(self):
        stores, _ = self.copies(MODEL + GRANTS)
        self.store = stores.pop("source")
        expected = self.exercise(False)
        for kind, store in stores.items():
            with self.subTest(program=kind):
                self.store = store
                self.assertEqual(self.exercise(True), expected)

    def test_public_explanation(self):
        stores, inputs = self.copies(MODEL + "\nTurnstile 'visible' is powered.\n")
        [[_, sentence]] = dict(json.loads(inputs["facts"]))["DerivationRuleHasText"]
        expected = None
        for kind, store in stores.items():
            with self.subTest(program=kind):
                self.stop_host()
                self.store = store
                doc = dict(self.call("resource", ["Turnstile", "visible"]))
                [[position, wording]] = doc["explanations"]
                self.assertEqual(doc["facts"][int(position)-1][0], "TurnstileIsActive")
                self.assertEqual(wording, sentence)
                if expected is None:
                    expected = doc
                self.assertEqual(doc, expected)

    def test_long_explanation(self):
        # A long rule is told with a condition on each line. An "and" that a quoted value holds breaks no line.
        rule = ["Turnstile is ready iff that Turnstile is powered", "and that Turnstile is active",
                "and that Turnstile has Gate Name 'north and south'", "and it is not true that that Turnstile is stopped"]
        package = self.root / "package"
        package.mkdir()
        (package / "package.json").write_text("{}", encoding="utf-8")
        (package / "gate.md").write_text(MODEL + "\nGate Name is a value type.\nTurnstile has Gate Name.\n"
                             "  Each Turnstile has at most one Gate Name.\nTurnstile is ready. *\n* " + " ".join(rule) +
                             ".\nTurnstile 'visible' is powered.\nTurnstile 'visible' has Gate Name 'north and south'.\n", encoding="utf-8")
        self.store = self.root / "source"
        self.generate([*effects.JAVA, "Compile", package, self.store], self.root,
                      dict(self.env, AREST_CENSUS=str(EXE), CENSUS_METAMODEL=str(effects.ROOT / "metamodel"),
                           AREST_MASTER_KEY=os.urandom(32).hex()))
        doc = dict(self.call("resource", ["Turnstile", "visible"]))
        told = {doc["facts"][int(i)-1][0]: rule for i, rule in doc["explanations"]}
        self.assertEqual(told["TurnstileIsReady"].rstrip("."), "* " + "\n  ".join(rule))
        self.assertNotIn("\n", told["TurnstileIsActive"])

    def test_empty_policy(self):
        # User is also in the imported metamodel. Repeating it in this app
        # activates policy even with no users, grants or authenticated callers.
        stores, inputs = self.copies(MODEL + "\nUser is an entity type.\n")
        for kind, store in stores.items():
            with self.subTest(program=kind):
                self.stop_host()
                self.store = store
                self.assertEqual(dict(self.call("resource", []))["links"], [])
                self.assertEqual(dict(self.call("resource", ["Piece"]))["status"], "403")
                self.assertEqual(self.call("actions", "gate-1"), [])
        self.stop_host()

        # A structural program suffices to read. Neither an absent publication
        # nor an invalid one authorizes a writer, even with a valid marker too.
        key = "FunctionCanCommitLocally"
        cells = dict(json.loads(inputs["facts"]))
        notes = cells["DerivationRuleHasText"]
        notes.append([notes[0][0], "different"])
        self.refuse("facts", json.dumps(list(cells.items())), "ambiguous wording")
        notes.pop()
        notes.append(["unknown.rule", "different"])
        self.refuse("facts", json.dumps(list(cells.items())), "unknown or protected derivation")
        notes.pop()
        writable = cells["FunctionAcceptsInputForFactType"]
        for predicate in ("TurnstileIsActive", "TurnstileIsStopped"):
            writable.append(["submit", predicate])
            self.refuse("facts", json.dumps(list(cells.items())), "publication includes a protected input")
            writable.pop()
        self.assertEqual(cells.pop(key), [["submit"]])
        self.refuse("facts", json.dumps(list(cells.items())), "no publication for local submission")
        cells[key] = [["submit"], ["submit", "extra"]]
        self.refuse("facts", json.dumps(list(cells.items())), "invalid publication role in " + key)
        marker = "Function 'submit' can commit locally."
        doc = inputs["forml"]
        self.assertEqual(doc.count(marker), 1)
        self.refuse("forml", doc.replace(marker, ""), "no publication for local submission")
        self.refuse("forml", doc + "\nFunction 'other' can commit locally.", "unexpected function in " + key)


if __name__ == "__main__":
    unittest.main()
