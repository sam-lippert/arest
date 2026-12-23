"""Check a compile over a store that holds facts.

A change of the readings is a change of the store: what is installed holds the
same tables and the same rows as a store built from the start and given the same
facts, and what the readings still say is not written again. Run python -B tools/lean-host/tests/install.py after building
readings-census and the Java host. The fixture has no connectors or registered
effects.
"""

import json
import os
import re
import shutil
import sqlite3
import subprocess
import unittest

import defaults
import effects


AT, BY, BEARS, INSURED = defaults.AT, defaults.BY, defaults.BEARS, defaults.INSURED

# What the readings gain: a fact type of its own table and one of a column, a rule for a fact type that has a default, one
# that reads what is derived from it, a rule that reads both, a constraint, and another value for a fact that is said.
GAINED = """
Parcel is fragile.
Depot is near Depot.
Parcel is insured if that Parcel is at some Depot and that Depot marks Parcel Label 'N'.
Parcel is early. *
* Parcel is early if that Parcel leaves on Weekday 'Tue'.
Parcel is early and insured. *
* Parcel is early and insured if that Parcel is early and that Parcel is insured.
Each Parcel is at some Depot.
Depot 'east' ships with Carrier 'green'.
""".replace("\nParcel is insured if", "\n+ Parcel is insured if")
SAID = "Carrier 'red' collects on Weekday 'Mon'."


def tables(store):
    """Each table of a store with its columns, and its rows under them, in any order."""
    db = sqlite3.connect((store / "store.db").as_uri() + "?mode=ro", uri=True)
    try:
        held = {}
        for (name,) in db.execute("SELECT name FROM sqlite_master WHERE type = 'table'").fetchall():
            quoted = '"' + name.replace('"', '""') + '"'
            columns = sorted(row[1] for row in db.execute(f"PRAGMA table_info({quoted})"))
            listed = ", ".join('"' + c.replace('"', '""') + '"' for c in columns)
            held[name] = columns, sorted(map(repr, db.execute(f"SELECT {listed} FROM {quoted}")))
        others = sorted(db.execute("SELECT type, name, sql FROM sqlite_master WHERE type <> 'table'").fetchall(), key=repr)
        return held, others
    finally:
        db.close()


class Install(unittest.TestCase):
    rpc = effects.Effects.rpc
    call = effects.Effects.call
    facts = effects.Effects.facts
    stop_host = effects.Effects.stop_host
    write = defaults.Defaults.write

    @classmethod
    def setUpClass(cls):
        defaults.Defaults.setUpClass.__func__(cls)

    build = classmethod(defaults.Defaults.build.__func__)

    def setUp(self):
        self.store = self.root / self._testMethodName
        shutil.copytree(self.base, self.store)
        self.host = None
        self.addCleanup(self.stop_host)
        self.write("assert", [AT, "p1", "north"], [AT, "p2", "south"], [AT, "p3", "south"], [BY, "p3", "red"],
                   [BEARS, "p1", "X"], [INSURED, "p1"], ["DepotShipsWithCarrier", "west", "green"])
        self.stop_host()

    def compile(self, model, store=None):
        """Compile the readings over a store: what is said of it, and whether it was compiled."""
        (self.root / "package" / "parcels.md").write_text(model, encoding="utf-8")
        built = subprocess.run([*effects.JAVA, "Compile", self.root / "package", store or self.store], cwd=self.root,
                               env=self.env, timeout=900, capture_output=True, encoding="utf-8", errors="replace")
        return built.stdout, built.returncode == 0

    def install(self, model):
        """Compile the readings over the store, and over a copy of it that another compiler is to have built, so that
        this one builds it from the start. The declarations keep their ordinals in both. To the facts written."""
        other = self.root / (self._testMethodName + "-anew")
        if other.exists():
            shutil.rmtree(other)
        shutil.copytree(self.store, other)
        account = json.loads((other / "app.lam.said").read_text(encoding="utf-8"))
        (other / "app.lam.said").write_text(json.dumps({**account, "compiler": "another"}), encoding="utf-8")
        said, compiled = self.compile(model, other)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("the store is built from the start: the compiler changed", said)
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("the store is built from the start", said)
        self.assertNotIn("rebuild", said, said[-1500:])
        (held, others), (anew, others_anew) = tables(self.store), tables(other)
        self.assertEqual(sorted(held), sorted(anew))
        for name in held:
            with self.subTest(table=name):
                self.assertEqual(held[name], anew[name])
        self.assertEqual(others, others_anew)
        [change] = re.findall(r"(\d+) facts said, (\d+) withdrawn", said)
        return tuple(map(int, change))

    def test_an_extension_and_back(self):
        gained = defaults.MODEL.replace(SAID, "Carrier 'red' collects on Weekday 'Tue'.") + GAINED
        self.assertNotEqual(gained, defaults.MODEL + GAINED)
        # No declaration that stands is written again: with the ordinals of those that follow it would be thousands.
        said, withdrawn = self.install(gained)
        self.assertLess(said, 400)
        self.assertLess(withdrawn, 40)
        held = {p: self.facts(p) for p in ("p1", "p2", "p3")}
        self.assertEqual({p: (BY in f and f[BY][0][-1], INSURED in f, "ParcelIsEarlyAndInsured" in f)
                          for p, f in held.items()},
                         {"p1": ("red", True, True), "p2": ("blue", True, True), "p3": ("red", False, False)})
        self.assertIn("ParcelIsEarly", held["p3"])
        self.stop_host()
        self.install(defaults.MODEL)
        # What was entered still stands, and the defaults beside it.
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])
        self.write("retract", ["Parcel", "p3"], [BY, "red"])
        self.assertEqual(self.facts("p3")[BY], [["p3", "blue"]])

    def test_a_fact_type_that_holds_a_fact(self):
        said, compiled = self.compile(defaults.MODEL + "\nDepot is near Depot.\nDepot 'north' is near Depot 'south'.\n")
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("rebuild", said, said[-1500:])
        self.assertIn("DepotIsNearDepot", self.facts("north"))
        self.stop_host()
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("rebuild", said)
        self.assertIn("facts of a fact type no longer declared", said)
        self.assertNotIn("DepotIsNearDepot", self.facts("north"))
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])

    def test_another_table(self):
        model = defaults.MODEL.replace("  Each Parcel is at at most one Depot.\n", "")
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("the store is built from the start: where ParcelIsAtDepot is stored", said)
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])

    def test_a_constraint_the_facts_break(self):
        before = {f.name: f.read_bytes() for f in self.store.iterdir()}
        said, compiled = self.compile(defaults.MODEL + "\nEach Depot marks some Parcel Label.\n")
        self.assertFalse(compiled, said[-1500:])
        self.assertIn("west", said)
        for name in ("app.lam", "app.lam.said", "store.db"):
            self.assertEqual((self.store / name).read_bytes(), before[name])


if __name__ == "__main__":
    unittest.main(verbosity=2)
