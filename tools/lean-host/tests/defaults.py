"""Check fields a rule fills while nothing is entered in them.

Run python -B tools/lean-host/tests/defaults.py after building readings-census
and the Java host. The fixture has no connectors or registered effects.
"""

import json
import os
import shutil
import subprocess
import unittest

import effects


EXE = effects.CENSUS.with_suffix(".exe") if os.name == "nt" else effects.CENSUS
MODEL = """
Domain 'parcels' has Description 'Fields a rule fills while nothing is entered in them.'.

Parcel(.id) is an entity type.
Depot(.Name) is an entity type.
Carrier(.Name) is an entity type.
Weekday is a value type.
  The possible values of Weekday are 'Mon', 'Tue', 'Wed'.
Parcel Label is a value type.

Parcel is at Depot.
  Each Parcel is at at most one Depot.
Depot ships with Carrier.
  Each Depot ships with at most one Carrier.
Carrier collects on Weekday.
  Each Carrier collects on at most one Weekday.
Carrier is bonded.
Depot marks Parcel Label.
Notice is a value type.
Depot posts Notice.

<!-- One value, and a second default that rests on the first. -->
Parcel goes by Carrier. +
  Each Parcel goes by at most one Carrier.
+ Parcel goes by Carrier if that Parcel is at some Depot and that Depot ships with that Carrier.
Parcel leaves on Weekday. +
  Each Parcel leaves on at most one Weekday.
+ Parcel leaves on Weekday if that Parcel goes by some Carrier and that Carrier collects on that Weekday.

<!-- Several facts can stand here, the entered beside the derived. -->
Parcel is insured. +
+ Parcel is insured if that Parcel goes by some Carrier and that Carrier is bonded.
Parcel bears Parcel Label. +
+ Parcel bears Parcel Label if that Parcel is at some Depot and that Depot marks that Parcel Label.

<!-- A default whose rule reads a fact type nobody can enter. -->
Parcel is watched. *
* Parcel is watched if that Parcel goes by some Carrier and that Carrier is bonded.
Parcel is tracked. +
+ Parcel is tracked if that Parcel is watched.

<!-- Semi-derived, and no sentence says how: it holds what is entered, and a rule may deny it. -->
Parcel is fragile. +
Parcel is stackable. *
* Parcel is stackable iff that Parcel is at some Depot and it is not true that that Parcel is fragile.
<!-- Derived, and no sentence says how, so that no fact of it is known does not say that there is none. -->
Parcel is lost. *
Parcel is traceable. *
* Parcel is traceable iff that Parcel is at some Depot and it is not true that that Parcel is lost.

<!-- One comparison with a literal, in full and in short three times, and two others. -->
Kilogram Count is a value type.
  The data type of Kilogram Count is decimal.
Parcel weighs Kilogram Count.
  Each Parcel weighs at most one Kilogram Count.
Parcel is hoisted. *
* Parcel is hoisted iff that Parcel weighs some Kilogram Count where that Kilogram Count >= Kilogram Count 20.
Parcel is lifted. *
* Parcel is lifted iff that Parcel weighs some Kilogram Count where Kilogram Count >= 20.
Parcel is heavy. *
* Parcel is heavy iff that Parcel weighs some Kilogram Count and that Kilogram Count is at least 20.
Parcel is craned. *
* Parcel is craned iff that Parcel weighs some Kilogram Count that is at least 20.
Parcel is strapped. *
* Parcel is strapped iff that Parcel weighs some Kilogram Count where that Kilogram Count is more than 20.
Parcel is light. *
* Parcel is light iff that Parcel weighs some Kilogram Count and that Kilogram Count is at most 5.5.

<!-- What ought to hold. A write that breaks it stands. -->
It is obligatory that each Depot posts at most one Notice.
It is obligatory that each Depot posts some Notice.

Depot 'north' ships with Carrier 'red'.
Depot 'south' ships with Carrier 'blue'.
Carrier 'red' collects on Weekday 'Mon'.
Carrier 'blue' collects on Weekday 'Tue'.
Carrier 'green' collects on Weekday 'Wed'.
Carrier 'blue' is bonded.
Depot 'north' marks Parcel Label 'N'.
Depot 'south' marks Parcel Label 'S'.
Depot 'north' posts Notice 'Say ''N'', not ''S''. It''s ''N''.'.
"""

AT, BY, BEARS, INSURED = "ParcelIsAtDepot", "ParcelGoesByCarrier", "ParcelBearsParcelLabel", "ParcelIsInsured"
WEIGHS = "ParcelWeighsKilogramCount"


class Defaults(unittest.TestCase):
    # Reuse the public MCP transport without the federation fixture.
    rpc = effects.Effects.rpc
    call = effects.Effects.call
    facts = effects.Effects.facts
    stop_host = effects.Effects.stop_host

    @classmethod
    def setUpClass(cls):
        cls.root = EXE.parent.parent.resolve() / ("defaults-" + os.urandom(12).hex())
        cls.root.mkdir()
        cls.addClassCleanup(shutil.rmtree, cls.root)
        package = cls.root / "package"
        package.mkdir()
        (package / "package.json").write_text("{}", encoding="utf-8")
        (package / "parcels.md").write_text(MODEL, encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        cls.env = {k: os.environ[k] for k in keys if k in os.environ}
        cls.env.update(AREST_BASE=str(effects.ROOT / "lambda/base"), AREST_CENSUS=str(EXE),
                       CENSUS_METAMODEL=str(effects.ROOT / "metamodel"), AREST_MASTER_KEY=os.urandom(32).hex())
        cls.base = cls.root / "compiled"
        cls.build(cls.base)

    @classmethod
    def build(cls, store):
        """Compile the package into a store. Answer how many facts it carried, or that it changed the store in place."""
        built = subprocess.run([*effects.JAVA, "Compile", cls.root / "package", store], cwd=cls.root, env=cls.env,
                               timeout=240, capture_output=True, encoding="utf-8", errors="replace")
        if built.returncode:
            raise RuntimeError(built.stderr[-1800:] + built.stdout[-500:])
        answer = json.loads(built.stdout.strip().splitlines()[-1])
        return answer[0] if answer == ["installed"] else int(answer[0][1])

    def setUp(self):
        self.store = self.root / self._testMethodName
        shutil.copytree(self.base, self.store)
        self.host = None
        self.addCleanup(self.stop_host)

    def write(self, verb, *rows, answer="committed"):
        result = self.call(verb, list(rows))
        self.assertEqual(result[0], answer, result)

    def expect(self, parcel, carrier, weekday, insured, labels):
        facts = self.facts(parcel)
        held = {k: sorted(row[-1] for row in facts.get(k, [])) for k in
                (BY, "ParcelLeavesOnWeekday", INSURED, BEARS)}
        self.assertEqual(held, {BY: [carrier] if carrier else [], "ParcelLeavesOnWeekday": [weekday] if weekday else [],
                                INSURED: [parcel] if insured else [], BEARS: labels})

    def test_one_value(self):
        parcel = ["Parcel", "p1"]
        self.write("assert", [AT, "p1", "north"])
        self.expect("p1", "red", "Mon", False, ["N"])
        # The entered value takes the place of the default, and the default resting on it follows.
        self.write("assert", [BY, "p1", "green"])
        self.expect("p1", "green", "Wed", False, ["N"])
        self.write("replace", parcel, [AT, "south"])
        self.expect("p1", "green", "Wed", False, ["S"])
        # Without the entered value the default is back, and follows its rule.
        self.write("retract", parcel, [BY, "green"])
        self.expect("p1", "blue", "Tue", True, ["S"])
        self.write("replace", parcel, [AT, "north"])
        self.expect("p1", "red", "Mon", False, ["N"])
        # The value the rule gives stays the default when it is said again, and cannot be withdrawn.
        self.write("assert", [BY, "p1", "red"])
        self.write("retract", parcel, [BY, "red"])
        self.expect("p1", "red", "Mon", False, ["N"])
        self.write("replace", parcel, [AT, "south"])
        self.expect("p1", "blue", "Tue", True, ["S"])
        # Two entered values are still two.
        self.write("assert", [BY, "p1", "green"])
        self.write("assert", [BY, "p1", "red"], answer="refused")
        self.expect("p1", "green", "Wed", False, ["S"])
        self.write("replace", parcel, [BY, "red"])
        self.expect("p1", "red", "Mon", False, ["S"])
        self.assertEqual(self.call("verify"), "T")

    def test_several_facts(self):
        parcel = ["Parcel", "p1"]
        self.write("assert", [AT, "p1", "north"], [BEARS, "p1", "X"], [INSURED, "p1"])
        self.expect("p1", "red", "Mon", True, ["N", "X"])
        self.write("replace", parcel, [AT, "south"])
        self.expect("p1", "blue", "Tue", True, ["S", "X"])
        self.write("retract", parcel, [BEARS, "X"])
        self.write("retract", parcel, [BEARS, "S"])
        self.expect("p1", "blue", "Tue", True, ["S"])
        self.assertEqual(self.call("verify"), "T")

    def test_quoted_words(self):
        # A doubled apostrophe is an apostrophe, whatever follows it, and the literal goes on.
        self.assertEqual(self.facts("north")["DepotPostsNotice"], [["north", "Say 'N', not 'S'. It's 'N'."]])

    def test_compared_with_a_literal(self):
        weights = {"p1": "5", "p2": "5.5", "p3": "19", "p4": "20", "p5": "100"}
        self.write("assert", *([WEIGHS, p, w] for p, w in weights.items()))
        held = {p: {k for k in self.facts(p) if k.startswith("ParcelIs")} for p in weights}
        least = {"ParcelIsHoisted", "ParcelIsLifted", "ParcelIsHeavy", "ParcelIsCraned"}
        self.assertEqual(held, {"p1": {"ParcelIsLight"}, "p2": {"ParcelIsLight"}, "p3": set(), "p4": least,
                                "p5": least | {"ParcelIsStrapped"}})

    def test_no_rule_said(self):
        self.write("assert", [AT, "p1", "north"], [AT, "p2", "north"], ["ParcelIsFragile", "p2"])
        self.assertIn("ParcelIsStackable", self.facts("p1"))
        self.assertNotIn("ParcelIsStackable", self.facts("p2"))
        # The denial follows what is entered.
        self.write("assert", ["ParcelIsFragile", "p1"])
        self.write("retract", ["Parcel", "p2"], ["ParcelIsFragile", "T"])
        self.assertNotIn("ParcelIsStackable", self.facts("p1"))
        self.assertIn("ParcelIsStackable", self.facts("p2"))
        for parcel in ("p1", "p2"):
            self.assertNotIn("ParcelIsTraceable", self.facts(parcel))

    def test_what_ought_to_hold_warns(self):
        def warned(verb, *rows):
            result = self.call(verb, list(rows))
            self.assertEqual(result[0], "committed", result)
            return [name for tag, broken in result[4:] if tag == "warnings" for name, _ in broken]
        posts = "DepotPostsNotice"
        # The south depot posts no notice already, so a write that adds nothing to that is not warned of it.
        self.assertEqual(warned("assert", [AT, "p1", "south"]), [])
        self.assertEqual(warned("assert", [posts, "north", "Closed"]), [f"deontic uniqueness of {posts} over roles [1]"])
        self.assertEqual(len(self.facts("north")[posts]), 2)
        self.assertEqual(warned("retract", ["Depot", "north"], [posts, "Closed"]), [])
        self.assertEqual(warned("assert", [AT, "p2", "east"]), [f"deontic mandatory: each Depot plays role 1 of {posts}"])
        self.assertEqual(warned("assert", [posts, "east", "Open"]), [])

    def test_last_entered_fact(self):
        self.write("assert", [AT, "p1", "south"], [AT, "p2", "south"], [BY, "p2", "green"], [AT, "p3", "south"])
        # A parcel that only its defaults speak of goes with them. One with an entered carrier stays.
        self.write("retract", ["Parcel", "p1"], [AT, "south"])
        self.assertEqual(self.facts("p1"), {})
        self.write("retract", ["Parcel", "p2"], [AT, "south"])
        self.expect("p2", "green", "Wed", False, [])
        self.write("replace", ["Parcel", "p2"], [BY, "blue"])
        self.assertIn("ParcelIsTracked", self.facts("p2"))
        self.write("retract", ["Parcel", "p2"], [BY, "blue"])
        self.assertEqual(self.facts("p2"), {})
        self.write("retract", ["Parcel", "p3"])
        self.assertEqual(self.facts("p3"), {})
        self.assertEqual(self.call("validate"), [])
        self.assertEqual(self.call("verify"), "T")

    def test_compile_carries_what_was_entered(self):
        entered = [[AT, "p1", "north"], [AT, "p2", "north"], [BY, "p2", "blue"], [BEARS, "p2", "X"]]
        self.write("assert", *entered)
        self.assertCountEqual([f for f in self.call("facts") if f[0].startswith("Parcel")], entered)
        # The store is changed in place, or built from the start where the last compile left no account of what it said.
        for answer in ("installed", len(entered)):
            self.stop_host()
            self.assertEqual(self.build(self.store), answer)
            self.expect("p1", "red", "Mon", False, ["N"])
            self.expect("p2", "blue", "Tue", True, ["N", "X"])
            (self.store / "app.lam.said").unlink()
        # What was a default before the compile is one after it.
        self.write("replace", ["Parcel", "p1"], [AT, "south"])
        self.write("replace", ["Parcel", "p2"], [AT, "south"])
        self.expect("p1", "blue", "Tue", True, ["S"])
        self.expect("p2", "blue", "Tue", True, ["S", "X"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
