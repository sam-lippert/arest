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
Notice is about Fact Type.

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

<!-- A fact type that rests on itself. -->
Parcel travels with Parcel. +
+ Parcel1 travels with Parcel2 if that Parcel2 travels with that Parcel1.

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

<!-- Each "some" is an instance of its own, and what a conclusion says of nothing in the condition is a constraint. -->
Parcel answers Parcel.
  Each Parcel answers at most one Parcel.
Parcel is a reply. *
* Parcel is a reply iff that Parcel answers some Parcel.
Parcel is a reply to a reply. *
* Parcel is a reply to a reply iff that Parcel answers some Parcel that answers some Parcel.
Seal Code is a value type.
Depot issues Seal Code.
Parcel is sealed.
Parcel has Seal Code. +
+ Parcel has Seal Code if that Parcel is at some Depot and that Depot issues that Seal Code.
If some Parcel is sealed then that Parcel has some Seal Code.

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

<!-- Two values of a crate compared, one constraint for each operator, in each of its forms. -->
Crate(.id) is an entity type.
Crate follows Crate.
  Each Crate follows at most one Crate.
  Crate follows Crate is acyclic.
Packing Date is a value type.
  The data type of Packing Date is date.
Crate has Packing Date.
  Each Crate has at most one Packing Date.
Due Date is a value type.
  The data type of Due Date is date.
Crate has Due Date.
  Each Crate has at most one Due Date.
Item Count is a value type.
  The data type of Item Count is integer.
Crate has Item Count.
  Each Crate has at most one Item Count.
Slot Count is a value type.
  The data type of Slot Count is integer.
Crate has Slot Count.
  Each Crate has at most one Slot Count.
Outer Width is a value type.
  The data type of Outer Width is decimal.
Crate has Outer Width.
  Each Crate has at most one Outer Width.
Inner Width is a value type.
  The data type of Inner Width is decimal.
Crate has Inner Width.
  Each Crate has at most one Inner Width.
Price is a value type.
  The data type of Price is decimal.
Crate has Price.
  Each Crate has at most one Price.
Cost is a value type.
  The data type of Cost is decimal.
Crate has Cost.
  Each Crate has at most one Cost.
Packed Count is a value type.
  The data type of Packed Count is decimal.
Crate has Packed Count.
  Each Crate has at most one Packed Count.
Scanned Count is a value type.
  The data type of Scanned Count is decimal.
Crate has Scanned Count.
  Each Crate has at most one Scanned Count.
Sender Code is a value type.
  The data type of Sender Code is text.
Crate has Sender Code.
  Each Crate has at most one Sender Code.
Receiver Code is a value type.
  The data type of Receiver Code is text.
Crate has Receiver Code.
  Each Crate has at most one Receiver Code.
Gross Weight is a value type.
  The data type of Gross Weight is decimal.
Crate has Gross Weight.
  Each Crate has at most one Gross Weight.
Net Weight is a value type.
  The data type of Net Weight is decimal.
Crate has Net Weight.
  Each Crate has at most one Net Weight.
For each Crate, if that Crate has some Packing Date and that Crate has some Due Date then that Packing Date is before that Due Date.
If some Crate has some Item Count and that Crate has some Slot Count then that Item Count is less than or equal to that Slot Count.
If some Crate has some Outer Width then that Crate has some Inner Width where that Outer Width is greater than that Inner Width.
For each Crate, if that Crate has some Price and that Crate has some Cost then that Price is at least that Cost.
For each Crate, if that Crate has some Packed Count and that Crate has some Scanned Count then that Packed Count is equal to that Scanned Count.
For each Crate, if that Crate has some Sender Code and that Crate has some Receiver Code then that Sender Code is not equal to that Receiver Code.
It is obligatory that for each Crate, if that Crate has some Gross Weight and that Crate has some Net Weight then that Gross Weight exceeds that Net Weight.
If some Crate1 follows some Crate2 and that Crate1 has some Packing Date1 and that Crate2 has some Packing Date2 then that Packing Date1 is after that Packing Date2.

<!-- What a rule calculates, by the functions that predicates carry: the metamodel's, and one of this model's own. -->
Fee is a value type.
  The data type of Fee is decimal.
Crate has Fee.
  Each Crate has at most one Fee.
Rebate is a value type.
  The data type of Rebate is decimal.
Crate has Rebate.
  Each Crate has at most one Rebate.
Net Fee is a value type.
  The data type of Net Fee is decimal.
Crate has Net Fee. *
  Each Crate has at most one Net Fee.
* Crate has Net Fee iff that Crate has some Fee and that Crate has some Rebate and that Net Fee is that Fee minus that Rebate.
Rebate Share is a value type.
  The data type of Rebate Share is decimal.
Object Type 'Rebate Share' has Scale '3'.
Crate has Rebate Share. *
  Each Crate has at most one Rebate Share.
* Crate has Rebate Share iff that Crate has some Fee and that Crate has some Rebate and that Rebate Share is that Rebate divided by that Fee.
Value is Value with tax. *
  For each Value, at most one Value is that Value with tax.
Function 'ValueIsValueWithTax' has Implementation 'S(A("COMP"), A("value:times"), S(A("CONS"), N(1), K(A("1.19"))))'.
Gross Fee is a value type.
  The data type of Gross Fee is decimal.
Crate has Gross Fee. *
  Each Crate has at most one Gross Fee.
* Crate has Gross Fee iff that Crate has some Net Fee and that Gross Fee is that Net Fee with tax.
Fee Date is a value type.
  The data type of Fee Date is date.
Crate has Fee Date.
  Each Crate has at most one Fee Date.
Final Date is a value type.
  The data type of Final Date is date.
Crate has Final Date. *
  Each Crate has at most one Final Date.
* Crate has Final Date iff that Crate has some Fee Date and that Final Date is Value '30' days after that Fee Date.
Fee Code is a value type.
  The data type of Fee Code is text.
Crate has Fee Code.
  Each Crate has at most one Fee Code.
Crate is express. *
* Crate is express iff that Crate has some Fee Code and that Fee Code starts with Value 'EX-'.
Crate is plain. *
* Crate is plain iff that Crate has some Fee Code and it is not true that that Fee Code starts with Value 'EX-'.
Floor Area is a value type.
  The data type of Floor Area is decimal.
Crate has Floor Area.
  Each Crate has at most one Floor Area.
Side Length is a value type.
  The data type of Side Length is decimal.
Crate has Side Length. *
  Each Crate has at most one Side Length.
* Crate has Side Length iff that Crate has some Floor Area and that Side Length is the square root of that Floor Area.
Volume is a value type.
  The data type of Volume is decimal.
Crate has Volume. *
  Each Crate has at most one Volume.
* Crate has Volume iff that Crate has some Side Length and that Volume is that Side Length to the power of Value '3'.

<!-- What a value can be: a constant of its data type, also where it identifies, and what a function says of it. -->
Voucher(.Voucher Number) is an entity type.
Voucher Number is a value type.
  The data type of Voucher Number is integer.
Crate has Voucher.
Hazard(.Hazard Code) is an entity type.
Hazard Code is a value type.
  The possible values of Hazard Code are 'A', 'B'.
Crate has Hazard.
Pickup Time is a value type.
  The data type of Pickup Time is dateTime.
Crate has Pickup Time.
Seal Code is a value type.
  The data type of Seal Code is text.
Crate has Seal Code.
It is impossible that some Crate has some Seal Code and that Seal Code is dashed.
If some Crate has some Seal Code then that Seal Code starts with Value 'S'.
It is obligatory that if some Crate has some Seal Code then that Seal Code ends with Value '9'.
Letter(.id) is an entity type.
Letter Body is a value type.
  The data type of Letter Body is text.
Letter has Letter Body.
  Each Letter has at most one Letter Body.
Style Rule(.Name) is an entity type.
Letter breaks Style Rule. **
  Each Letter, Style Rule combination occurs at most once in the population of Letter breaks Style Rule.
* Letter breaks Style Rule 'dash' if that Letter has some Letter Body and that Letter Body is dashed.
* Letter breaks Style Rule 'markup' if that Letter has some Letter Body and that Letter Body is marked up.
* Letter breaks Style Rule 'greeting' if that Letter has some Letter Body and that Letter Body opens with a greeting line.
* Letter breaks Style Rule 'closing' if that Letter has some Letter Body and that Letter Body ends with a closing.
* Letter breaks Style Rule 'title' if that Letter has some Letter Body and that Letter Body has a title line.
* Letter breaks Style Rule 'word' if that Letter has some Letter Body and that Letter Body contains Value 'synergy'.
It is forbidden that some Letter breaks some Style Rule.
Letter is answered.
Letter is unanswered.
Explicit Negation Fact Type 'Letter is unanswered' negates Fact Type 'Letter is answered'.
Letter is overdue. *
* Letter is overdue iff that Letter has some Letter Body and it is known to be false that that Letter is answered.
Letter is unsettled. *
* Letter is unsettled iff that Letter has some Letter Body and it is not true that that Letter is answered.
Letter may be answered. *
* Letter may be answered iff that Letter has some Letter Body and it is not known to be false that that Letter is answered.

<!-- Subtypes whose instances a rule says, in full and in part; clauses that say of a subtype what is declared of its
supertype; and the least and the greatest of a group. -->
Shipment(.id) is an entity type.
Freight is a subtype of Shipment.
Return is a subtype of Shipment.
Shipment weighs Kilogram Count.
  Each Shipment weighs at most one Kilogram Count.
Shipment is refused.
Freight is inspected.
Depot handles Shipment.
* Each Freight is a Shipment that weighs some Kilogram Count that is at least 100.
+ Each Return is a Shipment that is refused.
Shipment is released. +
+ Freight is released if that Freight is inspected.
Depot takes back Return. *
* Depot takes back Return iff that Depot handles that Return.
Shipment opens Return. *
* Shipment opens Return iff that Shipment is refused and that Shipment is that Return.
Depot has least- Kilogram Count. *
  Each Depot has at most one least- Kilogram Count.
* Depot has least- Kilogram Count iff least- Kilogram Count is the min of Kilogram Count where that Depot handles some Shipment and that Shipment weighs that Kilogram Count.
Depot has greatest- Kilogram Count. *
  Each Depot has at most one greatest- Kilogram Count.
* Depot has greatest- Kilogram Count iff greatest- Kilogram Count is the max of Kilogram Count where that Depot handles some Shipment and that Shipment weighs that Kilogram Count.

<!-- A choice between two subtypes, a ring without a cycle, and two facts of the same objects that exclude each other. -->
Truck(.id) is an entity type.
Truck has gross- Kilogram Count.
  Each Truck has at most one gross- Kilogram Count.
Own Truck is a subtype of Truck.
Hired Truck is a subtype of Truck.
Truck carries Kilogram Count.
  Each Truck carries at most one Kilogram Count.
For each Truck, exactly one of the following holds: that Truck is an Own Truck; that Truck is a Hired Truck.
Depot feeds Depot.
Depot feeds Depot is acyclic.
Depot buys Shipment.
Depot sells Shipment.
For each Depot and Shipment, at most one of the following holds: that Depot buys that Shipment; that Depot sells that Shipment.

<!-- Facts that are things, and whether two things are one. -->
Courier(.id) is an entity type.
Depot employs Courier.
  Each Depot, Courier combination occurs at most once in the population of Depot employs Courier.
Employment objectifies "Depot employs Courier".
Employment starts on Weekday.
  Each Employment starts on at most one Weekday.
Depot rivals Depot.
  Each Depot, Depot combination occurs at most once in the population of Depot rivals Depot.
Depot rivals Depot is irreflexive.
Rivalry objectifies "Depot rivals Depot".
Rivalry began on Weekday.
  Each Rivalry began on at most one Weekday.
Courier relieves Courier.
Courier relieves Courier is antisymmetric.
Courier trains Courier.
If some Courier1 trains some Courier2 then that Courier1 is different from that Courier2.
Depot bars Courier.
It is impossible that some Depot employs some Courier1 and that Depot bars some Courier2 and that Courier1 is the same as that Courier2.

Notice 'Kilograms' is about Fact Type 'Depot has greatest- Kilogram Count'.
Own Truck 't0' has gross Kilogram Count 7.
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
    def build(cls, store, limit=240):
        """Compile the package into a store. Answer how many facts it carried, that it changed the store in place, or that
        nothing it reads had changed."""
        built = subprocess.run([*effects.JAVA, "Compile", cls.root / "package", store], cwd=cls.root, env=cls.env,
                               timeout=limit, capture_output=True, encoding="utf-8", errors="replace")
        if built.returncode:
            raise RuntimeError(built.stderr[-1800:] + built.stdout[-500:])
        last = built.stdout.strip().splitlines()[-1]
        if last.startswith("install: nothing that is read changed"):
            return "unchanged"
        answer = json.loads(last)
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
        # The value the rule gives can be entered too, and then it stays where the rule gives another.
        self.write("assert", [BY, "p1", "red"])
        self.write("replace", parcel, [AT, "south"])
        self.expect("p1", "red", "Mon", False, ["S"])
        # Withdrawn, it is what the rule gives again, and that cannot be withdrawn.
        for _ in range(2):
            self.write("replace", parcel, [AT, "north"])
            self.write("retract", parcel, [BY, "red"])
            self.expect("p1", "red", "Mon", False, ["N"])
        self.write("replace", parcel, [AT, "south"])
        self.expect("p1", "blue", "Tue", True, ["S"])
        # Two entered values are still two.
        self.write("assert", [BY, "p1", "green"])
        self.write("assert", [BY, "p1", "red"], answer="refused")
        # A violation is answered with the sentence of its constraint, and two carriers leave on two weekdays.
        # The rows that break it are told once each, however many pairs of them there are.
        rows = dict(self.call("assert", [[BY, "p1", "red"], [BY, "p1", "blue"]])[1])
        self.assertEqual({name: sorted(v) for name, v in rows.items()},
                         {"Each Parcel goes by at most one Carrier.": [["p1", "blue"], ["p1", "green"], ["p1", "red"]],
                          "Each Parcel leaves on at most one Weekday.": [["p1", "Mon"], ["p1", "Tue"], ["p1", "Wed"]]})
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
        # What was entered stands when the rule that gave it too no longer does.
        self.write("assert", [BEARS, "p1", "S"])
        self.write("replace", parcel, [AT, "north"])
        self.expect("p1", "red", "Mon", True, ["N", "S", "X"])
        self.write("retract", parcel, [BEARS, "S"], [INSURED, "p1"])
        self.expect("p1", "red", "Mon", False, ["N", "X"])
        self.write("replace", parcel, [AT, "south"])
        self.expect("p1", "blue", "Tue", True, ["S", "X"])
        self.write("retract", parcel, [BEARS, "X"])
        self.write("retract", parcel, [BEARS, "S"])
        self.expect("p1", "blue", "Tue", True, ["S"])
        self.assertEqual(self.call("verify"), "T")

    def test_a_fact_type_that_rests_on_itself(self):
        """What follows from a fact alone goes with it, though each of the two follows from the other."""
        def pairs():
            return sorted(tuple(row) for row in self.facts("p1").get("ParcelTravelsWithParcel", []))
        self.write("assert", ["ParcelTravelsWithParcel", "p1", "p2"])
        self.assertEqual(pairs(), [("p1", "p2"), ("p2", "p1")])
        self.assertIn(["ParcelTravelsWithParcel", "p1", "p2"], self.call("facts"))
        self.assertNotIn(["ParcelTravelsWithParcel", "p2", "p1"], self.call("facts"))
        self.write("retract", ["Parcel", "p1"], ["ParcelTravelsWithParcel", "p2"])
        self.assertEqual(pairs(), [])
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

    def test_values_compared(self):
        """One constraint for each operator. Equal numerals are one value, and a row without both values asks nothing."""
        for left, right, holds, breaks in (
                ("Packing Date", "Due Date", ("2026-05-02", "2026-05-03"), ("2026-05-03", "2026-05-03")),
                ("Item Count", "Slot Count", ("9", "9.0"), ("10", "9")),
                ("Outer Width", "Inner Width", ("10", "9.5"), ("9.5", "9.50")),
                ("Price", "Cost", ("7", "7.00"), ("6.99", "7")),
                ("Packed Count", "Scanned Count", ("1.0", "1"), ("1", "2")),
                ("Sender Code", "Receiver Code", ("a", "b"), ("a", "a"))):
            with self.subTest(left=left):
                a, b = (f"CrateHas{n.replace(' ', '')}" for n in (left, right))
                key = left.split()[0]
                self.write("assert", [a, key, breaks[0]])
                refused = self.call("assert", [[b, key, breaks[1]]])
                self.assertEqual(refused[0], "refused", refused)
                # The violation is named by the constraint as the readings say it, and each of its rows holds the
                # constraint in full, the crate and the two values.
                [[name, [[said, *row]]]] = refused[1]
                self.assertIn(name, MODEL.splitlines())
                self.assertIn(f"some {left}", name)
                self.assertTrue(said.startswith(f"For each Crate, if that Crate has some {left} and that Crate has some "
                                                f"{right} then that {left} is "), said)
                self.assertEqual(row, [key, *breaks])
                self.write("replace", ["Crate", key], [a, holds[0]], [b, holds[1]])
        # The first value is checked when it changes, as the second was.
        self.assertEqual(self.call("replace", [["Crate", "Item"], ["CrateHasItemCount", "10"]])[0], "refused")
        self.meets()

    def test_values_compared_along_a_path(self):
        self.write("assert", ["CrateHasPackingDate", "c1", "2026-05-02"], ["CrateHasPackingDate", "c2", "2026-05-02"])
        refused = self.call("assert", [["CrateFollowsCrate", "c2", "c1"]])
        self.assertEqual(refused[0], "refused", refused)
        self.write("replace", ["Crate", "c2"], ["CrateHasPackingDate", "2026-05-03"])
        self.write("assert", ["CrateFollowsCrate", "c2", "c1"])

    def test_values_that_should_compare(self):
        """An obligation lets the write stand, and the write and the crate's own check name it."""
        made = self.call("assert", [["CrateHasGrossWeight", "c1", "3"], ["CrateHasNetWeight", "c1", "4"]])
        self.assertEqual((made[0], made[4][0], len(made[4][1])), ("committed", "warnings", 1), made)
        self.assertIn("It is obligatory that for each Crate, if that Crate has some Gross Weight and that Crate has "
                      "some Net Weight then that Gross Weight", json.dumps(self.call("synthesize", "c1")))

    def test_comparisons_stored(self):
        """A comparison is a constraint of its two roles, and its operator is one of NORMA's six."""
        for first, second, operator in (("PackingDate", "DueDate", "LessThan"),
                                        ("ItemCount", "SlotCount", "LessThanOrEqual"),
                                        ("OuterWidth", "InnerWidth", "GreaterThan"),
                                        ("Price", "Cost", "GreaterThanOrEqual"),
                                        ("PackedCount", "ScannedCount", "Equal"),
                                        ("SenderCode", "ReceiverCode", "NotEqual")):
            with self.subTest(operator=operator):
                name = f"CrateHas{first}.value-comparison.1"
                facts = self.facts(name)
                self.assertEqual(facts["ConstraintIsOfConstraintType"], [[name, "VC"]])
                self.assertEqual(facts["ConstraintComparesByValueComparisonOperator"], [[name, operator]])
                self.assertCountEqual([role for _, role in facts["ConstraintSpan"]],
                                      [f"CrateHas{v}.{i}" for v in (first, second) for i in (1, 2)])

    def calculated(self, crate):
        """What the rules calculate of a crate."""
        names = {f"CrateHas{n}" for n in ("NetFee", "RebateShare", "GrossFee", "FinalDate")}
        return {k[8:]: [row[-1] for row in v] for k, v in self.facts(crate).items() if k in names}

    def test_values_calculated(self):
        self.write("assert", ["CrateHasFee", "c1", "12.5"], ["CrateHasRebate", "c1", "2"])
        self.assertEqual(self.calculated("c1"), {"NetFee": ["10.5"], "RebateShare": ["0.16"], "GrossFee": ["12.495"]})
        # A value a rule reads changes what it calculates, and what is calculated from that.
        self.write("replace", ["Crate", "c1"], ["CrateHasRebate", "3.5"])
        self.assertEqual(self.calculated("c1"), {"NetFee": ["9"], "RebateShare": ["0.28"], "GrossFee": ["10.71"]})
        # Three decimals, as the value type says, and nothing where the function has no value.
        self.write("assert", ["CrateHasFee", "c2", "3"], ["CrateHasRebate", "c2", "2"])
        self.assertEqual(self.calculated("c2")["RebateShare"], ["0.667"])
        self.write("replace", ["Crate", "c2"], ["CrateHasFee", "0"])
        self.assertEqual(self.calculated("c2"), {"NetFee": ["-2"], "GrossFee": ["-2.38"]})
        self.write("retract", ["Crate", "c1"], ["CrateHasRebate", "3.5"])
        self.assertEqual(self.calculated("c1"), {})
        self.write("assert", ["CrateHasFeeDate", "c1", "2026-12-21"])
        self.assertEqual(self.calculated("c1"), {"FinalDate": ["2027-01-20"]})
        # A calculated fact is no one's to enter.
        self.assertNotEqual(self.call("assert", [["CrateHasNetFee", "c1", "1"]])[0], "committed")

    def test_roots_and_powers(self):
        made = lambda crate: [row[-1] for k in ("CrateHasSideLength", "CrateHasVolume") for row in self.facts(crate).get(k, [])]
        self.write("assert", ["CrateHasFloorArea", "c1", "6.25"], ["CrateHasFloorArea", "c2", "2"],
                   ["CrateHasFloorArea", "c3", "-4"], ["CrateHasFloorArea", "c4", "0"])
        self.assertEqual(made("c1"), ["2.5", "15.625"])
        self.assertEqual(made("c2"), ["1.4142135623731", "2.8284271247462"])
        # A number below zero has no root, so the rule says nothing of it.
        self.assertEqual(made("c3"), [])
        self.assertEqual(made("c4"), ["0", "0"])

    def test_values_of_their_data_type(self):
        for fact, said, values, others in (
                ("CrateHasFee", "The data type of Fee is decimal.", ("12", "-1.5e3"), ("dear", "1.", "1,5")),
                ("CrateHasFeeDate", "The data type of Fee Date is date.", ("2028-02-29",), ("2027-02-30", "2027-2-3", "soon")),
                ("CrateHasPickupTime", "The data type of Pickup Time is dateTime.",
                 ("2027-01-31", "2027-01-31T09:30", "2027-01-31T09:30:15.25+05:30"), ("2027-01-31T25:00", "09:30")),
                # A value type that identifies an entity type says what its identifiers can be.
                ("CrateHasVoucher", "The data type of Voucher Number is integer.", ("7", "-12"), ("7a", "7.5")),
                ("CrateHasHazard", "The possible values of Hazard Code are 'A', 'B'.", ("A",), ("C",))):
            with self.subTest(fact=fact):
                for value in others:
                    self.assertEqual(self.refused([fact, "c1", value]), [said], value)
                for i, value in enumerate(values):
                    self.write("assert", [fact, f"c{i}", value])

    def test_values_a_constraint_tests(self):
        """A constraint may ask a function of a value, as a rule may."""
        sealed = lambda code: self.call("assert", [["CrateHasSealCode", "c1", code]])
        for code, said in (("S-7 \u2014 9", "It is impossible that some Crate has some Seal Code and that Seal Code is dashed."),
                           ("X-79", "If some Crate has some Seal Code then that Seal Code starts with Value 'S'.")):
            self.assertEqual(self.refused(["CrateHasSealCode", "c1", code]), [said])
        owed = sealed("S-78")
        self.assertEqual((owed[0], owed[4][0]), ("committed", "warnings"), owed)
        self.assertEqual(owed[4][1][0][0],
                         "It is obligatory that if some Crate has some Seal Code then that Seal Code ends with Value '9'.")
        self.assertEqual(sealed("S-79")[0], "committed")

    def test_values_a_function_tests(self):
        self.write("assert", ["CrateHasFeeCode", "c1", "EX-7"], ["CrateHasFeeCode", "c2", "7-EX-"])
        held = {c: {k for k in self.facts(c) if k.startswith("CrateIs")} for c in ("c1", "c2")}
        self.assertEqual(held, {"c1": {"CrateIsExpress"}, "c2": {"CrateIsPlain"}})

    def test_how_a_text_is_written(self):
        body = "Your crate left today. It is due on Monday.\n\nIf it is late, answer here and we will trace it."
        written = {
            "": body, "dash": body.replace(". It", " \u2014 it"), "markup": "Pack these:\n1. a lid\n2. a label\nThen seal it.",
            "greeting": "Hi Ada,\n\n" + body, "closing": body + "\n\nBest regards,\nThe depot",
            "title": "Your crate left today.\nNext Steps\nWait for it to arrive.", "word": "The synergy of a crate and its lid is good.",
            "closing dash greeting markup": "Dear Ada,\n- a lid\n- a label - both\nThanks"}
        for i, (rules, text) in enumerate(written.items()):
            letter = f"letter-{i}"
            self.write("assert", ["LetterHasLetterBody", letter, text])
            broken = sorted(row[1] for row in self.facts(letter).get("LetterBreaksStyleRule", []))
            self.assertEqual(broken, sorted(rules.split()), text)

    def test_known_to_be_false(self):
        held = lambda letter: {k for k in self.facts(letter) if k in ("LetterIsOverdue", "LetterIsUnsettled",
                                                                     "LetterMayBeAnswered")}
        for letter in ("told", "untold", "done"):
            self.write("assert", ["LetterHasLetterBody", letter, "Your crate left today."])
        self.write("assert", ["LetterIsUnanswered", "told"], ["LetterIsAnswered", "done"])
        self.assertEqual(held("told"), {"LetterIsOverdue", "LetterIsUnsettled"})
        self.assertEqual(held("untold"), {"LetterIsUnsettled", "LetterMayBeAnswered"})
        self.assertEqual(held("done"), {"LetterMayBeAnswered"})
        # No population holds a fact and that it is false.
        self.assertNotEqual(self.call("assert", [["LetterIsAnswered", "told"]])[0], "committed")

    def meets(self):
        """The store breaks no constraint, and of the obligations only the one that no depot has met."""
        self.assertEqual(self.call("validate"), [["warnings", [["It is obligatory that each Depot posts some Notice.",
                                                               ["south"]]]]])

    def held(self, instance):
        """The fact types that hold of a shipment, each with the other values it is with."""
        return {k: sorted(v for row in rows for v in row if v != instance) for k, rows in self.facts(instance).items()
                if k.startswith(("Shipment", "Freight", "Depot"))}

    def test_subtypes_said(self):
        weighs, handles = "ShipmentWeighsKilogramCount", "DepotHandlesShipment"
        self.write("assert", [weighs, "s1", "120"], [weighs, "s2", "80"], [handles, "north", "s1"],
                   [handles, "north", "s2"], ["ShipmentIsRefused", "s2"])
        freight, back = self.held("s1"), self.held("s2")
        self.assertIn("ShipmentIsFreight", freight)
        self.assertNotIn("ShipmentIsReturn", freight)
        self.assertNotIn("ShipmentIsFreight", back)
        # A clause said of the subtype reads the supertype's facts, and the two names are one instance.
        self.assertTrue({"ShipmentIsReturn", "ShipmentOpensReturn", "DepotTakesBackReturn"} <= set(back), back)
        # What is derived of the subtype is a fact of its supertype.
        self.write("assert", ["FreightIsInspected", "s1"])
        self.assertIn("ShipmentIsReleased", self.held("s1"))
        # An instance leaves the subtype when what makes it one no longer holds, and no fact says something of it as one.
        self.assertEqual(self.call("replace", [["Shipment", "s1"], [weighs, "50"]])[1][0][1],
                         [["Freight participates", "s1"]])
        self.write("retract", ["Freight", "s1"], ["FreightIsInspected", "T"])
        self.write("replace", ["Shipment", "s1"], [weighs, "50"])
        self.assertNotIn("ShipmentIsFreight", self.held("s1"))
        # Nobody is entered as an instance of a subtype whose rule says who they are.
        self.assertEqual(self.refused(["ObjectTypeInstanceIsInstanceOfObjectType", "s2", "Freight"]),
                         ["Each Freight is a Shipment that weighs some Kilogram Count that is at least 100."])

    def test_a_fact_that_is_a_thing(self):
        works, starts = ["Employment", "north", "c1"], ["EmploymentStartsOnWeekday", "north.c1", "Mon"]
        # Something is said of a fact only where it is one, and the sentence that says so is told once.
        self.assertEqual(self.refused(starts), ['Employment objectifies "Depot employs Courier".'])
        self.write("assert", starts, works)
        self.assertEqual(self.call("query", "EmploymentInvolvesDepot"), [["north.c1", "north"]])
        self.assertEqual(self.call("query", "EmploymentInvolvesCourier"), [["north.c1", "c1"]])
        # It is not taken back from under what is said of it, unless that goes with it.
        self.assertEqual(self.call("assert", [], [works])[0], "refused")
        self.assertEqual(self.call("assert", [["Employment", "north", "c2"], ["EmploymentStartsOnWeekday", "north.c2", "Tue"]],
                                   [works, starts])[0], "committed")
        self.assertEqual(self.call("query", "EmploymentInvolvesCourier"), [["north.c2", "c2"]])
        # Where one type plays two roles, the links tell them apart.
        self.write("assert", ["Rivalry", "north", "south"], ["RivalryBeganOnWeekday", "north.south", "Mon"])
        self.assertEqual(self.call("query", "RivalryInvolvesFirstDepot"), [["north.south", "north"]])
        self.assertEqual(self.call("query", "RivalryInvolvesSecondDepot"), [["north.south", "south"]])
        self.assertEqual(self.call("verify"), "T")

    def test_what_a_verb_does_not_read_is_refused(self):
        said = self.call("create", ["Parcel", "p1"], ["Parcel", "p2"])
        self.assertEqual(said[0], "refused")
        self.assertIn("assert", said[1][0][0])
        self.assertEqual(self.call("query", "ParcelIsAtDepto"), ["refused", [["no fact type", "ParcelIsAtDepto"]]])
        self.assertEqual(self.call("query", ["minus", "ParcelIsAtDepot", "ParcelIsAtDepto"])[0], "refused")

    def test_whether_two_are_one(self):
        relieves, trains = "CourierRelievesCourier", "CourierTrainsCourier"
        # Antisymmetric: either relieves the other, not both, and whoever relieves itself breaks nothing.
        self.write("assert", [relieves, "c1", "c2"], [relieves, "c3", "c3"])
        self.assertEqual(len(self.refused([relieves, "c2", "c1"])), 1)
        # Two entities are one by how they are written, as their facts are, and not by what a numeral counts.
        self.assertEqual(len(self.refused([trains, "1", "1"])), 1)
        self.write("assert", [trains, "1", "1.0"], [trains, "1", "2"])
        self.write("assert", ["Employment", "north", "7"], ["DepotBarsCourier", "north", "7.0"])
        self.assertEqual(len(self.refused(["DepotBarsCourier", "north", "7"])), 1)
        self.assertEqual(self.call("verify"), "T")

    def refused(self, *rows):
        """The constraints an entry breaks."""
        result = self.call("assert", list(rows))
        self.assertEqual(result[0], "refused", result)
        return [name for name, _ in result[1]]

    def test_choice_between_subtypes(self):
        filed, carries = "ObjectTypeInstanceIsInstanceOfObjectType", "TruckCarriesKilogramCount"
        choice = ("For each Truck, exactly one of the following holds: that Truck is an Own Truck; "
                  "that Truck is a Hired Truck.")
        self.write("assert", [filed, "t1", "Own Truck"], [carries, "t1", "900"])
        self.assertEqual(set(self.refused([filed, "t1", "Hired Truck"])), {choice})
        self.assertEqual(set(self.refused([carries, "t2", "700"])), {choice})
        self.write("assert", [filed, "t2", "Hired Truck"], [carries, "t2", "700"])
        self.assertEqual(self.call("verify"), "T")

    def test_no_cycle(self):
        feeds = "DepotFeedsDepot"
        self.write("assert", [feeds, "a", "b"], [feeds, "b", "c"], [feeds, "b", "d"])
        self.assertEqual(len(self.refused([feeds, "c", "a"])), 1)
        self.assertEqual(len(self.refused([feeds, "d", "d"])), 1)
        self.write("assert", [feeds, "a", "c"], [feeds, "a", "d"])
        # Without the fact that closed the path, the other direction holds.
        self.write("retract", ["Depot", "b"], [feeds, "c"])
        self.write("assert", [feeds, "c", "b"])
        self.assertEqual(len(self.refused([feeds, "b", "c"])), 1)
        self.assertEqual(self.call("verify"), "T")

    def test_two_facts_exclude_each_other(self):
        buys, sells = "DepotBuysShipment", "DepotSellsShipment"
        self.write("assert", [buys, "north", "s1"], [sells, "south", "s1"], [sells, "north", "s2"])
        self.assertEqual(len(self.refused([sells, "north", "s1"])), 1)

    def test_least_and_greatest(self):
        weighs, handles = "ShipmentWeighsKilogramCount", "DepotHandlesShipment"

        def ends():
            facts = self.facts("north")
            return [[row[-1] for row in facts.get(f"DepotHas{end}KilogramCount", [])] for end in ("Least", "Greatest")]

        self.assertEqual(ends(), [[], []])
        self.write("assert", [handles, "north", "s1"], [handles, "north", "s2"], [handles, "north", "s3"],
                   [weighs, "s1", "9"], [weighs, "s2", "10"], [weighs, "s3", "10"])
        # As numbers: nine is less than ten.
        self.assertEqual(ends(), [["9"], ["10"]])
        self.write("retract", ["Shipment", "s1"], [weighs, "9"])
        self.assertEqual(ends(), [["10"], ["10"]])

    def test_a_reading_named_with_its_hyphen(self):
        self.assertIn(["NoticeIsAboutFactType", "Kilograms", "DepotHasGreatestKilogramCount"],
                      [[k, *row] for k, rows in self.call("get", "Kilograms") for row in rows])

    def test_a_subtype_says_a_bound_adjective_bare(self):
        self.assertEqual(self.facts("t0")["TruckHasGrossKilogramCount"], [["t0", "7"]])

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

    def test_some_introduces_another_instance(self):
        self.write("assert", ["ParcelAnswersParcel", "p2", "p1"], ["ParcelAnswersParcel", "p3", "p2"])
        held = {p: [k for k in ("ParcelIsAReply", "ParcelIsAReplyToAReply") if k in self.facts(p)] for p in ("p1", "p2", "p3")}
        self.assertEqual(held, {"p1": [], "p2": ["ParcelIsAReply"], "p3": ["ParcelIsAReply", "ParcelIsAReplyToAReply"]})

    def test_a_conclusion_about_nothing_in_the_condition_is_a_constraint(self):
        rule = "If some Parcel is sealed then that Parcel has some Seal Code."
        self.write("assert", ["DepotIssuesSealCode", "south", "S-1"])
        refused = self.call("assert", [["ParcelIsSealed", "p1"]])
        self.assertEqual((refused[0], [name for name, _ in refused[1]]), ("refused", [rule]))
        self.write("assert", ["ParcelIsSealed", "p1"], ["ParcelHasSealCode", "p1", "X-1"])
        self.assertEqual(self.facts("p1")["ParcelHasSealCode"], [["p1", "X-1"]])
        self.write("assert", ["ParcelIsSealed", "p2"], [AT, "p2", "south"])
        self.assertEqual(self.facts("p2")["ParcelHasSealCode"], [["p2", "S-1"]])

    def test_what_is_derived_is_not_entered(self):
        self.assertEqual(self.call("assert", [["ParcelIsStackable", "p1"], ["ParcelIsBlue", "p1"], [AT, "p1", "north"]]), [
            "refused", [["is derived, and not entered", [["ParcelIsStackable", "p1"]]],
                        ["fits no fact type", [["ParcelIsBlue", "p1"]]]]])

    def test_what_ought_to_hold_warns(self):
        def warned(verb, *rows):
            result = self.call(verb, list(rows))
            self.assertEqual(result[0], "committed", result)
            return [name for tag, broken in result[4:] if tag == "warnings" for name, _ in broken]
        posts = "DepotPostsNotice"
        # The south depot posts no notice already, so a write that adds nothing to that is not warned of it.
        self.assertEqual(warned("assert", [AT, "p1", "south"]), [])
        self.assertEqual(warned("assert", [posts, "north", "Closed"]), ["It is obligatory that each Depot posts at most one Notice."])
        self.assertEqual(len(self.facts("north")[posts]), 2)
        self.assertEqual(warned("retract", ["Depot", "north"], [posts, "Closed"]), [])
        self.assertEqual(warned("assert", [AT, "p2", "east"]), ["It is obligatory that each Depot posts some Notice."])
        self.assertEqual(warned("assert", [posts, "east", "Open"]), [])
        # Its sentence is the text of each, so that one no Predicate decides can be judged.
        text = dict(self.call("query", "ConstraintHasText"))
        self.assertEqual([text.get(k) for k in (f"{posts}.duty.1", f"{posts}.duty.2", "LetterBreaksStyleRule.duty.1")], [
            "It is obligatory that each Depot posts at most one Notice.", "It is obligatory that each Depot posts some Notice.",
            "It is forbidden that some Letter breaks some Style Rule."])
        judged = [k for k, modality in self.call("query", "ConstraintHasModalityOfModalityType") if modality == "Deontic"]
        self.assertEqual([k for k in judged if k not in text], [])
        self.assertIn([f"{posts}.duty.1"], self.call("query", "ConstraintIsSemantic"))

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
        self.meets()
        self.assertEqual(self.call("verify"), "T")

    def test_compile_refuses_readings_that_break_their_constraints(self):
        source, store = self.root / "violating", self.root / "violated"
        shutil.copytree(self.root / "package", source)
        self.addCleanup(shutil.rmtree, source)

        def compiled(*facts):
            shutil.copy(self.root / "package" / "parcels.md", source / "parcels.md")
            with open(source / "parcels.md", "a", encoding="utf-8") as f:
                f.write("".join(fact + "\n" for fact in facts))
            done = subprocess.run([*effects.JAVA, "Compile", source, store], cwd=self.root, env=self.env, timeout=240,
                                  capture_output=True, encoding="utf-8", errors="replace")
            return done.returncode, [json.loads(line) for line in done.stdout.splitlines() if line.startswith("[")]
        code, said = compiled("Parcel 'p1' is at Depot 'north'.", "Parcel 'p1' is at Depot 'south'.")
        self.assertNotEqual(code, 0, said)
        # A row holds one depot. The facts are judged before they are stored, with what the defaults make of them.
        self.assertEqual([name for name, _ in said[-1][1]], [
            "Each Parcel is at at most one Depot.", "Each Parcel goes by at most one Carrier.",
            "Each Parcel leaves on at most one Weekday."], said[-1])
        self.assertFalse((store / "app.lam").exists())
        # Without the second depot the package compiles, and the compile tells what the readings and the facts owe.
        code, said = compiled("Parcel 'p1' is at Depot 'north'.")
        self.assertEqual(code, 0, said)
        self.assertEqual(said[-2][1], [
            ["It is obligatory that when an asserted fact type has exactly two roles that both reference the same "
             "object type, some ring constraint spans those roles",
             [["ParcelTravelsWithParcel"], ["ParcelAnswersParcel"], ["CourierTrainsCourier"]]],
            ["It is obligatory that some rule or some function derives each fact type that is marked derived",
             [["ParcelIsLost"], ["ParcelIsTraceable"], ["ParcelIsFragile"]]],
            ["It is obligatory that each Depot posts some Notice.", ["south"]]])
        served = (store / "app.lam").read_bytes()
        self.assertNotEqual(compiled("Parcel 'p1' is at Depot 'north'.", "Parcel 'p1' is at Depot 'south'.")[0], 0)
        self.assertEqual((store / "app.lam").read_bytes(), served)

    def test_compile_carries_what_was_entered(self):
        entered = [[AT, "p1", "north"], [AT, "p2", "north"], [BY, "p2", "blue"], [BEARS, "p2", "X"]]
        self.write("assert", *entered, [BEARS, "p1", "X"], [AT, "p3", "south"])
        self.write("retract", ["Parcel", "p1"], [BEARS, "X"])
        self.write("retract", ["Parcel", "p3"])
        # What was entered and still stands, and nothing that the readings say or a rule gives.
        self.assertCountEqual(self.call("facts"), entered)
        # The store is left as it is, or built from the start where the last compile left no account of what it said.
        for answer in ("unchanged", len(entered)):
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


class Refused(unittest.TestCase):
    """A comparison that would be neither checked nor used to derive a fact is refused with its reason."""

    def reason(self, *sentences):
        """What the census says of the last sentence."""
        source = EXE.parent.parent / f"defaults-{os.urandom(12).hex()}.md"
        source.write_text("\n".join(sentences), encoding="utf-8")
        self.addCleanup(source.unlink)
        env = {k: v for k, v in os.environ.items() if not k.startswith("CENSUS_")}
        done = subprocess.run([EXE, "--meanings", effects.ROOT / "metamodel", source], env=env, timeout=240,
                              capture_output=True, encoding="utf-8", errors="replace")
        self.assertNotEqual(done.returncode, 0, done.stdout[-600:])
        self.assertIn("REFUSED\t" + sentences[-1].rstrip("."), done.stdout)
        return done.stdout

    def test_entities_compared(self):
        said = self.reason("Crate(.id) is an entity type.", "Truck(.id) is an entity type.", "Crate is on Truck.",
                           "Crate returns on Truck.", "If some Crate is on some Truck1 and that Crate returns on some "
                           "Truck2 then that Truck1 is less than that Truck2.")
        self.assertIn("a count or a uniqueness", said)

    def test_one_of_two_instances(self):
        said = self.reason("Crate(.id) is an entity type.", "Crate follows Crate.", "Crate is late.",
                           "If some Crate follows some Crate then that Crate is late.")
        self.assertIn("number them", said)

    def ended(self, text, emit=False):
        """What the census says when it ends on a package of these readings."""
        source = EXE.parent.parent / f"defaults-{os.urandom(12).hex()}"
        source.mkdir()
        self.addCleanup(shutil.rmtree, source)
        (source / "crates.md").write_text(text, encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if not k.startswith("CENSUS_")}
        env["CENSUS_METAMODEL"] = str(effects.ROOT / "metamodel")
        if emit:
            (source / "package.json").write_text('{"name": "crates", "version": "0.0.1"}', encoding="utf-8")
            env["CENSUS_EMIT"] = str(source / "app.lam")
        done = subprocess.run([EXE, source], env=env, timeout=240, capture_output=True, encoding="utf-8",
                              errors="replace")
        self.assertNotEqual(done.returncode, 0, done.stdout[-600:])
        self.assertFalse((source / "app.lam").exists())
        return done.stderr

    def test_rules_in_a_circle(self):
        rules = ["Crate is light if that Crate is sealed and it is not true that that Crate is heavy",
                 "Crate is weighed if that Crate is light", "Crate is heavy if that Crate is weighed"]
        said = self.ended("Crate(.id) is an entity type.\nCrate is sealed.\nCrate is packed.\nCrate is light. *\n"
                          "Crate is heavy. *\nCrate is weighed. *\nCrate is marked. *\n* " +
                          ".\n* ".join([*rules, "Crate is marked if that Crate is light"]) + ".\n")
        said = said[said.index("These rules lead in a circle to something one of them denies"):]
        self.assertEqual(len(said.strip().splitlines()), 4, said)
        for rule in rules:
            self.assertIn(rule, said)

    def test_known_falsity_of_what_nothing_negates(self):
        rule = "Crate is loose iff it is known to be false that that Crate is sealed"
        said = self.ended(f"Crate(.id) is an entity type.\nCrate is sealed.\nCrate is loose. *\n* {rule}.\n")
        self.assertIn("No fact type negates", said)
        self.assertIn(rule, said)

    def test_absence_of_what_may_be_unknown(self):
        # A permit is declared open-world, so a crate without one may have one. What is derived from its facts is as
        # open, so denying that is refused as well, and the rule that denies a closed fact type is not named.
        said = self.ended(
            "Crate(.id) is an entity type.\nPermit(.id) is an entity type.\n"
            "Object Type 'Permit' is declared open-world.\nCrate has Permit.\n"
            "  Each Crate, Permit combination occurs at most once in the population of Crate has Permit.\n"
            "Crate is sealed.\nCrate is packed.\nCrate is allowed. *\nCrate is stopped. *\nCrate is loose. *\n"
            "* Crate is allowed iff that Crate has some Permit.\n"
            "* Crate is stopped iff that Crate is packed and it is not true that that Crate is allowed.\n"
            "* Crate is loose iff that Crate is packed and it is not true that that Crate is sealed.\n", emit=True)
        self.assertIn("because its object type is declared open-world", said)
        self.assertIn("Crate is stopped iff", said)
        self.assertNotIn("Crate is loose iff", said)
        self.assertNotIn("Crate is allowed iff", said)

    def test_comparison_of_nothing_said(self):
        self.reason("Crate(.id) is an entity type.", "Packing Date is a value type.", "Due Date is a value type.",
                    "Crate has Packing Date.", "Crate has Due Date.",
                    "If some Crate has some Packing Date then that Packing Date is before that Due Date.")


if __name__ == "__main__":
    unittest.main(verbosity=2)
