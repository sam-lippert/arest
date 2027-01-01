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
# What a compile says where the facts of the app's own are all that changed.
ALONE = "every definition but the one that says facts of the app's own is as it was"
# And where the words of fact types changed, or both.
WORDS = "every definition but those that hold the readings' words, and the one that says facts, is as it was"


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


def definitions(store):
    """The definitions of a store's program, in any order: those of the program before stand after those formed anew."""
    return sorted(d.strip() for d in ("\n" + (store / "app.lam").read_text(encoding="utf-8")).split("\nDEF("))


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
        (other / "app.lam.said").write_text(json.dumps({**account, "compiler": "another", "reads": "another"}), encoding="utf-8")
        said, compiled = self.compile(model, other)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("the store is built from the start: the compiler reads its declarations another way", said)
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.assertEqual(re.findall("the store is built from the start.*", said), [])
        self.assertNotIn("rebuild", said, said[-1500:])
        (held, others), (anew, others_anew) = tables(self.store), tables(other)
        self.assertEqual(sorted(held), sorted(anew))
        for name in held:
            with self.subTest(table=name):
                self.assertEqual(held[name], anew[name])
        self.assertEqual(others, others_anew)
        self.told = said
        [change] = re.findall(r"(\d+) facts said, (\d+) withdrawn", said)
        return tuple(map(int, change))

    def test_an_extension_and_back(self):
        gained = defaults.MODEL.replace(SAID, "Carrier 'red' collects on Weekday 'Tue'.") + GAINED
        self.assertNotEqual(gained, defaults.MODEL + GAINED)
        # No declaration that stands is written again: with the ordinals of those that follow it would be thousands.
        said, withdrawn = self.install(gained)
        self.assertLess(said, 400)
        # Each parcel is at a depot now, so nothing asks any more that it plays some role: that constraint goes, with its
        # type, its modality and the span, number and position of each of its fourteen roles. One fact is said no more.
        self.assertEqual(withdrawn, 1 + 3 + 3 * 14)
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

    def test_a_state_machine_gains_a_transition(self):
        tickets = """
Ticket(.Name) is an entity type.
Ticket is independent.
Ticket is stamped.
Ticket is voided.
State Machine Definition 'ticket' is for Object Type 'Ticket'.
Status 'Fresh' is defined in State Machine Definition 'ticket'.
Status 'Fresh' is initial in State Machine Definition 'ticket'.
Status 'Stamped' is defined in State Machine Definition 'ticket'.
Transition 'stamp' is defined in State Machine Definition 'ticket'.
Transition 'stamp' is from Status 'Fresh'.
Transition 'stamp' is to Status 'Stamped'.
Transition 'stamp' is triggered by Fact Type 'Ticket is stamped'.
"""
        voiding = """
Status 'Void' is defined in State Machine Definition 'ticket'.
Transition 'void' is defined in State Machine Definition 'ticket'.
Transition 'void' is from Status 'Fresh'.
Transition 'void' is to Status 'Void'.
Transition 'void' is triggered by Fact Type 'Ticket is voided'.
"""
        status = "ObjectTypeInstanceIsCurrentlyInStatus"
        # A new object type starts nobody, and a Transition that nothing triggered moves nobody.
        self.install(defaults.MODEL + tickets)
        self.write("assert", ["TicketIsStamped", "t1"])
        self.write("create", ["Ticket", "t2"])
        self.stop_host()
        self.install(defaults.MODEL + tickets + voiding)
        self.assertEqual([self.facts(t)[status] for t in ("t1", "t2")], [[["t1", "Stamped"]], [["t2", "Fresh"]]])
        self.write("assert", ["TicketIsVoided", "t2"])
        self.assertEqual(self.facts("t2")[status], [["t2", "Void"]])
        self.stop_host()
        # Something triggered this one, so the store without it is built from the start.
        said, compiled = self.compile(defaults.MODEL + tickets)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("trigger the Transition 'void', which changed", said)

    def test_what_nobody_entered_is_derived(self):
        said = "\nParcel is weighed.\nParcel is sorted.\n"
        self.install(defaults.MODEL + said)
        self.write("assert", ["ParcelIsWeighed", "p1"])
        self.stop_host()
        derived = said.replace("Parcel is sorted.", "Parcel is sorted. **\n* Parcel is sorted iff that Parcel is weighed.")
        self.install(defaults.MODEL + derived)
        self.assertIn("ParcelIsSorted", self.facts("p1"))
        self.assertNotIn("ParcelIsSorted", self.facts("p2"))

    def test_what_was_entered_is_told_from_what_was_derived(self):
        said = """
Parcel carries Notice.
Parcel 'p9' is at Depot 'south'.
Parcel 'p9' is insured.
Parcel 'p8' is at Depot 'south'.
"""
        derived = """
Parcel is noticed. *
* Parcel is noticed iff that Parcel carries some Notice.
"""
        self.install(defaults.MODEL + said + derived)
        self.write("assert", ["ParcelCarriesNotice", "p4", "N"])
        self.assertIn("ParcelIsNoticed", self.facts("p4"))
        self.stop_host()
        # The rules that gave these are gone, with a fact type they read and with a fact they rested on.
        less = defaults.MODEL
        for gone in ("+ Parcel is tracked if that Parcel is watched.\n", "Parcel is watched. *\n",
                     "* Parcel is watched if that Parcel goes by some Carrier and that Carrier is bonded.\n",
                     "Carrier 'blue' is bonded.\n"):
            self.assertIn(gone, less)
            less = less.replace(gone, "")
        self.install(less + said)
        held = {p: self.facts(p) for p in ("p1", "p2", "p8", "p9")}
        self.assertEqual({p: (INSURED in f, "ParcelIsTracked" in f) for p, f in held.items()},
                         {"p1": (True, False), "p2": (False, False), "p8": (False, False), "p9": (True, False)})

    def test_a_fact_that_the_readings_say_too(self):
        # From the compile on that says it, the fact is the readings', and it goes with its sentence.
        entered = [AT, "p1", "north"]
        self.assertIn(entered, self.call("facts"))
        self.stop_host()
        self.install(defaults.MODEL + "\nParcel 'p1' is at Depot 'north'.\n")
        listed = self.call("facts")
        self.assertNotIn(entered, listed)
        self.assertIn([AT, "p2", "south"], listed)
        self.stop_host()
        self.install(defaults.MODEL)
        self.assertNotIn(AT, self.facts("p1"))
        self.assertIn(BEARS, self.facts("p1"))

    def test_a_rule_over_what_it_derives(self):
        ring = """
Depot feeds Depot. +
Depot 'north' feeds Depot 'south'.
Depot 'south' feeds Depot 'west'.
"""
        said, compiled = self.compile(defaults.MODEL + ring + "+ Depot1 feeds Depot3 if that Depot1 feeds some Depot2 "
                                      "and that Depot2 feeds that Depot3.\n")
        self.assertTrue(compiled, said[-1500:])
        self.assertIn(["north", "west"], self.facts("north")["DepotFeedsDepot"])
        self.stop_host()
        # What the readings said of it is theirs again, and what the rule gave goes with the rule.
        self.install(defaults.MODEL + ring)
        self.assertEqual(self.facts("north")["DepotFeedsDepot"], [["north", "south"]])
        self.assertEqual(self.facts("west")["DepotFeedsDepot"], [["south", "west"]])

    def test_a_rule_that_goes_over_what_was_entered(self):
        ring = "\nDepot feeds Depot. +\nDepot 'north' feeds Depot 'south'.\n"
        rule = "+ Depot1 feeds Depot3 if that Depot1 feeds some Depot2 and that Depot2 feeds that Depot3.\n"
        self.install(defaults.MODEL + ring + rule)
        self.write("assert", ["DepotFeedsDepot", "south", "west"])
        self.assertIn(["north", "west"], self.facts("north")["DepotFeedsDepot"])
        self.stop_host()
        said, compiled = self.compile(defaults.MODEL + ring)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("what was entered of DepotFeedsDepot", said)
        self.assertEqual(self.facts("north")["DepotFeedsDepot"], [["north", "south"]])
        self.assertEqual(self.facts("west")["DepotFeedsDepot"], [["south", "west"]])

    def test_a_fact_of_the_env(self):
        env = self.root / "package" / ".env"
        self.addCleanup(lambda: env.unlink(missing_ok=True))
        env.write_text("Depot 'north' posts Notice 'One'.\nDepot 'north' posts Notice 'Other'.\n", encoding="utf-8")
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn(["north", "Other"], self.facts("north")["DepotPostsNotice"])
        self.stop_host()
        env.write_text("Depot 'north' posts Notice 'One'.\n", encoding="utf-8")
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("the store is built from the start: the .env changed", said)
        self.assertNotIn(["north", "Other"], self.facts("north")["DepotPostsNotice"])
        self.assertIn(["north", "One"], self.facts("north")["DepotPostsNotice"])

    def test_a_sealed_value_is_not_shown(self):
        env = self.root / "package" / ".env"
        self.addCleanup(lambda: env.unlink(missing_ok=True))
        env.write_text("Depot 'north' opens with Pass Phrase 'open sesame'.\n", encoding="utf-8")
        model = defaults.MODEL + """
Pass Phrase is a value type.
Depot opens with Pass Phrase.
  Each Depot opens with at most one Pass Phrase.
Object Type 'Pass Phrase' is stored through Function 'crypt:encrypt'.
"""
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])

        def held():
            store = sqlite3.connect((self.store / "store.db").as_uri() + "?mode=ro", uri=True)
            try:
                return dict(store.execute('SELECT "Depot", "DepotOpensWithPassPhrase" FROM "Depot" '
                                          'WHERE "DepotOpensWithPassPhrase" IS NOT NULL'))
            finally:
                store.close()
        north = held()["north"]
        self.assertNotIn("sesame", north)
        # a rule that gives another depot the same value has the store built from the start, and what says why shows no value
        said, compiled = self.compile(model + "+ Depot 'west' opens with Pass Phrase if Depot 'north' opens with that Pass Phrase.\n")
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("rebuild", said)
        self.assertIn("⟦sealed⟧", said)
        self.assertNotIn(north, said)
        self.assertEqual(held(), {"north": north, "west": north})
        # and so where its fact type is said no more
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn(north, said)

    def test_the_actor_is_the_writer(self):
        signs = "ClerkSignsOffParcel"
        said, compiled = self.compile(defaults.MODEL + """
Clerk(.Name) is an entity type.
Clerk signs off Parcel.
Constraint 'sign-off-by-clerk' is of Constraint Type 'AW'.
Constraint 'sign-off-by-clerk' spans Role 'ClerkSignsOffParcel.1'.
Constraint 'sign-off-by-clerk' has modality of Modality Type 'Alethic'.
""")
        self.assertTrue(compiled, said[-1500:])
        self.env = {**self.env, "AREST_LOGIN": "ann"}
        self.write("assert", [signs, "ann", "p1"], [AT, "p4", "south"])
        self.write("create", ["Clerk", "ann"], [signs, "p2"])
        # No verb enters or withdraws what another says, and nothing that is asked for with it is written.
        row = [["Clerk", "bob"], [signs, "p1"]]
        for verb, rows in (("assert", [[AT, "p5", "south"], [signs, "bob", "p1"]]), ("create", row), ("replace", row),
                           ("retract", row)):
            with self.subTest(verb=verb):
                self.assertEqual(self.call(verb, rows),
                                 ["refused", [["the actor is not the writer", [[signs, "bob", "p1"]]]]])
        self.assertNotIn(AT, self.facts("p5"))
        self.assertEqual(sorted(self.facts("ann")[signs]), [["ann", "p1"], ["ann", "p2"]])
        self.stop_host()
        # Who compiles carries over what everyone entered.
        account = json.loads((self.store / "app.lam.said").read_text(encoding="utf-8"))
        (self.store / "app.lam.said").write_text(json.dumps({**account, "compiler": "another", "reads": "another"}), encoding="utf-8")
        self.env["AREST_LOGIN"] = "bob"
        said, compiled = self.compile((self.root / "package" / "parcels.md").read_text(encoding="utf-8"))
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("the store is built from the start", said)
        self.assertEqual(sorted(self.facts("ann")[signs]), [["ann", "p1"], ["ann", "p2"]])
        self.write("retract", ["Clerk", "ann"], [signs, "p1"], answer="refused")

    def test_what_is_owed(self):
        # What an instance has passed, the calls made for it and those asked for again are carried as they were entered:
        # a store built anew owes the calls the old one owed, and makes none twice.
        owed, passed, performed = ("PredicateIsOwedForObjectTypeInstance", "ObjectTypeInstanceHasPassedTransition",
                                   "PredicateIsPerformedForObjectTypeInstance")
        model = defaults.MODEL + """
Parcel is sent off.
Parcel is checked.
State Machine Definition 'parcel' is for Object Type 'Parcel'.
Status 'waiting' is initial in State Machine Definition 'parcel'.
Status 'gone' is terminal in State Machine Definition 'parcel'.
Transition 'send off' is defined in State Machine Definition 'parcel'.
Transition 'send off' is from Status 'waiting'.
Transition 'send off' is to Status 'gone'.
Transition 'send off' is triggered by Event Type 'Parcel is sent off'.
Predicate 'tell depot' is performed during Transition 'send off'.
Fact Type 'Parcel is checked' is activated by Predicate 'weigh parcel'.
API 'ParcelIsChecked.weigh parcel' accepts Object Type 'Parcel' as parameter.
"""
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.write("assert", ["ParcelIsSentOff", "p1"], ["ParcelIsSentOff", "p2"])
        self.write("assert", *(["ParcelIsChecked", p] for p in ("p1", "p2", "p3")))
        self.write("assert", [performed, "tell depot", "p2"], [performed, "weigh parcel", "p2"],
                   [performed, "weigh parcel", "p3"])
        self.write("retract", ["Parcel", "p3"], ["ParcelIsChecked", "T"])
        self.write("assert", ["ParcelIsChecked", "p3"])
        held = lambda: {k: sorted(self.call("query", k)) for k in (owed, passed, performed)}
        before = held()
        self.assertEqual(before, {
            owed: [["tell depot", "p1"], ["weigh parcel", "p1"], ["weigh parcel", "p3"]],
            passed: [["p1", "send off"], ["p2", "send off"]],
            performed: [["tell depot", "p2"], ["weigh parcel", "p2"], ["weigh parcel", "p3"]]})
        self.stop_host()
        self.install(model + "\nParcel is bulky.\n")
        self.assertEqual(held(), before)
        self.stop_host()
        self.store = self.root / (self._testMethodName + "-anew")
        self.assertEqual(held(), before)

    def test_a_fact_type_that_holds_a_fact(self):
        said, compiled = self.compile(defaults.MODEL + "\nDepot is near Depot.\nDepot 'north' is near Depot 'south'.\n")
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("rebuild", said, said[-1500:])
        self.assertIn("DepotIsNearDepot", self.facts("north"))
        self.stop_host()
        # The facts are the readings' own, so they go with it, and with them who is there by no other fact.
        self.install(defaults.MODEL)
        self.assertNotIn("DepotIsNearDepot", self.facts("north"))
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])
        self.stop_host()
        # So they do where each depot has to have one, and where a rule read it, or the fact type has another name now.
        ranked = """
Rank is a value type.
Depot has Rank.
  Each Depot has exactly one Rank.
Depot 'north' has Rank '1'.
Depot 'south' has Rank '2'.
Depot 'west' has Rank '2'.
Depot 'far' has Rank '3'.
Parcel ranks as Rank. *
* Parcel ranks as Rank if that Parcel is at some Depot and that Depot has that Rank.
"""
        named = set(re.findall("Depot '([^']+)'", defaults.MODEL)) - {"north", "south", "west"}
        ranked += "".join(f"Depot '{d}' has Rank '4'.\n" for d in sorted(named))
        self.install(defaults.MODEL + ranked)
        self.assertEqual(self.facts("p2")["ParcelRanksAsRank"], [["p2", "2"]])
        self.stop_host()
        # A new instance that has to have what only a rule gives, and the fact type is derived from now on.
        tiers = """
Tier(.Name) is an entity type.
Tier has Rank.
  Each Tier has exactly one Rank.
Tier covers Depot.
Tier 'low' covers Depot 'north'.
"""
        derived = tiers.replace("Tier has Rank.", "Tier has Rank. *") + """
* Tier 'low' has Rank if Depot 'north' has that Rank.
* Tier 'high' has Rank if Depot 'far' has that Rank.
Tier 'high' covers Depot 'far'.
"""
        self.install(defaults.MODEL + ranked + tiers + "Tier 'low' has Rank '1'.\n")
        self.assertEqual(self.facts("low")["TierHasRank"], [["low", "1"]])
        self.stop_host()
        self.install(defaults.MODEL + ranked + derived)
        self.assertEqual(self.facts("high")["TierHasRank"], [["high", "3"]])
        self.stop_host()
        self.install(defaults.MODEL + ranked.replace("Depot has Rank", "Depot is of Rank").replace("has exactly one Rank", "is of exactly one Rank")
                     .replace("' has Rank '", "' is of Rank '").replace("that Depot has that Rank", "that Depot is of that Rank"))
        self.assertEqual(self.facts("p2")["ParcelRanksAsRank"], [["p2", "2"]])
        self.stop_host()
        self.install(defaults.MODEL)
        # One that the readings said and a rule concludes from now on.
        self.install(defaults.MODEL + "\nParcel is bulky.\nParcel 'p3' is bulky.\n")
        self.assertIn("ParcelIsBulky", self.facts("p3"))
        self.stop_host()
        self.install(defaults.MODEL + "\nParcel is bulky. *\n* Parcel is bulky if that Parcel is insured.\n")
        self.assertIn("ParcelIsBulky", self.facts("p2"))
        self.assertNotIn("ParcelIsInsured", self.facts("p3"))
        self.assertNotIn("ParcelIsBulky", self.facts("p3"))

    def test_a_migration(self):
        """What was entered of a fact type that follows from others now becomes facts of those."""
        handed, dropped = "ParcelWasHandedToCarrier", "ParcelWasDroppedAtDepotByCarrier"
        received, left = "CarrierReceivedParcel", "ParcelWasLeftAtDepot"
        before = defaults.MODEL + """
Parcel was handed to Carrier.
Parcel was dropped at Depot by Carrier.
  In each population of Parcel was dropped at Depot by Carrier, each Parcel, Depot, Carrier combination occurs at most once.
"""
        new = "\nCarrier received Parcel.\nParcel was left at Depot.\n"
        now = defaults.MODEL + new + """
Parcel was handed to Carrier. *
* Parcel was handed to Carrier iff that Carrier received that Parcel.
Parcel was dropped at Depot by Carrier. *
* Parcel was dropped at Depot by Carrier iff that Parcel was left at that Depot and that Carrier received that Parcel.
"""
        moves = """
Migration 'handed' has Fact Type 'Parcel was handed to Carrier' as source.
Migration 'handed' produces Fact Type 'Carrier received Parcel' as target.
Migration 'handed' has Timestamp '2027-01-01T00:00:00Z'.
Migration 'dropped' has Fact Type 'Parcel was dropped at Depot by Carrier' as source.
Migration 'dropped' produces Fact Type 'Carrier received Parcel' as target.
Migration 'dropped' produces Fact Type 'Parcel was left at Depot' as target.
Migration 'dropped' has Timestamp '2027-01-01T00:00:01Z'.
"""
        self.install(before)
        self.write("assert", [handed, "p1", "red"], [dropped, "p2", "north", "green"])
        self.stop_host()
        # A compile that says nothing of them replaces nothing.
        said, compiled = self.compile(now)
        self.assertFalse(compiled, said[-1500:])
        self.assertIn(handed, said)
        said, compiled = self.compile(now + moves)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn(f"migration: what was entered of {handed} becomes facts of {received}", said)
        # What was entered still holds: it follows from what it became.
        self.assertEqual(self.facts("p1")[received], [["red", "p1"]])
        self.assertEqual(self.facts("p1")[handed], [["p1", "red"]])
        self.assertEqual(self.facts("p2")[left], [["p2", "north"]])
        self.assertEqual(self.facts("p2")[dropped], [["p2", "north", "green"]])
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])
        self.assertNotIn(handed, str(self.call("facts")))
        self.stop_host()
        # Nothing was entered of them any more, so the old fact types can go.
        self.install(defaults.MODEL + new)
        self.assertEqual(self.facts("p2")[left], [["p2", "north"]])
        self.assertEqual(self.facts("p1")[received], [["red", "p1"]])
        self.assertNotIn(handed, self.facts("p1"))

    def test_an_object_type_that_goes(self):
        docks = """
Dock(.Name) is an entity type.
Dock is of Depot.
  Each Dock is of exactly one Depot.
Dock 'N1' is of Depot 'north'.
Dock 'S1' is of Depot 'south'.
Lamp(.Name) is an entity type.
Lamp is independent.
Lamp hangs in Depot.
Lamp 'green'.
Lamp 'amber'.
Cold Dock is an entity type.
Cold Dock is a subtype of Dock.
Cold Dock 'S1'.
Express Depot is an entity type.
Express Depot is a subtype of Depot.
Express Depot 'north'.
Depot has Dock Count. *
* Depot has Dock Count if Dock Count is the count of Dock where that Dock is of that Depot.
Dock Count is a value type.
  The data type of Dock Count is Numeric: Unsigned Integer.
"""
        self.install(defaults.MODEL + docks)
        self.assertEqual(self.facts("south")["DepotHasDockCount"], [["south", "1"]])
        self.stop_host()
        self.install(defaults.MODEL)
        self.assertEqual(self.facts("N1"), {})
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])
        self.assertNotIn("DepotHasDockCount", self.facts("south"))
        self.stop_host()
        # An instance that somebody entered does not go with it: the compile names it and replaces nothing.
        self.install(defaults.MODEL + docks)
        self.write("assert", ["ObjectTypeInstanceIsInstanceOfObjectType", "blue", "Lamp"])
        self.stop_host()
        before = {n: (self.store / n).read_bytes() for n in ("app.lam", "app.lam.said", "store.db")}
        said, compiled = self.compile(defaults.MODEL)
        self.assertFalse(compiled, said[-1500:])
        self.assertIn("blue", said)
        self.assertEqual({n: (self.store / n).read_bytes() for n in before}, before)

    def test_a_fact_type_that_holds_an_entered_fact(self):
        # What somebody entered does not go with its fact type: the compile names the fact and replaces nothing.
        said, compiled = self.compile(defaults.MODEL + "\nParcel is bulky.\n")
        self.assertTrue(compiled, said[-1500:])
        self.write("assert", ["ParcelIsBulky", "p1"])
        self.stop_host()
        before = {n: (self.store / n).read_bytes() for n in ("app.lam", "app.lam.said", "store.db")}
        said, compiled = self.compile(defaults.MODEL)
        self.assertFalse(compiled, said[-1500:])
        self.assertIn("ParcelIsBulky", said)
        self.assertEqual({n: (self.store / n).read_bytes() for n in before}, before)
        self.write("retract", ["Parcel", "p1"], ["ParcelIsBulky", "T"])
        self.stop_host()
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("ParcelIsBulky", self.facts("p1"))
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])

    def test_another_table(self):
        model = defaults.MODEL.replace("  Each Parcel is at at most one Depot.\n", "")
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("the store is built from the start: where ParcelIsAtDepot is stored", said)
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])

    def test_a_subtype_link(self):
        # A link changes what follows from the memberships the store keeps, and none of the rows. What reads one in the
        # type above it is derived anew, and asked again.
        link, instance = "\nCourier is a subtype of Carrier.\n", "ObjectTypeInstanceIsInstanceOfObjectType"
        model = defaults.MODEL + """
Courier(.id) is an entity type.
Courier rides for Depot.
Courier is hired.
Depot is staffed. *
* Depot is staffed if some Courier rides for that Depot and that Courier is hired.
"""
        self.compile(model)
        self.write("assert", ["CourierRidesForDepot", "c1", "north"], ["CourierIsHired", "c1"])
        self.assertEqual(self.facts("c1")[instance], [["c1", "Courier"]])
        self.stop_host()
        self.install(model + link)
        self.assertEqual(self.facts("c1")[instance], [["c1", "Carrier"], ["c1", "Courier"]])
        self.assertEqual(self.call("verify"), "T")
        self.write("assert", ["CourierRidesForDepot", "c2", "south"])
        self.stop_host()
        self.install(model)
        self.assertEqual([self.facts(c)[instance] for c in ("c1", "c2")], [[["c1", "Courier"]], [["c2", "Courier"]]])
        self.assertEqual(self.call("verify"), "T")

    def test_a_subtype_link_below_an_independent_type(self):
        # The reference of each instance of the independent type is a row of its own, so the store is built anew.
        model = defaults.MODEL + """
Carrier is independent.
Courier(.id) is an entity type.
Courier rides for Depot.
"""
        self.compile(model)
        self.write("assert", ["CourierRidesForDepot", "c1", "north"])
        self.stop_host()
        said, compiled = self.compile(model + "\nCourier is a subtype of Carrier.\n")
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("built from the start: a supertype of an instance of Carrier, which is independent", said)
        self.assertIn(["c1", "Carrier"], self.facts("c1")["ObjectTypeInstanceIsInstanceOfObjectType"])

    def test_a_compile_cut_short(self):
        # The store is replaced and the rest is not: the next compile replaces the rest before it does anything else.
        self.stop_host()
        model = defaults.MODEL + "\nParcel is fragile.\n"
        self.install(model)
        names = [f"app.lam{x}" for x in ("", ".places", ".ddl", ".said", ".install")]
        held, anew = tables(self.store), {n: (self.store / n).read_bytes() for n in names if (self.store / n).exists()}
        for name in names:
            build, served = self.store / name.replace("app.lam", "app.lam.build"), self.store / name
            served.replace(build)
            before = self.store / name.replace("app.lam", "app.lam.prev")
            if before.exists():
                shutil.copy(before, served)
        (self.store / "store.db.owed").write_text("\n".join(["store.db.build", *(n.replace("app.lam", "app.lam.build") for n in anew)]))
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("the store is built from the start", said)
        self.assertEqual({n: (self.store / n).read_bytes() for n in anew if n != "app.lam.install"},
                         {n: b for n, b in anew.items() if n != "app.lam.install"})
        self.assertEqual(tables(self.store), held)
        self.assertEqual([p.name for p in self.store.iterdir() if p.suffix in (".owed", ".build")], [])

    def test_a_compile_of_what_was_compiled(self):
        # Where nothing that is read changed there is nothing to do: what is served is not written again, and what was
        # entered stands. Another account of what was read, or another program than the one it tells of, is no such case.
        self.stop_host()
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        files = {f.name: (f.stat().st_mtime_ns, f.read_bytes()) for f in self.store.iterdir()}
        defined = definitions(self.store)
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("nothing that is read changed since the compile before, so its store is served as it is", said)
        self.assertEqual({f.name: (f.stat().st_mtime_ns, f.read_bytes()) for f in self.store.iterdir()}, files)
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])
        self.stop_host()
        with (self.store / "app.lam").open("a", encoding="utf-8") as program:
            program.write("\n")
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("nothing that is read changed", said)
        self.assertEqual(definitions(self.store), defined)
        self.assertEqual(self.facts("p3")[BY], [["p3", "red"]])

    def test_a_definition_as_the_compile_before_wrote_it(self):
        # What a fact type's change is formed from has a number. Where the program before has that number, the text is
        # taken from there, and what the compile before worked out on the way is begun with. The program holds the same
        # definitions as one that is formed from the start.
        self.stop_host()
        taken = r"of them (\d+) as the compile before wrote them"
        for step, model in enumerate((defaults.MODEL + GAINED, defaults.MODEL)):
            with self.subTest(step=step):
                anew = self.root / f"{self._testMethodName}-{step}"
                shutil.copytree(self.store, anew)
                (anew / "app.lam.kept").unlink()
                (anew / "app.lam.state").unlink()
                said, compiled = self.compile(model, anew)
                self.assertTrue(compiled, said[-1500:])
                self.assertEqual(re.findall(taken, said), [])
                said, compiled = self.compile(model)
                self.assertTrue(compiled, said[-1500:])
                [count] = re.findall(taken, said)
                self.assertGreater(int(count), 1000)
                self.assertEqual(definitions(self.store), definitions(anew))
                self.assertEqual(tables(self.store), tables(anew))
        # Nothing is taken from a program that another compiler wrote, or one that is not what was written.
        kept = self.store / "app.lam.kept"
        kept.write_bytes(b"another " + kept.read_bytes())
        said, compiled = self.compile(defaults.MODEL + GAINED)
        self.assertTrue(compiled, said[-1500:])
        self.assertEqual(re.findall(taken, said), [])

    def test_a_compile_by_the_same_program_elsewhere(self):
        # What a compile hands on holds functions, which are found again in the program that wrote it, by its path. The
        # same program in another place does without them, and compiles the same.
        self.stop_host()
        anew = self.root / (self._testMethodName + "-anew")
        shutil.copytree(self.store, anew)
        place = defaults.EXE.with_name("census-" + os.urandom(6).hex() + defaults.EXE.suffix)
        shutil.copy(defaults.EXE, place)
        self.addCleanup(place.unlink)
        said, compiled = self.compile(defaults.MODEL + GAINED)
        self.assertTrue(compiled, said[-1500:])
        self.env = {**self.env, "AREST_CENSUS": str(place)}
        said, compiled = self.compile(defaults.MODEL + GAINED, anew)
        self.assertTrue(compiled, said[-1500:])
        self.assertEqual(definitions(self.store), definitions(anew))
        self.assertEqual(tables(self.store), tables(anew))

    def test_a_design_the_store_holds_as_applied(self):
        # A Schema Design is facts of the store, walked through the design procedure by its transitions. Once it is
        # applied, the compile reads the sentences its note says with the package's: its fact type is mapped, its
        # constraint judges and the fact it says is held. A design short of applied adds nothing.
        note = "\n".join(["Parcel is rerouted to Depot.", "Each Parcel is rerouted to at most one Depot.",
                          "Parcel 'p1' is rerouted to Depot 'south'."])
        for design, text in (("d1", note), ("d2", "Parcel is misplaced.")):
            self.write("assert", ["SchemaDesignHasDesignNote", design, text],
                       ["SchemaDesignTargetsDomain", design, "parcels"],
                       ["SchemaDesignProposesFunction", design, design + " as noted"],
                       ["SchemaDesignNotesElementaryFacts", design])
        status = lambda design: self.call("query", ["sel", "ObjectTypeInstanceIsCurrentlyInStatus", 1, design])
        self.assertEqual(status("d2"), [["d2", "step2-populate"]])
        for step in ("advance-to-step3", "advance-to-step4", "advance-to-step5", "advance-to-step6"):
            self.call("submit", "SchemaDesign", "d1", step, [])
        self.write("assert", ["SchemaDesignIsEvaluated", "d1"])
        for step in ("prove-design", "complete-design", "apply-design"):
            self.call("submit", "SchemaDesign", "d1", step, [])
        self.assertEqual(status("d1"), [["d1", "applied"]])
        self.stop_host()
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertEqual((self.store / "designs.md").read_text(encoding="utf-8"), note + "\n\n")
        self.assertRegex(said, r"designs: 1 applied in the store, read with the package from .*designs\.md: d1\n")
        columns = tables(self.store)[0]["Parcel"][0]
        self.assertIn("ParcelIsReroutedToDepot", columns)
        self.assertNotIn("ParcelIsMisplaced", columns)
        self.assertEqual(self.facts("p1")["ParcelIsReroutedToDepot"], [["p1", "south"]])
        self.write("assert", ["ParcelIsReroutedToDepot", "p2", "north"])
        refused = self.call("assert", [["ParcelIsReroutedToDepot", "p2", "south"]])
        self.assertEqual(refused[0], "refused", refused)
        self.assertEqual(refused[1][0][0], "Each Parcel is rerouted to at most one Depot.")
        self.assertEqual(status("d1"), [["d1", "applied"]])
        # What the store holds as applied is what was read, so a compile over it has nothing to do.
        self.stop_host()
        files = {f.name: (f.stat().st_mtime_ns, f.read_bytes()) for f in self.store.iterdir()}
        said, compiled = self.compile(defaults.MODEL)
        self.assertTrue(compiled, said[-1500:])
        self.assertIn("nothing that is read changed since the compile before, so its store is served as it is", said)
        self.assertEqual({f.name: (f.stat().st_mtime_ns, f.read_bytes()) for f in self.store.iterdir()}, files)

    @unittest.skipUnless(os.name == "nt", "a file held open is replaced elsewhere")
    def test_a_store_held_open(self):
        self.stop_host()
        before = {f.name: f.read_bytes() for f in self.store.iterdir() if ".prev" not in f.name}
        db = sqlite3.connect(self.store / "store.db")
        self.addCleanup(db.close)
        db.execute("SELECT count(*) FROM sqlite_master").fetchall()
        said, compiled = self.compile(defaults.MODEL + "\nParcel is fragile.\n")
        self.assertFalse(compiled)
        self.assertIn("is held open by another process, so nothing is replaced", said)
        self.assertEqual({n: (self.store / n).read_bytes() for n in before}, before)

    def test_a_constraint_the_facts_break(self):
        before = {f.name: f.read_bytes() for f in self.store.iterdir()}
        said, compiled = self.compile(defaults.MODEL + "\nEach Depot marks some Parcel Label.\n")
        self.assertFalse(compiled, said[-1500:])
        self.assertIn("west", said)
        for name in ("app.lam", "app.lam.said", "store.db"):
            self.assertEqual((self.store / name).read_bytes(), before[name])

    def test_a_change_of_facts_alone(self):
        rule = """
Constraint 'depot-word' has Text 'It is forbidden that a Depot promises a Weekday'.
Constraint 'depot-word' is of Constraint Type 'DF_owa'.
Constraint 'depot-word' has modality of Modality Type 'Deontic'.
Constraint 'depot-word' spans Role 'ParcelIsAtDepot.1'.
"""
        model = defaults.MODEL + rule
        # A rule for a judge is such facts, and so are its text, a value said, a fact more and one of a fact type that a
        # rule fills too.
        self.assertEqual(self.install(model), (4, 0))
        self.assertIn(ALONE, self.told)
        changed = model.replace("promises a Weekday", "promises any Weekday").replace(SAID, SAID.replace("Mon", "Tue"))
        self.assertEqual(self.install(changed), (2, 2))
        self.assertIn(ALONE, self.told)
        more = changed + "\nDepot 'south' posts Notice 'closed on Monday'.\nParcel 'p8' is insured.\n"
        said, withdrawn = self.install(more)
        self.assertGreaterEqual(said, 2)
        self.assertEqual((withdrawn, ALONE in self.told), (0, True))
        self.assertIn(INSURED, self.facts("p8"))
        self.assertEqual(self.facts("p1")[BY], [["p1", "red"]])
        self.stop_host()
        # A value that its type does not have, and a second value where there is one at most.
        kept = {f.name: f.read_bytes() for f in self.store.iterdir()}
        for wrong in ("Carrier 'blue' collects on Weekday 'Sun'.", "Depot 'north' ships with Carrier 'blue'."):
            with self.subTest(wrong=wrong):
                said, compiled = self.compile(more + wrong + "\n")
                self.assertFalse(compiled, said[-1500:])
                for name in ("app.lam", "app.lam.said", "store.db"):
                    self.assertEqual((self.store / name).read_bytes(), kept[name])
        # What a definition is made from is not one of them, be it a sentence of the schema or a fact.
        for other in ("Parcel is bulky.", "Domain 'parcels' has Access 'public'."):
            with self.subTest(other=other):
                self.install(more + other + "\n")
                self.assertNotIn(ALONE, self.told)
        # An account on one line, of a compiler that does not tell the facts apart, is one still.
        self.install(more)
        path = self.store / "app.lam.said"
        account = json.loads(path.read_text(encoding="utf-8"))
        apart = account.pop("loose")
        alternate = [f for f in apart if any(".alt." in x for x in f)]
        account["schema"] += alternate
        account["said"] += [f for f in apart if f not in alternate]
        for name in ("saying", "others", "entered", "made", "app:loose", "facts"):
            del account[name]
        path.write_text(json.dumps(account), encoding="utf-8")
        said, compiled = self.compile(changed)
        self.assertTrue(compiled, said[-1500:])
        self.assertNotIn("the store is built from the start", said)
        self.assertNotIn(ALONE, said)
        self.assertNotIn(INSURED, self.facts("p8"))

    def test_a_change_of_words_alone(self):
        at, marks = "Parcel is at Depot.\n", "Depot marks Parcel Label.\n"
        def reads(*more, model=defaults.MODEL, sentence=at):
            self.assertIn("\n" + sentence, model)
            return model.replace("\n" + sentence, "\n" + " / ".join([sentence[:-2], *more]) + ".\n")
        def told(*expected):
            self.assertIn(WORDS, self.told)
            self.assertIn("0 statements change the tables", self.told)
            self.assertEqual(definitions(self.store), definitions(self.root / (self._testMethodName + "-anew")))
            self.assertEqual(sorted(" ".join(t) for _, t in self.call("say", AT, ["p1", "north"])),
                             sorted(["Parcel p1 is at Depot north", *expected]))
            self.stop_host()
        # An alternate reading comes, another one stands in its place, and a second fact type has one, beside a fact.
        self.install(reads("Depot holds Parcel"))
        told("Depot north holds Parcel p1")
        self.install(reads("Depot stores Parcel", "Depot keeps Parcel"))
        told("Depot north stores Parcel p1", "Depot north keeps Parcel p1")
        both = reads("Parcel Label is on Depot", model=reads("Depot keeps Parcel"), sentence=marks)
        self.install(both + "Depot 'south' posts Notice 'it keeps Parcel and is on Depot'.\n")
        told("Depot north keeps Parcel p1")
        # What changes more than the words is read with everything else: an adjective names a column, a rule can be said
        # in the new words, and one of two fact types cannot be told by words that the other has.
        for other in (reads("Depot has held- Parcel"),
                      reads("Depot keeps Parcel") + "Depot is full. *\n* Depot is full iff that Depot keeps some Parcel.\n"):
            with self.subTest(other=other[-80:]):
                self.install(other)
                self.assertNotIn(WORDS, self.told)
                self.assertNotIn(ALONE, self.told)
        said, compiled = self.compile(reads("Depot marks Parcel Label"))
        self.assertNotIn(WORDS, said)
        self.install(defaults.MODEL)
        self.install(reads("Depot holds Parcel"))
        # And they go again.
        self.install(defaults.MODEL)
        told()

    def test_a_rule_that_goes_with_what_was_entered_about_it(self):
        def rule(name):
            return f"""
Constraint '{name}' has Text 'It is forbidden that a Depot promises a Weekday'.
Constraint '{name}' is of Constraint Type 'DF_owa'.
Constraint '{name}' has modality of Modality Type 'Deontic'.
Constraint '{name}' spans Role 'ParcelIsAtDepot.1'.
"""
        model = defaults.MODEL + "\nParcel keeps Constraint.\nParcel is praised. *\n* Parcel is praised iff that Parcel keeps some Constraint.\n"
        self.install(model + rule("one-word") + rule("two-words"))
        self.write("assert", ["ParcelKeepsConstraint", "p1", "one-word"], ["ParcelKeepsConstraint", "p1", "two-words"],
                   ["ParcelKeepsConstraint", "p2", "one-word"],
                   *(["ParcelKeepsConstraint", "p3", rule_] for rule_ in ("DepotPostsNotice.duty.1", "DepotPostsNotice.duty.2",
                                                                          "LetterBreaksStyleRule.duty.1")))
        self.stop_host()
        # The verdicts on a rule go with it, whether the rule alone is withdrawn or the store is built anew (install).
        self.install(model + rule("two-words"))
        self.assertIn(ALONE, self.told)
        self.assertIn("obligations no longer declared, with what was entered about them: one-word\n", self.told)
        self.assertEqual(self.facts("p1")["ParcelKeepsConstraint"], [["p1", "two-words"]])
        self.assertNotIn("ParcelIsPraised", self.facts("p2"))
        self.assertNotIn("one-word", str(self.call("facts")))
        self.assertEqual(len(self.facts("p3")["ParcelKeepsConstraint"]), 3)
        self.stop_host()
        # So they do where the schema changes too. A sentence has a number for a name, and where another has that number
        # now, it is another rule.
        first = "It is obligatory that each Depot posts at most one Notice.\n"
        self.assertIn(first, model)
        self.install(model.replace(first, "") + "\nParcel is bulky.\n")
        self.assertNotIn(ALONE, self.told)
        self.assertNotIn("ParcelKeepsConstraint", self.facts("p1"))
        self.assertEqual(self.facts("p3")["ParcelKeepsConstraint"], [["p3", "LetterBreaksStyleRule.duty.1"]])
        self.assertNotIn("two-words", str(self.call("facts")))

    def test_a_mandatory_role_and_a_role_that_comes_to_count(self):
        # Of a mandatory role that was one before, only the players of the roles that now count beside it are asked.
        model = defaults.MODEL + """
Each Parcel is at some Depot.
Letter(.id) is an entity type.
Letter is stamped.
"""
        said, compiled = self.compile(model)
        self.assertTrue(compiled, said[-1500:])
        self.write("assert", ["LetterIsStamped", "l1"])
        self.stop_host()
        for more, player in (("Letter is a subtype of Parcel.", "l1"), ("Parcel is bulky.\nParcel 'p7' is bulky.", "p7")):
            with self.subTest(more=more):
                before = {f.name: f.read_bytes() for f in self.store.iterdir()}
                said, compiled = self.compile(model + "\n" + more + "\n")
                self.assertFalse(compiled, said[-1500:])
                self.assertIn(player, said)
                for name in ("app.lam", "app.lam.said", "store.db"):
                    self.assertEqual((self.store / name).read_bytes(), before[name])
        self.install(model + "\nParcel is bulky.\nParcel 'p1' is bulky.\n")
        self.assertIn("ParcelIsBulky", self.facts("p1"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
