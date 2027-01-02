"""Check the events explain finds for what was observed.

Run python -B tools/lean-host/tests/explain.py after building readings-census
and the Java host. The fixture has no connectors or registered effects.
"""

import contextlib
import hashlib
import itertools
import json
import os
import sqlite3
import unittest

import defaults


MODEL = """
Domain 'leaks' has Description 'Events, the traces they leave and the constraints on what can happen.'.

Person(.Name) is an entity type.
Room(.Name) is an entity type.
Valve(.Name) is an entity type.
Alarm(.Name) is an entity type.
Door(.Name) is an entity type.
Setting is a value type.
  The possible values of Setting are 'low', 'high'.

Valve is in Room.
  Each Valve is in at most one Room.
Alarm watches Room.
Room drains into Room.
Room feeds Room. *
* Room1 feeds Room2 if Room1 drains into Room2.
* Room1 feeds Room3 if Room1 drains into Room2 and Room2 feeds Room3.
Person was in Room.

<!-- The events. -->
Person turned Valve.
  For each Valve, at most one Person turned that Valve.
Person unlocked Door.
Door was pushed.
Valve jammed at Setting.
  Each Valve jammed at at most one Setting.
If some Person turned some Valve then that Person was in some Room where that Valve is in that Room.
<!-- What ought not to happen, and can. -->
It is forbidden that some Person turned some Valve that is in Room 'cellar'.

<!-- The traces they leave. A trace can rest on another, and on a recursive fact type. -->
Room is wet. +
+ Room is wet if some Person turned some Valve and that Valve is in that Room.
+ Room is wet if some Person turned some Valve and that Valve is in some Room1 and that Room1 feeds that Room.
Alarm sounds. +
+ Alarm sounds if that Alarm watches some Room and that Room is wet.
Door is open. +
+ Door is open if some Person unlocked that Door and that Door was pushed.
Valve rattles. +
+ Valve rattles if that Valve jammed at Setting 'high'.
Valve is worn. +
+ Valve is worn if that Valve jammed at some Setting.

<!-- No event leaves this one. -->
Room smells of smoke.

Valve 'v1' is in Room 'hall'.
Valve 'v2' is in Room 'cellar'.
Valve 'v3' is in Room 'attic'.
Valve 'v4' is in Room 'shed'.
Room 'attic' drains into Room 'hall'.
Room 'hall' drains into Room 'cellar'.
Room 'cellar' drains into Room 'hall'.
Alarm 'a1' watches Room 'hall'.
Alarm 'a2' watches Room 'shed'.
Person 'ann' was in Room 'hall'.
Person 'ann' was in Room 'cellar'.
Person 'bob' was in Room 'attic'.
Door 'gate' was pushed.
Person 'bob' unlocked Door 'hatch'.
Person 'ann' unlocked Door 'hatch'.

<!-- Two traces observed. -->
Door 'lid' is open.
Room 'attic' is wet.
Room 'shed' smells of smoke.
"""

# Laws of logic said as readings: inference and transposition as rules, and no contradiction as a constraint.
LAWS = """
Domain 'laws' has Description 'Propositions, what one implies of another, and what follows from those that are given.'.

<!-- A Proposition is the metamodel's (metamodel/propositions.md). -->
Proposition implies Proposition.

<!-- The events. -->
Proposition is given.
Proposition is rejected.

<!-- Inference: a Proposition that is asserted and implies another asserts that one. -->
Proposition is asserted. *
* Proposition is asserted if that Proposition is given.
* Proposition2 is asserted if Proposition1 is asserted and Proposition1 implies Proposition2.

<!-- Transposition: what implies a refuted Proposition is refuted. -->
Proposition is refuted. *
* Proposition is refuted if that Proposition is rejected.
* Proposition1 is refuted if Proposition1 implies Proposition2 and Proposition2 is refuted.

It is impossible that some Proposition is asserted and that Proposition is refuted.

Proposition 'it rained' implies Proposition 'the grass is wet'.
Proposition 'the sprinkler ran' implies Proposition 'the grass is wet'.
Proposition 'the grass is wet' implies Proposition 'the shoes are wet'.
Proposition 'the sprinkler ran' implies Proposition 'the tap was open'.
Proposition 'the tap was open' is rejected.
"""

WET, SOUNDS, OPEN, TURNED = "RoomIsWet", "AlarmSounds", "DoorIsOpen", "PersonTurnedValve"
# a fact type that is only derived
FEEDS = "RoomFeedsRoom"
EVENTS = {TURNED: ("Person", "Valve"), "PersonUnlockedDoor": ("Person", "Door"), "DoorWasPushed": ("Door",),
          "ValveJammedAtSetting": ("Valve", "Setting"), "ValveIsInRoom": ("Valve", "Room"),
          "AlarmWatchesRoom": ("Alarm", "Room"), "RoomDrainsIntoRoom": ("Room", "Room"),
          "PersonWasInRoom": ("Person", "Room")}
TYPES = {"Person": ["ann", "bob"], "Room": ["hall", "cellar", "attic", "shed"], "Valve": ["v1", "v2", "v3", "v4"],
         "Alarm": ["a1", "a2"], "Door": ["gate", "hatch", "lid"], "Setting": ["low", "high"]}


class Explain(defaults.Defaults):
    @classmethod
    def setUpClass(cls):
        text, defaults.MODEL = defaults.MODEL, MODEL
        try:
            super().setUpClass()
        finally:
            defaults.MODEL = text

    def explain(self, *facts, events=None):
        return self.call("explain", list(facts), *([] if events is None else [events]))

    def found(self, *facts):
        """Each set of events that explains, with the observed facts that follow from it."""
        return {frozenset(map(tuple, events)): sorted(map(tuple, follow))
                for tag, events, follow, *_ in (r for r in self.explain(*facts) if r[0] == "explains")}

    def digest(self):
        with contextlib.closing(sqlite3.connect(self.store / "store.db")) as db:
            return hashlib.sha256("\n".join(db.iterdump()).encode()).hexdigest()

    def every_point(self, *facts):
        """Working back finds exactly the events that judging every point of the product keeps."""
        for fact in facts:
            with self.subTest(fact=fact):
                kept = set()
                for k, types in EVENTS.items():
                    for values in itertools.product(*(TYPES[t] for t in types)):
                        [row] = self.explain(fact, events=[[k, *values]])
                        if row[0] == "explains" and row[2]:
                            kept.add((k, *values))
                self.assertTrue(kept)
                self.assertEqual({e for [e] in map(tuple, self.found(fact))}, kept)

    # Each has the host, and the time a host is given, to itself.
    def test_every_point_of_a_wet_room(self):
        self.every_point([WET, "hall"], [WET, "attic"])

    def test_every_point_of_an_alarm_and_a_door(self):
        self.every_point([SOUNDS, "a1"], [OPEN, "gate"], [OPEN, "hatch"])

    def test_every_point_of_a_valve(self):
        self.every_point(["ValveRattles", "v1"], ["ValveIsWorn", "v2"])

    def test_every_point_of_what_only_follows(self):
        self.every_point([FEEDS, "shed", "hall"])

    def test_traces_and_constraints(self):
        # Each valve reaches the hall through the rooms that drain into it, and only who was there can have turned it.
        self.assertEqual(self.found([WET, "hall"]), {frozenset({(TURNED, *e)}): [(WET, "hall")]
                                                     for e in (("ann", "v1"), ("ann", "v2"), ("bob", "v3"))})
        [[tag, events, [[name, facts]]]] = self.explain([WET, "hall"], events=[[TURNED, "bob", "v1"]])
        self.assertEqual((tag, events), ("is inconsistent", [[TURNED, "bob", "v1"]]))
        self.assertEqual(name, "If some Person turned some Valve then that Person was in some Room where that Valve is "
                               "in that Room.")
        self.assertEqual(facts, [["PersonWasInRoom", "bob", "v1"]])
        # Nobody was in the shed, so its own valve was not turned. Water from another room takes a second event.
        self.assertEqual(self.explain([WET, "shed"], events=[[TURNED, "ann", "v4"]])[0][0], "is inconsistent")
        shed = self.found([WET, "shed"])
        self.assertIn(frozenset({(TURNED, "ann", "v1"), ("RoomDrainsIntoRoom", "hall", "shed")}), shed)
        for events in shed:
            self.assertEqual(sorted(e[0] for e in events), [TURNED, "RoomDrainsIntoRoom"])

    def test_what_else_follows(self):
        rows = {tuple(events[0]): also for _, events, _, also, *_ in self.explain([WET, "hall"])}
        self.assertEqual(sorted(rows[TURNED, "ann", "v1"]), [[SOUNDS, "a1"], [WET, "cellar"]])

    def test_together(self):
        # One event can leave several traces. Where one explains them all, it comes first.
        rows = self.explain([SOUNDS, "a1"], [WET, "hall"])
        self.assertEqual([sorted(r[2]) for r in rows], [[[SOUNDS, "a1"], [WET, "hall"]]] * 3 + [[[SOUNDS, "a1"]]])
        # Where none does, each is answered with what it explains.
        rows = sorted(self.explain([OPEN, "gate"], [WET, "hall"], [SOUNDS, "a1"]), key=lambda r: -len(r[2]))
        self.assertEqual([sorted(r[2]) for r in rows[:3]], [[[SOUNDS, "a1"], [WET, "hall"]]] * 3)
        self.assertEqual({e for r in rows[3:] for e in map(tuple, r[1])},
                         {("PersonUnlockedDoor", "ann", "gate"), ("PersonUnlockedDoor", "bob", "gate"),
                          ("AlarmWatchesRoom", "a1", "attic")})
        # A gate and a lid: the lid lacks both of its facts, which are supposed together.
        rows = self.found([OPEN, "gate"], [OPEN, "lid"])
        self.assertEqual({k for k, v in rows.items() if v == [(OPEN, "lid")]},
                         {frozenset({("PersonUnlockedDoor", p, "lid"), ("DoorWasPushed", "lid")}) for p in ("ann", "bob")})
        self.assertEqual(sum(v == [(OPEN, "gate")] for v in rows.values()), 2)

    def test_nothing_to_suppose(self):
        self.write("assert", [TURNED, "ann", "v1"])
        [[*row, inferences, broken]] = self.explain([WET, "hall"])
        self.assertEqual((row, broken), (["explains", [], [[WET, "hall"]], []], []))
        # Each inference the observed fact rests on: the facts a rule reads, the rule, and what it concludes from them.
        self.assertIn([[[TURNED, "ann", "v1"], ["ValveIsInRoom", "v1", "hall"]],
                       "+ Room is wet if some Person turned some Valve and that Valve is in that Room", [WET, "hall"]],
                      inferences)
        for premisses, rule, conclusion in inferences:
            self.assertIn(conclusion[0], (WET, FEEDS))
            self.assertIn(" if ", rule)
        # A valve somebody turned was turned by nobody else.
        self.assertEqual(self.explain([WET, "hall"], events=[[TURNED, "bob", "v1"]])[0][0], "is inconsistent")
        smoke = ["RoomSmellsOfSmoke", "shed"]
        self.assertEqual(self.explain(smoke), [["nothing explains", [smoke]]])
        self.assertEqual(self.explain(["RoomIsHaunted", "shed"]), [["fits no fact type", [["RoomIsHaunted", "shed"]]]])
        # What only follows is explained as a trace is, and is no event.
        [[*row, inferences, broken]] = self.explain([FEEDS, "attic", "hall"])
        self.assertEqual((row, broken), (["explains", [], [[FEEDS, "attic", "hall"]], []], []))
        self.assertIn([[["RoomDrainsIntoRoom", "attic", "hall"]], "* Room1 feeds Room2 if Room1 drains into Room2",
                       [FEEDS, "attic", "hall"]], inferences)
        self.assertEqual(self.explain([WET, "shed"], events=[[FEEDS, "hall", "shed"]]),
                         [["fits no fact type", [[FEEDS, "hall", "shed"]]]])

    def test_what_the_events_ought_not_to_do(self):
        # An obligation rules nothing out: what breaks it still explains, and the row ends with what it breaks, as a
        # write's answer names it. What breaks none says so.
        rows = {tuple(map(tuple, events)): broken for _, events, *_, broken in self.explain([WET, "cellar"])}
        ought = "It is forbidden that some Person turned some Valve that is in Room 'cellar'."
        self.assertEqual({events: [name for name, _ in broken] for events, broken in rows.items()},
                         {((TURNED, "ann", "v1"),): [], ((TURNED, "ann", "v2"),): [ought], ((TURNED, "bob", "v3"),): []})
        [[*_, broken]] = self.explain([WET, "cellar"], events=[[TURNED, "ann", "v2"]])
        self.assertEqual(broken, rows[((TURNED, "ann", "v2"),)])
        # a write of the same answers the same
        self.assertIn(["warnings", broken], self.call("assert", [[TURNED, "ann", "v2"]]))

    def test_values_listed_but_not_held(self):
        # No valve has jammed, so only the value constraint says what a setting can be.
        self.assertEqual(set(self.found(["ValveIsWorn", "v1"])),
                         {frozenset({("ValveJammedAtSetting", "v1", s)}) for s in ("low", "high")})

    def test_what_the_facts_show_of_a_fact_type(self):
        # the smallest sets of roles on which no two facts agree, and the roles that every known instance plays
        for ft, *shown in [
            ("ValveIsInRoom", ["Valve", "Room"], [["1"], ["2"]], ["1", "2"], "4"),
            ("PersonWasInRoom", ["Person", "Room"], [["2"]], ["1"], "3"),
            ("RoomDrainsIntoRoom", ["Room", "Room"], [["1"]], [], "3"),
            ("DoorWasPushed", ["Door"], [["1"]], [], "1"),
            ("PersonTurnedValve", ["Person", "Valve"], [], [], "0"),
        ]:
            with self.subTest(fact_type=ft):
                self.assertEqual(self.call("propose", ft), [ft, *shown])
        self.assertEqual(self.call("propose", "PersonIsInRoom"), ["refused", [["no fact type", "PersonIsInRoom"]]])
        said = {ft: rest for ft, *rest in self.call("propose")}
        self.assertEqual(said["PersonWasInRoom"], [["Person", "Room"], [], []])

    def test_nothing_is_stored(self):
        self.explain([WET, "hall"])  # the host is up, and any index it adds is there
        before = self.digest()
        self.explain([WET, "hall"], [SOUNDS, "a1"], [OPEN, "lid"])
        self.explain([WET, "hall"], events=[[TURNED, "ann", "v1"]])
        self.assertEqual(self.digest(), before)

    # The fields of the fixture this one builds on.
    test_one_value = None

    def test_a_value_is_one_thing(self):
        # A fact is its fact type and one value for each role: a list where a value belongs fits no fact type.
        for fact in ([WET, ["hall"]], [WET, [["hall"]]], [FEEDS, "attic", ["hall"]]):
            self.assertEqual(self.explain(fact), [["fits no fact type", [fact]]])
        self.assertEqual(self.explain([WET, "hall"], events=[[TURNED, "ann", ["v1"]]]),
                         [["fits no fact type", [[TURNED, "ann", ["v1"]]]]])


class Laws(defaults.Defaults):
    @classmethod
    def setUpClass(cls):
        text, defaults.MODEL = defaults.MODEL, LAWS
        try:
            super().setUpClass()
        finally:
            defaults.MODEL = text

    explain, found = Explain.explain, Explain.found

    def test_laws_are_tried_by_working_back(self):
        asserted, given = "PropositionIsAsserted", "PropositionIsGiven"
        rain, sprinkler, grass, shoes = "it rained", "the sprinkler ran", "the grass is wet", "the shoes are wet"
        # Nothing is given, so nothing is asserted. What is refuted follows from what is rejected, by transposition.
        refuted, implies, tap = "PropositionIsRefuted", "PropositionImpliesProposition", "the tap was open"
        transposition = "* Proposition1 is refuted if Proposition1 implies Proposition2 and Proposition2 is refuted"
        self.assertEqual(self.explain([refuted, sprinkler]), [["explains", [], [[refuted, sprinkler]], [], [
            [[[implies, sprinkler, tap], [refuted, tap]], transposition, [refuted, sprinkler]],
            [[["PropositionIsRejected", tap]], "* Proposition is refuted if that Proposition is rejected", [refuted, tap]]], []]])
        # An assertion is worked back through each inference that concludes it, link after link, to what can be given.
        # The sprinkler leads there too, but it is refuted, and the constraint leaves it out.
        self.assertEqual(self.found([asserted, shoes]),
                         {frozenset({(given, p)}): [(asserted, shoes)] for p in (rain, grass, shoes)})
        [[tag, events, [[name, facts]]]] = self.explain([asserted, shoes], events=[[given, sprinkler]])
        self.assertEqual((tag, events), ("is inconsistent", [[given, sprinkler]]))
        self.assertEqual(name, "It is impossible that some Proposition is asserted and that Proposition is refuted.")
        # What else follows from an event is each link of the chain on the way.
        also = {tuple(events[0]): sorted(more) for _, events, _, more, *_ in self.explain([asserted, shoes])}
        self.assertEqual(also[given, rain], [[asserted, rain], [asserted, grass]])
        # Each link is an inference: the premisses, the rule, and the conclusion, all three asserted.
        inference = "* Proposition2 is asserted if Proposition1 is asserted and Proposition1 implies Proposition2"
        chain = {tuple(events[0]): steps for _, events, _, _, steps, _ in self.explain([asserted, shoes])}[given, rain]
        self.assertEqual(chain, [
            [[[asserted, grass], [implies, grass, shoes]], inference, [asserted, shoes]],
            [[[asserted, rain], [implies, rain, grass]], inference, [asserted, grass]],
            [[[given, rain]], "* Proposition is asserted if that Proposition is given", [asserted, rain]]])
        # Once a premiss is given, the conclusion is inferred, and nothing is left to suppose.
        self.write("assert", [given, rain])
        self.assertEqual(self.explain([asserted, shoes]), [["explains", [], [[asserted, shoes]], [], chain, []]])


for case in Explain, Laws:
    for name in [n for n in vars(defaults.Defaults) if n.startswith("test_")]:
        setattr(case, name, None)


def load_tests(loader, tests, pattern):
    return unittest.TestSuite(loader.loadTestsFromTestCase(case) for case in (Explain, Laws))


if __name__ == "__main__":
    unittest.main(verbosity=2)
