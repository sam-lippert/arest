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
                for tag, events, follow, _ in (r for r in self.explain(*facts) if r[0] == "explains")}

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
        rows = {tuple(events[0]): also for _, events, _, also in self.explain([WET, "hall"])}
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
        self.assertEqual(self.explain([WET, "hall"]), [["explains", [], [[WET, "hall"]], []]])
        # A valve somebody turned was turned by nobody else.
        self.assertEqual(self.explain([WET, "hall"], events=[[TURNED, "bob", "v1"]])[0][0], "is inconsistent")
        smoke = ["RoomSmellsOfSmoke", "shed"]
        self.assertEqual(self.explain(smoke), [["nothing explains", [smoke]]])
        self.assertEqual(self.explain(["RoomIsHaunted", "shed"]), [["fits no fact type", [["RoomIsHaunted", "shed"]]]])
        # What only follows is explained as a trace is, and is no event.
        self.assertEqual(self.explain([FEEDS, "attic", "hall"]), [["explains", [], [[FEEDS, "attic", "hall"]], []]])
        self.assertEqual(self.explain([WET, "shed"], events=[[FEEDS, "hall", "shed"]]),
                         [["fits no fact type", [[FEEDS, "hall", "shed"]]]])

    def test_values_listed_but_not_held(self):
        # No valve has jammed, so only the value constraint says what a setting can be.
        self.assertEqual(set(self.found(["ValveIsWorn", "v1"])),
                         {frozenset({("ValveJammedAtSetting", "v1", s)}) for s in ("low", "high")})

    def test_nothing_is_stored(self):
        self.explain([WET, "hall"])  # the host is up, and any index it adds is there
        before = self.digest()
        self.explain([WET, "hall"], [SOUNDS, "a1"], [OPEN, "lid"])
        self.explain([WET, "hall"], events=[[TURNED, "ann", "v1"]])
        self.assertEqual(self.digest(), before)

    # The fields of the fixture this one builds on.
    test_one_value = None


for name in [n for n in vars(defaults.Defaults) if n.startswith("test_")]:
    setattr(Explain, name, None)


def load_tests(loader, tests, pattern):
    return loader.loadTestsFromTestCase(Explain)


if __name__ == "__main__":
    unittest.main(verbosity=2)
