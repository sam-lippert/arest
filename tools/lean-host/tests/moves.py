"""Check that a trigger moves an instance once, when a write states it, and what an instance is offered.

Run python -B tools/lean-host/tests/moves.py after building readings-census
and the Java host. The fixture has no connectors or registered effects.
"""

import os
import shutil
import unittest

import defaults
import effects


TRANSITION = """Transition '{0}' is defined in State Machine Definition '{4}'.
Transition '{0}' is from Status '{1}'.
Transition '{0}' is to Status '{2}'.
Transition '{0}' is triggered by Event Type '{3}'.
"""
STEPS = [("place", "draft", "placed", "Order is placed"), ("check", "placed", "checked", "Order is reviewed"),
         ("approve", "checked", "approved", "Order is reviewed"), ("ship", "approved", "shipped", "Courier takes Order"),
         ("cancel", "placed", "cancelled", "Order is cancelled")]
MODEL = """
Domain 'orders' has Description 'Orders that triggers move.'.

Order(.id) is an entity type.
Courier(.Name) is an entity type.
Order Note is a value type.
Order has Order Note.
  Each Order has at most one Order Note.
Order is placed.
Order is reviewed.
Order is paid.
Order is refunded.
Courier takes Order.
Order is cancelled. *
* Order is cancelled if that Order is refunded.
State Machine Definition 'order' is for Object Type 'Order'.
Status 'draft' is initial in State Machine Definition 'order'.
Status 'shipped' is terminal in State Machine Definition 'order'.
Status 'cancelled' is terminal in State Machine Definition 'order'.
""" + "".join(TRANSITION.format(*step, "order") for step in reversed(STEPS)) + """
Guard 'payment' guards Transition 'ship'.
Guard 'payment' references Fact Type 'OrderIsPaid'.
Order 'said' is reviewed.
Order 'said' is placed.
"""
# A Status that holds a machine of its own, whose end the outer machine takes on by the same event.
TICKETS = """
Domain 'tickets' has Description 'Tickets whose open Status holds a machine of its own.'.

Ticket(.id) is an entity type.
Clerk(.Name) is an entity type.
Desk(.Name) is an entity type.
Ticket is urgent.
Ticket waits at Desk. +
  Each Ticket waits at at most one Desk.
+ Ticket waits at Desk 'front' if that Ticket is urgent.
Clerk takes Ticket.
Clerk merges Ticket.
Clerk closes Ticket.
Constraint 'taken-by-the-caller' is of Constraint Type 'AW'.
Constraint 'taken-by-the-caller' spans Role 'ClerkTakesTicket.1'.
Constraint 'taken-by-the-caller' has modality of Modality Type 'Alethic'.
State Machine Definition 'ticket' is for Object Type 'Ticket'.
Status 'open' is initial in State Machine Definition 'ticket'.
Status 'open' has sub-machine State Machine Definition 'open ticket'.
Status 'received' is initial in State Machine Definition 'open ticket'.
Status 'closed' is terminal in State Machine Definition 'ticket'.
""" + "".join(TRANSITION.format(*step) for step in [
    ("close", "open", "closed", "Clerk closes Ticket", "ticket"),
    ("close merged", "merged", "closed", "Clerk merges Ticket", "ticket"),
    ("take", "received", "taken", "Clerk takes Ticket", "open ticket"),
    ("merge", "taken", "merged", "Clerk merges Ticket", "open ticket")])

PLACED, REVIEWED, PAID, NOTE = "OrderIsPlaced", "OrderIsReviewed", "OrderIsPaid", "OrderHasOrderNote"
REFUNDED, TAKES = "OrderIsRefunded", "CourierTakesOrder"
URGENT, WAITS = "TicketIsUrgent", "TicketWaitsAtDesk"
TAKEN, MERGED, CLOSED = (f"Clerk{verb}Ticket" for verb in ("Takes", "Merges", "Closes"))
STATUS, PASSED = "ObjectTypeInstanceIsCurrentlyInStatus", "ObjectTypeInstanceHasPassedTransition"


class Moves(unittest.TestCase):
    rpc = effects.Effects.rpc
    call = effects.Effects.call
    facts = effects.Effects.facts
    stop_host = effects.Effects.stop_host
    setUp = defaults.Defaults.setUp
    write = defaults.Defaults.write
    build = classmethod(defaults.Defaults.build.__func__)

    @classmethod
    def setUpClass(cls):
        cls.root = defaults.EXE.parent.parent.resolve() / ("moves-" + os.urandom(12).hex())
        cls.root.mkdir()
        cls.addClassCleanup(shutil.rmtree, cls.root)
        cls.readings = cls.root / "package" / "orders.md"
        cls.readings.parent.mkdir()
        (cls.readings.parent / "package.json").write_text("{}", encoding="utf-8")
        cls.readings.write_text(MODEL, encoding="utf-8")
        cls.readings.with_name("tickets.md").write_text(TICKETS, encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        cls.env = {k: os.environ[k] for k in keys if k in os.environ}
        cls.env.update(AREST_BASE=str(effects.ROOT / "lambda/base"), AREST_CENSUS=str(defaults.EXE),
                       CENSUS_METAMODEL=str(effects.ROOT / "metamodel"), AREST_MASTER_KEY=os.urandom(32).hex())
        cls.base = cls.root / "compiled"
        cls.build(cls.base)

    def stands(self, order, status, *passed):
        facts = self.facts(order)
        self.assertEqual(facts[STATUS], [[order, status]])
        self.assertCountEqual(facts.get(PASSED, []), [[order, t] for t in passed])

    def offered(self, instance):
        return {dict(a)["transition"]: dict(a) for a in self.call("actions", instance)}

    def test_each_trigger_takes_one_step(self):
        # What the readings say is the first write of the store. A write is a set, so its triggers have no order.
        self.stands("said", "checked", "place", "check")
        self.write("assert", [REVIEWED, "o1"], [PLACED, "o1"])
        self.stands("o1", "checked", "place", "check")
        # The event is what the write states, whether or not the store holds the fact.
        self.write("assert", [REVIEWED, "o1"])
        self.stands("o1", "approved", "place", "check", "approve")
        self.write("assert", [PLACED, "o1"], [REVIEWED, "o1"])
        self.stands("o1", "approved", "place", "check", "approve")
        self.assertEqual(self.call("verify"), "T")

    def test_a_guard_met_later_moves_nothing(self):
        self.write("assert", [PLACED, "o1"], [REVIEWED, "o1"])
        self.write("assert", [REVIEWED, "o1"], [TAKES, "Ann", "o1"])
        self.stands("o1", "approved", "place", "check", "approve")
        self.write("assert", [PAID, "o1"])
        self.stands("o1", "approved", "place", "check", "approve")
        self.write("assert", [TAKES, "Ann", "o1"])
        self.stands("o1", "shipped", "place", "check", "approve", "ship")
        # Nor does a guard that is no longer met take a step back.
        self.write("retract", ["Order", "o1"], [PAID, "T"])
        self.stands("o1", "shipped", "place", "check", "approve", "ship")
        self.assertEqual(self.call("verify"), "T")

    def test_a_withdrawn_trigger_takes_the_last_step_back(self):
        order = ["Order", "o1"]
        self.write("assert", [PLACED, "o1"], [NOTE, "o1", "first"])
        # A row replaced with what it held states no event, and takes none back.
        self.write("replace", order, [PLACED, "T"], [NOTE, "second"])
        self.stands("o1", "placed", "place")
        self.write("retract", order, [PLACED, "T"])
        self.stands("o1", "draft")
        self.write("assert", [PLACED, "o1"], [REVIEWED, "o1"])
        # The trigger of an earlier step can go, and the order stays where it is.
        self.write("retract", order, [PLACED, "T"])
        self.stands("o1", "checked", "place", "check")
        self.write("retract", order)
        self.assertEqual(self.facts("o1"), {})
        self.write("assert", [NOTE, "o1", "again"])
        self.stands("o1", "draft")
        self.assertEqual(self.call("verify"), "T")

    def test_a_rule_gives_a_trigger(self):
        self.write("assert", [REFUNDED, "o1"])
        self.stands("o1", "draft")
        self.write("assert", [PLACED, "o2"])
        self.write("assert", [REFUNDED, "o2"])
        self.stands("o2", "cancelled", "place", "cancel")
        self.write("assert", [PLACED, "o3"], [REFUNDED, "o3"])
        self.stands("o3", "cancelled", "place", "cancel")
        self.assertEqual(self.call("verify"), "T")

    def test_a_compile_carries_the_status(self):
        self.write("assert", [PLACED, "o1"], [REVIEWED, "o1"])
        self.write("assert", [REVIEWED, "o1"], [TAKES, "Ann", "o1"])
        self.write("assert", [PAID, "o1"], [REVIEWED, "o2"], [NOTE, "o3", "new"], [REVIEWED, "said"])
        listed = self.call("facts")
        self.assertIn([STATUS, "o2", "draft"], listed)
        self.assertNotIn([STATUS, "o3", "draft"], listed)

        def check():
            self.stands("o1", "approved", "place", "check", "approve")
            self.stands("o2", "draft")
            self.stands("o3", "draft")
            self.stands("said", "approved", "place", "check", "approve")
            self.assertEqual(self.call("validate"), [])
            self.assertEqual(self.call("verify"), "T")

        check()
        self.stop_host()
        self.assertEqual(self.build(self.store), "installed")
        check()
        # Built from the start, where the last compile left no account of what it said.
        (self.store / "app.lam.said").unlink()
        self.stop_host()
        self.assertEqual(self.build(self.store), len(listed))
        check()
        self.write("assert", [TAKES, "Ann", "o1"])
        self.stands("o1", "shipped", "place", "check", "approve", "ship")

    def test_an_event_is_offered_as_the_transition_it_takes(self):
        self.write("assert", [PLACED, "o1"])
        for name, status in (("check", "checked"), ("approve", "approved")):
            offers = self.offered("o1")
            self.assertEqual(list(offers), [name])
            answer = dict(self.call(*offers[name]["submit"], []))
            self.assertEqual((answer["outcome"], answer["state"]), ("committed", status))
        self.stands("o1", "approved", "place", "check", "approve")

    def test_a_status_holds_a_machine(self):
        kind = "ObjectTypeInstanceIsInstanceOfObjectType"
        self.write("assert", [URGENT, "t1"])
        self.stands("t1", "received")
        # The desk is an instance that only the rule names.
        self.assertEqual(self.facts("front")[WAITS], [["t1", "front"]])
        self.assertIn(["front", "Desk"], self.facts("front")[kind])
        # An event that says who fires it is offered to a caller with a name.
        self.assertEqual(list(self.offered("t1")), ["close"])
        self.stop_host()
        self.env = {**self.env, "AREST_LOGIN": "Ann"}
        self.assertEqual(list(self.offered("t1")), ["close", "take"])
        take = self.offered("t1")["take"]
        self.assertEqual((take["to"], take["fields"]), ("taken", [["1", "Clerk"]]))
        self.assertEqual(dict(self.call(*take["submit"], [["1", "Bob"]]))["outcome"], "refused")
        self.assertEqual(dict(self.call(*take["submit"], [["1", "Ann"]]))["state"], "taken")
        # Where the inner machine ends, the event takes the ticket on.
        merge = self.offered("t1")
        self.assertEqual(list(merge), ["close", "merge"])
        self.assertEqual(dict(self.call(*merge["merge"]["submit"], [["1", "Ann"]]))["state"], "closed")
        self.stands("t1", "closed", "take", "merge", "close merged")
        self.assertEqual(self.offered("t1"), {})
        self.write("retract", ["Clerk", "Ann"], [MERGED, "t1"])
        self.stands("t1", "taken", "take")
        # A Transition out of the composite Status leaves each Status in it, and is taken back to the one it left.
        self.write("assert", [URGENT, "t2"], [CLOSED, "Ann", "t1"], [CLOSED, "Ann", "t2"])
        self.stands("t1", "closed", "take", "close")
        self.stands("t2", "closed", "close")
        self.write("retract", ["Clerk", "Ann"], [CLOSED, "t1"], [CLOSED, "t2"])
        self.stands("t1", "taken", "take")
        self.stands("t2", "received")
        self.write("assert", [TAKEN, "Ann", "t3"], [MERGED, "Ann", "t3"])
        self.stands("t3", "closed", "take", "merge", "close merged")
        self.assertEqual(self.call("validate"), [])
        self.assertEqual(self.call("verify"), "T")

    def test_host_versions_answer_as_their_definitions(self):
        """Each operation a host overrides (metamodel/resolution.md) answers what its definition does."""
        answers, store = [], self.store
        for switch in ({}, {"AREST_NO_TWINS": "1"}):
            self.env = {**type(self).env, **switch}
            self.store = store if not switch else store.with_name(store.name + "-plain")
            if switch:
                shutil.copytree(self.base, self.store)
            self.write("assert", [PLACED, "o1"], [REVIEWED, "o1"], [NOTE, "o1", "na\u00efve \U0001f69a"])
            self.write("assert", [NOTE, "o1", "other"], answer="refused")
            answers.append([self.call(verb, *args) for verb, *args in
                            (("get", "o1"), ("resource", ["Order"]), ("actions", "o1"))])
            self.stop_host()
        self.assertEqual(*answers)


if __name__ == "__main__":
    unittest.main()
