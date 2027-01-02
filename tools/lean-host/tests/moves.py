"""Check that a trigger moves an instance once, when a write states it, and what an instance is offered.

Run python -B tools/lean-host/tests/moves.py after building readings-census
and the Java host. The fixture has no connectors or registered effects.
"""

import os
import shutil
import sqlite3
import unittest
from contextlib import closing
from concurrent.futures import ThreadPoolExecutor
from itertools import chain
from unittest import mock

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
Courier is trained.
Courier is booked.
Courier is free. *
* Courier is free iff that Courier is trained and it is not true that that Courier is booked.
Courier is overbooked. *
* Courier is overbooked iff that Courier is booked and it is not true that that Courier is free.
State Machine Definition 'courier' is for Object Type 'Courier'.
Status 'idle' is initial in State Machine Definition 'courier'.
Status 'reserved' is terminal in State Machine Definition 'courier'.
Status 'dropped' is terminal in State Machine Definition 'courier'.
""" + "".join(TRANSITION.format(*step, "courier") for step in [
    ("reserve", "idle", "reserved", "Courier is booked"), ("drop", "idle", "dropped", "Courier is overbooked")]) + """
Locker(.Name) is an entity type.
Parcel(.id) is an entity type.
Parcel is in Locker. +
  Each Parcel is in at most one Locker.
Parcel replaces Parcel.
  Each Parcel replaces at most one Parcel.
No Parcel replaces itself.
+ Parcel1 is in Locker if that Parcel1 replaces some Parcel2 and that Parcel2 is in that Locker.
Parcel is bulky.
Locker is full. *
* Locker is full iff some Parcel is in that Locker and that Parcel is bulky.
State Machine Definition 'locker' is for Object Type 'Locker'.
Status 'empty' is initial in State Machine Definition 'locker'.
Status 'closed' is terminal in State Machine Definition 'locker'.
""" + TRANSITION.format("close locker", "empty", "closed", "Locker is full", "locker") + """
Guard 'free' guards Transition 'reserve'.
Guard 'free' references Fact Type 'Courier is free'.
Order 'said' is reviewed.
Order 'said' is placed.
"""
# A Status that holds a machine of its own, whose end the outer machine takes on by the same event.
TICKETS = """
Domain 'tickets' has Description 'Tickets whose open Status holds a machine of its own.'.

App is an entity type.
App displays Object Type.
App leads to Object Type. *
App lists Object Type. *
* App leads to Object Type1 iff that App displays Object Type1 and Object Type1 is child of some Object Type2 and that App displays that Object Type2.
* App lists Object Type iff that App displays that Object Type and it is not true that that App leads to that Object Type.
App 'desk' displays Object Type 'Batch'.
App 'desk' displays Object Type 'Sealed Batch'.
App 'desk' displays Object Type 'Ticket'.
Batch(.Name) is an entity type.
Sealed Batch is a subtype of Batch.
Foreign Batch is a subtype of Batch.
Fact Type 'ForeignBatchIsASubtypeOfBatch' has Assimilation Absorption Choice 'Separate'.
Customs Code is a value type.
Foreign Batch has Customs Code.
  Each Foreign Batch has at most one Customs Code.
Batch is heavy.
Batch is sorted.
Ticket is in Batch.
  Each Ticket is in at most one Batch.
Ticket(.id) is an entity type.
Clerk(.Name) is an entity type.
Clerk stamps Batch.
  Each Clerk, Batch combination occurs at most once in the population of Clerk stamps Batch.
Clerk opens Sealed Batch.
  Each Clerk, Sealed Batch combination occurs at most once in the population of Clerk opens Sealed Batch.
Desk(.Name) is an entity type.
Room is a value type.
Desk is in Room.
  Each Desk is in at most one Room.
Room is locked.
Crew(.Name) is an entity type.
Night Crew is a subtype of Crew.
Rescue Crew is a subtype of Night Crew.
Fact Type 'NightCrewIsASubtypeOfCrew' has Assimilation Absorption Choice 'Separate'.
Fact Type 'RescueCrewIsASubtypeOfNightCrew' has Assimilation Absorption Choice 'Separate'.
Crew has Motto.
  Each Crew has at most one Motto.
Rescue Crew has Radio Code.
  Each Rescue Crew has at most one Radio Code.
Motto is a value type.
Radio Code is a value type.
Watch(.Name) is an entity type.
Gate Mark is a value type.
Shift Day is a value type.
Watch guards Gate Mark on Shift Day.
  Each Watch, Gate Mark, Shift Day combination occurs at most once in the population of Watch guards Gate Mark on Shift Day.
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

# Values whose names say what an entry of a list shows.
LETTERS = """
Domain 'letters' has Description 'Letters and the replies among them.'.

Letter(.Letter Id) is an entity type.
Reply is a subtype of Letter.
Fact Type 'ReplyIsASubtypeOfLetter' has Assimilation Absorption Choice 'Separate'.
Tray(.Name) is an entity type.
Subject is a value type.
Address is a value type.
Letter Body is a value type.
  The data type of Letter Body is largeText.
Timestamp is a value type.
File Name is a value type.
Due Date is a value type.
Letter has Subject.
  Each Letter has at most one Subject.
Letter has from Address.
  Each Letter has at most one from Address.
Letter has to Address.
  Each Letter has at most one to Address.
Letter has Letter Body.
  Each Letter has at most one Letter Body.
Letter has Timestamp.
  Each Letter has at most one Timestamp.
Letter has first- Due Date.
  Each Letter has at most one first- Due Date.
Reply has File Name.
  Each Reply has at most one File Name.
Label is a value type.
Refund(.Id) is an entity type.
Refund is for Address.
  Each Refund is for at most one Address.
Tray has Label.
  Each Tray has at most one Label.
Letter lies in Tray.
  Each Letter, Tray combination occurs at most once in the population of Letter lies in Tray.
"""

# An app with users: a clerk has an account, and an event names who does it by the clerk or by the user.
CASES = """
Domain 'cases' has Description 'Cases that a caller works.'.

App is an entity type.
App answers authorization with Fact Type.
  Each App answers authorization with at most one Fact Type.
App 'desk' answers authorization with Fact Type 'User is authorized'.
User is authorized.
Case(.id) is an entity type.
Clerk(.Email) is an entity type.
Lead is a subtype of Clerk.
Reason is a value type.
Clerk has User.
  Each Clerk has at most one User.
  For each User, at most one Clerk has that User.
Case is opened.
Lead accepts Case for Reason.
User closes Case.
User 'u-7' is authorized.
User 'u-8' is authorized.
Clerk 'ann@example.com' has User 'u-7'.
Case 'c1' is opened.
State Machine Definition 'case' is for Object Type 'Case'.
Status 'waiting' is initial in State Machine Definition 'case'.
Status 'done' is terminal in State Machine Definition 'case'.
""" + "".join(TRANSITION.format(*step, "case") for step in [
    ("accept", "waiting", "accepted", "Lead accepts Case for Reason"),
    ("close", "accepted", "done", "User closes Case")])

PLACED, REVIEWED, PAID, NOTE = "OrderIsPlaced", "OrderIsReviewed", "OrderIsPaid", "OrderHasOrderNote"
REFUNDED, TAKES = "OrderIsRefunded", "CourierTakesOrder"
URGENT, WAITS = "TicketIsUrgent", "TicketWaitsAtDesk"
TAKEN, MERGED, CLOSED = (f"Clerk{verb}Ticket" for verb in ("Takes", "Merges", "Closes"))
STATUS, PASSED = "ObjectTypeInstanceIsCurrentlyInStatus", "ObjectTypeInstanceHasPassedTransition"


def compiled(cls, name, **readings):
    """Compile a package with a document for each domain, for a class's cases to copy."""
    cls.root = defaults.EXE.parent.parent.resolve() / (name + "-" + os.urandom(12).hex())
    cls.root.mkdir()
    cls.addClassCleanup(shutil.rmtree, cls.root)
    package = cls.root / "package"
    package.mkdir()
    (package / "package.json").write_text("{}", encoding="utf-8")
    for domain, text in readings.items():
        (package / (domain + ".md")).write_text(text, encoding="utf-8")
    keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
    cls.env = {k: os.environ[k] for k in keys if k in os.environ}
    cls.env.update(AREST_BASE=str(effects.ROOT / "lambda/base"), AREST_CENSUS=str(defaults.EXE),
                   CENSUS_METAMODEL=str(effects.ROOT / "metamodel"), AREST_MASTER_KEY=os.urandom(32).hex())
    cls.base = cls.root / "compiled"
    cls.build(cls.base)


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
        compiled(cls, "moves", orders=MODEL, tickets=TICKETS, letters=LETTERS)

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

    def test_an_app_starts_with_what_it_lists(self):
        # App 'desk' displays batches and tickets, and a batch leads to its tickets.
        lists = [["Batch", ["Batch"]], ["Sealed Batch", ["SealedBatch"]]]
        for app in ([], ["desk"]):
            self.assertEqual(dict(self.call("resource", [], *app))["links"], lists)
        # The root of an App that lists nothing is the store's.
        self.assertIn(["Order", ["Order"]], dict(self.call("resource", [], "another"))["links"])
        # What it does not display is there by its address.
        self.write("assert", [NOTE, "o1", "first"])
        self.assertIn(["o1", ["Order", "o1"]], dict(self.call("resource", ["Order"]))["links"])

        # The same lists are the tabs of a client that has them, and the one that is open is marked.
        def tabs(path, controls="render:tabview render:tabitem"):
            panes = dict(self.call("navigate", [], path, [["master", 400]], controls.split(), [], [], "desk")[2])
            return [(p["Title"], p["NavigationLink"], p.get("Selected")) for kind, p in
                    ((row[0], dict(row[-1])) for row in panes.get("tabs", [])) if kind == "tabitem"]
        for path, marked in ([], "Batch"), (["Batch"], "Batch"), (["SealedBatch"], "Sealed Batch"), (["Ticket"], None):
            self.assertEqual(tabs(path), [(n, a, "true" if n == marked else None) for n, a in lists])
        self.assertEqual(tabs([], "render:listview"), [])

        # A tab has a stack of its own, which begins at its list, on one pane and on two.
        def stacks(path, *widths):
            answer = self.call("navigate", [], path, [[w, 400] for w in widths], ["render:tabitem"], [], [], "desk")
            return answer[0]
        batch = [["Batch"], ["Batch", "b1"]]
        self.write("assert", ["BatchIsHeavy", "b1"])
        self.assertEqual(stacks([], "master"), [["master", batch[:1]]])
        self.assertEqual(stacks(batch[1], "master"), [["master", batch]])
        self.assertEqual(stacks([], "master", "detail"), [["master", batch[:1]], ["detail", []]])
        self.assertEqual(stacks(batch[1], "master", "detail"), [["master", batch[:1]], ["detail", batch[1:]]])

    def test_a_list_leads_to_its_parts(self):
        kind = "ObjectTypeInstanceIsInstanceOfObjectType"
        self.write("assert", ["BatchIsHeavy", "b1"], ["BatchIsSorted", "b2"], ["BatchIsSorted", "b3"],
                   [kind, "b3", "Sealed Batch"], ["TicketIsInBatch", "t1", "b1"])

        def page(*path):
            p = dict(self.call("resource", list(path)))
            self.assertEqual(p["status"], "200")
            return p["links"], p["references"]
        entries = [[b, ["Batch", b]] for b in ("b1", "b2", "b3")]
        whole, sealed = ["Batch", ["Batch"]], ["Sealed Batch", ["SealedBatch"]]
        heavy, sorted_ = ["Batch is heavy", ["BatchIsHeavy"]], ["Batch is sorted", ["BatchIsSorted"]]
        foreign = ["Foreign Batch", ["ForeignBatch"]]
        self.assertEqual(page("Batch"), (entries, [heavy, sorted_, foreign, sealed]))
        # A part leads back to the list. It holds entries of it, each at its own address, which leads to the lists it is in.
        self.assertEqual(page("BatchIsSorted"), (entries[1:], [whole]))
        self.assertEqual(page("SealedBatch"), (entries[2:], [whole]))
        self.assertEqual(page("Batch", "b1")[1], [whole, heavy])
        self.assertEqual(page("Batch", "b2")[1], [whole, sorted_])
        # A subtype with a table of its own has a page of its own for an entry, and each of the two leads to the other.
        self.write("assert", ["BatchIsHeavy", "b4"], ["ForeignBatchHasCustomsCode", "b4", "7208"])
        self.assertEqual(page("ForeignBatch"), ([["b4", ["ForeignBatch", "b4"]]], [whole]))
        self.assertEqual(page("ForeignBatch", "b4"), ([["Batch", ["Batch", "b4"]]], [foreign]))
        self.assertEqual(page("Batch", "b4"), ([["ForeignBatch", ["ForeignBatch", "b4"]],
                                                ["ClerkStampsBatch.2", ["ClerkStampsBatch.2", "b4"]]], [whole, heavy]))
        # An entry with a row in that table alone is a Batch as well: listed, opened and changed as one.
        self.write("assert", ["ForeignBatchHasCustomsCode", "b5", "7208"])
        self.assertEqual(page("Batch")[0], entries + [[b, ["Batch", b]] for b in ("b4", "b5")])
        self.assertEqual(page("ForeignBatch", "b5"), ([["Batch", ["Batch", "b5"]]], [foreign]))
        self.assertEqual(page("Batch", "b5"), ([["ForeignBatch", ["ForeignBatch", "b5"]],
                                                ["ClerkStampsBatch.2", ["ClerkStampsBatch.2", "b5"]]], [whole]))
        [save] = [c for c in map(dict, dict(self.call("resource", ["Batch", "b5"]))["commands"]) if c["operation"] == "update"]
        given = [[f[0], "T" if f[0] == "BatchIsHeavy" else f[2]] for f in save["fields"]]
        answer = dict(self.call("submit", *save["submit"][1:], given))
        self.assertEqual((answer["outcome"], answer["path"]), ("committed", ["Batch", "b5"]))
        self.assertEqual(page("Batch", "b5")[1], [whole, heavy])
        # An instance that only the facts of other tables name is one of its type: listed, and opened.
        self.assertEqual(page("Desk")[0], [])
        self.write("assert", ["TicketWaitsAtDesk", "t1", "side"], ["ClerkOpensSealedBatch", "ann", "b6"])
        self.assertEqual(page("Desk")[0], [["side", ["Desk", "side"]]])
        self.assertIn(["Desk · side", ["Desk", "side"]], page("Ticket", "t1")[1])
        self.assertEqual(page("Desk", "side"), ([["TicketWaitsAtDesk.2", ["TicketWaitsAtDesk.2", "side"]]], [["Desk", ["Desk"]]]))
        for name in "Batch", "SealedBatch":
            self.assertIn(["b6", ["Batch", "b6"]], page(name)[0])
        self.assertIn(["ClerkOpensSealedBatch.2", ["ClerkOpensSealedBatch.2", "b6"]], page("Batch", "b6")[0])
        # A value is one of its type by the roles it plays.
        self.write("assert", ["DeskIsInRoom", "side", "12"], ["RoomIsLocked", "9"])
        self.assertEqual(page("Room")[0], [["9", ["Room", "9"]], ["12", ["Room", "12"]]])
        self.assertEqual(page("Room", "12")[0], [["DeskIsInRoom.2", ["DeskIsInRoom.2", "12"]]])
        # Once nothing names it, it is none.
        self.write("retract", ["Desk", "side"], ["DeskIsInRoom", "12"])
        self.write("retract", ["Ticket", "t1"], ["TicketWaitsAtDesk", "side"])
        self.assertEqual((page("Desk")[0], page("Room")[0]), ([], [["9", ["Room", "9"]]]))
        for path in ["Desk", "side"], ["Room", "12"]:
            self.assertEqual(dict(self.call("resource", path))["status"], "404")
        # So is one whose type is further below, with a type between the two that has no table.
        self.write("assert", ["RescueCrewHasRadioCode", "r1", "7"])
        self.assertEqual(page("RescueCrew", "r1")[0], [["Crew", ["Crew", "r1"]]])
        self.assertEqual(page("Crew", "r1")[0], [["RescueCrew", ["RescueCrew", "r1"]]])
        self.assertEqual(self.call("verify"), "T")

    def test_an_entry_of_a_list_shows_what_its_values_are_named_for(self):
        def said(letter, **values):
            return [["LetterHas" + k, letter, v] for k, v in values.items()]
        body = "The pump is loud.\nIt began on Monday. " + "x" * 200
        self.write("assert", *said("l1", Subject="Pump", FromAddress="ada", ToAddress="ben", LetterBody=body,
                                   Timestamp="2026-03-02T09:30:00Z", FirstDueDate="2026-04-01"),
                   *said("r1", ToAddress="ada", Timestamp="2026-03-03T08:00:00Z"), ["ReplyHasFileName", "r1", "fan.txt"],
                   *said("r2", Subject="Fan"), ["ReplyHasFileName", "r2", "old.txt"], *said("l2", FirstDueDate="2026-05-01"),
                   ["LetterLiesInTray", "l1", "in"], ["LetterLiesInTray", "l2", "in"], ["LetterLiesInTray", "r2", "in"],
                   ["TrayHasLabel", "in", "Incoming"])

        def items(*path):
            page = dict(self.call("resource", list(path)))
            self.assertEqual(page["status"], "200")
            return {name: dict(shown) for name, shown in page["items"] if name}

        def itself(*path):
            return dict(dict(dict(self.call("resource", list(path)))["items"])[""])
        # The first line of the body, no further than an entry has room for. A date that is named for more than the date
        # stands for none, so l2 shows no more than its name.
        pump = {"Text": "Pump", "Subtext": "ada \u2192 ben", "DateText": "2026-03-02T09:30:00Z",
                "MessageText": (body.replace("\n", " "))[:159] + "\u2026"}
        fan = {"Text": "Fan"}
        reply = {"Text": "fan.txt", "Subtext": "ada", "DateText": "2026-03-03T08:00:00Z"}
        # An entry with no text of its own goes by the address that it has.
        self.assertEqual(items("Letter"), {"l1": pump, "r1": {"Text": "ada", "DateText": reply["DateText"]}, "r2": fan})
        # A reply shows what is said of the letter that it is, before what is named less well for it.
        self.assertEqual(items("Reply"), {"r1": reply, "r2": fan})
        # It is so in each list of letters. One that belongs to an entity has the whole of each body, as its page shows it.
        tray = dict(self.call("resource", ["Tray", "in"]))
        self.assertEqual([items(*path) for _, path in tray["links"]], [{"l1": {**pump, "MessageText": body}, "r2": fan}], tray)
        for path in ["Tray"], ["LetterLiesInTray", "l1"]:
            self.assertEqual(items(*path), {"in": {"Text": "Incoming"}})
        # An entity's page says the same of the entity, and which of its facts said it. What a list holds is told by its type.
        self.assertEqual(itself("Tray", "in"), {"Type": "Tray", "Text": "Incoming"})
        self.assertEqual(itself("Letter", "l1"), {"Type": "Letter", "Text": "Pump", "From": "ada", "To": "ben",
                                                  "DateText": pump["DateText"], "MessageText": body})
        # What no text names goes by what it is for.
        self.write("assert", ["RefundIsForAddress", "f1", "ada"])
        self.assertEqual(items("Refund"), {"f1": {"Text": "f1 \u00b7 ada"}})
        self.assertEqual({k: v["Fills"] for k, v in items("Letter", "l1").items() if "Fills" in v},
                         {"LetterHasSubject": "Text", "LetterHasFromAddress": "From", "LetterHasToAddress": "To",
                          "LetterHasLetterBody": "MessageText", "LetterHasTimestamp": "DateText"})
        self.assertEqual((itself("Letter"), itself("LetterLiesInTray.2", "in")),
                         ({"Type": "Letter"}, {"Type": "Letter lies in Tray", "Leads": "Letter"}))

        # The rows of a screen have the same.
        def rows(*path, widths=("master",)):
            panes = dict(self.call("navigate", [], list(path), [[w, 400] for w in widths], ["render:button"], [], [])[2])
            return [{k: v for k, v in dict(row[-1]).items() if k in ("Title", "Subtext", "DateText", "MessageText", "Selected")}
                    for row in panes["master"] if row[0] == "button"]
        shown = lambda item, name: {"Title": item.get("Text", name), **{k: v for k, v in item.items() if k != "Text"}}
        self.assertEqual([r for r in rows("Reply") if r["Title"] in ("fan.txt", "Fan")], [shown(reply, "r1"), shown(fan, "r2")])
        beside = rows("Reply", "r1", widths=("master", "detail"))
        self.assertIn({**shown(reply, "r1"), "Selected": "true"}, beside)

        # A caller sees of an entry what they may read on its page.
        grant = "UserIsAuthorizedForPermissionOnFunction"
        self.write("assert", ["UserIsAuthenticated", "Ada"], [grant, "Ada", "read", "Reply"])
        self.stop_host()
        self.env = dict(self.env, AREST_LOGIN="Ada")
        self.assertEqual(items("Reply"), {"r1": {"Text": "fan.txt"}, "r2": {"Text": "old.txt"}})
        self.write("assert", [grant, "Ada", "read", "Letter"], [grant, "Ben", "read", "LetterHasToAddress"])
        self.assertEqual(items("Reply"), {"r1": {k: v for k, v in reply.items() if k != "Subtext"}, "r2": fan})

    def test_an_entitys_page_shows_its_fields(self):
        self.write("assert", *(["LetterHas" + k, "l1", v] for k, v in {
                       "Subject": "Pump", "FromAddress": "ada", "ToAddress": "ben", "LetterBody": "It is loud.",
                       "Timestamp": "2026-03-02T09:30:00Z"}.items()),
                   ["ReplyHasFileName", "l1", "fan.txt"], ["LetterLiesInTray", "l1", "in"], ["TrayHasLabel", "in", "Incoming"],
                   ["RefundIsForAddress", "f1", "ada"])

        def fields(*path):
            return {name: dict(said) for name, said in dict(self.call("resource", list(path))).get("fields", [])}

        def said(*path, parts=("Text", "Type", "Value")):
            return {name: tuple(f[p] for p in parts if p in f) for name, f in fields(*path).items()}
        # What identifies the letter comes first, then each field by the noun of its value, or by the word bound to that.
        self.assertEqual(list(said("Letter", "l1").items()), [
            ("", ("Letter Id", "Letter Id", "l1")), ("LetterHasSubject", ("Subject", "Subject", "Pump")),
            ("LetterHasFromAddress", ("From Address", "Address", "ada")), ("LetterHasToAddress", ("To Address", "Address", "ben")),
            ("LetterHasLetterBody", ("Letter Body", "Letter Body", "It is loud.")),
            ("LetterHasTimestamp", ("Timestamp", "Timestamp", "2026-03-02T09:30:00Z")),
            ("Reply", ("Reply", "Reply")), ("LetterLiesInTray", ("Tray", "Tray"))])
        self.assertEqual(fields("Letter", "l1")["LetterHasLetterBody"]["Control"], "textarea")
        # A field of many values says where they are, and the entity as another of its types is led to in the same way.
        self.assertEqual(said("Letter", "l1", parts=["List"])["LetterLiesInTray"], (["LetterLiesInTray", "l1"],))
        self.assertEqual(said("Letter", "l1", parts=["List"])["Reply"], (["Reply", "l1"],))
        self.assertEqual(said("Tray", "in"), {"": ("Name", "Name", "in"), "TrayHasLabel": ("Label", "Label", "Incoming"),
                                              "LetterLiesInTray.2": ("Letter", "Letter")})
        # A page of anything else has none.
        self.assertEqual((fields("Letter"), fields("LetterLiesInTray", "l1"), fields()), ({}, {}, {}))
        # The form that edits the letter calls its fields the same.
        [update] = [dict(c) for c in dict(self.call("resource", ["Letter", "l1"]))["commands"] if dict(c)["operation"] == "update"]
        named = said("Letter", "l1", parts=["Text"])
        self.assertEqual([(name, (label,)) for name, label, *_ in update["fields"] if name in named],
                         [(name, text) for name, text in named.items() if name.startswith("LetterHas")])
        # A caller sees the fields that they may read.
        grant = "UserIsAuthorizedForPermissionOnFunction"
        self.write("assert", ["UserIsAuthenticated", "Ada"], [grant, "Ada", "read", "Letter"], [grant, "Ben", "read", "LetterHasToAddress"])
        self.stop_host()
        self.env = dict(self.env, AREST_LOGIN="Ada")
        self.assertEqual(list(fields("Letter", "l1")),
                         ["", "LetterHasSubject", "LetterHasFromAddress", "LetterHasLetterBody", "LetterHasTimestamp"])

    def test_the_pages_of_one_entity_are_led_to_by_their_grants(self):
        # A subtype with a table of its own and its supertype have a page each for one entity. Each leads to the other
        # for a caller who may read it, and not for one who may not.
        grant = "UserIsAuthorizedForPermissionOnFunction"
        self.write("assert", ["ForeignBatchHasCustomsCode", "b4", "7208"], ["UserIsAuthenticated", "Ada"],
                   [grant, "Ada", "read", "Foreign Batch"])
        self.stop_host()
        self.env = dict(self.env, AREST_LOGIN="Ada")

        def leads(*path):
            page = dict(self.call("resource", list(path)))
            return page["status"], [address for _, address in page["links"]]
        foreign, batch = ["ForeignBatch", "b4"], ["Batch", "b4"]
        self.assertEqual((leads(*foreign), leads(*batch)), (("200", []), ("403", [])))
        self.write("assert", [grant, "Ada", "read", "Batch"])
        self.assertEqual((leads(*foreign), leads(*batch)), (("200", [batch]), ("200", [foreign])))

    def test_every_link_leads_to_a_page(self):
        self.write("assert", ["TicketIsInBatch", "t1", "b1"], ["TicketWaitsAtDesk", "t1", "side"], ["ClerkStampsBatch", "ann", "b1"],
                   ["DeskIsInRoom", "back", "12"], ["WatchGuardsGateMarkOnShiftDay", "red", "north", "Monday"])
        # From what the app starts with, and from the metamodel's own list of functions.
        seen, dead = {(), ("Function",)}, []

        # The pages are many tens of thousands, so several hosts of the store read them side by side.
        def visited(host, share):
            pages = []
            for path, source in share:
                page = dict(host.call("resource", list(path)))
                pages.append((path, source, page["status"], page["links"] + page.get("references", [])))
            return pages
        hosts = [self] + [type(self)(self._testMethodName) for _ in range(3)]
        for host in hosts[1:]:
            host.store, host.host = self.store, None
            self.addCleanup(host.stop_host)
        left = [(path, ()) for path in seen]
        with ThreadPoolExecutor(len(hosts)) as pool:
            while left:
                shares = [left[i:8000:len(hosts)] for i in range(len(hosts))]
                left = left[8000:]
                for path, source, status, addresses in chain.from_iterable(pool.map(visited, hosts, shares)):
                    if status != "200":
                        dead.append((path, source))
                    for _, address in addresses:
                        if tuple(address) not in seen:
                            seen.add(tuple(address))
                            left.append((tuple(address), path))
        kinds = {path[0]: (path, source) for path, source in dead}
        self.assertEqual(kinds, {}, f"{len(dead)} of {len(seen)} addresses lead nowhere")
        self.assertLessEqual({("Desk", "side"), ("Room", "12"), ("Predicate", "pTicketIsInBatch")}, seen)

    def test_a_first_fact_is_entered_in_its_list(self):
        self.write("assert", ["BatchIsHeavy", "b1"], ["BatchIsHeavy", "b3"],
                   ["ObjectTypeInstanceIsInstanceOfObjectType", "b3", "Sealed Batch"])

        def page(*path):
            return dict(self.call("resource", list(path)))

        def submit(command, *values):
            answer = dict(self.call("submit", *command["submit"][1:], list(values)))
            return answer["outcome"], answer["path"]
        stamps, opens = "ClerkStampsBatch.2", "ClerkOpensSealedBatch.2"
        # An entity leads to each list that its facts are entered in, while it is empty too, by the types that it is of.
        self.assertEqual(page("Batch", "b1")["links"], [[stamps, [stamps, "b1"]]])
        self.assertCountEqual(page("Batch", "b3")["links"], [[stamps, [stamps, "b3"]], [opens, [opens, "b3"]]])
        empty = page(stamps, "b1")
        self.assertEqual((empty["status"], empty["links"]), ("200", []))
        self.assertEqual([page(*path)["status"] for path in ([stamps, "b2"], [opens, "b1"], [opens, "b3"])], ["404", "404", "200"])
        # The first is entered there, and the entity is in its role already.
        [command] = map(dict, empty["commands"])
        self.assertEqual(command["fields"], [["2", "Batch", "b1", "T"], ["1", "Clerk", "", "T"]])
        # A new fact leads back to the entity that it was entered for.
        self.assertEqual(submit(command, ["2", "b1"], ["1", "Ann"]), ("committed", ["Batch", "b1"]))
        self.assertEqual(page(stamps, "b1")["links"], [["Ann", [stamps, "b1", "Ann"]]])
        # The fact is changed and deleted from there as from its table's page.
        change, delete = map(dict, page(stamps, "b1", "Ann")["commands"])
        self.assertEqual(submit(change, ["2", "b1"], ["1", "Bob"]), ("committed", ["ClerkStampsBatch", "Bob", "b1"]))
        self.assertEqual(self.call("query", "ClerkStampsBatch"), [["Bob", "b1"]])
        delete = dict(page(stamps, "b1", "Bob")["commands"][1])
        self.assertEqual(submit(delete), ("committed", ["ClerkStampsBatch"]))
        self.assertEqual(page(stamps, "b1")["links"], [])
        # A value of a type without a table is found in the facts alone, so its list is there with the first of them.
        guards = "WatchGuardsGateMarkOnShiftDay"
        self.write("assert", [guards, "red", "north", "Monday"])
        self.assertEqual(page(guards, "red")["links"], [["north", [guards, "red", "north"]]])
        self.assertEqual(page(guards, "red", "north")["links"], [["Monday", [guards, "red", "north", "Monday"]]])
        self.assertEqual(page(guards, "red", "south")["status"], "404")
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

    def test_a_guard_is_asked_over_what_the_event_finds(self):
        # A courier who is booked is not free, so the event of the step denies its own guard.
        booked, trained = "CourierIsBooked", "CourierIsTrained"
        self.write("assert", [trained, "Bob"])
        answer = dict(self.call(*self.offered("Bob")["reserve"]["submit"], []))
        self.assertEqual((answer["status"], answer["state"]), ("200", "reserved"))
        self.stands("Bob", "reserved", "reserve")
        # What is said with the event is there when it arrives.
        self.write("assert", [booked, "Eve"], [trained, "Eve"])
        self.stands("Eve", "reserved", "reserve")
        self.assertNotIn("reserve", self.offered("Una"))
        self.write("assert", [booked, "Una"])
        self.stands("Una", "dropped", "drop")
        self.assertEqual(self.call("verify"), "T")

    def test_a_withdrawn_trigger_takes_the_last_step_back(self):
        order = ["Order", "o1"]
        self.write("assert", [PLACED, "o1"], [NOTE, "o1", "first"])
        # A row replaced with what it held states no event, and takes none back.
        self.write("replace", order, [PLACED, "T"], [NOTE, "second"])
        self.stands("o1", "placed", "place")
        self.write("retract", order, [PLACED, "T"])
        self.stands("o1", "draft")
        self.assertEqual(self.call("facts"), [[NOTE, "o1", "second"]])
        self.write("assert", [PLACED, "o1"], [REVIEWED, "o1"])
        # The trigger of an earlier step can go, and the order stays where it is.
        self.write("retract", order, [PLACED, "T"])
        self.stands("o1", "checked", "place", "check")
        self.write("retract", order)
        self.assertEqual(self.facts("o1"), {})
        self.write("assert", [NOTE, "o1", "again"])
        self.stands("o1", "draft")
        self.assertEqual(self.call("verify"), "T")

    def test_an_instance_that_stays_stands_where_it_stood(self):
        # A locker is filed by its parcels alone, and what parcel is in it is a fact that a rule can give too.
        within = "ParcelIsInLocker"
        self.write("assert", [within, "p1", "l1"], [within, "p2", "l1"], ["ParcelIsBulky", "p2"])
        self.stands("l1", "closed", "close locker")
        # One parcel goes, or goes to another locker, and the other one keeps the first locker as it was.
        self.write("retract", ["Parcel", "p1"], [within, "l1"])
        self.stands("l1", "closed", "close locker")
        self.write("assert", [within, "p3", "l1"])
        self.call("assert", [[within, "p3", "l2"]], [[within, "p3", "l1"]])
        self.stands("l1", "closed", "close locker")
        self.stands("l2", "empty")
        # With its last parcel the locker goes, and its Status with it.
        self.write("retract", ["Parcel", "p2"])
        self.assertEqual(self.facts("l1"), {})
        self.write("assert", [within, "p1", "l1"])
        self.stands("l1", "empty")
        self.assertEqual(self.call("verify"), "T")

    def test_a_rule_gives_a_trigger(self):
        self.write("assert", [REFUNDED, "o1"])
        self.stands("o1", "draft")
        self.write("assert", [PLACED, "o2"])
        self.write("assert", [REFUNDED, "o2"])
        self.stands("o2", "cancelled", "place", "cancel")
        self.write("assert", [PLACED, "o3"], [REFUNDED, "o3"])
        self.stands("o3", "cancelled", "place", "cancel")
        # What rules conclude in a write is judged after what the write states, so the review comes first.
        self.write("assert", [PLACED, "o4"])
        self.write("assert", [REVIEWED, "o4"], [REFUNDED, "o4"])
        self.stands("o4", "checked", "place", "check")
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
        # The readings gain a fact type, so the store is changed in place.
        orders = self.root / "package" / "orders.md"
        self.addCleanup(orders.write_text, MODEL, encoding="utf-8")
        orders.write_text(MODEL + "\nOrder is boxed.\n", encoding="utf-8")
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
        self.assertEqual((take["to"], take["fields"]), ("taken", [["1", "Clerk", "Ann"]]))
        self.assertEqual(dict(self.call(*take["submit"], [["1", "Bob"]]))["outcome"], "refused")
        self.assertEqual(dict(self.call(*take["submit"], []))["state"], "taken")
        self.assertEqual(self.facts("Ann")[TAKEN], [["Ann", "t1"]])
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

    def test_a_compile_leaving_each_override_to_its_definition_fills_the_same_store(self):
        """What the host answers itself while it compiles (metamodel/resolution.md) it answers as the definition does."""
        plain = self.root / "plain"
        with mock.patch.dict(type(self).env, AREST_NO_OVERRIDE="1"):
            self.build(plain, limit=900)
        def said(store):
            with closing(sqlite3.connect(store / "store.db")) as db:
                return list(db.iterdump())
        self.assertEqual(said(plain), said(self.base))


class Callers(unittest.TestCase):
    rpc = effects.Effects.rpc
    call = effects.Effects.call
    facts = effects.Effects.facts
    stop_host = effects.Effects.stop_host
    setUp = defaults.Defaults.setUp
    build = classmethod(defaults.Defaults.build.__func__)
    offered = Moves.offered
    setUpClass = classmethod(lambda cls: compiled(cls, "callers", cases=CASES))

    def test_the_caller_does_it_unless_another_is_given(self):
        def sign_in(name):
            self.stop_host()
            self.env = {**self.env, "AREST_LOGIN": name}

        # An account that no clerk has determines none.
        sign_in("u-8")
        accept = self.offered("c1")["accept"]
        self.assertEqual(accept["fields"], [["1", "Lead"], ["3", "Reason"]])
        answer = dict(self.call(*accept["submit"], [["3", "urgent"]]))
        self.assertEqual((answer["status"], answer["state"]), ("422", "waiting"))
        # A lead is a clerk, and the caller's account is of one clerk.
        sign_in("u-7")
        accept = self.offered("c1")["accept"]
        self.assertEqual(accept["fields"], [["1", "Lead", "ann@example.com"], ["3", "Reason"]])
        panes = dict(self.call("navigate", [], ["Case", "c1"], [["master", 400]], ["render:textbox"], [], [])[2])
        # Who the caller determines is not asked for.
        boxes = [dict(row[5]) for row in panes["master"] if row[0] == "textbox"]
        self.assertEqual([(b["Label"], b.get("Text")) for b in boxes if b.get("SubmitGroup") == "accept"],
                         [("Reason (required)", None)])
        self.assertEqual(dict(self.call(*accept["submit"], []))["status"], "422")
        answer = dict(self.call(*accept["submit"], [["3", "urgent"]]))
        self.assertEqual((answer["outcome"], answer["state"]), ("committed", "accepted"))
        self.assertEqual(self.facts("c1")["LeadAcceptsCaseForReason"], [["ann@example.com", "c1", "urgent"]])
        close = self.offered("c1")["close"]
        self.assertEqual(close["fields"], [["1", "User", "u-7"]])
        self.assertEqual(dict(self.call(*close["submit"], [["1", "u-8"]]))["state"], "done")
        self.assertEqual(self.facts("c1")["UserClosesCase"], [["u-8", "c1"]])


if __name__ == "__main__":
    unittest.main()
