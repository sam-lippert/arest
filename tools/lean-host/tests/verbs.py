"""What a store does when it is asked, beside holding facts and answering for them: it numbers what is created without
an id, states a trigger again that came before its time, and says a constraint in the words of the readings.

Run python -B tests/verbs.py after building readings-census and the Java host. AREST_TEST_HOST names another host.
"""

import unittest

import defaults
import effects
import toolbox

READINGS = """# What is asked at a desk

Ticket(.Ticket Nr) is an entity type.
Ticket Nr is a value type.
  The data type of Ticket Nr is autoCounter.
Urgent Ticket is a subtype of Ticket.
Person(.Name) is an entity type.

Ticket was opened by Person.
  Each Ticket was opened by exactly one Person.
Ticket follows Ticket.
  Each Ticket follows at most one Ticket.
Person watches Ticket.
Ticket is answered.
Ticket is closed.
Ticket is paid.
It is obligatory that each Ticket is paid.

State Machine Definition 'Ticket' is for Object Type 'Ticket'.
Status 'Open' is initial in State Machine Definition 'Ticket'.
Transition 'answer' is defined in State Machine Definition 'Ticket'.
Transition 'answer' is from Status 'Open'.
Transition 'answer' is to Status 'Answered'.
Transition 'answer' is triggered by Event Type 'Ticket is answered'.
Transition 'close' is defined in State Machine Definition 'Ticket'.
Transition 'close' is from Status 'Answered'.
Transition 'close' is to Status 'Closed'.
Transition 'close' is triggered by Event Type 'Ticket is closed'.
"""
OPENED, FOLLOWS, WATCHES = "TicketWasOpenedByPerson", "TicketFollowsTicket", "PersonWatchesTicket"
STATUS = "ObjectTypeInstanceIsCurrentlyInStatus"


class Verbs(unittest.TestCase):
    rpc, call, stop_host = effects.Effects.rpc, effects.Effects.call, effects.Effects.stop_host
    build = classmethod(defaults.Defaults.build.__func__)
    packaged, compiled = toolbox.Toolbox.packaged, toolbox.Toolbox.compiled

    def setUp(self):
        self.compiled(READINGS)

    def opened(self, by):
        """The Tickets that a Person opened."""
        return sorted((t for t, p in self.call("query", OPENED) if p == by), key=int)

    def test_the_next_number(self):
        def create(kind, by, nr="", **more):
            answer = self.call("create", {kind: nr, OPENED: by, **more})
            self.assertIn(answer[0], ("committed", "committed_with_violations"), answer)
            return self.opened(by)
        self.assertEqual(create("Ticket", "ann"), ["1"])
        self.assertEqual(create("Ticket", "ann"), ["1", "2"])
        # one that is named keeps its name, and the next goes on from it
        self.assertEqual(create("Ticket", "bob", "40"), ["40"])
        self.assertEqual(create("Ticket", "cy"), ["41"])
        # a number that is held in any role is held
        self.assertEqual(self.call("assert", [[WATCHES, "ann", "70"], [OPENED, "70", "hal"]])[0], "committed")
        self.assertEqual(create("Ticket", "dee"), ["71"])
        # the instances of a subtype are numbered with the others
        self.assertEqual(create("UrgentTicket", "eve", TicketIsPaid="T"), ["72"])
        # a word is no number, and is passed over
        self.call("create", {"Ticket": "x9", OPENED: "fay"})
        self.assertEqual(create("Ticket", "gus"), ["73"])

    def test_the_next_number_of_a_form(self):
        page = dict(self.call("resource", ["Ticket"]))
        [offer] = [dict(c) for c in page["commands"] if dict(c)["operation"] == "create"]
        key = offer["fields"][0]
        self.assertEqual(key, ["id", "Ticket", "", "F"])
        self.assertEqual(dict(dict(offer["design"])["id"])["Placeholder"], "next number")
        for nr in "1", "2":
            [_, path, operation, witness] = offer["submit"]
            filled = [[f[0], "ann" if f[0] == OPENED else ""] for f in offer["fields"]]
            answer = dict(self.call("submit", path, operation, witness, filled))
            self.assertEqual([answer["status"], answer["path"]], ["200", ["Ticket", nr]], answer)
        self.assertEqual(self.opened("ann"), ["1", "2"])

    def test_a_trigger_that_came_early(self):
        def status(ticket):
            return dict(self.call("query", STATUS)).get(ticket)
        for ticket in "1", "2":
            self.call("create", {"Ticket": ticket, OPENED: "ann", "TicketIsClosed": "T"})
            self.call("assert", [["TicketIsAnswered", ticket]])
            self.assertEqual(status(ticket), "Answered")
        self.assertEqual(self.call("replay", "1")[0], "committed")
        self.assertEqual([status("1"), status("2")], ["Closed", "Answered"])
        # what has moved it is not stated again, so it stays where it is
        self.assertEqual(self.call("replay", ["1", "2"])[0], "committed")
        self.assertEqual([status("1"), status("2")], ["Closed", "Closed"])
        before = sorted(map(str, self.call("facts")))
        self.assertEqual(self.call("replay", ["1", "2", "nobody"])[0], "committed")
        self.assertEqual(sorted(map(str, self.call("facts"))), before)

    def test_the_diagram(self):
        root = dict(self.call("resource", []))
        self.assertIn(["Diagram", ["diagram"]], root["references"])
        page = dict(self.call("resource", ["diagram"]))
        self.assertEqual([page["status"], page["kind"], page["path"]], ["200", "diagram", ["diagram"]])
        # a Ticket is opened by one Person, so it stands below. What it is to itself puts it below nothing
        # and a Person, of whom nothing more is said, has no list
        self.assertEqual(page["links"], [["Ticket", ["Ticket"]]])
        self.assertEqual(page["facts"], [["0", "Person", []],
                                         ["1", "Ticket", ["Ticket was opened by Person", "Ticket follows Ticket"]]])
        drawn = str(self.call("navigate", [], ["diagram"], [["master", "400"]], [], [], []))
        places = [drawn.index(text) for text in ("'Rank 0'", "'Person'", "'Rank 1'", "'Ticket'", "'Ticket was opened by Person · Ticket")]
        self.assertEqual(places, sorted(places))

    def test_a_constraint_in_words(self):
        names = [c for c, _ in self.call("query", "ConstraintIsOfConstraintType")]
        said = {c: self.call("verbalize", c) for c in names if c.startswith("Ticket") or c.startswith("p" + "Ticket")}
        told = {t for t in said.values() if isinstance(t, str)}
        self.assertLessEqual({"Each Ticket was opened by exactly one Person.", "Each Ticket follows at most one Ticket.",
                              "It is obligatory that each Ticket is paid."}, told, said)
        self.assertEqual(self.call("verbalize", "nothing"),
                         ["refused", [["no sentence says a constraint of this name", "nothing"]]])
        # a refusal says it in the same words
        self.assertEqual(self.call("assert", [["TicketIsAnswered", "9"]])[1][0][0],
                         "Each Ticket was opened by exactly one Person.")


if __name__ == "__main__":
    unittest.main(verbosity=2)
