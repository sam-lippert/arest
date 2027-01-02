"""Check what the census declares for one reading at a time.

Run python -B tools/lean-host/tests/reader.py after lake build readings-census. Each case names a sentence by what it
declares, never by a number the compiler gives out. The metamodel is read with every sample, since it declares the
relations a sample's declarations are facts of.
"""

import json
import os
import subprocess
import unittest
from collections import defaultdict
from pathlib import Path
from uuid import uuid4

HOST = Path(__file__).resolve().parents[1]
BUILD = HOST / ".lake" / "build"
CENSUS = BUILD / "bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
METAMODEL = HOST.parents[1] / "metamodel"
ENV = {k: v for k, v in os.environ.items() if not k.startswith("CENSUS_")}

SAMPLE = """Person(.id) is an entity type.
Email is a value type.
Person has first- given Email.
Person is open-world.
Person is of schema:Thing.
Person is machine-decidable. *
* Person is machine-decidable if that Person is open-world.

Parcel(.id) is an entity type.
Dispatch(.id) is an entity type.
Dispatch concerns Parcel / Parcel receives Dispatch.
Person packs Parcel.
Each Person packs at most one Parcel.
Each Dispatch concerns exactly one Parcel.
Each Dispatch concerns exactly one Parcel.
Each Parcel receives at most one Dispatch.

Document(.id) is an entity type.
Document is filed.
* Each Draft is a Document that is filed.
Report is a subtype of Document.
Report has Author / Author writes Report.
Author(.id) is an entity type.

Ticket(.id) is an entity type.
Ticket is filed.
Ticket is open. *
Ticket is accepted. +
Ticket is archived.
* Ticket is open iff that Ticket is filed.
+ Ticket is accepted if that Ticket is filed.
+ Ticket is accepted if that Ticket is archived.
Ticket is active. *
Ticket is active.
Ticket is queued. +
Ticket is queued. *
Ticket is queued. +
Ticket is selected.
* Ticket is selected iff that Ticket is active.
+ Ticket is queued if that Ticket is active.
Ticket is counted.
Ticket is checked.
If some Ticket is counted then that Ticket is checked.
Ticket is undelivered. *
* Ticket is undelivered if it is not true that that Ticket is filed.

Message(.id) is an entity type.
Message responds to Message.
Message relates Message to Message.
Message is answered. *
* Message1 is answered if some Message2 responds to that Message1.
Message is circular. *
* Message is circular iff that Message responds to that Message.
Message introduces Message. *
* Message1 introduces Message2 if Message1 relates that Message1 to some Message2.
Message reaches Message. *
* Message1 reaches Message2 if Message1 responds to Message2.
* Message1 reaches Message3 if Message1 reaches Message2 and Message2 reaches Message3.
Message precedes Message.
If Message1 precedes Message2 and Message2 precedes Message3 then Message1 precedes Message3.

Student is a value type.
Subject is a value type.
Final Enrollment(.Student, .Subject) is an entity type.
Final Enrollment has alternate- Subject.
Seating(.Student, .Subject) is an entity type.
Seating has first- listed Subject.
Subject identifies Seating.

Mark(.id) is an entity type.
Place is a value type.
Sentence(.id) is an entity type.
Mark has Place in Sentence / Sentence has Mark at Place.
Each Sentence, Place combination occurs at most once in the population of Mark has Place in Sentence.
Each Mark, Sentence combination occurs at most once in the population of Mark has Place in Sentence.
Each Mark has some Place in some Sentence.
Mark precedes Mark in Sentence.
Each Mark, Mark combination occurs at most once in the population of Mark precedes Mark in Sentence.
Mark is part of Sentence.
In each population of Mark is part of Sentence, each Mark, Sentence combination occurs at most once.
Membership objectifies "Mark is part of Sentence".

Blueprint(.id) is an entity type.
Blueprint replaces Blueprint.
Each Blueprint replaces at most one Blueprint.
For each Blueprint, at most one Blueprint replaces that Blueprint.
Blueprint amends Blueprint.
Each Blueprint amends at most one Blueprint.
For each Blueprint, exactly one Blueprint amends that Blueprint.
Blueprint extends Blueprint.
Each Blueprint extends at most one Blueprint.
For each Blueprint, some Blueprint extends that Blueprint.

Line(.id) is an entity type.
Order(.id) is an entity type.
Number is a value type.
Warehouse(.id) is an entity type.
Order includes Line / Line belongs to Order.
Line has Number.
Line ships from Warehouse.
For each Order, Number and Warehouse, at most one Line belongs to that Order and has that Number and ships from that Warehouse.

Company(.id) is an entity type.
City(.id) is an entity type.
Person lives in City.
Person works for Company.
Company is located in City.
Person works for some Company and that Company is located in that City iff that Person lives in some City.

Amount is a value type.
Total is a value type.
Company employs Person.
Person earns Amount.
Company has Total. *
* Company1 has Total iff Total is the sum of Amount1 where Company1 employs Person1 and Person1 earns Amount1.

Paint(.id) is an entity type.
Pigment is a value type.
Hue is a subtype of Pigment.
Scarlet is a subtype of Hue.
The possible values of Pigment are 'red', 'λ, blue', 'O''Brien', 'red', '#', ''.
The possible values of Pigment are '#', 'red', 'λ, blue', 'O''Brien', ''.
Grade is a value type.
The possible values of Grade are 1, 2.
Pigment is visible.
Paint has Hue.
Paint mixes Pigment with Scarlet.
Paint changes Scarlet to Hue at Pigment.
Paint has color- Pigment. *
* Paint has color- Pigment if that Paint has that Hue and that Hue is that Pigment.

Lamp(.id) is an entity type.
Move(.id) is an entity type.
Lamp is special.
Lamp is ordinary.
Move is from Lamp.
Move is to Lamp.
For each Lamp, some Move is from that Lamp or some Move is to that Lamp.
For each Lamp, at most one of the following holds: that Lamp is ordinary; that Lamp is special.
Lamp is broken.
It is impossible that some Lamp is broken.

Parade(.id) is an entity type.
Parade is announced.
Parade is cancelled.
Parade is routed.
Parade is under way.
Parade is led by Person.
Parade passes Place.
If some Parade is announced then that Parade is not cancelled.
Each Parade that is not routed is not under way.
It is impossible that some Parade passes no Place.
Parade is leaderless. *
* Parade is leaderless iff that Parade is led by no Person.
Parade is public.
Parade is not public.
Parade is private. *
* Parade is private iff that Parade is not public.
"""


# What a constraint in other words says: declarations for the sentences of both columns, then each sentence as NORMA,
# Halpin or Curland says it (the metamodel's patterns "in other words") beside the one it is read as.
WORDED = """Country(.code) is an entity type.
Academic(.name) is an entity type.
Professor is an entity type.
Teacher is an entity type.
Tutor is an entity type.
Trainer is an entity type.
Subject(.code) is an entity type.
Person(.name) is an entity type.
Parent is an entity type.
Grandparent is an entity type.
Hour(.code) is an entity type.
Activity(.code) is an entity type.
Room(.nr) is an entity type.
Row(.nr) is an entity type.
Plane(.nr) is an entity type.
Seat(.id) is an entity type.
Bench(.id) is an entity type.
Desk(.id) is an entity type.
Letter is a value type.
Price is a value type.
Cost is a value type.
Course(.code) is an entity type.
Order(.nr) is an entity type.
Date(.ymd) is an entity type.
Parcel(.nr) is an entity type.
Weight is a value type.
Width is a value type.
Area(.name) is an entity type.
Pet(.name) is an entity type.
Cat is a subtype of Pet.
Dog is a subtype of Pet.
Widow is a subtype of Person.
Academic teaches Subject.
Academic teaches Course.
Person is a parent of Person.
Person is a husband of Person.
Person is a wife of Person.
Person was born in Country / the birth of Person occurred in Country.
Person visited Country.
Person avoids Country.
Person smokes.
Person is old.
Person is cancer prone.
Person is employed.
Person is self-employed.
Person is insured.
Person passed Course.
Person enrolled in Course.
Person authored Course.
Person reviewed Course.
Person knows Person.
Room at Hour is booked for Activity.
Seat is in Row.
Seat has Letter.
Row contains Bench.
Bench has Letter.
Desk is in Row.
Desk has Letter.
Desk is of Plane.
Order was placed on Date.
Order has Price.
Order has Cost.
Parcel has Weight.
Parcel has Width.
Parcel is labelled.
Area contains Area.
Area precedes Area.
Area borders Area.
Pet has Weight.
Member(.nr) is an entity type.
Patron is a subtype of Member.
Hall(.nr) is an entity type.
Member is active.
Member is on leave.
Member is listed.
Member is anonymous.
Member is present.
Member is excused.
Member is waiting.
Member books Hall.
Member sponsors Hall.
Member tours Hall.
Member reviews Hall.
Member recommends Hall.
Hall is lit.
Hall is open.
Hall is hired.
Hall is clean.
"""
WORDS = [
    ("Country is independent (it may have instances that play no other roles).", "Country is independent."),
    ("Each Professor is an instance of Academic.", "Professor is a subtype of Academic."),
    ("Each Tutor is both a Teacher and a Professor.", "Tutor is a subtype of Teacher.\nTutor is a subtype of Professor."),
    ("* Each Trainer is both a Teacher and a Professor.",
     "Trainer is a subtype of Teacher.\nTrainer is a subtype of Professor.\n* Each Trainer is a Teacher that is some "
     "Professor."),
    ("*Each Teacher is by definition some Academic that teaches some Subject.",
     "* Each Teacher is an Academic that teaches some Subject."),
    ("*Each Parent is by definition some Person who is a parent of some Person.",
     "* Each Parent is a Person that is a parent of some Person."),
    ("* Each Widow is a Person who is old.", "* Each Widow is a Person that is old."),
    ("+Each derived Grandparent is by definition some Person that is a parent of some Parent.",
     "+ Each Grandparent is a Person that is a parent of some Parent."),
    ("It is necessary that each Person was born in some Country.", "Each Person was born in some Country."),
    ("For each Person, the birth of that Person occurred in at most one Country.",
     "Each Person was born in at most one Country."),
    ("Each Person who smokes is cancer prone.", "Each Person that smokes is cancer prone."),
    ("Each Hour, Activity combination is unique in the population of Room at Hour is booked for Activity.",
     "Each Hour, Activity combination occurs at most once in the population of Room at Hour is booked for Activity."),
    ("It is impossible that the same Person, Country combination occurs more than once in the population of Person "
     "visited Country.",
     "Each Person, Country combination occurs at most once in the population of Person visited Country."),
    ("It is impossible that the same Person, Country combination occurs more than once in the same population of Person "
     "avoids Country.",
     "Each Person, Country combination occurs at most once in the population of Person avoids Country."),
    ("Context: Seat is in Row; Seat has Letter. In this context, each Row, Letter combination is associated with at most "
     "one Seat.", "For each Row and Letter, at most one Seat is in that Row and has that Letter."),
    ("Context: Row contains Bench; Bench has Letter.\nIn this context, each Row, Letter combination is associated with at "
     "most one Bench.", "For each Letter and Row, at most one Bench has that Letter and that Row contains that Bench."),
    ("Context: Desk is in Row; Desk has Letter; Desk is of Plane. In this context, each Row, Letter, Plane combination is "
     "associated with at most one Desk.",
     "For each Row, Letter and Plane, at most one Desk is in that Row and has that Letter and is of that Plane."),
    ("It is impossible that any Order was placed on no Date.", "Each Order was placed on some Date."),
    ("For each Course, it is impossible that no Person enrolled in that Course.",
     "For each Course, some Person enrolled in that Course."),
    ("It is impossible that some Person participates in none of the following: that Person is employed; that Person is "
     "self-employed.", "For each Person, at least one of the following holds: that Person is employed; that Person is "
     "self-employed."),
    ("For each Order, it is impossible that that Order was placed on more than one Date.",
     "Each Order was placed on at most one Date."),
    ("It is impossible that the same Parcel has more than one Weight.", "Each Parcel has at most one Weight."),
    ("For each Person1, at most one Person2 is a husband of that Person1.",
     "For each Person, at most one Person is a husband of that Person."),
    ("For each Person1, some Person2 is a parent of that Person1.",
     "For each Person, some Person is a parent of that Person."),
    ("For each Person1, it is forbidden that more than one Person2 is a wife of that Person1.",
     "It is obligatory that for each Person, at most one Person is a wife of that Person."),
    ("For each Course, it is forbidden that more than one Academic teaches that Course.",
     "It is obligatory that for each Course, at most one Academic teaches that Course."),
    ("Person passed Course only if Person enrolled in Course.", "Person enrolled in Course if Person passed Course."),
    ("It is impossible that some Person smokes unless that Person is old.",
     "If some Person smokes then that Person is old."),
    ("It is forbidden that some Person smokes unless that Person is employed.",
     "It is obligatory that if some Person smokes then that Person is employed."),
    ("It is impossible that some Person is self-employed and it is not true that that Person is insured.",
     "If some Person is self-employed then that Person is insured."),
    ("It is obligatory that if some Person smokes then that Person is cancer prone unless that Person is old.",
     "It is obligatory that if some Person smokes and it is not true that that Person is old then that Person is cancer "
     "prone."),
    ("If some Person is old then that Person is employed or that Person is self-employed.",
     "If some Person is old and it is not true that that Person is self-employed then that Person is employed."),
    ("Each Person is employed unless that Person is old.",
     "For each Person, that Person is employed or that Person is old."),
    ("For each Order, that Order has some Price if and only if that Order has some Cost.",
     "That Order has some Price if and only if that Order has some Cost."),
    ("For each Parcel, all or none of the following hold: that Parcel has some Weight; that Parcel has some Width; that "
     "Parcel is labelled.",
     "That Parcel has some Weight if and only if that Parcel has some Width.\nThat Parcel has some Width if and only if "
     "that Parcel is labelled."),
    ("No Person authored and reviewed the same Course.",
     "It is impossible that some Person authored some Course and that Person reviewed that Course."),
    ("It is impossible that some Person that is old is cancer prone.",
     "It is impossible that some Person is old and that Person is cancer prone."),
    ("For each Order, if that Order has some Price and has some Cost then Price is greater than Cost.",
     "For each Order, if that Order has some Price and that Order has some Cost then that Price is greater than that "
     "Cost."),
    ("If some Person smokes and is old then that Person is cancer prone.",
     "If some Person smokes and that Person is old then that Person is cancer prone."),
    ("No Area contains the same Area.", "No Area contains itself."),
    ("Area precedes Area is asymmetric, transitive.",
     "Area precedes Area is asymmetric.\nArea precedes Area is transitive."),
    ("If Person1 knows some Person2 then Person1 knows itself.",
     "If some Person1 knows some Person2 then that Person1 knows that Person1."),
    ("Each Pet is some Cat or is some Dog.",
     "For each Pet, at least one of the following holds: that Pet is a Cat; that Pet is a Dog."),
    ("It is forbidden that the same Parcel has more than one Width.",
     "It is obligatory that each Parcel has at most one Width."),
    ("Each Member is active or that Member is on leave.",
     "For each Member, at least one of the following holds: that Member is active; that Member is on leave."),
    ("Each Patron is listed or is anonymous.",
     "For each Patron, at least one of the following holds: that Patron is listed; that Patron is anonymous."),
    ("For each Patron, that Patron is present or that Patron is excused.",
     "For each Patron, at least one of the following holds: that Patron is present; that Patron is excused."),
    ("It is obligatory that each Patron books some Hall or is waiting.",
     "It is obligatory that for each Patron, at least one of the following holds: that Patron books some Hall; that Patron "
     "is waiting."),
    ("It is impossible that Hall is lit unless that Hall is open.", "If some Hall is lit then that Hall is open."),
    ("It is forbidden that Hall is hired unless that Hall is clean.",
     "It is obligatory that if some Hall is hired then that Hall is clean."),
    ("Each Member that is a Patron sponsors some Hall.", "Each Patron sponsors some Hall."),
    ("If some Member is a Patron then that Member tours some Hall.", "Each Patron tours some Hall."),
    ("It is obligatory that each Member that is a Patron reviews some Hall.",
     "It is obligatory that each Patron reviews some Hall."),
    ("It is obligatory that if some Member is a Patron then that Member recommends some Hall.",
     "It is obligatory that each Patron recommends some Hall."),
    # A role says which fact type it is of, so a sentence that names both says no more.
    ("Function 'weigh' yields Fact Type 'Parcel has Width' with Role 'ParcelHasWidth.2' from JSON Path '$.width'.",
     "Function 'weigh' yields Role 'ParcelHasWidth.2' from JSON Path '$.width'."),
    ("Function 'tell' sends Fact Type 'Parcel has Width' with Role 'ParcelHasWidth.1' to JSON Path 'id'.",
     "Function 'tell' sends Role 'ParcelHasWidth.1' to JSON Path 'id'."),
]


def census(*args):
    return subprocess.run([CENSUS, *args], cwd=BUILD, env=dict(ENV, CENSUS_METAMODEL=str(METAMODEL)),
                          capture_output=True, encoding="utf-8")


def population(text):
    """The facts of the metamodel's relations that a sample's declarations are, and what the census says of the sample."""
    base = BUILD / f"reader-{uuid4().hex}"
    source, rows = base.with_suffix(".md"), base.with_suffix(".json")
    try:
        source.write_text(text, encoding="utf-8")
        done = subprocess.run([CENSUS, "--meanings", METAMODEL, source], cwd=BUILD, capture_output=True, encoding="utf-8",
                              env=dict(ENV, CENSUS_POPULATION=str(rows)))
        if done.returncode:
            raise AssertionError((done.stdout + done.stderr)[-2000:])
        return [(name, tuple(row)) for name, row in json.loads(rows.read_text(encoding="utf-8"))]
    finally:
        source.unlink(missing_ok=True)
        rows.unlink(missing_ok=True)


class Declared(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = defaultdict(list)
        for name, row in population(SAMPLE):
            cls.rows[name].append(row)

    def ordered(self, relation, *prefixes):
        """The first members of an ordering relation, those that start with a prefix, by their ordinals."""
        rows = [(int(n), x) for x, n in self.rows[relation] if x.startswith(prefixes)]
        return [x for _, x in sorted(rows)]

    def spans(self, constraint):
        return {role.rsplit(".", 1)[1] for c, role in self.rows["ConstraintSpan"] if c == constraint}

    def keys(self, fact):
        """The roles each uniqueness constraint of a fact type spans, and its mandatory roles."""
        kinds = {c: k for c, k in self.rows["ConstraintIsOfConstraintType"] if c.startswith(fact + ".")}
        return (sorted("".join(sorted(self.spans(c))) for c, k in kinds.items() if k == "UC"),
                sorted("".join(self.spans(c)) for c, k in kinds.items() if k == "MC"))

    def bound(self, step):
        """The variables of a path or a step, by position."""
        rows = [(int(p), int(v)) for s, v, p in self.rows["PathStepBindsVariableNumberAtPosition"] if s == step]
        return [v for _, v in sorted(rows)]

    def paths(self, name):
        """The role paths of a name in the order they are declared: the kind, what it binds, and each step."""
        reads = dict(self.rows["PathStepReadsFactType"])
        tests = dict(self.rows["PathStepTestsValuesOfObjectType"])
        denied = {s for s, in self.rows["PathStepIsNegated"]}
        kinds, order = dict(self.rows["RolePathHasPathKind"]), dict(self.rows["RolePathHasDeclarationOrder"])
        out = []
        for path in sorted((p for p, n in self.rows["RolePathHasName"] if n == name), key=lambda p: int(order[p])):
            at = dict(self.rows["PathStepHasPosition"])
            steps = sorted((int(at[s]), s) for s, p in self.rows["PathStepIsInRolePath"] if p == path)
            out.append((kinds[path], self.bound(path),
                        [(reads.get(s, tests.get(s)), self.bound(s), s in denied) for _, s in steps]))
        return out

    def comparisons(self, head):
        """The set comparisons that conclude a fact type: the kind and, for each role spanned, its sequence and place."""
        rule = dict(self.rows["DerivationRuleIsProvidedByConstraint"])
        concludes = [rule[r] for r, f in self.rows["DerivationRuleProducesFactType"] if f == head and r in rule]
        kinds = dict(self.rows["ConstraintIsOfConstraintType"])
        sequence = dict(self.rows["ConstraintSpanHasSequenceNumber"])
        place = dict(self.rows["ConstraintSpanHasPosition"])
        return [(kinds[c], [(r, sequence[f"{c}.{r}"], place[f"{c}.{r}"])
                            for d, r in self.rows["ConstraintSpan"] if d == c]) for c in concludes]

    def test_words(self):
        """A bound adjective stays apart from punctuation inside a word."""
        said = dict(self.rows["ReadingHasText"])
        for fact, text in [("PersonHasFirstGivenEmail", "Person has first - given Email"),
                           ("PersonIsOpenWorld", "Person is open-world"),
                           ("PersonIsOfSchema:Thing", "Person is of schema:Thing"),
                           ("PersonIsMachineDecidable", "Person is machine-decidable")]:
            self.assertEqual(said[fact + ".primary"], text)

    def test_repeated_occurrences(self):
        """A constraint stated twice is one constraint that occurs twice, whichever reading states it."""
        pack, subject, other, required = ("PersonPacksParcel.uc.1", "DispatchConcernsParcel.uc.1",
                                          "DispatchConcernsParcel.uc.2", "DispatchConcernsParcel.1.mc")
        about = ("PersonPacksParcel.", "DispatchConcernsParcel.")
        self.assertEqual(self.ordered("ConstraintHasDeclarationOrder", *about), [pack, subject, other, required])
        self.assertEqual(self.ordered("ConstraintOccursAtDeclarationOrder", *about),
                         [pack, subject, subject, other, required, required])

    def test_primaries_and_subtypes(self):
        """The authored fact types come first, then the one a rule says a subtype's members in, then the subtype facts, a
        rule's subtype in the place it is defined."""
        self.assertEqual(self.ordered("FactTypeHasDeclarationOrder", "Document", "Draft", "Report"),
                         ["DocumentIsFiled", "ReportHasAuthor", "DocumentIsDraft", "DraftIsASubtypeOfDocument",
                          "ReportIsASubtypeOfDocument"])
        self.assertEqual(self.ordered("FactTypeIsAssertedAtDeclarationOrder", "Document", "Draft", "Report"),
                         ["DocumentIsFiled", "ReportHasAuthor"])
        self.assertTrue({("Draft", "entity"), ("Report", "entity")} <= set(self.rows["ObjectTypeIsOfObjectKind"]))

    def test_assertions(self):
        """Each declaration and rule of a fact type that can be entered is an occurrence of it, under each mark."""
        self.assertEqual(self.ordered("FactTypeIsAssertedAtDeclarationOrder", "TicketIsFiled", "TicketIsOpen",
                                      "TicketIsAccepted", "TicketIsArchived"),
                         ["TicketIsFiled", "TicketIsAccepted", "TicketIsArchived", "TicketIsAccepted", "TicketIsAccepted"])
        self.assertEqual(self.ordered("FactTypeIsAssertedAtDeclarationOrder", "TicketIsActive", "TicketIsQueued",
                                      "TicketIsSelected"),
                         ["TicketIsActive", "TicketIsQueued", "TicketIsQueued", "TicketIsQueued"])
        marks = {f: m for f, m in self.rows["FactTypeHasDerivationMode"] if f.startswith("Ticket")}
        self.assertEqual((marks["TicketIsOpen"], marks["TicketIsAccepted"]), ("fully-derived", "semi-derived"))

    def test_repeated_players(self):
        """A second mention of a type is the first's object only where the sentence says so."""
        [(kind, spans)] = self.comparisons("MessageIsCircular")
        self.assertEqual((kind, spans), ("EQ", [("MessageRespondsToMessage.1", "1", "1"),
                                                ("MessageRespondsToMessage.2", "1", "1"), ("MessageIsCircular.1", "2", "1")]))
        [(kind, spans)] = self.comparisons("MessageIsAnswered")
        self.assertEqual((kind, spans), ("SS", [("MessageRespondsToMessage.1", "1", "2"),
                                                ("MessageRespondsToMessage.2", "1", "1"), ("MessageIsAnswered.1", "2", "1")]))
        [(kind, spans)] = self.comparisons("MessageIntroducesMessage")
        self.assertEqual([place for role, _, place in spans if role.startswith("MessageRelates")], ["1", "1", "2"])

    def test_recursion(self):
        """A marked recursive join derives, and an unmarked one constrains."""
        self.assertEqual(self.paths("MessageReachesMessage"),
                         [("implication", [1, 2], [("MessageReachesMessage", [1, 3], False),
                                                   ("MessageReachesMessage", [3, 2], False)])])
        self.assertIn("MessageReachesMessage", {f for _, f in self.rows["DerivationRuleProducesFactType"]})
        self.assertNotIn("implication", {kind for kind, _, _ in self.paths("MessagePrecedesMessage")})
        self.assertNotIn("MessagePrecedesMessage", {f for _, f in self.rows["DerivationRuleProducesFactType"]})

    def test_check_and_fill(self):
        """An implication without a mark is checked, and one with a mark supplies its facts."""
        checked = [c for c, r in self.rows["ConstraintSpan"] if r == "TicketIsChecked.1"
                   and ("SS" == dict(self.rows["ConstraintIsOfConstraintType"])[c])]
        self.assertEqual(len(checked), 1)
        self.assertNotIn(checked[0], {c for _, c in self.rows["DerivationRuleIsProvidedByConstraint"]})
        self.assertEqual(self.comparisons("TicketIsOpen"),
                         [("EQ", [("TicketIsFiled.1", "1", "1"), ("TicketIsOpen.1", "2", "1")])])

    def test_denial(self):
        """A rule with only a denied leg ranges over the instances of its type."""
        [(_, _, steps)] = self.paths("TicketIsUndelivered")
        self.assertIn(("TicketIsFiled", [1], True), steps)
        self.assertTrue([s for s in steps if s[0] == "ObjectTypeInstanceIsInstanceOfObjectType" and not s[2]], steps)

    def test_not(self):
        """A clause said with "not" or "no" is the denial of the fact type declared without it, and a consequent so
        denied says what never holds; a fact type declared with "not" is one of its own."""
        self.assertIn(("prohibition", [1], [("ParadeIsAnnounced", [1], False), ("ParadeIsCancelled", [1], False)]),
                      self.paths("ParadeIsAnnounced"))
        sequence = {span: n for span, n in self.rows["ConstraintSpanHasSequenceNumber"] if span.startswith("ParadeIsRouted")}
        self.assertEqual(sequence, {"ParadeIsRouted.comparison.1.ParadeIsUnderWay.1": "1",
                                    "ParadeIsRouted.comparison.1.ParadeIsRouted.1": "2"})
        self.assertEqual(self.keys("ParadePassesPlace"), ([], ["1"]))
        self.assertIn(("ParadeIsLedByPerson", [1, 2], True), self.paths("ParadeIsLeaderless")[0][2])
        self.assertEqual(self.comparisons("ParadeIsPrivate"),
                         [("EQ", [("ParadeIsNotPublic.1", "1", "1"), ("ParadeIsPrivate.1", "2", "1")])])

    def test_compound_reference(self):
        """Each part of a compound reference scheme is its plain reading, on whichever side the entity stands."""
        for fact, keys in [("FinalEnrollmentHasStudent", (["1"], ["1"])), ("FinalEnrollmentHasSubject", (["1"], ["1"])),
                           ("FinalEnrollmentHasAlternateSubject", ([], [])), ("SeatingHasStudent", (["1"], ["1"])),
                           ("SubjectIdentifiesSeating", (["2"], ["2"])), ("SeatingHasFirstListedSubject", ([], []))]:
            self.assertEqual(self.keys(fact), keys, fact)
        declared = self.ordered("FactTypeIsAssertedAtDeclarationOrder", "FinalEnrollment", "Ticket")
        self.assertEqual(declared[-2:], ["FinalEnrollmentHasStudent", "FinalEnrollmentHasSubject"])
        self.assertIn(("external uniqueness", [1, 2, 3], [("FinalEnrollmentHasStudent", [1, 2], False),
                                                          ("FinalEnrollmentHasSubject", [1, 3], False)]),
                      self.paths("Final Enrollment has Student and has Subject"))

    def test_mandatory_order(self):
        """The mandatory role of a ternary keeps its place before those of the compound references."""
        self.assertEqual(self.ordered("ConstraintOccursAtDeclarationOrder", "MarkHasPlaceInSentence.1.mc",
                                      "FinalEnrollmentHasStudent.1.mc", "FinalEnrollmentHasSubject.1.mc"),
                         ["MarkHasPlaceInSentence.1.mc", "FinalEnrollmentHasStudent.1.mc", "FinalEnrollmentHasSubject.1.mc"])

    def test_keys(self):
        """A key spans the roles its sentence names, in either form, in an objectified fact type and on a ring."""
        self.assertEqual(self.keys("MarkHasPlaceInSentence"), (["13", "23"], ["1"]))
        # two roles of one noun, both named: the combination is those two roles
        self.assertEqual(self.keys("MarkPrecedesMarkInSentence"), (["12"], []))
        self.assertEqual(self.keys("Membership"), (["12"], []))  # an objectified fact type is named by its entity
        for verb, mandatory in [("Replaces", []), ("Amends", ["2"]), ("Extends", ["2"])]:
            keys = ["1"] if verb == "Extends" else ["1", "2"]
            self.assertEqual(self.keys(f"Blueprint{verb}Blueprint"), (keys, mandatory), verb)

    def test_external_key(self):
        """An external key keeps every part, and an inverse reading binds the primary roles."""
        self.assertEqual(self.paths("Line belongs to Order and has Number and ships from Warehouse"),
                         [("external uniqueness", [1, 2, 3, 4], [("OrderIncludesLine", [2, 1], False),
                                                                 ("LineHasNumber", [1, 3], False),
                                                                 ("LineShipsFromWarehouse", [1, 4], False)])])

    def test_join_equality(self):
        """A join equality checks both directions, each over the roles its antecedent projects."""
        lives, works, located = (("PersonLivesInCity", [1, 3], False), ("PersonWorksForCompany", [1, 2], False),
                                 ("CompanyIsLocatedInCity", [2, 3], False))
        self.assertEqual(self.paths("PersonWorksForCompany"),
                         [("subset", [1, 3], [lives]), ("superset", [1, 3], [lives, works, located]),
                          ("subset", [1, 2, 3], [works, located]), ("superset", [1, 2, 3], [works, located, lives])])

    def test_sum(self):
        """A sum keeps the row an amount is read from, so equal amounts on two rows count twice."""
        [path] = [p for p, n in self.rows["RolePathHasName"] if n == "CompanyHasTotal"]
        self.assertIn((path, "sum"), self.rows["RolePathAppliesAggregateOperator"])
        self.assertIn((path, "1"), self.rows["RolePathGroupsByArgumentLength"])
        self.assertIn((path, "2"), self.rows["RolePathFoldsIntoPosition"])
        self.assertEqual(self.bound(path), [1, 4, 3])

    def test_value_ranges(self):
        """Each literal is one inclusive range, in the order first said and with its quotes read once."""
        order = {r: int(n) for r, n in self.rows["ValueRangeHasDeclarationOrder"]}
        lower, upper = dict(self.rows["ValueRangeHasLowerBound"]), dict(self.rows["ValueRangeHasUpperBound"])
        value, closed = dict(self.rows["BoundHasLexicalValue"]), dict(self.rows["BoundHasClusivity"])
        for name, literals in [("Pigment", ["red", "λ, blue", "O'Brien", "#", ""]), ("Grade", ["1", "2"])]:
            ranges = sorted((r for t, r in self.rows["ObjectTypeHasValueRange"] if t == name), key=order.get)
            self.assertEqual([value[lower[r]] for r in ranges], literals)
            self.assertEqual([value[upper[r]] for r in ranges], literals)
            self.assertEqual({closed[b] for r in ranges for b in (lower[r], upper[r])}, {"inclusive"})

    def test_value_checks(self):
        """Every entered role of the type or of a subtype is tested, and no role of a derived fact type is."""
        found = []
        for fact in ("PigmentIsVisible", "PaintHasHue", "PaintMixesPigmentWithScarlet",
                     "PaintChangesScarletToHueAtPigment", "PaintHasColorPigment"):
            for kind, _, steps in self.paths(fact):
                if steps[-1][0] == "Pigment":
                    self.assertEqual((kind, steps[0][0], steps[-1][2]), ("prohibition", fact, True))
                    found.append((fact, steps[-1][1]))
        self.assertEqual(found, [("PigmentIsVisible", [1]), ("PaintHasHue", [2]), ("PaintMixesPigmentWithScarlet", [2]),
                                 ("PaintMixesPigmentWithScarlet", [3]), ("PaintChangesScarletToHueAtPigment", [2]),
                                 ("PaintChangesScarletToHueAtPigment", [3]), ("PaintChangesScarletToHueAtPigment", [4])])

    def test_choices(self):
        """An exclusion, a disjunctive mandatory and a prohibition keep their own scopes."""
        self.assertIn(("prohibition", [1], [("LampIsOrdinary", [1], False), ("LampIsSpecial", [1], False)]),
                      self.paths("LampIsOrdinary"))
        neither = [("MoveIsFromLamp", [3, 1], True), ("MoveIsToLamp", [3, 1], True)]
        for fact in ("MoveIsFromLamp", "MoveIsToLamp"):
            self.assertIn(("prohibition", [1], [(fact, [2, 1], False), *neither]), self.paths(fact))
        self.assertIn(("prohibition", [1], [("LampIsBroken", [1], False)]), self.paths("LampIsBroken"))


class Worded(unittest.TestCase):
    def test_other_words(self):
        """A constraint in other words is the constraint its other form says: the declarations are the same facts, but
        for the place among them that a sentence has."""
        said, meant = (sorted((name, row) for name, row in population(WORDED + "\n".join(pair[side] for pair in WORDS))
                              if not name.endswith("DeclarationOrder")) for side in (0, 1))
        self.assertEqual(sorted(set(said) - set(meant)), [])
        self.assertEqual(sorted(set(meant) - set(said)), [])
        self.assertEqual(said, meant)

    def test_reference_modes(self):
        """A reference mode is said in parentheses after its object type: a popular one after a dot, a unit before a
        colon, and any other by itself. Each is a mode of the type, and no part of its name. A mode that names a value
        type the readings declare says which value type identifies the entity type: Rmap unpacks it into the key."""
        rows = defaultdict(list)
        for name, row in population("Parcel(.nr) is an entity type.\nParcel Weight(kg:) is an entity type.\n"
                                    "Gust(knots:) is an entity type.\nSite(URL) is an entity type.\n"
                                    "Badge Nr is a value type.\nGuard(.Badge Nr) is an entity type.\n"
                                    "Parcel has Parcel Weight.\nSite has Gust.\nParcel is shown at Site.\n"
                                    "Guard watches Site."):
            rows[name].append(row)
        # Proposition is the metamodel's own.
        self.assertEqual([list(row) for row in rows["EntityTypeIsIdentifiedByValueType"] if row[0] != "Proposition"],
                         [["Site", "URL"], ["Guard", "Badge Nr"]])
        modes = dict(rows["EntityTypeHasReferenceMode"])
        self.assertEqual([modes[n] for n in ("Parcel", "Parcel Weight", "Gust", "Site")], ["nr", "kg", "knots", "URL"])
        kinds = dict(rows["ReferenceModeIsOfReferenceModeType"])
        self.assertEqual([kinds.get(m) for m in ("nr", "kg", "knots", "URL")], ["popular", "unit-based", "unit-based", None])


class Refused(unittest.TestCase):
    def read(self, *sentences):
        """What the census says of a reading. A sentence it can't read is named and no declaration comes of it."""
        source = BUILD / f"reader-{uuid4().hex}.md"
        try:
            source.write_text("\n".join(sentences), encoding="utf-8")
            done = census("--meanings", METAMODEL, source)
            return done.returncode, done.stdout + done.stderr
        finally:
            source.unlink(missing_ok=True)

    def refused(self, *sentences):
        """The last sentence is the one that can't be read."""
        code, said = self.read(*sentences)
        self.assertNotEqual(code, 0, said[-600:])
        self.assertIn("REFUSED\t" + sentences[-1].rstrip("."), said)

    def test_what_an_answer_fills(self):
        """A rule may deny what a Function's answer fills, though no sentence says a rule for it. What nothing fills is
        no ground for a denial: the rule is left out, and named."""
        rule = "* Parcel is open iff that Parcel is known and it is not true that that Parcel is paid."
        said = ["Parcel(.nr) is an entity type.", "Parcel is known.", "Parcel is paid. *", "Parcel is open. *", rule]
        source = BUILD / f"reader-{uuid4().hex}.md"
        self.addCleanup(source.unlink, missing_ok=True)
        for more, left in ((), 1), (("Function 'readParcel' yields Role 'ParcelIsPaid.1' from JSON Path '$.nr'.",), 0), (
                ("Function 'readParcel' yields Fact Type 'Parcel is paid' with Role 'ParcelIsPaid.1' from JSON Path '$.nr'.",),
                0):
            with self.subTest(more=more):
                source.write_text("\n".join([*said, *more]), encoding="utf-8")
                told = census(METAMODEL, source).stdout
                self.assertIn(f" kept, {left} left out for denying", told)
                self.assertEqual(left, told.count("  derives nothing: " + rule.rstrip(".")), told[-800:])

    def test_no_declaration(self):
        """A sentence written as no fact type is says none: it is named, not read as a fact type of its words."""
        for bad in ("Person smokes (as far as is known).", "Person smokes: always.", "Person is “old” in Country."):
            with self.subTest(sentence=bad):
                self.refused("Person(.name) is an entity type.", "Country(.code) is an entity type.", "Person smokes.", bad)

    def test_undeclared_player(self):
        self.refused("Move(.id) is an entity type.", "Move is from Move.",
                     "For each Lamp, some Move is from that Lamp or some Move is to that Lamp.")
        self.refused("The possible values of Paint Shade are 'red'.")

    def test_undeclared_consequent(self):
        self.refused("Lamp(.id) is an entity type.", "Lamp is lit.", "If Lamp1 is lit then Lamp1 evicts Lamp1.")

    def test_mismatched_choice(self):
        self.refused("Lamp(.id) is an entity type.", "Move(.id) is an entity type.", "Move is from Lamp.",
                     "Move is to Lamp.", "For each Lamp, some Move is from that Lamp or some Move is to that Move.")

    def test_malformed_values(self):
        for bad in ("'red'..'violet'", "'red',", "'red' 'violet'"):
            with self.subTest(values=bad):
                self.refused("Paint Shade is a value type.", f"The possible values of Paint Shade are {bad}.")

    def test_contradictory_values(self):
        code, said = self.read("Paint Shade is a value type.", "The possible values of Paint Shade are 'red', 'violet'.",
                               "The possible values of Paint Shade are 'red', 'green'.")
        self.assertNotEqual(code, 0)
        self.assertIn("conflicting value declarations", said)

    def test_ambiguous_reference(self):
        """Two readings of one part leave a compound reference scheme without a mapping, and a sentence that says which
        of them identifies the entity settles it."""
        readings = ["Student(.id) is an entity type.", "Subject(.id) is an entity type.",
                    "Final Enrollment(.Student, .Subject) is an entity type.", "Final Enrollment has Student.",
                    "Final Enrollment belongs to Subject.", "Subject identifies Final Enrollment."]
        code, said = self.read(*readings)
        self.assertNotEqual(code, 0, said[-600:])
        self.assertIn("2 fact types say its Subject: Final Enrollment belongs to Subject; Subject identifies Final Enrollment",
                      said)
        code, said = self.read(*readings, "For each Student and Subject, at most one Final Enrollment has that Student "
                               "and belongs to that Subject.")
        self.assertEqual(code, 0, said[-600:])

    def test_denial_cycle(self):
        """Rules that deny each other have no least fixed point, so the compile stops and says them."""
        source = BUILD / f"reader-{uuid4().hex}"
        (source / "readings").mkdir(parents=True)
        reading = source / "readings" / "cycle.md"
        try:
            reading.write_text("\n".join(["Lamp(.id) is an entity type.", "Lamp is fitted.", "Lamp is lit. *",
                                          "Lamp is dark. *", "* Lamp is lit if that Lamp is fitted and that Lamp is not dark.",
                                          "* Lamp is dark if that Lamp is fitted and that Lamp is not lit."]),
                               encoding="utf-8")
            done = census(source)
            said = done.stdout + done.stderr
            self.assertNotEqual(done.returncode, 0, said[-600:])
            for rule in ("Lamp is lit if that Lamp is fitted", "Lamp is dark if that Lamp is fitted"):
                self.assertIn(rule, said)
        finally:
            reading.unlink(missing_ok=True)
            (source / "readings").rmdir()
            source.rmdir()


if __name__ == "__main__":
    unittest.main(verbosity=2)
