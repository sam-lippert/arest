"""Check the constraints of NORMA's toolbox in NORMA's words, each as a rule and as an obligation.

Run python -B -u tools/lean-host/tests/toolbox.py after building readings-census and the Java host. AREST_TEST_HOST
names another host. READINGS says the constraints as NORMA verbalizes them (VerbalizationCoreSnippets.xml), indented
under what they are about. STEPS says what is then taken and what is refused: a line is one write, which adds facts (+)
or takes them back (-), and after the arrow stands the sentence that it breaks. The same readings said as obligations
take every step but those of a double arrow, and the answer warns of the same sentences. Most readings and steps are
those of the dialogue in arest-paper, examples/constraints.md and constraints.talk.
"""

import os
import re
import shutil
import unittest

import defaults
import effects


READINGS = """
Domain 'toolbox' has Description 'Every constraint in the words in which NORMA says it.'.

Person(.name) is an entity type.
Country(.code) is an entity type.
Date is a value type.
PassportNr is a value type.

<!-- Uniqueness -->
Person was born in Country / the birth of Person occurred in Country.
  Each Person was born in at most one Country.
Person has PassportNr / PassportNr is of Person.
  Each PassportNr is of at most one Person.
Room(.nr) is an entity type.
HourSlot(.code) is an entity type.
Activity(.code) is an entity type.
Room at HourSlot is booked for Activity.
  For each Room and HourSlot, that Room at that HourSlot is booked for at most one Activity.
  For each HourSlot and Activity, at most one Room at that HourSlot is booked for that Activity.
Order(.nr) is an entity type.
Order was placed on Date.
  For each Order, it is impossible that that Order was placed on more than one Date.
Person is a husband of Person.
  For each Person1, at most one Person2 is a husband of that Person1.

<!-- External uniqueness -->
Seat(.id) is an entity type.
Row(.nr) is an entity type.
Letter is a value type.
Seat is in Row.
Seat has Letter.
  For each Row and Letter, at most one Seat is in that Row and has that Letter.

<!-- Ordered sets -->
Chat(.nr) is an entity type.
Message(.nr) is an entity type.
Place is a value type.
  The data type of Place is integer.
Message belongs to Chat.
  Each Message belongs to at most one Chat.
  <!-- said again, as an app says a library's fact type again to mark it -->
Message belongs to Chat. +
Message has Place.
  Each Message has at most one Place.
  For each Chat and Place, at most one Message belongs to that Chat and has that Place.
  For each Chat, message.place values are sequential from 0.
Paper(.nr) is an entity type.
Rank is a value type.
  The data type of Rank is integer.
Paper was authored by Person in Rank.
  For each Paper and Person, that Paper was authored by that Person in at most one Rank.
  For each Paper and Rank, that Paper was authored by at most one Person in that Rank.
  For each Paper, Rank values are sequential from 1.

<!-- Mandatory roles -->
Employee(.nr) is an entity type.
Department(.code) is an entity type.
Employee works for Department.
Employee is retired.
  Each Employee works for some Department.
Tool(.nr) is an entity type.
Tool is sharp.
Tool was built in Country.
  It is impossible that any Tool was built in no Country.
Visitor(.nr) is an entity type.
Visitor signed on Date.
Visitor is expected.
Visitor was invited by Person.
Visitor is late.
  Each Visitor signed on some Date or was invited by some Person or is expected.

<!-- Subset, equality and exclusion -->
Person smokes.
Person is cancer prone.
  If some Person smokes then that Person is cancer prone.
Student(.nr) is an entity type.
Course(.code) is an entity type.
Student enrolled in Course.
Student passed Course.
  Student passed Course only if Student enrolled in Course.
Shipment(.nr) is an entity type.
Shipment is paid.
Shipment is free.
Shipment is insured.
Shipment is returned.
Shipment is refunded.
Shipment is sent.
Shipment is stamped.
  It is impossible that some Shipment is insured unless that Shipment is paid.
  It is impossible that some Shipment is refunded and it is not true that that Shipment is returned.
  If some Shipment is sent then that Shipment is paid unless that Shipment is free.
  If some Shipment is stamped then that Shipment is paid or that Shipment is free.
Crate(.nr) is an entity type.
Crate is sealed.
Crate is weighed.
Crate is empty.
  Each Crate is weighed unless that Crate is empty.
Patient(.nr) is an entity type.
Gender(.code) is an entity type.
Prostate Status is a value type.
Pregnancy Count is a value type.
Patient has Gender.
  Each Patient has at most one Gender.
Male Patient is a subtype of Patient.
* Each Male Patient is a Patient that has Gender 'M'.
Male Patient has Prostate Status.
  Each Male Patient has at most one Prostate Status.
Female Patient is a subtype of Patient.
* Each Female Patient is a Patient that has Gender 'F'.
Female Patient has Pregnancy Count.
  Each Female Patient has exactly one Pregnancy Count.
Advisor(.name) is an entity type.
Language(.name) is an entity type.
Advisor serves in Country.
Advisor speaks Language.
Language is used by Country.
  If some Advisor serves in some Country then that Advisor speaks some Language that is used by that Country.
Patient(.nr) is an entity type.
SystolicBP is a value type.
DiastolicBP is a value type.
Patient has SystolicBP.
Patient has DiastolicBP.
  For each Patient, that Patient has some SystolicBP if and only if that Patient has some DiastolicBP.
Parcel(.nr) is an entity type.
Weight is a value type.
Width is a value type.
Parcel has Weight.
Parcel has Width.
Parcel is labelled.
  For each Parcel, all or none of the following hold: that Parcel has some Weight; that Parcel has some Width; that Parcel is labelled.
Book(.isbn) is an entity type.
Person authored Book.
Person reviewed Book.
  No Person authored and reviewed the same Book.
Driver(.nr) is an entity type.
Driver holds licence of Country.
Driver is barred.
  For each Driver, at most one of the following holds: that Driver holds licence of some Country; that Driver is barred.
Account(.nr) is an entity type.
Account is open.
Account is closed.
Account is frozen.
Account is audited.
  For each Account, exactly one of the following holds: that Account is open; that Account is closed; that Account is frozen.
Pet(.name) is an entity type.
Pet weighs Weight.
Cat is a subtype of Pet.
Dog is a subtype of Pet.
Cat purrs.
Dog barks.
  For each Pet, at most one of the following holds: that Pet is some Cat; that Pet is some Dog.
  Each Pet is some Cat or is some Dog.

<!-- Value comparison -->
Project(.nr) is an entity type.
Project started on Date.
Project ended on Date.
  For each Project, if that Project started on some Date1 and ended on some Date2 then Date1 is less than or equal to Date2.
Item(.nr) is an entity type.
Price is a value type.
Cost is a value type.
Item has Price.
Item has Cost.
  For each Item, if that Item has some Price and has some Cost then Price is greater than Cost.

<!-- Rings -->
Area(.name) is an entity type.
Area contains Area.
  No Area contains the same Area.
Area borders on Area.
  If Area1 borders on Area2 then Area2 borders on Area1.
Task(.nr) is an entity type.
Task precedes Task.
  If Task1 precedes Task2 then it is impossible that Task2 precedes Task1.
  If Task1 precedes Task2 and Task2 precedes Task3 then Task1 precedes Task3.
Task blocks Task.
  No Task may cycle back to itself via one or more traversals through Task blocks Task.
Task is next to Task.
  If Task1 is next to Task2 and Task2 is next to Task3 then it is impossible that Task1 is next to Task3.
Node(.nr) is an entity type.
Node knows Node.
  If Node1 knows some Node2 then Node1 knows itself.

<!-- Independence -->
Panel(.nr) is an entity type.
Panel is independent (it may have instances that play no other roles).
Person is on Panel.

<!-- Frequency -->
Expert(.name) is an entity type.
Lecture(.code) is an entity type.
Expert reviews Lecture.
  Each Expert in the population of “Expert reviews Lecture” occurs there at least 2 and at most 3 times.
Committee(.nr) is an entity type.
Committee includes Expert.
  Each Committee in the population of “Committee includes Expert” occurs there at least 2 times.
Player(.name) is an entity type.
Team(.name) is an entity type.
Season(.nr) is an entity type.
Player plays for Team in Season.
  Each Team, Season combination in the population of “Player plays for Team in Season” occurs there at most 2 times.

<!-- Cardinality -->
President(.name) is an entity type.
President is in office.
  Each population of President contains at most 2 instances.
Prize(.name) is an entity type.
Winner(.name) is an entity type.
Prize goes to Winner.
Prize is withheld.
  Each population of Winner contains at most 2 instances.
  For each population of “Prize is withheld”, the number of Prize instances is at most 1.
Judge(.name) is an entity type.
Judge is seated.
  Each population of Judge contains at least 2 and at most 3 instances.
Juror(.name) is an entity type.
Juror is sworn.
  For each population of “Juror is sworn”, the number of Juror instances is at least 1.
Judge 'J1' is seated. Judge 'J2' is seated. Juror 'Bob' is sworn.

<!-- Possible values -->
FitnessRating(.nr) is an entity type.
  The possible values of FitnessRating_nr are at least 1 to at most 10.
Person has FitnessRating.
Temperature(Celsius:) is an entity type.
  The possible values of CelsiusValue are at least -273.15 to below 0.
Sample(.nr) is an entity type.
Sample was kept at Temperature.
Height is a value type.
Person has Height.
  The possible values of Height in Person has Height are at least 20 to at most 270.
Score is a value type.
  The possible values of Score are 0, 5, at least 10 to at most 20, above 100.
Person reached Score.
Tip is a value type.
  The possible values of Tip are above 0 to at most 50.
Person gave Tip.
Gender(.code) is an entity type.
The possible values of Gender_code are 'M', 'F'.
Person is of Gender.
"""

STEPS = """
+ Person 'Ann' was born in Country 'AU'.
+ Person 'Ann' was born in Country 'NZ'. → Each Person was born in at most one Country.
+ Person 'Ann' has PassportNr 'N1'; Person 'Ann' has PassportNr 'N2'.
+ Person 'Bob' has PassportNr 'N1'. → Each PassportNr is of at most one Person.
+ Room '20' at HourSlot 'Mo9' is booked for Activity 'VMC'.
+ Room '20' at HourSlot 'Mo9' is booked for Activity 'AQD'. → For each Room and HourSlot, that Room at that HourSlot is booked for at most one Activity.
+ Room '33' at HourSlot 'Mo9' is booked for Activity 'VMC'. → For each HourSlot and Activity, at most one Room at that HourSlot is booked for that Activity.
+ Room '33' at HourSlot 'Mo9' is booked for Activity 'AQD'.
+ Order '1' was placed on Date '2026-01-02'.
+ Order '1' was placed on Date '2026-01-03'. → For each Order, it is impossible that that Order was placed on more than one Date.
+ Person 'Dan' is a husband of Person 'Eve'.
+ Person 'Dan' is a husband of Person 'Fay'.
+ Person 'Bob' is a husband of Person 'Eve'. → For each Person1, at most one Person2 is a husband of that Person1.

+ Seat 'a' is in Row '1'; Seat 'a' has Letter 'A'; Seat 'b' is in Row '1'.
+ Seat 'b' has Letter 'A'. → For each Row and Letter, at most one Seat is in that Row and has that Letter.
+ Seat 'b' has Letter 'B'.

+ Message 'm1' belongs to Chat '1'; Message 'm1' has Place '0'; Message 'm2' belongs to Chat '1'; Message 'm2' has Place '1'.
+ Message 'm3' belongs to Chat '1'; Message 'm3' has Place '3'. → For each Chat, message.place values are sequential from 0.
+ Message 'm3' belongs to Chat '1'.
+ Message 'm3' has Place '2'; Message 'm4' belongs to Chat '2'; Message 'm4' has Place '0'.
+ Message 'm5' belongs to Chat '3'; Message 'm5' has Place '1'. → For each Chat, message.place values are sequential from 0.
- Message 'm2' has Place '1'. → For each Chat, message.place values are sequential from 0.
- Message 'm3' has Place '2'.
+ Paper '1' was authored by Person 'Ann' in Rank '1'; Paper '1' was authored by Person 'Bob' in Rank '2'.
+ Paper '1' was authored by Person 'Cid' in Rank '4'. → For each Paper, Rank values are sequential from 1.
+ Paper '2' was authored by Person 'Ann' in Rank '0'. → For each Paper, Rank values are sequential from 1.
- Paper '1' was authored by Person 'Ann' in Rank '1'. → For each Paper, Rank values are sequential from 1.

+ Employee '1' works for Department 'CS'; Employee '1' works for Department 'EE'.
- Employee '1' works for Department 'CS'.
+ Employee '2' is retired. → Each Employee works for some Department.
+ Tool '1' is sharp; Tool '1' was built in Country 'NO'.
+ Tool '2' is sharp. → It is impossible that any Tool was built in no Country.
+ Visitor '1' is expected; Visitor '1' is late.
+ Visitor '2' signed on Date '2026-01-02'; Visitor '2' is late.
- Visitor '2' signed on Date '2026-01-02'. → Each Visitor signed on some Date or was invited by some Person or is expected.
+ Visitor '3' is late. → Each Visitor signed on some Date or was invited by some Person or is expected.
+ Visitor '3' is late; Visitor '3' was invited by Person 'Ann'.

+ Person 'Ann' smokes. → If some Person smokes then that Person is cancer prone.
+ Person 'Ann' smokes; Person 'Ann' is cancer prone.
- Person 'Ann' is cancer prone. → If some Person smokes then that Person is cancer prone.
+ Student '1' enrolled in Course 'C1'; Student '1' passed Course 'C1'.
+ Student '1' passed Course 'C2'. → Student passed Course only if Student enrolled in Course.
- Student '1' enrolled in Course 'C1'. → Student passed Course only if Student enrolled in Course.
+ Shipment '1' is insured. → It is impossible that some Shipment is insured unless that Shipment is paid.
+ Shipment '1' is insured; Shipment '1' is paid.
- Shipment '1' is paid. → It is impossible that some Shipment is insured unless that Shipment is paid.
+ Shipment '2' is refunded. → It is impossible that some Shipment is refunded and it is not true that that Shipment is returned.
+ Shipment '2' is refunded; Shipment '2' is returned.
+ Shipment '3' is sent. → If some Shipment is sent then that Shipment is paid unless that Shipment is free.
+ Shipment '3' is sent; Shipment '3' is free.
+ Shipment '1' is sent.
- Shipment '3' is free. → If some Shipment is sent then that Shipment is paid unless that Shipment is free.
+ Shipment '4' is stamped. → If some Shipment is stamped then that Shipment is paid or that Shipment is free.
+ Shipment '4' is stamped; Shipment '4' is free.
+ Crate '1' is sealed. → Each Crate is weighed unless that Crate is empty.
+ Crate '1' is sealed; Crate '1' is empty.
+ Crate '2' is sealed; Crate '2' is weighed.
+ Patient '1' has Gender 'M'.
+ Male Patient '1' has Prostate Status 'normal'.
- Patient '1' has Gender 'M'. ⇒ Each Male Patient is a Patient that has Gender 'M'.
+ Patient '2' has Gender 'F'. → Each Female Patient has exactly one Pregnancy Count.
+ Patient '2' has Gender 'F'; Female Patient '2' has Pregnancy Count '0'.
+ Male Patient '2' has Prostate Status 'normal'. ⇒ Each Male Patient is a Patient that has Gender 'M'.
+ Language 'French' is used by Country 'CA'; Language 'English' is used by Country 'US'; Advisor 'A' speaks Language 'French'.
+ Advisor 'A' serves in Country 'CA'.
+ Advisor 'A' serves in Country 'US'. → If some Advisor serves in some Country then that Advisor speaks some Language that is used by that Country.
- Language 'French' is used by Country 'CA'. → If some Advisor serves in some Country then that Advisor speaks some Language that is used by that Country.
+ Patient '1' has SystolicBP '120'; Patient '1' has DiastolicBP '80'.
+ Patient '2' has SystolicBP '120'. → For each Patient, that Patient has some SystolicBP if and only if that Patient has some DiastolicBP.
- Patient '1' has SystolicBP '120'. → For each Patient, that Patient has some SystolicBP if and only if that Patient has some DiastolicBP.
+ Parcel '1' has Weight '2'; Parcel '1' has Width '30'; Parcel '1' is labelled.
+ Parcel '2' has Weight '2'; Parcel '2' is labelled. → For each Parcel, all or none of the following hold: that Parcel has some Weight; that Parcel has some Width; that Parcel is labelled.
- Parcel '1' is labelled. → For each Parcel, all or none of the following hold: that Parcel has some Weight; that Parcel has some Width; that Parcel is labelled.
+ Person 'Ann' authored Book 'B1'; Person 'Ann' reviewed Book 'B2'.
+ Person 'Ann' reviewed Book 'B1'. → No Person authored and reviewed the same Book.
+ Person 'Ann' authored Book 'B2'. → No Person authored and reviewed the same Book.
+ Driver '1' holds licence of Country 'AU'; Driver '2' is barred.
+ Driver '1' is barred. → For each Driver, at most one of the following holds: that Driver holds licence of some Country; that Driver is barred.
+ Account '1' is open.
+ Account '1' is closed. → For each Account, exactly one of the following holds: that Account is open; that Account is closed; that Account is frozen.
+ Account '2' is audited. → For each Account, exactly one of the following holds: that Account is open; that Account is closed; that Account is frozen.
+ Pet 'Tom' weighs Weight '4'. → Each Pet is some Cat or is some Dog.
+ Pet 'Tom' weighs Weight '4'; Cat 'Tom' purrs.
+ Dog 'Tom' barks. → For each Pet, at most one of the following holds: that Pet is some Cat; that Pet is some Dog.

+ Project '1' started on Date '2026-01-02'; Project '1' ended on Date '2026-01-02'; Project '2' started on Date '2026-03-02'.
+ Project '2' ended on Date '2026-02-28'. → For each Project, if that Project started on some Date1 and ended on some Date2 then Date1 is less than or equal to Date2.
+ Item '1' has Price '20'; Item '1' has Cost '9'.
+ Item '1' has Cost '20'. → For each Item, if that Item has some Price and has some Cost then Price is greater than Cost.

+ Area 'Alps' contains Area 'Tyrol'.
+ Area 'Alps' contains Area 'Alps'. → No Area contains the same Area.
+ Area 'A' borders on Area 'B'. → If Area1 borders on Area2 then Area2 borders on Area1.
+ Area 'A' borders on Area 'B'; Area 'B' borders on Area 'A'.
+ Task '1' precedes Task '2'.
+ Task '2' precedes Task '3'. → If Task1 precedes Task2 and Task2 precedes Task3 then Task1 precedes Task3.
+ Task '2' precedes Task '3'; Task '1' precedes Task '3'.
+ Task '8' precedes Task '9'; Task '9' precedes Task '8'; Task '8' precedes Task '8'; Task '9' precedes Task '9'. → If Task1 precedes Task2 then it is impossible that Task2 precedes Task1.
+ Task '1' blocks Task '2'; Task '2' blocks Task '3'.
+ Task '3' blocks Task '1'. → No Task may cycle back to itself via one or more traversals through Task blocks Task.
+ Task '5' blocks Task '5'. → No Task may cycle back to itself via one or more traversals through Task blocks Task.
+ Task '1' is next to Task '2'; Task '2' is next to Task '3'.
+ Task '1' is next to Task '3'. → If Task1 is next to Task2 and Task2 is next to Task3 then it is impossible that Task1 is next to Task3.
+ Node '1' knows Node '2'. → If Node1 knows some Node2 then Node1 knows itself.
+ Node '1' knows Node '1'.
+ Node '1' knows Node '2'.

+ Panel '7'.

+ Expert 'E1' reviews Lecture 'L1'. → Each Expert in the population of “Expert reviews Lecture” occurs there at least 2 and at most 3 times.
+ Expert 'E1' reviews Lecture 'L1'; Expert 'E1' reviews Lecture 'L2'.
+ Expert 'E1' reviews Lecture 'L3'.
+ Expert 'E1' reviews Lecture 'L4'. → Each Expert in the population of “Expert reviews Lecture” occurs there at least 2 and at most 3 times.
- Expert 'E1' reviews Lecture 'L3'.
- Expert 'E1' reviews Lecture 'L2'. → Each Expert in the population of “Expert reviews Lecture” occurs there at least 2 and at most 3 times.
+ Committee '1' includes Expert 'E1'; Committee '1' includes Expert 'E2'.
+ Committee '2' includes Expert 'E1'. → Each Committee in the population of “Committee includes Expert” occurs there at least 2 times.
- Committee '1' includes Expert 'E2'. → Each Committee in the population of “Committee includes Expert” occurs there at least 2 times.
+ Player 'Kim' plays for Team 'Reds' in Season '2026'; Player 'Lee' plays for Team 'Reds' in Season '2026'; Player 'Moe' plays for Team 'Reds' in Season '2025'.
+ Player 'Moe' plays for Team 'Reds' in Season '2026'. → Each Team, Season combination in the population of “Player plays for Team in Season” occurs there at most 2 times.
+ Player 'Moe' plays for Team 'Blues' in Season '2026'.

+ President 'Ada' is in office; President 'Bea' is in office.
+ President 'Cleo' is in office. → Each population of President contains at most 2 instances.
- President 'Bea' is in office.
+ President 'Cleo' is in office.
+ Prize 'Cup' goes to Winner 'W1'; Prize 'Medal' goes to Winner 'W2'; Prize 'Bowl' goes to Winner 'W2'.
+ Prize 'Bowl' goes to Winner 'W3'. → Each population of Winner contains at most 2 instances.
+ Prize 'Cup' is withheld.
+ Prize 'Medal' is withheld. → For each population of “Prize is withheld”, the number of Prize instances is at most 1.

+ Judge 'J3' is seated.
+ Judge 'J4' is seated. → Each population of Judge contains at least 2 and at most 3 instances.
- Judge 'J1' is seated.
- Judge 'J2' is seated. → Each population of Judge contains at least 2 and at most 3 instances.
- Juror 'Bob' is sworn. → For each population of “Juror is sworn”, the number of Juror instances is at least 1.
+ Juror 'Ann' is sworn.
- Juror 'Bob' is sworn.

+ Person 'Ann' has FitnessRating '1'; Person 'Ann' has FitnessRating '10'.
+ Person 'Ann' has FitnessRating '11'. → The possible values of FitnessRating_nr are at least 1 to at most 10.
+ Person 'Ann' has FitnessRating '0.5'. → The possible values of FitnessRating_nr are at least 1 to at most 10.
+ Sample '1' was kept at Temperature '-273.15'; Sample '1' was kept at Temperature '-0.01'.
+ Sample '1' was kept at Temperature '0'. → The possible values of CelsiusValue are at least -273.15 to below 0.
+ Sample '1' was kept at Temperature '-274'. → The possible values of CelsiusValue are at least -273.15 to below 0.
+ Person 'Ann' has Height '20'; Person 'Bob' has Height '270'.
+ Person 'Ann' has Height '271'. → The possible values of Height in Person has Height are at least 20 to at most 270.
+ Person 'Ann' reached Score '5'; Person 'Ann' reached Score '15'; Person 'Ann' reached Score '100.5'.
+ Person 'Ann' reached Score '7'. → The possible values of Score are 0, 5, at least 10 to at most 20, above 100.
+ Person 'Ann' reached Score '100'. → The possible values of Score are 0, 5, at least 10 to at most 20, above 100.
+ Person 'Ann' gave Tip '0.5'; Person 'Ann' gave Tip '50'.
+ Person 'Ann' gave Tip '0'. → The possible values of Tip are above 0 to at most 50.
+ Person 'Ann' is of Gender 'F'.
+ Person 'Bob' is of Gender 'm'. ⇒ The possible values of Gender_code are 'M', 'F'.

+ Order '9'. ⇒ Each Order was placed on some Date.
+ Country 'XX'. ⇒ For each Country, some Person was born in that Country or some Tool was built in that Country or some Advisor serves in that Country or some Language is used by that Country or some Driver holds licence of that Country.
"""


def fact(said):
    """The fact that a sentence says: the name of its fact type, and its values."""
    parts = re.split(r"'([^']*)'", said.strip().rstrip("."))
    return ["".join(word[0].upper() + word[1:] for part in parts[::2] for word in part.split()), *parts[1::2]]


def taken(said):
    """The fact that a sentence says as `retract` names it: by the object that plays its first role."""
    name, first, *others = fact(said)
    return [[said.strip().split(" '")[0], first], [name, *others]]


def steps():
    """Each step: its line, whether it adds, what it says, the sentence it breaks, and whether an obligation refuses it."""
    for line in filter(None, STEPS.splitlines()):
        said, arrow, broken = (re.split("(→|⇒)", line[1:]) + ["", ""])[:3]
        yield line, line[0] == "+", said.split(";"), broken.strip(), arrow == "⇒"


def obligation(sentence):
    """The sentence as an obligation, in NORMA's words."""
    if sentence.startswith("It is impossible that"):
        return sentence.replace("It is impossible that", "It is forbidden that", 1)
    if sentence.startswith("The possible values of"):
        return sentence.replace("The possible", "It is obligatory that the", 1)
    first = sentence.split()[0]
    return "It is obligatory that " + (sentence[0].lower() if first in ("Each", "For", "If", "No") else sentence[0]) + sentence[1:]


class Toolbox(unittest.TestCase):
    rpc = effects.Effects.rpc
    call = effects.Effects.call
    stop_host = effects.Effects.stop_host
    build = classmethod(defaults.Defaults.build.__func__)

    def packaged(self, readings):
        """The package of an app of these readings, and the place of its store."""
        cls = type(self)
        cls.root = defaults.EXE.parent.parent.resolve() / ("toolbox-" + os.urandom(12).hex())
        package = cls.root / "package"
        package.mkdir(parents=True)
        self.addCleanup(shutil.rmtree, cls.root)
        (package / "package.json").write_text("{}", encoding="utf-8")
        (package / "toolbox.md").write_text(readings, encoding="utf-8")
        keys = ("SYSTEMROOT", "PATH", "TMP", "TEMP", "WINDIR", "JAVA_HOME")
        cls.env = {k: os.environ[k] for k in keys if k in os.environ}
        cls.env.update(AREST_BASE=str(effects.ROOT / "lambda/base"), AREST_CENSUS=str(defaults.EXE),
                       CENSUS_METAMODEL=str(effects.ROOT / "metamodel"), AREST_MASTER_KEY=os.urandom(32).hex())
        self.store = cls.root / "store"
        self.host = None
        self.addCleanup(self.stop_host)

    def compiled(self, readings):
        """A store of an app of these readings."""
        self.packaged(readings)
        self.build(self.store)

    def write(self, adds, said):
        """The answer to a step. An object that is said alone is created, and a fact is taken back by its first object."""
        if not adds:
            return [self.call("retract", taken(sentence)) for sentence in said][-1]
        facts = [fact(sentence) for sentence in said]
        alone = len(facts[0]) == 2 and said[0].strip().endswith("'.")
        return self.call("create" if alone else "assert", facts)

    def said(self, violations):
        """The sentences broken, each once: a sentence that is tested in two ways is answered by each."""
        return list(dict.fromkeys(name for name, _ in violations))

    def test_as_rules(self):
        self.compiled(READINGS)
        for line, adds, said, broken, _ in steps():
            with self.subTest(step=line):
                answer = self.write(adds, said)
                if broken:
                    self.assertEqual([answer[0], self.said(answer[1])], ["refused", [broken]])
                else:
                    self.assertEqual(answer[0], "committed", answer)
                    self.assertEqual([tag for tag, _ in answer[4:]], [])

    def test_as_obligations(self):
        self.compiled(re.sub(r"(?m)^  (.*)$", lambda m: "  " + obligation(m[1]), READINGS))
        for line, adds, said, broken, refused in steps():
            with self.subTest(step=line):
                answer = self.write(adds, said)
                if refused:
                    self.assertEqual([answer[0], self.said(answer[1])], ["refused", [broken]])
                    continue
                self.assertEqual(answer[0], "committed", answer)
                self.assertEqual(self.said([v for tag, warned in answer[4:] if tag == "warnings" for v in warned]),
                                 [obligation(broken)] if broken else [])
                if broken:
                    self.assertEqual(self.write(not adds, said)[0], "committed")


if __name__ == "__main__":
    unittest.main(verbosity=2)
