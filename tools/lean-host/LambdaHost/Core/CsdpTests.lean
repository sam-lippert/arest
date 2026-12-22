import LambdaHost.Core.Csdp
/-!
CSDP AND RMAP RUN ON PARSED VERBALIZATIONS: HALPIN'S STUDENT DATA (2001, Section 4.5, Table 4.11 and Figure 4.49).

Each sentence list below is what the parser reads from its verbalization (each guard's first check), and the checks of
Core.Csdp and the relational map of Core.Rmap are run over it as the build compiles this file: a guard that fails fails
the build. The names of a fact type's values are the parser's; the values are Halpin's.

Halpin schematizes the report as one quaternary, `Person seeking Degree enrolled in Subject scoring Rating`, its
uniqueness on Person and Subject. Its key spans two of its four roles, so the arity check fails: by the n-1 rule it is a
conjunction of smaller fact types (Core.split_of_arity). Split on Person, as the functional dependency from Person to
Degree says, it is the binary `Person seeks Degree`, each Person seeking at most one Degree, and the ternary
`Person for Subject scored Rating`, unique on Person and Subject, and the split schema passes the check. Its examples
are read as facts of the fact types their readings name, one said in the binary's alternate `Degree is sought by Person`
read in the binary's order; its population check passes, and fails where a Person seeks two Degrees. The map gives each
Person a row holding the Degree sought, and the ternary a table of its own keyed by Person and Subject.

A logical derivation, noted at step 5, extends the data: `Person is enrolled in Faculty` where `Person seeks Degree` and
`Degree is offered by Faculty`. An enrollment the rule derives from the examples follows from them, and one it does not
derive does not follow, though the examples stay consistent with the readings, so the app would drop it
(Core.kept_iff_follows).

AREST's additions. Objectification, in the example of Halpin's 2020 note: `Person was born in Country`, keyed on Person,
fails the spanning check, so a fact type attached to its objectification, flattened, is a ternary keyed on one role and
splits (Core.objectify_split), while `Person visited Country`, keyed on both roles, passes. Process modeling: the
procedure's own machine (metamodel/csdp.md), its definition said as facts of the metamodel's state machine readings,
passes the process check, and fails it where a revision goes back to step 1, which the metamodel models instead as a
design of its own.
-/
namespace Core.CsdpTests
open Verbalization (BReading plainReading parse verbalize vocabulary)

/-- The nouns the sentences say. -/
def nouns : Verbalization.Segmenter :=
  vocabulary [["Person"], ["Degree"], ["Subject"], ["Rating"], ["Faculty"], ["Country"], ["Transition"], ["Status"],
    ["State", "Machine", "Definition"]]

/-- Person seeking Degree enrolled in Subject scoring Rating. -/
def studies : BReading :=
  plainReading ["Person"] [(["seeking"], ["Degree"]), (["enrolled", "in"], ["Subject"]), (["scoring"], ["Rating"])] []

/-- Halpin's quaternary, with three rows of his report. -/
def quaternary : List Verbalization.Obj :=
  [.entityType ["Person"] "surname", .entityType ["Degree"] "code", .entityType ["Subject"] "code",
   .valueType ["Rating"], .factType studies false,
   .combination [["Person"], ["Subject"]] studies,
   .fact studies ["Adams", "BSc", "CS112", "7"], .fact studies ["Brown", "BA", "CS110", "6"],
   .fact studies ["Adams", "BSc", "PD102", "7"]]

#guard (quaternary.map verbalize).mapM (parse nouns) == some quaternary
#guard (schemaOf quaternary).ucs == [("PersonSeekingDegreeEnrolledInSubjectScoringRating", [0, 2])]
#guard (factsOf quaternary).length == 3 && (unreadOf quaternary).isEmpty
#guard typedB (signatureOf quaternary) (factsOf quaternary)
#guard keysInB (signatureOf quaternary) (schemaOf quaternary)
#guard !arityB (signatureOf quaternary) (schemaOf quaternary)
#guard popCheck quaternary

/-- Person seeks Degree. -/
def seeks : BReading := plainReading ["Person"] [(["seeks"], ["Degree"])] []
/-- Degree is sought by Person. -/
def soughtBy : BReading := plainReading ["Degree"] [(["is", "sought", "by"], ["Person"])] []
/-- Person for Subject scored Rating. -/
def scored : BReading := plainReading ["Person"] [(["for"], ["Subject"]), (["scored"], ["Rating"])] []
/-- Person admires Person, a reading no sentence declares. -/
def admires : BReading := plainReading ["Person"] [(["admires"], ["Person"])] []

/-- The quaternary split on Person, with the report's facts and one said in a reading no sentence declares. -/
def split : List Verbalization.Obj :=
  [.entityType ["Person"] "surname", .entityType ["Degree"] "code", .entityType ["Subject"] "code",
   .valueType ["Rating"], .readings seeks [soughtBy] false, .factType scored false,
   .quantified .atMostOne ["Person"] ["seeks"] [] ["Degree"] [],
   .quantified .some ["Person"] ["seeks"] [] ["Degree"] [],
   .combination [["Person"], ["Subject"]] scored,
   .fact seeks ["Adams", "BSc"], .fact soughtBy ["BA", "Brown"],
   .fact scored ["Adams", "CS112", "7"], .fact scored ["Adams", "PD102", "7"], .fact scored ["Brown", "CS110", "6"],
   .fact admires ["Adams", "Brown"]]

#guard (split.map verbalize).mapM (parse nouns) == some split
#guard (schemaOf split).ucs == [("PersonSeeksDegree", [0]), ("PersonForSubjectScoredRating", [0, 1])]
#guard factsOf split ==
  [("PersonSeeksDegree", ["Adams", "BSc"]), ("PersonSeeksDegree", ["Brown", "BA"]),
   ("PersonForSubjectScoredRating", ["Adams", "CS112", "7"]),
   ("PersonForSubjectScoredRating", ["Adams", "PD102", "7"]),
   ("PersonForSubjectScoredRating", ["Brown", "CS110", "6"])]
#guard unreadOf split == [.fact admires ["Adams", "Brown"]]
#guard typedB (signatureOf split) (factsOf split)
#guard keysInB (signatureOf split) (schemaOf split) && arityB (signatureOf split) (schemaOf split)
#guard coversB (signatureOf split) (schemaOf split).mcPos
#guard rulesTypedB (signatureOf split) (schemaOf split).rules
#guard aggsArityB (signatureOf split) (schemaOf split).aggs
#guard popCheck split
#guard !popCheck (split ++ [.fact seeks ["Adams", "BA"]])

/-- A narrower alternate supplies its two players in the opposite order.
The subject inherits through two links, including an exclusive subtype. -/
def specialized : BReading := plainReading ["Doctorate"] [(["is", "sought", "by"], ["Student"])] []
def graduate : Verbalization.Obj := .fact specialized ["PhD", "Lee"]
def education : List Verbalization.Obj :=
  [.readings seeks [soughtBy] false, .subtype ["Student"] ["Person"],
   .exclusiveSubtypes [["Doctorate"], ["Master"]] ["Higher", "Degree"],
   .subtype ["Higher", "Degree"] ["Degree"], graduate]

#guard instanceOfIn (Reader.of (namedOf education) (altsOf education) (subtypePairs education)) graduate ==
  some (("PersonSeeksDegree", ["Lee", "PhD"]), [["Student"], ["Doctorate"]])
#guard factsOf education == factsOf education.reverse && (unreadOf education).isEmpty
#guard typedB (signatureOf education) (factsOf education)
#guard instanceOf education (.fact specialized ["PhD"]) == none
#guard instanceOf education (.fact {specialized with tail := ["abroad"]} ["PhD", "Lee"]) == none
#guard instanceOf (education ++ [.factType specialized false]) graduate ==
  some ("DoctorateIsSoughtByStudent", ["PhD", "Lee"])

def graduateRole := plainReading ["Doctorate"] [(["is", "sought", "by"], ["Person"])] []
def studentRole := plainReading ["Degree"] [(["is", "sought", "by"], ["Student"])] []
def competing := education ++ [.factType graduateRole false, .factType studentRole false]
#guard instanceOf (education ++ [.factType graduateRole false]) graduate ==
  some ("DoctorateIsSoughtByPerson", ["PhD", "Lee"])
#guard unreadOf competing == [graduate] && unreadOf competing.reverse == [graduate]

#guard (cellsOf split (halpinGrouping split) (factsOf split)).map (·.1) ==
  [(.object ["Person"], ["Adams"]), (.object ["Person"], ["Brown"]),
   (.own "PersonForSubjectScoredRating", ["Adams", "CS112"]), (.own "PersonForSubjectScoredRating", ["Adams", "PD102"]),
   (.own "PersonForSubjectScoredRating", ["Brown", "CS110"])]

/-- Degree is offered by Faculty. -/
def offeredBy : BReading := plainReading ["Degree"] [(["is", "offered", "by"], ["Faculty"])] []
/-- Person is enrolled in Faculty, derived. -/
def enrolledIn : BReading := plainReading ["Person"] [(["is", "enrolled", "in"], ["Faculty"])] []

/-- The derivation noted at step 5, with the report's Degrees and an enrollment the rule derives. -/
def derive : List Verbalization.Obj :=
  [.entityType ["Person"] "surname", .entityType ["Degree"] "code", .entityType ["Faculty"] "name",
   .factType seeks false, .factType offeredBy false, .factType enrolledIn true,
   .quantified .atMostOne ["Person"] ["seeks"] [] ["Degree"] [],
   .rule false enrolledIn [(false, seeks), (false, offeredBy)],
   .fact seeks ["Adams", "BSc"], .fact seeks ["Brown", "BA"], .fact offeredBy ["BSc", "Science"],
   .fact offeredBy ["BA", "Arts"], .fact enrolledIn ["Adams", "Science"]]

/-- The same, with an enrollment the rule does not derive. -/
def misenrolled : List Verbalization.Obj := derive ++ [.fact enrolledIn ["Brown", "Science"]]

#guard (derive.map verbalize).mapM (parse nouns) == some derive
#guard (schemaOf derive).rules.length == 1
#guard consistentWith (schemaOf derive) (factsOf derive) &&
  followsFrom (schemaOf derive) (factsOf derive) (factsOf derive)
#guard consistentWith (schemaOf misenrolled) (factsOf misenrolled) &&
  !followsFrom (schemaOf misenrolled) (factsOf misenrolled) (factsOf misenrolled)

/-- Person was born in Country, objectified as Birth in Halpin's 2020 note. -/
def bornIn : BReading := plainReading ["Person"] [(["was", "born", "in"], ["Country"])] []
/-- Person visited Country. -/
def visited : BReading := plainReading ["Person"] [(["visited"], ["Country"])] []

/-- The note's fact type, keyed on Person, and one keyed on both its roles. -/
def births : List Verbalization.Obj :=
  [.entityType ["Person"] "surname", .entityType ["Country"] "code", .factType bornIn false, .factType visited false,
   .quantified .atMostOne ["Person"] ["was", "born", "in"] [] ["Country"] [],
   .combination [["Person"], ["Country"]] visited]

#guard (births.map verbalize).mapM (parse nouns) == some births
#guard (schemaOf births).ucs == [("PersonWasBornInCountry", [0]), ("PersonVisitedCountry", [0, 1])]
#guard !spanningB (signatureOf births) (schemaOf births) "PersonWasBornInCountry"
#guard spanningB (signatureOf births) (schemaOf births) "PersonVisitedCountry"
#guard shortKey 3 [0] && !shortKey 3 [0, 1]

/-- The repeated Status in metamodel/state.md. The combination spans all three roles, even if it names
the State Machine Definition first. One Status alone cannot distinguish the source from the destination. -/
def leads : BReading :=
  plainReading ["Status"] [(["leads", "to"], ["Status"]), (["in"], ["State", "Machine", "Definition"])] []

def statusCombination (ns : List Verbalization.Words) : List Verbalization.Obj :=
  [.factType leads true, .combination ns leads]

def fullSpan := statusCombination [["Status"], ["Status"], ["State", "Machine", "Definition"]]
def reordered := statusCombination [["State", "Machine", "Definition"], ["Status"], ["Status"]]
def ambiguous := statusCombination [["Status"], ["State", "Machine", "Definition"]]
def wrongCounts :=
  statusCombination [["Status"], ["State", "Machine", "Definition"], ["State", "Machine", "Definition"]]

#guard [fullSpan, reordered, ambiguous, wrongCounts].all fun os =>
  (os.map verbalize).mapM (parse nouns) == some os && (schemaOfFast os).ucs == (schemaOf os).ucs
#guard (schemaOf fullSpan).ucs == [("StatusLeadsToStatusInStateMachineDefinition", [0, 1, 2])]
#guard (schemaOf reordered).ucs == (schemaOf fullSpan).ucs
#guard keysInB (signatureOf fullSpan) (schemaOf fullSpan)
#guard spanningB (signatureOf fullSpan) (schemaOf fullSpan) "StatusLeadsToStatusInStateMachineDefinition"
#guard (schemaOf ambiguous).ucs.isEmpty && (schemaOf wrongCounts).ucs.isEmpty

/-- Transition is defined in State Machine Definition. -/
def definedIn : BReading :=
  plainReading ["Transition"] [(["is", "defined", "in"], ["State", "Machine", "Definition"])] []
/-- Transition is from Status. -/
def fromStatus : BReading := plainReading ["Transition"] [(["is", "from"], ["Status"])] []
/-- Transition is to Status. -/
def toStatus : BReading := plainReading ["Transition"] [(["is", "to"], ["Status"])] []

/-- A transition of the machine CSDP, as the metamodel says it. -/
def transition (t a b : String) : List Verbalization.Obj :=
  [.fact definedIn [t, "CSDP"], .fact fromStatus [t, a], .fact toStatus [t, b]]

/-- The procedure's machine (metamodel/csdp.md): its readings and the facts that define it. -/
def csdpMachine : List Verbalization.Obj :=
  [.entityType ["Transition"] "id", .entityType ["Status"] "id", .entityType ["State", "Machine", "Definition"] "name",
   .factType definedIn false, .factType fromStatus false, .factType toStatus false] ++
  transition "advance-to-step2" "step1-elementary-facts" "step2-populate" ++
  transition "advance-to-step3" "step2-populate" "step3-trim-derivations" ++
  transition "advance-to-step4" "step3-trim-derivations" "step4-uniqueness" ++
  transition "advance-to-step5" "step4-uniqueness" "step5-mandatory" ++
  transition "advance-to-step6" "step5-mandatory" "step6-value-subtype" ++
  transition "advance-to-step7" "step6-value-subtype" "step7-final-checks" ++
  transition "prove-design" "step6-value-subtype" "step7-final-checks" ++
  transition "revise" "step6-value-subtype" "revised" ++
  transition "complete-design" "step7-final-checks" "designed"

/-- The machine described through the metamodel's fact types, as the readings name them. -/
def csdpDesc : Machine :=
  { smd := "CSDP", forType := "StateMachineDefinitionIsForObjectType",
    instOf := "ObjectTypeInstanceIsInstanceOfObjectType", defined := "TransitionIsDefinedInStateMachineDefinition",
    «from» := "TransitionIsFromStatus", event := "TransitionIsTriggeredByEventType", to := "TransitionIsToStatus",
    initial := "StatusIsInitialInStateMachineDefinition", current := "StateMachineIsCurrentlyInStatus" }

#guard (csdpMachine.map verbalize).mapM (parse nouns) == some csdpMachine
#guard (unreadOf csdpMachine).isEmpty
#guard ftKey csdpMachine definedIn == some csdpDesc.defined && ftKey csdpMachine fromStatus == some csdpDesc.«from» &&
  ftKey csdpMachine toStatus == some csdpDesc.to
#guard (processOf csdpDesc (factsOf csdpMachine)).statuses.length == 9
#guard Forecast.acyclicB (processOf csdpDesc (factsOf csdpMachine))
#guard !Forecast.acyclicB (processOf csdpDesc
  (factsOf (csdpMachine ++ transition "revise-in-place" "step6-value-subtype" "step1-elementary-facts")))

end Core.CsdpTests
