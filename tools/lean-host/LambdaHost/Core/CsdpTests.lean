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
-/
namespace Core.CsdpTests
open Verbalization (BReading plainReading parse verbalize vocabulary)

/-- The nouns the sentences say. -/
def nouns : Verbalization.Segmenter := vocabulary [["Person"], ["Degree"], ["Subject"], ["Rating"]]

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
#guard coversB (signatureOf split) (schemaOf split).binFTs
#guard rulesTypedB (signatureOf split) (schemaOf split).rules
#guard aggsArityB (signatureOf split) (schemaOf split).aggs
#guard popCheck split
#guard !popCheck (split ++ [.fact seeks ["Adams", "BA"]])
#guard (cellsOf split (halpinGrouping split) (factsOf split)).map (·.1) ==
  [(.object ["Person"], ["Adams"]), (.object ["Person"], ["Brown"]),
   (.own "PersonForSubjectScoredRating", ["Adams", "CS112"]), (.own "PersonForSubjectScoredRating", ["Adams", "PD102"]),
   (.own "PersonForSubjectScoredRating", ["Brown", "CS110"])]

end Core.CsdpTests
