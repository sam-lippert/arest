import LambdaHost.Core.DomainMeaning

/- The same words may appear with another key or role sequence.
   A corpus audit must catch this even if the templates print alike. -/
open Core Verbalization
open Core.ReadingMeaning

private def noun := ["Domain"]
private def uses := bin noun ["uses"] noun
private def inverse := bin noun ["is","used","by"] noun
private def ds := [Verbalization.Obj.readings uses [inverse] false]
private def S := Verbalization.vocabulary [noun]

private def model (order : List Nat) : Bootstrap.Model :=
  { schema := ⟨[],[]⟩, mandatoryById := [], parents := [], controls := [], modes := [], implications := []
    speech := [⟨"DomainUsesDomain",[noun,noun],[⟨[0,1],[["uses"]],[]⟩,⟨order,[["is","used","by"]],[]⟩]⟩] }

#guard checked S ds (model [1,0])
#guard !checked S ds (model [0,1])
#guard !checked S ds (model [1,1])
#guard !checked S ds { model [1,0] with speech := [] }
#guard !checked S [] (model [1,0])
#guard !checked S ds { model [1,0] with speech := (model [1,0]).speech ++ (model [1,0]).speech }
#guard (stored (model [1,0])).map (·.phrase) == (stored (model [0,1])).map (·.phrase)

private def alt : Entry := ⟨"DomainUsesDomain",[noun,noun],inverse,some ([1,0],[1,0])⟩
#guard alt.read S (alt.words ["A","B"]) == some ("DomainUsesDomain",["B","A"])
#guard alt.read S (alt.words ["A","A"]) == some ("DomainUsesDomain",["A","A"])
#guard alt.read S (verbalize (.fact uses ["A","B"])) == none

private def role := ["Role"]
private def position := ["Position"]
private def reading := ["Reading"]
private def r := plainReading role [(["has"],position),(["in"],reading)] []
private def a := plainReading reading [(["has"],role),(["at"],position)] []
private def tuples := [Verbalization.Obj.readings r [a] false]
private def es := (declarations tuples).getD []
private def key : DomainKeys.Entry :=
  (atPos,["Role","Position","Reading"],"Role has Position in Reading")

#guard DomainMeaning.matchesKey es key
#guard !DomainMeaning.matchesKey es (atPos,["Position","Role","Reading"],key.2.2)
#guard !DomainMeaning.matchesKey es (atPos,key.2.1,"Reading has Role at Position")
#guard !DomainMeaning.matchesKey es ("RoleHasReadingInPosition",key.2)
#guard !DomainMeaning.matchesKey (es ++ es) key
#guard !DomainMeaning.matchesKey [] key
#guard instanceOf tuples (.fact a ["reading","role","3"]) == some (atPos,["role","3","reading"])

private def tableKey (p adj : Words) := qReading ["Table"] p adj ["Table","Key"] []
private def qualified ds :=
  DesignReadings.qualify ds .atMostOne ["Table"] ["has"] ["primary"] ["Table","Key"] []
private def ordinary := tableKey ["has","primary"] []
private def adjective := tableKey ["has"] ["primary"]

#guard qualified [ordinary] == .quantified .atMostOne ["Table"] ["has","primary"] [] ["Table","Key"] []
#guard qualified [ordinary, adjective] == qualified []
#guard qualified [adjective, ordinary] == qualified []
#guard ucOf [.factType ordinary false] (qualified [ordinary]) == [("TableHasPrimaryTableKey",[0])]

