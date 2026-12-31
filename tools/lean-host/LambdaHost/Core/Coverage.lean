import LambdaHost.Core.Rebuild

namespace Core.Bootstrap
open Verbalization (Words)

def assertedAt := "FactTypeIsAssertedAtDeclarationOrder"

/-- Each asserted declaration contributes its roles to the population of
their players. The same fact type may be declared more than once, and a
semi-derived fact type also has a derived declaration. -/
def assertionOrder (objs : List Verbalization.Obj) : List Fact :=
  (declsIn (namedOf objs) objs).zipIdx.filterMap fun ((k, derived), i) =>
    if derived then none else some (assertedAt, [k, toString (i + 1)])

/-- An ordinal identifies one declaration occurrence. Retiring one leaves a
gap. Changing a fact type to fully derived removes its roles from coverage. -/
def assertedRoles (fts : List (String × List Words)) (modes : Modes) (p : List Fact) :
    Except String (List (String × List Words)) := do
  let mut order : Std.HashMap Nat (String × List Words) := {}
  for row in ofType p assertedAt do
    let [k, n] := row | throw s!"invalid arity of {assertedAt}"
    let some (i+1) := n.toNat? | throw s!"invalid assertion order of {k}"
    if order.contains i then throw s!"ambiguous assertion order {n}"
    let some players := fts.lookup k | throw s!"unknown asserted fact type {k}"
    order := order.insert i (k, players)
  let sorted := order.toList.mergeSort fun a b => decide (a.1 ≤ b.1)
  return sorted.filterMap fun (_, k, players) =>
    match modes.lookup k with
    | some "fully-derived" | some "derived-and-stored" => none
    | _ => some (k, players)

abbrev RoleSet := List (String × Nat × Nat)

/-- Use the same reading as the reference scheme expansion. Another
binary between the same players may have an adjective or a predicate
suffix, and its role is an ordinary fact role. -/
private def identifying (primaries : List (Verbalization.BReading × String)) (noun : Words) (mode : String) :
    RoleSet :=
  (refParts mode).filterMap fun part => do
    let (first, r) ← partReading (primaries.map Prod.fst) noun part
    let k ← primaries.lookup r
    return (k, 2, if first then 0 else 1)

structure Participation where
  implied : List (String × RoleSet × List String)
  explicit : List (String × RoleSet)

def Participation.tests (ps : Participation) : List Join.JRule :=
  (ps.explicit.map fun (noun, roles) => participationTest instances noun roles) ++
    ps.implied.map fun (noun, roles, subs) => participationTest instances noun roles subs

/-- The declared mandatory roles also apply to the population of references.
Only the additional disjunction depends on independence. A fully derived
predicate cannot require an input. Its roles are absent from asserted.
The parent plays one role in each direct subtype fact. A subtype's own
roles belong to the subtype, even if it inherits the parent's identifier. -/
def participationCandidates (controls : List Fact) (primaries : List (Verbalization.BReading × String))
    (asserted : List (String × List Words))
    (mandatory : List (String × Nat)) : Participation := Id.run do
  if !asserted.any (·.1 == instances) then return ⟨[], []⟩
  let ps := (ofType controls sub).filterMap fun
    | [a, b] => some (a.splitOn " ", b.splitOn " ")
    | _ => none
  let refs := (ofType controls refMode).filterMap fun
    | [a, b] => some (a, b)
    | _ => none
  let roots := ((ofType controls objectKind).filterMap fun
    | [n, kind] => if (ps.lookup (n.splitOn " ")).isNone then some (n, kind) else none
    | _ => none).eraseDups.mergeSort (fun a b => decide (a.1 ≤ b.1))
  let fts := eraseDupsH asserted
  let all := fts.flatMap fun (k, ns) =>
    ns.zipIdx.map fun (n, i) => (n, k, ns.length, i)
  -- the roles of each player, the declared mandatory roles, the subtypes of each supertype and the binaries by the nouns
  -- they are of, each asked for every root
  let played := byKey (·.1) all
  let must := Std.HashSet.ofList mandatory
  let below := byKey (·.2) ps
  let modes := byFirst refs
  let mut implicitRows := #[]
  let mut declared := #[]
  for (name, kind) in roots do
    let n := name.splitOn " "
    let ids := identifying primaries n (modes[name]?.getD "")
    let mut roles := #[]
    let mut required := false
    for (_, k, ar, j) in played.getD n [] do
      if k == instances then continue
      let r := (k, ar, j)
      let mc := must.contains (k, j)
      if mc then declared := declared.push (name, [r])
      if ids.contains r then continue
      if mc then required := true
      roles := roles.push r
    let subs := ((below.getD n []).map fun p => " ".intercalate p.1).eraseDups.mergeSort
    if kind == "entity" && !required && !(roles.isEmpty && subs.isEmpty) then
      implicitRows := implicitRows.push (name, roles.toList, subs)
  return ⟨implicitRows.toList, declared.toList⟩

def participation (controls : List Fact) (primaries : List (Verbalization.BReading × String))
    (asserted : List (String × List Words))
    (mandatory : List (String × Nat)) : Participation :=
  let ps := participationCandidates controls primaries asserted mandatory
  let free := ofType controls independent
  { ps with implied := ps.implied.filter fun row => !free.contains [row.1] }

/-- The object type a state machine is for, and the Status an instance of it starts in. -/
def machineOf := "StateMachineDefinitionIsForObjectType"
def machineStart := "StatusIsInitialInStateMachineDefinition"

/-- For this check two kinds of object type are as one that is independent, and how they are stored stays as it is. Where
the store may lack facts of a type, that an instance of it plays no role is only unknown (Core.Unknown). And an instance
that a state machine is for has a Status once it is there, which is a fact it plays a role in. -/
def excused (said : List Fact) : List Fact :=
  let begun := (ofType said machineStart).filterMap (·[1]?)
  ((ofType said Unknown.assumption).filterMap fun
    | [n, "open"] => some (independent, [n])
    | _ => none) ++
  (ofType said machineOf).filterMap fun
    | [d, n] => if begun.contains d then some (independent, [n]) else none
    | _ => none

/-- Independence removes exactly this type's implied obligation. The
identifier's mandatory roles and all explicit obligations remain. -/
theorem participation_iff (controls : List Fact) (primaries : List (Verbalization.BReading × String))
    (asserted : List (String × List Words))
    (mandatory : List (String × Nat)) :
    let ps := participation controls primaries asserted mandatory
    let candidates := participationCandidates controls primaries asserted mandatory
    ps.explicit = candidates.explicit ∧
    ∀ n rs subs, (n, rs, subs) ∈ ps.implied ↔
      (n, rs, subs) ∈ candidates.implied ∧ (independent, [n]) ∉ controls := by
  refine ⟨rfl, fun n rs subs => ?_⟩
  simp [participation, mem_ofType']

/-- Distinguish the implied disjunction from every declared mandatory on
the same roles. Each alternative is a one-role sequence. -/
def Participation.facts (ps : Participation) (s : Schema) : List Fact :=
  ps.implied.flatMap fun (noun, direct, subs) =>
    let c := noun ++ ".implied"
    let roles := direct ++ subs.map fun n => (subName n noun, 2, 1)
    [(impliesMandatory, [noun, c]), (classified, [c, "MC"]), (modality, [c, "Alethic"])] ++
    roles.zipIdx.flatMap fun ((k, _, j), i) =>
      match (s.fts.find? (·.name == k)).bind (·.roles[j]?) with
      | none => []
      | some (r, _) =>
        let id := c ++ "." ++ r
        [(spans, [c, r]), (sequenceNo, [id, toString (i+1)]), (spanPos, [id, "1"])]

/-- A simple mandatory applies to each object playing any asserted role of
the target's player or one of its subtypes. All subtype links participate,
including those outside the preferred identification path. Within each
occurrence the primary reading orders the roles, as in roleTableAll. -/
def covered (m : Model) (p : List Fact) (mandatory : List (String × String × Nat)) :
    Except String (List (String × List (String × Nat) × String × Nat)) := do
  let fts := m.fts
  let asserted ← assertedRoles fts m.modes p
  let ps := (ofType m.controls sub).filterMap fun
    | [a, b] => some (a.splitOn " ", b.splitOn " ")
    | _ => none
  let roles := asserted.flatMap fun (k, players) =>
    players.zipIdx.map fun (noun, j) => (upsOf ps ps.length noun, k, j)
  mandatory.mapM fun (c, k, j) => do
    let some noun := (fts.lookup k).bind (·[j]?) | throw s!"unknown mandatory role of {k}"
    let plays := playedAllIn roles noun
    if plays.isEmpty then throw s!"no asserted roles cover the mandatory role of {k}"
    return (c, plays, k, j)

/-- The declared mandatory roles of a model, covered. -/
def coverage (m : Model) (p : List Fact) := covered m p m.mandatoryById

end Core.Bootstrap
