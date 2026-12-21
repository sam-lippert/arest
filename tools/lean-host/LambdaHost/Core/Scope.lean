import LambdaHost.Core.Repair

namespace Core

/-- The slice for a changed instance. Positions are one-based, as in
Sql.roleReads. Bound roles name a cell. Endpoints select additional
cells from either side of a change. Supports select cells needed by a
producer whose result is keyed by a different entity. -/
structure CellScope where
  bound : List (String × Nat) := []
  endpoints : List (String × Nat) := []
  supports : List (String × Nat) := []
  /-- Fixed witnesses belong to particular producers. A lookup can serve several heads. -/
  producers : List (String × List (String × Nat × String)) := []
  wider : List String := []
  onDrop : List String := []
deriving Repr

namespace CellScope

abbrev Literal := String × Nat × String

def literals (s : CellScope) := (s.producers.flatMap Prod.snd).eraseDups

def owners (s : CellScope) (l : Literal) :=
  s.producers.filterMap fun (k, ls) => if ls.contains l then some k else none

def needed (s : CellScope) (ns : List String) :=
  s.literals.filter fun l => touch (s.owners l) ns

private def roleOf (l : Join.Leg) (x : Join.Arg) : Option (String × Nat) := do
  let i ← l.args.idxOf? x
  return (l.ft, i + 1)

/-- A rule local to one cell has a positive witness for the cell.
An unbound input changing that cell must either name it or force a
wider read. A rule returning another entity, e.g. a machine for an
instance, needs all its binding witnesses from the other relation. -/
private def follow (p : CellScope) (r : Join.JRule) (test retained : Bool) : Option CellScope := do
  let keyed := r.legs.filter fun l => (p.bound.lookup l.ft).isSome
  let target := if test then none else p.bound.lookup r.head
  if keyed.isEmpty && target.isNone then return p
  if keyed.isEmpty then
    -- An explicit entity link can project a stored state onto an
    -- instance. Include its inverse bindings before projecting.
    let j ← target
    let x ← r.out[j-1]?
    let .var _ := x | none
    let support ← (r.legs.filter (!·.neg)).findSome? (roleOf · x)
    return {p with supports := support :: p.supports}
  -- A rule may join several independently typed players. Each fixed
  -- role supplies a reverse lookup for the entire matching population.
  if !test && target.isNone && !retained then
    let fixed := keyed.filterMap fun l => do
      let (.val v, j) ← l.args.zipIdx.find? (fun (a, _) => match a with | .val _ => true | _ => false)
        | none
      return (l.ft, j+1, v)
    if fixed.length == keyed.length then return {p with producers := (r.head, fixed) :: p.producers}
  let witness ← keyed.find? (!·.neg)
  let i ← p.bound.lookup witness.ft
  let x ← witness.args[i-1]?
  let .var _ := x | none
  guard (keyed.all fun l => ((p.bound.lookup l.ft).bind fun j => l.args[j-1]?) == some x)
  let others := r.legs.filter fun l => (p.bound.lookup l.ft).isNone
  if let some j := target then guard (r.out[j-1]? == some x)
  else if !test then
    -- Entered or semi-derived heads retain their prior rows. A new
    -- positive witness suffices when the other legs have not changed.
    -- Explicit withdrawal must check all other possible witnesses.
    if retained && keyed.all (!·.neg) then
      return {p with wider := others.map (·.ft) ++ p.wider, onDrop := r.head :: p.onDrop}
    let support ← (others.filter (!·.neg)).findSome? (roleOf · x)
    return {p with supports := support :: p.supports}
  return {p with
    endpoints := (others.filterMap (roleOf · x)) ++ p.endpoints
    wider := (others.filterMap fun l => if (roleOf l x).isSome then none else some l.ft) ++ p.wider}

/-- Scope a relation only if every way to produce or check it is
covered. Cross-cell constraints and global folds retain the full
dependency slice. Compare against the constraint spans, never the
first column chosen by a table layout. -/
def plan (S : CSchema) (places : List String) (bound : List (String × Nat))
    (events : List (String × Nat)) : Option CellScope := do
  let heads := (ruleHeads S.lv).eraseDups
  let keyed := bound.map Prod.fst
  guard (!bound.isEmpty && !(S.aggs.any fun a => keyed.contains a.head || touch keyed (joinReads a.stand)))
  guard (!S.subs.any fun s => touch keyed (subReads s))
  guard (!S.xucs.any fun r => touch keyed (joinReads r))
  for (k, span) in S.ucs do
    if let some j := bound.lookup k then guard (span.contains (j - 1))
  let mut p : CellScope := {bound, endpoints := bound ++ events}
  for (legs, k, j) in S.mcs do
    let roles := (k,j) :: legs
    if keyed.contains k then
      for (f, i) in roles do
        if let some n := bound.lookup f then guard (n == i + 1)
        else p := {p with endpoints := (f, i + 1) :: p.endpoints}
    else if legs.any (fun (f, _) => keyed.contains f) then
      -- A new violation needs a new player or loss of its mandatory
      -- fact. Only the latter needs the other players of a shared key.
      if places.contains k then p := {p with onDrop := k :: p.onDrop}
      else p := {p with wider := k :: p.wider}
  for r in S.rules do p ← follow p r false (places.contains r.head)
  for r in S.tests do p ← follow p r true false
  -- A derived endpoint or a changing reverse witness might not be
  -- present in either input. Reopen the entire affected relation then.
  let extra := (p.endpoints.filter fun (k, _) => heads.contains k && !keyed.contains k).map Prod.fst
  let supports := p.supports.eraseDups
  guard (!supports.any fun (k, _) => heads.contains k)
  return {p with
    supports, endpoints := p.endpoints.eraseDups
    wider := (p.wider ++ extra ++ supports.map Prod.fst).eraseDups}

end CellScope
end Core
