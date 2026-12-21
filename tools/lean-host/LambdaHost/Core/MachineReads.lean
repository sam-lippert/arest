import LambdaHost.Core.Serve

/-! The history of a subject is addressed by its own role. The other
legs of a process rule are addressed by following the variables of the
same join. Read both the prior steps and possible steps of the walk.
A type can have multiple definitions and a definition many edges. -/
namespace Core.MachineReads
open Serve

inductive Source where
  | subject
  | steps
  | role (ft : String) (position : Nat)
deriving BEq, Repr

structure Probe where
  ft : String
  position : Nat
  source : Source
deriving BEq, Repr

abbrev Layer := List Probe
abbrev Bindings := List (Nat × Source)

private def bind (b : Bindings) (l : Join.Leg) : Bindings := Id.run do
  if l.neg then return b
  let mut out := b
  for (a,i) in l.args.zipIdx do
    if let .var v := a then
      if (out.lookup v).isNone then out := (v, .role l.ft (i+1)) :: out
  return out

private def resolve (b : Bindings) (l : Join.Leg) : Option Probe :=
  l.args.zipIdx.findSome? fun (a,i) => do
    let .var v := a | none
    return ⟨l.ft,i+1,← b.lookup v⟩

/-- Every unbound leg must be reachable from the player of the output,
a retained membership, or a step of the same walk. Only a positive
input can bind another variable. A denied input is still probed. -/
def path (A : App) (s : CellScope) (r : Join.JRule) : Option (List Layer) := do
  let j ← s.bound.lookup r.head
  let some (Join.Arg.var x) := r.out[j-1]? | none
  let mut b : Bindings := [(x, .subject)]
  let mut remaining : List Join.Leg := []
  for l in r.legs do
    if let some i := s.bound.lookup l.ft then
      guard (l.args[i-1]? == some (.var x))
      if !l.neg && l.ft == A.ik then b := bind b l
      if !l.neg && l.ft == A.passed && i == 1 then
        if let some (Join.Arg.var v) := l.args[1]? then
          if (b.lookup v).isNone then b := (v, .steps) :: b
    else
      -- Input availability is a read question. A materialized
      -- derivation can supply a leg without accepting direct writes.
      guard (A.names.contains l.ft && (A.fts.lookup l.ft).any (·.length == l.args.length))
      remaining := l :: remaining
  let mut layers := []
  for _ in [:remaining.length] do
    if remaining.isEmpty then break
    let next := remaining.filterMap (resolve b)
    guard (!next.isEmpty)
    layers := next :: layers
    let prior := b
    for l in remaining do
      if (resolve prior l).isSome then b := bind b l
    remaining := remaining.filter fun l => (resolve prior l).isNone
  guard remaining.isEmpty
  return layers.reverse

def merge : List Layer → List Layer → List Layer
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ++ y).eraseDups :: merge xs ys

structure Plan where
  inputs : List String
  stages : List Layer

/-- Restrict the optimization to retained-membership edits with local
heads. Checks, aggregates and affected supports without a player-bound
path force the ordinary loader. All producers of each head participate. -/
def plan (A : App) (s : CellScope) (p : Repair) : Option Plan := do
  guard (!A.ms.isEmpty && s.bound.contains (A.ik, 1))
  let bound := s.bound.map Prod.fst
  let ok := fun (hs : List String) =>
    !hs.contains A.ik && hs.all bound.contains && !touch hs s.wider &&
    !A.S.aggs.any (fun a => hs.contains a.head) &&
    A.repairSchema.readLists.all fun ks => !touch hs ks || ks.all bound.contains
  let changes ← ([A.cur, A.passed].filter (· != "")).mapM (p.impact.lookup ·)
  guard (changes.all ok)
  -- A guard input can change through a local unary derivation such
  -- as powered → active. Validate its entire impact just as for events.
  let subjects := (subjectRoles A).filterMap fun (k,_) =>
    if (A.P.lookup k).isSome && bound.contains k then some k else none
  let inputs := (eventKeys A.ms ++ subjects).eraseDups.filter fun k =>
    (p.impact.lookup k).any ok && !s.onDrop.contains k
  guard (!inputs.isEmpty)
  let hs := (changes.flatten ++ inputs.flatMap (look p.impact)).eraseDups
  let mut stages := []
  for r in A.S.rules do
    if hs.contains r.head then stages := merge stages (← path A s r)
  guard (!stages.isEmpty)
  return ⟨inputs, stages⟩

def roles (A : App) : List (String × Nat) :=
  let roots := A.cur :: A.passed :: eventKeys A.ms ++ (subjectRoles A).map Prod.fst
  match plan A (cellScope A) (repairPlan A.repairSchema roots) with
  | none => []
  | some q => (q.stages.flatten.map fun e => (e.ft, e.position)).eraseDups

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def col (k : String) (i : Nat) := Form.comp (.alpha (.sel (i+1))) (typeF k)

/-- A membership can license several transitions, including a newly
permitted step absent from the previous history. Include them all. -/
def possibleF (A : App) : Form :=
  let rows := A.ms.flatMap fun m => m.steps.map fun st => Obj.q [.a m.ty, .a st.tr]
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let transitions := Form.comp (.alpha (op "theta:at_key" (.pair (.prim "id") (.const ix)))) (col A.ik 2)
  catF [col A.passed 2, .comp (.alpha (.sel 2)) (op "concat" transitions)]

/-- Over ⟨db, subjects, rows so far⟩. A layer uses only earlier
replies. Deduplicate pairs before each call and facts after each reply. -/
def layerF (A : App) (layer : Layer) : Form :=
  let pairs := layer.map fun e =>
    let ids := match e.source with
      | .subject => Form.sel 2
      | .steps => Form.comp (possibleF A) (.sel 3)
      | .role k i => Form.comp (col k i) (.sel 3)
    op "distl" (.pair (.const (.q [.a e.ft, .n e.position])) ids)
  let extra := op "app:roles" (.pair (.sel 1) (op "dedup" (catF pairs)))
  listF [.sel 1, .sel 2, op "dedup" (catF [.sel 3, extra])]

/-- Over ⟨db, read names, filed rows, withdrawals⟩. No relation is
elided just because its name resembles part of the process vocabulary.
Every omitted relation must have a compiled probe. -/
def loader (A : App) (s : CellScope) (p : Repair) (q : Plan) : Form :=
  let ordinary := loadCellsF s p
  let outputs := (q.stages.flatten.map (·.ft)).eraseDups
  let bound := s.bound.map Prod.fst
  let outside := fun f ns => op "null" (.comp diffF (.pair f (.const (atoms ns))))
  let approved := outside (.comp (.alpha (.sel 1)) (.sel 3)) (A.ik :: q.inputs)
  let covered := outside (.sel 2) (bound ++ outputs)
  let requested := Form.comp diffF (.pair (.sel 2) (.const (atoms outputs)))
  let first := Form.comp ordinary (listF [.sel 1, requested, .sel 3, .sel 4])
  let ids := op "dedup" (.comp (playersF s.endpoints) (.sel 3))
  let seed := listF [.sel 1, ids, first]
  let batch := q.stages.foldl (fun f layer => Form.comp (layerF A layer) f) seed
  .cond (op "and" (.pair approved covered)) (.comp (.sel 3) batch) ordinary

def focused (A : App) (p : Repair) : Option Form :=
  let s := cellScope A
  (plan A s p).map (loader A s p)

end Core.MachineReads
