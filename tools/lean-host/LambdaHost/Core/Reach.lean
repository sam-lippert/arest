import LambdaHost.Core.DefaultForms
import LambdaHost.Core.Judge
import LambdaHost.Core.Ask
import LambdaHost.Core.Check

/-! # What a change can reach

A change to a population is judged over the facts it can reach, and over no others. A rule or a constraint is a join,
so a changed fact reaches its conclusion through the values it shares with the join's other legs: each leg is read at a
role whose value is already known, and says the values of the leg's other roles in turn. The conclusions reached this
way are the only ones derived again, each from every rule that gives it, and what they reach is followed likewise.

The plan of these reads is made once, from the schema. A *tag* names a set of values: those a changed fact of one fact
type has at one role, or those the facts read at one step have at one role. A *node* reads one fact type at one role for
the values of one tag. The loop below fills the tags from the changed facts until no value is new. -/
namespace Core.Reach
open Mu Algebra

abbrev Tag := Nat

/-- The values a leg states at its positions, which a fact matching it holds. -/
abbrev Consts := List (Nat × String)

/-- Of the facts holding these values, the value at a position to a tag, or, at no position, only that there is such a
fact: the empty value. -/
structure Emit where
  consts : Consts
  pos : Option Nat
  tag : Tag
deriving DecidableEq, Hashable, Repr

/-- One fact type read at one role, or whole, for the values of a tag. -/
structure Node where
  ft : String
  pos : Option Nat
  src : Tag
deriving DecidableEq, Hashable, Repr

/-- The plan: the tags a changed fact of a fact type fills, the reads with what their facts fill, the values passed
from a tag to another, a value given where a tag holds any, for each conclusion the role by which it is limited and the
tag of the values it is limited to, the same for each constraint, and the fact types that can change. -/
structure Plan where
  seeds : List (String × List Emit) := []
  reads : List (Node × List Emit) := []
  flows : List (Tag × Tag) := []
  gives : List (Tag × Tag × String) := []
  keys : List (String × Option Nat × Tag) := []
  checks : List (String × Option Nat × Tag) := []
  changes : List String := []

/-! ## The schema's joins -/

/-- What the plan is made from: the fact types with a table, the roles whose value names one fact, the roles whose new
values no read can say (what an aggregate folds to), the fact types that can change, and the literal relations, whose
facts are the schema's own: no table holds them and no change touches them. -/
structure Schema where
  tables : Std.HashSet String
  single : Std.HashSet (String × Nat)
  silent : Std.HashSet (String × Nat)
  changes : Std.HashSet String
  literal : Std.HashSet String

def constsOf (l : Join.Leg) : Consts :=
  l.args.zipIdx.filterMap fun (a, i) => match a with | .val c => some (i, c) | .var _ => none

def varsOf (l : Join.Leg) : List (Nat × Nat) :=
  l.args.zipIdx.filterMap fun (a, i) => match a with | .var v => some (v, i) | .val _ => none

/-- The variables of a leg whose values a fact matching it shares with the join, each with its role. A denied leg is
asked over what the said legs before it bind, and any value does for a variable they do not. -/
def shared (legs : Array Join.Leg) (i : Nat) : List (Nat × Nat) :=
  match legs[i]? with
  | none => []
  | some l =>
    if l.neg then
      let bound := ((legs.toList.take i).filter (!·.neg)).flatMap fun m => (varsOf m).map (·.1)
      (varsOf l).filter fun (v, _) => bound.contains v
    else varsOf l

/-- The leg to read next and the role to read it at, over the variables known: a said leg before a denied one, and
among those one whose value names one fact, then one that states a value, then the first. A said leg no known variable
reaches is read by a value it states, and whole only where it states none. -/
def pick (e : Schema) (legs : Array Join.Leg) (rest : List Nat) (known : List Nat) : Option (Nat × Option Nat) :=
  let score := fun (i : Nat) => do
    let l ← legs[i]?
    let at' := (shared legs i).filter fun (v, _) => known.contains v
    let one := at'.find? fun (_, j) => e.single.contains (l.ft, j)
    let j ← (one.orElse fun _ => at'.head?).map (·.2)
    return ((if l.neg then 10 else 0) + (if one.isSome then 0 else if (constsOf l).isEmpty then 2 else 1), i, j)
  let best := (rest.filterMap score).foldl (init := none) fun (b : Option (Nat × Nat × Nat)) x =>
    match b with | none => some x | some y => if x.1 < y.1 then some x else b
  let stated := fun (i : Nat) => (legs[i]?).bind fun l => (constsOf l).head?.map (·.1)
  let said := fun (i : Nat) => (legs[i]?).any (!·.neg)
  let first := (rest.find? fun i => said i && (stated i).isSome).orElse fun _ => rest.find? said
  match best, first with
  | some (s, i, j), some w => if s < 10 then some (i, some j) else some (w, stated w)
  | some (_, i, j), none => some (i, some j)
  | none, some w => some (w, stated w)
  | none, none => rest.head?.map fun i => (i, stated i)

/-- The variables a read leg makes known: those of a said leg at a role whose values can be said. -/
def learns (e : Schema) (l : Join.Leg) : List (Nat × Nat) :=
  if l.neg then [] else (varsOf l).filter fun (_, j) => !e.silent.contains (l.ft, j)

/-- The order in which a join's legs are read from the variables known, each with its role. -/
def order (e : Schema) (legs : Array Join.Leg) : Nat → List Nat → List Nat → List (Nat × Option Nat)
  | 0, _, _ => []
  | k + 1, rest, known =>
    match pick e legs rest known with
    | none => []
    | some (i, j) =>
      let more := match legs[i]? with | some l => (learns e l).map (·.1) | none => []
      (i, j) :: order e legs k (rest.erase i) (known ++ more)

/-! ## The plan -/

/-- What a rule says at a role of its conclusion. -/
inductive Src where
  | tags (ts : List Tag)
  | val (c : String)
  | silent

structure Build where
  next : Nat := 0
  views : Std.HashMap String (Array Emit) := {}
  delta : Std.HashMap (String × Consts × Option Nat) Tag := {}
  nodeIx : Std.HashMap Node Nat := {}
  nodes : Array Node := #[]
  emits : Array (Array Emit) := #[]
  emitIx : Std.HashMap (Nat × Consts × Nat) Tag := {}
  made : Array (String × Array Src × Tag) := #[]
  given : Std.HashMap (Tag × String) Tag := {}

abbrev M := StateM Build

/-- The values a changed fact of a fact type holding these values has at a role. -/
def changed (ft : String) (cs : Consts) (j : Option Nat) : M Tag := do
  let b ← get
  if let some t := b.delta[(ft, cs, j)]? then return t
  let t := b.next
  set { b with
    next := t + 1, delta := b.delta.insert (ft, cs, j) t
    views := b.views.insert ft ((b.views.getD ft #[]).push ⟨cs, j, t⟩) }
  return t

def node (ft : String) (pos : Option Nat) (src : Tag) : M Nat := do
  let b ← get
  let n : Node := ⟨ft, pos, src⟩
  if let some i := b.nodeIx[n]? then return i
  let i := b.nodes.size
  set { b with nodeIx := b.nodeIx.insert n i, nodes := b.nodes.push n, emits := b.emits.push #[] }
  return i

/-- The values the facts a node reads have at a role, of those holding these values. -/
def read (n : Nat) (cs : Consts) (j : Nat) : M Tag := do
  let b ← get
  if let some t := b.emitIx[(n, cs, j)]? then return t
  let t := b.next
  set { b with
    next := t + 1, emitIx := b.emitIx.insert (n, cs, j) t
    emits := b.emits.modify n (·.push ⟨cs, some j, t⟩) }
  return t

/-- The tag that holds a value a leg states, wherever `active` holds one. -/
def standing (active : Tag) (c : String) : M Tag := do
  let b ← get
  if let some t := b.given[(active, c)]? then return t
  let t := b.next
  set { b with next := t + 1, given := b.given.insert (active, c) t }
  return t

/-- Read a join's legs in their order from the variables known, `active` holding a value where the join is asked. A
variable has the values of the facts read and of the changed ones, which no table holds yet. -/
def follow (e : Schema) (legs : Array Join.Leg) (rest : List Nat) (known : Std.HashMap Nat (List Tag))
    (active : Tag) : M (Std.HashMap Nat (List Tag)) := do
  let mut known := known
  for (i, pos) in order e legs rest.length rest (known.toList.map (·.1)) do
    let some l := legs[i]? | continue
    let cs := constsOf l
    let srcs ← match pos.bind (l.args[·]?) with
      | some (.var v) => pure (known.getD v []).eraseDups
      | some (.val c) => pure [← standing active c]
      | none => pure [active]
    let mut nodes := []
    if e.tables.contains l.ft then
      for s in srcs do nodes := (← node l.ft pos s) :: nodes
    for (v, j) in learns e l do
      unless known.contains v do
        let mut ts := []
        for n in nodes do ts := (← read n cs j) :: ts
        if e.changes.contains l.ft then ts := (← changed l.ft cs (some j)) :: ts
        known := known.insert v ts
  return known

/-- From each leg of a rule that a changed fact can match, the conclusions it reaches. -/
def reaches (e : Schema) (r : Join.JRule) : M Unit := do
  let legs := r.legs.toArray
  for (l, i) in r.legs.zipIdx do
    unless e.changes.contains l.ft do continue
    let cs := constsOf l
    let mut known : Std.HashMap Nat (List Tag) := {}
    for (v, j) in shared legs i do
      unless e.silent.contains (l.ft, j) || known.contains v do
        known := known.insert v [← changed l.ft cs (some j)]
    let j := (List.range l.args.length).find? fun j => !e.silent.contains (l.ft, j)
    let active ← changed l.ft cs j
    let found ← follow e legs ((List.range legs.size).erase i) known active
    let outs := r.out.map fun
      | .val c => Src.val c
      | .var v => match found[v]? with | some ts => Src.tags ts | none => Src.silent
    modify fun b => { b with made := b.made.push (r.head, outs.toArray, active) }

/-- How many legs of the rules are read whole where their conclusion is known at a role. -/
def wholes (e : Schema) (rs : List Join.JRule) (p : Nat) : Nat :=
  (rs.map fun r =>
    let known := match r.out[p]? with | some (.var v) => [v] | _ => []
    ((order e r.legs.toArray r.legs.length (List.range r.legs.length) known).filter (·.2.isNone)).length).sum

/-- The role a conclusion is limited by: one every rule says, from which the fewest legs are read whole, and among
those one whose value names one fact. -/
def keyRole (e : Schema) (among : List Nat) (h : String) (rs : List Join.JRule) : Option Nat :=
  let ps := among.filter fun p => !e.silent.contains (h, p) && rs.all fun r => p < r.out.length
  let scored := ps.map fun p => (2 * wholes e rs p + if e.single.contains (h, p) then 0 else 1, p)
  (scored.foldl (init := none) fun (b : Option (Nat × Nat)) x =>
    match b with | none => some x | some y => if x.1 < y.1 then some x else b).map (·.2)

/-- Each rule that gives a conclusion reached, read from the conclusion's value at its key role. -/
def supports (e : Schema) (h : String) (key : Option Nat) (rs : List Join.JRule) : M Tag := do
  let d ← changed h [] key
  if e.tables.contains h then discard (node h key d)
  for r in rs do
    let known : Std.HashMap Nat (List Tag) := match key.bind (r.out[·]?) with
      | some (.var v) => ({} : Std.HashMap Nat (List Tag)).insert v [d]
      | _ => {}
    discard (follow e r.legs.toArray (List.range r.legs.length) known d)
  return d

/-- A machine: its object type, the Statuses an instance can be left in, its Transitions and its triggers, each at the
position of the instance. -/
structure Machine where
  ty : String
  statuses : List String
  transitions : List String
  triggers : List (String × Nat)

/-- An instance's standing is walked again where its filing or a fact of a trigger changes. -/
def stands (e : Schema) (ik cur passed : String) (m : Machine) : M Unit := do
  let subject ← changed ("subject " ++ m.ty) [] (some 0)
  let mut from' := [← changed ik [(1, m.ty)] (some 0)]
  for (k, i) in m.triggers do
    let n ← node ik (some 0) (← changed k [] (some i))
    from' := (← read n [(1, m.ty)] 0) :: from'
  modify fun b => { b with made := b.made.push ("subject " ++ m.ty, #[.tags from'], subject) }
  for ft in [ik, cur, passed] do
    if e.tables.contains ft then discard (node ft (some 0) subject)
  for s in m.statuses do
    modify fun b => { b with made := b.made.push (cur, #[.tags [subject], .val s], subject) }
  unless passed.isEmpty do
    for t in m.transitions do
      modify fun b => { b with made := b.made.push (passed, #[.tags [subject], .val t], subject) }

/-! ## The constraints as rules

Each constraint is judged by a key: a uniqueness by the roles it spans, a mandatory role by its player, a join by what
it concludes. A rule concluding the key from each join the constraint reads says which keys a change can touch, and
reading from the key every such join says all that decides it. -/

/-- A leg over a fact type with fresh variables from `base`, and one variable shared at a role. -/
def sharing (ft : String) (n j v base : Nat) (neg : Bool := false) : Join.Leg :=
  { ft, neg, args := (List.range n).map fun i => .var (if i == j then v else base + i) }

def checksOf (arity : Std.HashMap String Nat) (S : CSchema) : List (String × List Nat × List Join.JRule) :=
  let n := fun k => arity.getD k 0
  let named := fun (h : String) (r : Join.JRule) => { r with head := h }
  (S.mcs.mapIdx fun i (ps, k, j) => ("mandatory " ++ toString i, [0], ps.map fun (f, p) =>
      { head := "mandatory " ++ toString i, out := [.var 0]
        legs := [sharing f (n f) p 0 1, sharing k (n k) j 0 (n f + 1) true] })) ++
    (S.tests.mapIdx fun i q => let h := "test " ++ toString i; (h, List.range q.out.length, [named h q])) ++
    (S.xucs.mapIdx fun i x => let h := "external " ++ toString i; (h, xucKs x, [named h x])) ++
    S.subs.mapIdx fun i s => let h := "subset " ++ toString i; (h, List.range s.1.out.length, [named h s.1, named h s.2])

/-- The pairs of facts of a fact type alike at the roles span, the values of both in one row. -/
def alikeRule (h k : String) (n : Nat) (span : List Nat) : Join.JRule :=
  let second := (List.range n).map fun i => Join.Arg.var (if span.contains i then i else n + i)
  { head := h, out := (List.range n).map .var ++ second
    legs := [{ ft := k, args := (List.range n).map .var }, { ft := k, args := second }] }

/-- The joins a deontic schema warns by: its constraints as the schema's own are read (checksOf), and for each of its
uniqueness constraints the pairs of facts alike at the roles it spans. Such a constraint can be broken in the store, so
its role names no one fact, and the facts alike there are asked for as any join's rows are. -/
def dutiesOf (arity : Std.HashMap String Nat) (S : CSchema) : List (String × List Nat × List Join.JRule) :=
  ((checksOf arity S).map fun (h, among, rs) => ("duty " ++ h, among, rs.map fun r => { r with head := "duty " ++ h })) ++
    S.ucs.mapIdx fun i (k, span) =>
      let h := "duty unique " ++ toString i
      (h, span, [alikeRule h k (arity.getD k 0) span])

/-- An aggregate as a rule: its join, concluding the group's key with no value at the place of what it folds to. -/
def grouped (a : Agg.ARule) : Join.JRule :=
  let key := a.jr.out.take a.nkey
  { a.jr with head := a.head, out := key.take a.pos ++ .var (nextVar a.jr) :: key.drop a.pos }

/-- The fact type whose entered facts stand under a name, or the name itself. -/
def unmark (D : List Dflt) (k : String) : String := ((D.find? (·.mark == k)).map (·.ft)).getD k

/-- A rule reading the fact types themselves in the place of the names their entered facts stand under. -/
def unmarked (D : List Dflt) (r : Join.JRule) : Join.JRule :=
  { r with legs := r.legs.map fun l => { l with ft := unmark D l.ft } }

/-- A rule of a fact type with a default reads what is entered at each key, which it yields to. -/
def yielding (D : List Dflt) (r : Join.JRule) : Join.JRule := unmarked D (yield D r)

/-- The roles whose new values no read can say: what an aggregate folds to, and what a rule says only from such. -/
def silentRoles (S : CSchema) : Std.HashSet (String × Nat) := Id.run do
  let mut out : Std.HashSet (String × Nat) := {}
  for a in S.aggs do out := out.insert (a.head, a.pos)
  for _ in [:S.rules.length + 1] do
    let mut next := out
    for r in S.rules do
      for (a, i) in r.out.zipIdx do
        if let .var v := a then
          let said := (r.legs.filter (!·.neg)).flatMap fun l =>
            (varsOf l).filterMap fun (w, j) => if w == v then some (l.ft, j) else none
          if !said.isEmpty && said.all out.contains then next := next.insert (r.head, i)
    if next.size == out.size then break
    out := next
  return out

/-- A mandatory role is judged for a player that comes to play another role or loses the mandatory one, and where it
still plays the mandatory one that settles it. What else it plays is asked of the store only for the rest. -/
def witness (e : Schema) (name : String) (m : List (String × Nat) × String × Nat) : M Unit := do
  let (ps, k, j) := m
  if e.silent.contains (k, j) then return
  let d ← changed name [] (some 0)
  let from' ← ((ps ++ [(k, j)]).filter fun f => e.changes.contains f.1 && !e.silent.contains f).mapM fun (f, p) =>
    changed f [] (some p)
  if e.tables.contains k then discard (node k (some j) d)
  modify fun b => { b with made := b.made.push (name, #[.tags from'], d) }

def widths (arity : List (String × Nat)) : Std.HashMap String Nat :=
  arity.foldl (fun m (k, n) => if m.contains k then m else m.insert k n) {}

/-- The rules that give what a change can reach: the schema's, each aggregate's join and each constraint's. -/
def conclusions (S : CSchema) (D : List Dflt) : List Join.JRule := S.rules.map (yielding D) ++ S.aggs.map grouped

def followed (S : CSchema) (D : List Dflt) (arity : List (String × Nat)) : List Join.JRule :=
  conclusions S D ++ (checksOf (widths arity) S).flatMap (·.2.2)

def setting (S : CSchema) (D : List Dflt) (tables entered : List String) (ik cur passed : String) : Schema where
  tables := .ofList tables
  single := .ofList (S.ucs.filterMap fun (k, span) => match span with | [i] => some (k, i) | _ => none)
  silent := silentRoles S
  changes := .ofList (entered ++ (conclusions S D).map (·.head) ++ [ik, cur, passed].filter (· != ""))
  literal := .ofList (S.lits.map (·.1))

/-- The plan of a schema. `arity` gives every fact type's roles, `tables` those the store holds, `entered` those a
change can enter or withdraw, and `settled` the mandatory roles the store answers for by player. `checks` are the
joins whose rows are compared, each with the roles they are compared by, the schema's constraints where none are given. -/
def plan (S : CSchema) (D : List Dflt) (arity : List (String × Nat)) (tables entered : List String)
    (ik cur passed : String) (ms : List Machine) (settled : List (List (String × Nat) × String × Nat) := [])
    (checks : List (String × List Nat × List Join.JRule) := checksOf (widths arity) S) : Plan := Id.run do
  let ar := widths arity
  let rules := conclusions S D
  let heads := (rules.map (·.head)).eraseDups
  let e := setting S D tables entered ik cur passed
  let by' : Std.HashMap String (List Join.JRule) :=
    rules.reverse.foldl (fun m r => m.insert r.head (r :: m.getD r.head [])) {}
  let act : M (List (String × Option Nat × Tag) × List (String × Option Nat × Tag)) := do
    let mut keys := []
    let mut compared := []
    for h in heads do
      let rs := by'.getD h []
      let n := ar.getD h ((rs.head?.map (·.out.length)).getD 0)
      -- a value entered at a key takes the place of another there, so the facts alike at a key are asked for together
      let kept := (D.find? (·.ft == h)).map (·.keys) |>.getD []
      let key := keyRole e ((List.range n).filter fun p => kept.all (·.contains p)) h rs
      for r in rs do reaches e r
      keys := (h, key, ← supports e h key rs) :: keys
    for (h, among, rs) in checks do
      for r in rs do reaches e r
      let key := keyRole e among h rs
      compared := (h, key, ← supports e h key rs) :: compared
    for (m, i) in settled.zipIdx do witness e ("settled " ++ toString i) m
    -- the facts a change enters or withdraws, and those alike under a uniqueness constraint
    let spans : Std.HashMap String (List (List Nat)) :=
      S.ucs.foldl (fun m (k, span) => m.insert k (span :: m.getD k [])) {}
    for k in e.changes.toList do
      if e.tables.contains k then
        let n := ar.getD k 0
        let open' := fun p => !e.silent.contains (k, p)
        for span in (spans.getD k []) ++ [List.range n] do
          let p := (span.find? fun p => open' p && e.single.contains (k, p)).orElse fun _ => span.find? open'
          discard (node k p (← changed k [] p))
    for m in ms do stands e ik cur passed m
    return (keys, compared)
  let ((keys, checks), b) := act.run {}
  let mut flows : Array (Tag × Tag) := #[]
  let mut gives : Array (Tag × Tag × String) := #[]
  for (h, outs, active) in b.made do
    for v in b.views.getD h #[] do
      let fits := v.consts.all fun (i, c) => match outs[i]? with | some (.val c') => c == c' | _ => true
      if fits then
        match v.pos.bind (outs[·]?) with
        | some (.tags ts) => for t in ts do flows := flows.push (t, v.tag)
        | some (.val c) => gives := gives.push (active, v.tag, c)
        | some .silent => pure ()
        | none => gives := gives.push (active, v.tag, "")
  for ((active, c), t) in b.given.toList do gives := gives.push (active, t, c)
  -- a value is passed on only where a read or a conclusion waits for it
  let mut live : Std.HashSet Tag := ((keys ++ checks).map (·.2.2)).foldl (·.insert ·) {}
  for n in b.nodes do live := live.insert n.src
  let mut into : Std.HashMap Tag (List Tag) := {}
  for (s, t) in flows do into := into.insert t (s :: into.getD t [])
  for (s, t, _) in gives do into := into.insert t (s :: into.getD t [])
  let mut queue := live.toList
  while !queue.isEmpty do
    let mut more := []
    for t in queue do
      for s in into.getD t [] do
        unless live.contains s do live := live.insert s; more := s :: more
    queue := more
  let kept := fun (es : Array Emit) => (es.filter fun x => live.contains x.tag).toList
  return {
    seeds := b.views.toList.map fun (k, es) => (k, kept es)
    reads := (b.nodes.zip (b.emits.map kept)).toList
    flows := (flows.filter fun (_, t) => live.contains t).toList.eraseDups
    gives := (gives.filter fun (_, t, _) => live.contains t).toList.eraseDups
    keys, checks
    changes := e.changes.toList ++ checks.map (·.1) }

/-- The roles the plan reads by, which the store indexes, each position counted from 1. -/
def Plan.roles (p : Plan) : List (String × Nat) :=
  (p.reads.filterMap fun (n, _) => n.pos.map fun j => (n.ft, j + 1)).eraseDups

/-! ## The rules limited to what is reached

Each rule gets a leg over the values its conclusion is asked for, before its others, so it is joined from those (Bancilhon,
Maier, Sagiv and Ullman's magic sets). The leg is of a fact type of its own, whose facts the loop below states. -/

def asked (h : String) : String := "asked " ++ h

/-- A rule joined from the values its conclusion is asked for at a role, or where it is asked for at all. -/
def demand (h : String) (key : Option Nat) (out : List Join.Arg) (r : Join.JRule) : Join.JRule :=
  { r with legs := { ft := asked h, args := [(key.bind (out[·]?)).getD (.val "")] } :: r.legs }

/-- The first value under each name. -/
def firsts {α : Type} (l : List (String × α)) : Std.HashMap String α := l.foldr (fun (k, v) m => m.insert k v) {}

abbrev Keys := Std.HashMap String (Option Nat × Tag)

def limitRule (keys : Keys) (r : Join.JRule) : Join.JRule :=
  match keys[r.head]? with | some (key, _) => demand r.head key r.out r | none => r

def limitAgg (keys : Keys) (a : Agg.ARule) : Agg.ARule :=
  match keys[a.head]? with
  | some (key, _) => { a with jr := demand a.head key (grouped a).out a.jr }
  | none => a

def Plan.limit (p : Plan) (S : CSchema) : CSchema :=
  let keys := firsts p.keys
  { S with rules := S.rules.map (limitRule keys), aggs := S.aggs.map (limitAgg keys) }

/-! ## The loop -/

def op (k : String) (f : Form) := Form.comp (.prim k) f
def bin (k : String) (x y : Form) := op k (.pair x y)
def nilF := Form.const (.q [])
def each (f xs : Form) := Form.comp (.alpha f) xs
def pickF (p xs : Form) := Form.comp (.filter p) xs

/-- ⟨position, row⟩ to the row's value there, for the positions from i, of which there are k. -/
def valueAt (i : Nat) : Nat → Form
  | 0 => .const (.a "")
  | k + 1 => .cond (bin "eq" (.sel 1) (.const (.n i))) (.comp (.sel i) (.sel 2)) (valueAt (i + 1) k)

def Emit.obj (e : Emit) : Obj :=
  .q [.q (e.consts.map fun (i, c) => .q [.n (i + 2), .a c]), .n ((e.pos.map (· + 2)).getD 0), .n e.tag]

/-- ⟨fact, ⟨values stated, position, tag⟩⟩ to the tag with the fact's value there, where it holds the values. -/
def emitF (width : Nat) : Form :=
  let value := Form.comp (valueAt 2 width) (.pair (.comp (.sel 2) (.sel 2)) (.sel 1))
  let pair := listF [listF [.comp (.sel 3) (.sel 2), value]]
  let agrees := bin "eq" (.comp (valueAt 2 width) (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))) (.comp (.sel 2) (.sel 2))
  let misses := pickF (op "not" agrees) (bin "distl" (.sel 1) (.comp (.sel 1) (.sel 2)))
  .cond (op "null" (.comp (.sel 1) (.sel 2))) pair (.cond (op "null" misses) pair nilF)

/-- ⟨facts, what each fills⟩ to the tags filled, each with a value. -/
def emitsF (width : Nat) : Form :=
  .cond (op "null" (.sel 2)) nilF
    (op "concat" (each (op "concat" (.comp (.alpha (emitF width)) (.prim "distr"))) (op "distl" (.pair (.sel 1) (.sel 2)))))

/-- ⟨⟨role, what its facts fill⟩, ⟨database, values⟩⟩ to ⟨the tags filled, the facts with one of the values there⟩. -/
def roleF (width : Nat) : Form :=
  .comp (.pair (.comp (emitsF width) (.pair (.sel 2) (.sel 1))) (.sel 2))
    (.pair (.comp (.sel 2) (.sel 1))
      (op "app:roleSets" (listF [.comp (.sel 1) (.sel 2), listF [.comp (.sel 1) (.sel 1)], .comp (.sel 2) (.sel 2)])))

/-- ⟨⟨fact type, what its facts fill⟩, ⟨database, values⟩⟩ to ⟨the tags filled, all its facts⟩. -/
def wholeF (width : Nat) (load : Form) : Form :=
  .comp (.pair (.comp (emitsF width) (.pair (.sel 2) (.sel 1))) (.sel 2))
    (.pair (.comp (.sel 2) (.sel 1)) (.comp load (.pair (.comp (.sel 1) (.sel 2)) (listF [.comp (.sel 1) (.sel 1)]))))

/-- ⟨database, values, ⟨tag, tags passed to, values given, roles read, tables read⟩⟩ to ⟨the tags filled, the facts
read⟩. -/
def stepF (width : Nat) (load : Form) : Form :=
  let entry := fun i => Form.comp (.sel i) (.sel 3)
  let flows := op "concat" (each (.prim "distl") (bin "distr" (entry 2) (.sel 2)))
  let on := fun f i => each f (bin "distr" (entry i) (.pair (.sel 1) (.sel 2)))
  .comp (.pair (op "concat" (listF [.sel 1, .sel 2, op "concat" (each (.sel 1) (.sel 3))]))
      (op "concat" (each (.sel 2) (.sel 3))))
    (listF [flows, entry 3, bin "concat" (on (roleF width) 4) (on (wholeF width load) 5)])

/-- ⟨database, ⟨tag, its pairs⟩⟩ to what its values say, for the tag that has an entry. -/
def runF (width : Nat) (load : Form) (ix : Obj) : Form :=
  let values := each (.sel 2) (.comp (.sel 2) (.sel 2))
  each (stepF width load) (each (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .sel 2])
    (bin "distl" (.pair (.sel 1) values) (bin "theta:at_key" (.comp (.sel 1) (.sel 2)) (.const ix))))

/-- ⟨database, tags filled anew, tags filled, facts read⟩ to the next. -/
def roundF (width : Nat) (load : Form) (ix : Obj) : Form :=
  let groups := Form.comp Ask.groupsF (.pair (.const (.n 1)) (.sel 2))
  let answers := op "concat" (each (runF width load ix) (bin "distl" (.sel 1) groups))
  -- ⟨database, filled, facts, answers⟩
  let next := listF [.sel 1, .comp diffF (.pair (op "dedup" (op "concat" (each (.sel 1) (.sel 4)))) (.sel 2)), .sel 2,
    bin "concat" (.sel 3) (op "concat" (each (.sel 2) (.sel 4)))]
  .comp next (listF [.sel 1, bin "concat" (.sel 3) (.sel 2), .sel 4, answers])

def gather {κ α : Type} [BEq κ] [Hashable κ] (l : List (κ × List α)) : Std.HashMap κ (List α) :=
  l.foldr (fun (k, xs) m => m.insert k (xs ++ m.getD k [])) {}

/-- A read by a role, with what its facts fill; and a read of a whole fact type. -/
def roleRead (n : Node) (es : List Emit) : List Obj := match n.pos with
  | some j => [.q [.q [.a n.ft, .n (j + 1)], .q (es.map Emit.obj)]]
  | none => []

def wholeRead (n : Node) (es : List Emit) : List Obj := match n.pos with
  | some _ => []
  | none => [.q [.a n.ft, .q (es.map Emit.obj)]]

/-- What the values of each tag say, by the tag. -/
def Plan.actions (p : Plan) : Obj :=
  let flows := gather (p.flows.map fun (s, t) => (s, [Obj.n t]))
  let gives := gather (p.gives.map fun (s, t, v) => (s, [Obj.q [.n t, .a v]]))
  let roles := gather (p.reads.map fun (n, es) => (n.src, roleRead n es))
  let whole := gather (p.reads.map fun (n, es) => (n.src, wholeRead n es))
  let tags := (Std.HashSet.ofList (p.flows.map (·.1) ++ p.gives.map (·.1) ++ p.reads.map (·.1.src))).toList
  Sql.keyed (tags.map fun t =>
    .q [.n t, .q (flows.getD t []), .q (gives.getD t []), .q (roles.getD t []), .q (whole.getD t [])])

/-- ⟨database, changed facts⟩ to the loop's first state: what the changed facts fill. -/
def Plan.startF (p : Plan) (width : Nat) : Form :=
  let fills := op "concat" (each (.sel 2) (bin "theta:at_key" (.sel 1)
    (.const (Sql.keyed (p.seeds.map fun (k, es) => .q [.a k, .q (es.map Emit.obj)])))))
  listF [.sel 1, op "dedup" (op "concat" (each (.comp (emitsF width) (.pair (listF [.prim "id"]) fills)) (.sel 2))),
    nilF, nilF]

/-- The loop's last state to the facts read, and the values each conclusion is asked for. -/
def Plan.answerF (p : Plan) : Form :=
  let want := each (listF [.comp (.sel 2) (.sel 2), .comp (.sel 2) (.sel 1)])
    (op "concat" (each (.comp (.prim "distl") (.pair (.prim "id") (bin "theta:at_key" (.sel 1)
      (.const (Sql.keyed (p.keys.map fun (h, _, t) => .q [.n t, .a (asked h)])))))) (.sel 3)))
  bin "concat" (op "dedup" (.sel 4)) want

/-- The most roles a fact type has. -/
def widest (arity : List (String × Nat)) : Nat := (arity.map (·.2)).foldl max 0

/-- ⟨database, changed facts⟩ to the facts they reach, and the values each conclusion is asked for. -/
def Plan.reachV (p : Plan) (load : Form) (arity : List (String × Nat)) : V :=
  form "COMP" [p.answerF.toV, form "WHILE" [(op "not" (op "null" (.sel 2))).toV,
    (roundF (widest arity) load p.actions).toV], (p.startF (widest arity)).toV]

/-- Whether an emit names only roles there are. -/
def Emit.within (e : Emit) (n : Nat) : Bool := e.pos.all (decide <| · < n) && e.consts.all fun c => decide (c.1 < n)

/-- Whether the loop runs as planned: each emit and each read names a role its fact type has, and the plan's lists are
of a size the machine numbers. -/
def Plan.runs (p : Plan) (arity : List (String × Nat)) : Bool :=
  let ar := widths arity
  let fits := fun k (es : List Emit) => (ar[k]?).all fun n => decide (n ≤ widest arity) && es.all (·.within n)
  p.seeds.all (fun (k, es) => fits k es) && p.reads.all (fun (n, es) => fits n.ft es) &&
    decide (p.seeds.length < 2 ^ 62) && decide (p.keys.length < 2 ^ 62) &&
    decide (p.flows.length + p.gives.length + p.reads.length < 2 ^ 62)

/-- The conclusions asked for among the facts, each fact type once. -/
def Plan.headsF (p : Plan) : Form :=
  let ix := (keyedP (.q [.n 1, .q (p.keys.map fun (h, _, _) => .q [.a (asked h), .a h])])).getD (.q [])
  op "dedup" (each (.sel 2) (op "concat" (each (bin "theta:at_key" (.sel 1) (.const ix)) (.prim "id"))))

/-- ⟨facts, facts⟩: of the first, those of these fact types that the second asks for, or all but those. -/
def Plan.askedF (p : Plan) (among : List String) (them : Bool := true) : Form :=
  let rows := p.keys.filterMap fun (h, k, _) =>
    if among.contains h then some (Obj.q [.a h, .a (asked h), .n ((k.map (· + 2)).getD 0)]) else none
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let names := p.keys.map fun (h, _, _) => Obj.a (asked h)
  let wanted := pickF (bin "theta:has_key" (.sel 1)
    (.const ((keyedP (.q [.n 1, .q (names.map fun n => .q [n])])).getD (.q [])))) (.sel 2)
  let keyed := bin "theta:keyed" (.const (.n 1)) (each (.pair (.prim "id") (.prim "id")) wanted)
  -- ⟨fact, keyed⟩
  let row := Form.comp (.sel 1) (bin "theta:at_key" (.comp (.sel 1) (.sel 1)) (.const ix))
  -- ⟨row, fact, keyed⟩
  let width := (p.keys.map fun (_, k, _) => (k.map (· + 1)).getD 0).foldl max 0
  let value := Form.comp (valueAt 2 width) (.pair (.comp (.sel 3) (.sel 1)) (.sel 2))
  let hit := Form.comp (bin "theta:has_key" (listF [.comp (.sel 2) (.sel 1), value]) (.sel 3))
    (listF [row, .sel 1, .sel 2])
  let stale := Form.cond (bin "theta:has_key" (.comp (.sel 1) (.sel 1)) (.const ix)) hit (.const F)
  each (.sel 1) (pickF (if them then stale else op "not" stale) (bin "distr" (.sel 1) keyed))

end Core.Reach
