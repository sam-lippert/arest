import LambdaHost.Core.MadeParts

/-! # The definitions of a fact type, each an object of its kind

What follows a change is a few definitions for each fact type, for each constraint and for each aggregate (Change.Item).
Each of them is an object that names its kind first, and one definition for each kind makes the function of every object
of that kind (Definition "The metamodel", equation K): so the program holds what the schema says, and once for all
schemas how it is done. -/
namespace Core.Made
open Mu Algebra JoinForm Join Change

/-! ## The kinds -/

/-- The kinds of the definitions that follow a change. -/
inductive Kind where
  /-- the parts that wait for a fact, by their stages -/
  | stages
  /-- what gives a fact again -/
  | again
  /-- the reasons of a fact -/
  | whys
  /-- a fact with the level it is concluded at -/
  | own
  /-- the instances that a fact names to be moved -/
  | subject
  /-- which of the facts given a state holds -/
  | held
  /-- how a constraint is told -/
  | told
  /-- the groups of an aggregate -/
  | fold
  /-- the roles that the instances of a population owe -/
  | owes
  /-- the instances that are of a population -/
  | plays
  /-- how a mandatory constraint is told -/
  | lacks
deriving DecidableEq

/-- The definition that makes the functions of a kind's objects. -/
def Kind.name : Kind → String
  | .stages => "kind:stages" | .again => "kind:again" | .whys => "kind:whys" | .own => "kind:own" | .subject => "kind:subject"
  | .held => "kind:held" | .told => "kind:told" | .fold => "kind:fold" | .owes => "kind:owes" | .plays => "kind:plays" | .lacks => "kind:lacks"
def Kind.maker : Kind → Form
  | .stages => stagesM | .again => againM | .whys => allWhysM | .own => ownM | .subject => subjectM
  | .held => heldM | .told => checkM | .fold => foldM | .owes => owesM | .plays => playsM | .lacks => toldM
def Kind.all : List Kind := [.stages, .again, .whys, .own, .subject, .held, .told, .fold, .owes, .plays, .lacks]
theorem Kind.mem_all (k : Kind) : k ∈ Kind.all := by cases k <;> decide

theorem Kind.pure (k : Kind) : k.maker.usesDedup = false := by cases k <;> decide

/-! ## The definitions of an item -/

instance (q : JRule) : Decidable (Sized q) := inferInstanceAs (Decidable (_ < _))
instance : (p : Part) → Decidable (PartOk p)
  | .joins q _ => inferInstanceAs (Decidable (Sized q))
  | .groups a head => inferInstanceAs (Decidable (Sized (ofRows a).jr ∧ Sized (seedR a.jr head)))
  | .given _ => isTrue trivial
  | .owes name _ => inferInstanceAs (Decidable (name ≠ "apndl"))
  | .lacks .. => isTrue trivial
instance (h : String) (c : Check) : Decidable (CheckOk h c) := inferInstanceAs (Decidable (_ ∧ _))

/-- A definition: the form that it means and, where a kind has it, the object that it is. -/
structure Said where
  name : String
  means : Unit → Form
  object : Option (Kind × (Unit → Obj)) := none

/-- A definition as it is written. -/
def Said.value (d : Said) : V := match d.object with
  | some (k, o) => madeV k.name (o ())
  | none => (d.means ()).toV

/-- A definition whose object the kind's maker makes the form of. -/
def Said.Sound (d : Said) : Prop := ∀ k o, d.object = some (k, o) → Makes (o ()) k.maker (d.means ())

/-- A sound definition, as it is written, means its form. -/
theorem Said.Sound.means {d : Said} (h : d.Sound) {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hm : defs["MADE"]? = some L.MADE)
    (hk : ∀ k : Kind, Den defs reg (.s k.name) = Den defs reg k.maker.toV) : Den defs reg d.value = Den defs reg (d.means ()).toV := by
  unfold Said.value
  split
  · rename_i k o e
    exact made_means hd hm (hk k) k.pure (h k o e)
  · rfl

/-- An object of a kind, where what is asked of it holds and it holds anything. -/
def objectIf (p : Prop) [Decidable p] (k : Kind) (o : Unit → Obj) : Option (Kind × (Unit → Obj)) := if p then some (k, o) else none
theorem sound_if {p : Prop} [Decidable p] {k : Kind} {o : Unit → Obj} {name : String} {means : Unit → Form}
    (h : p → Makes (o ()) k.maker (means ())) : Said.Sound ⟨name, means, objectIf p k o⟩ := by
  intro k' o' e
  simp only [objectIf] at e
  split at e
  · rename_i hp; injection e with e; injection e with e1 e2; subst e1; subst e2; exact h hp
  · cases e

/-- What is given with its stage, gathered: each stage once, in the order that they come in, with what is of it. -/
def byStage {α : Type} (xs : List (Nat × α)) : List (Nat × List α) :=
  (xs.map (·.1)).eraseDups.map fun n => (n, (xs.filter (·.1 == n)).map (·.2))
theorem byStage_all {α : Type} {P : α → Prop} {xs : List (Nat × α)} (h : ∀ x ∈ xs, P x.2) : ∀ s ∈ byStage xs, ∀ p ∈ s.2, P p := by
  intro s hs p hp
  simp only [byStage, List.mem_map] at hs
  obtain ⟨n, _, rfl⟩ := hs
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact h x (List.mem_filter.mp hx).1

/-- The parts of a definition by their stages. -/
def stagedSaid (name : String) (E : Setting) (ps : List (Nat × Part)) : Said :=
  ⟨name, fun _ => stagesF ((byStage ps).map fun (n, ps) => (n, ps.map (·.form E))),
    objectIf (ps ≠ [] ∧ ∀ p ∈ ps, PartOk p.2) .stages fun _ => stagesO E (byStage ps)⟩
theorem staged_sound (name : String) (E : Setting) (ps : List (Nat × Part)) : (stagedSaid name E ps).Sound :=
  sound_if fun h => mk_stages E _ (byStage_all h.2)

/-- Which of the facts given a state holds, found by their players at this role. -/
def heldSaid (k : String) (held : Nat) : Form :=
  .comp (.comp diffF (.pair (.sel 1) diffF)) (.pair (.sel 1) (.comp (atF k (some held)) (playersOf held)))

/-- The definitions of an item, each with the form that it means and the object that it is. -/
def _root_.Core.Change.Item.said : Item → List Said
  | .cell c k said denied again why own subjects held asked =>
    let E := asked.setting
    let wakes := (((said.map (·.1) ++ denied.map (·.1)).filter (4 ≤ ·)).map (· / 2)).eraseDups
    [stagedSaid ("from " ++ c) E said, stagedSaid ("against " ++ c) E denied,
     ⟨"again " ++ c, fun _ => Core.catF (again.map (·.form E)), objectIf (again ≠ [] ∧ ∀ p ∈ again, PartOk p) .again fun _ => .q (again.map (partO E))⟩] ++
    (why.toList.map fun rs => ⟨"why " ++ c, fun _ => .comp (.prim "dedup") (Core.catF (rs.map fun (r, text) => whyF E text r)),
      objectIf (rs ≠ [] ∧ ∀ r ∈ rs, Sized (heldR r.1)) .whys fun _ => .q (rs.map fun (r, text) => whyO E text r)⟩) ++
    [⟨"wakes " ++ c, fun _ => .const (.q (wakes.map .n)), none⟩,
     ⟨"own " ++ c, fun _ => (match own with | some n => .comp (.alpha (.pair (.const (.n n)) (.prim "id"))) (.sel 1) | none => .const (.q [])),
       objectIf (own ≠ none) .own fun _ => .q (own.toList.map .n)⟩,
     ⟨"subject " ++ c, fun _ => .comp (.prim "dedup") (Core.catF (subjects.map fun i => .comp (.alpha (.sel (i + 1))) (.sel 1))),
       objectIf (subjects ≠ []) .subject fun _ => nums (subjects.map (· + 1))⟩,
     ⟨"held " ++ c, fun _ => heldSaid k held, some (.held, fun _ => heldO k held)⟩]
  | .told h c asked => [⟨"told " ++ h, fun _ => c.toldF asked.setting h, objectIf (CheckOk h c) .told fun _ => checkO asked.setting h c⟩]
  | .folds name a seed asked => [⟨name, fun _ => Change.foldF asked.setting a seed,
      objectIf (Sized (ofRows a).jr ∧ Sized (seedR a.jr seed)) .fold fun _ => foldO asked.setting a seed⟩]
  | .owed owes plays o => [⟨owes, fun _ => o.owesF, some (.owes, fun _ => owedO o)⟩, ⟨plays, fun _ => o.playsF, some (.plays, fun _ => owedO o)⟩] ++
      o.roles.map fun (h, name, k, j) => ⟨"told " ++ h, fun _ => Owed.toldF plays name k j, objectIf (plays ≠ "apndl") .lacks fun _ => toldO plays name k j⟩

/-- **Each definition of an item is the object of its form.** -/
theorem _root_.Core.Change.Item.said_sound (i : Item) : ∀ d ∈ i.said, d.Sound := by
  cases i with
  | cell c k said denied again why own subjects held asked =>
    intro d hd
    simp only [Item.said, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Option.mem_toList] at hd
    rcases hd with ((rfl | rfl | rfl) | ⟨rs, _, rfl⟩) | rfl | rfl | rfl | rfl
    · exact staged_sound _ _ _
    · exact staged_sound _ _ _
    · exact sound_if fun h => mk_again _ _ h.2
    · exact sound_if fun h => mk_allWhys _ _ h.2
    · intro _ _ e; cases e
    · exact sound_if fun _ => mk_own _
    · exact sound_if fun _ => mk_subject _
    · intro k o e; injection e with e; injection e with e1 e2; subst e1; subst e2; exact mk_held _ _
  | told h c asked =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact sound_if fun h => mk_check _ _ _ h
  | folds name a seed asked =>
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact sound_if fun h => mk_fold _ _ _ h.1 h.2
  | owed owes plays o =>
    intro d hd
    simp only [Item.said, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hd
    rcases hd with (rfl | rfl) | ⟨r, _, rfl⟩
    · intro k o e; injection e with e; injection e with e1 e2; subst e1; subst e2; exact mk_owes _
    · intro k o e; injection e with e; injection e with e1 e2; subst e1; subst e2; exact mk_plays _
    · exact sound_if fun h => mk_told _ _ _ _ h

end Core.Made

namespace Core.Change
open Mu Algebra Made

/-- The definitions of an item as they are written. -/
def Item.definitions (i : Item) : List (String × (Unit → V)) := i.said.map fun d => (d.name, fun _ => d.value)

/-- **Each definition of an item, as it is written, means its form**, in a program that defines MADE and what makes the
functions of each kind. -/
theorem Item.definitions_mean (i : Item) {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hm : defs["MADE"]? = some L.MADE)
    (hk : ∀ k : Made.Kind, defs[k.name]? = some k.maker.toV) :
    i.definitions.map (fun p => (p.1, Den defs reg (p.2 ()))) = i.said.map fun d => (d.name, Den defs reg (d.means ()).toV) := by
  simp only [Item.definitions, List.map_map]
  exact List.map_congr_left fun d h => by
    simp only [Function.comp_apply, (i.said_sound d h).means hd hm fun k => Den_def defs reg (hk k)]

/-- The definitions that follow a change through those of its fact types, and what makes the functions of each kind. -/
def Source.following (D : Source) : List (String × (Unit → V)) :=
  let apart := D.apart.map (·.1)
  [("change:ask", fun _ => askF.toV), ("change:held", fun _ => heldF.toV), ("change:doubt", fun _ => whileNew (doubtF apart)),
    ("change:gain", fun _ => whileNew (gainF apart)),
    ("change:follow", fun _ => followV apart), ("change:breaks", fun _ => (breaksF apart 0).toV),
    ("change:why", fun _ => (whysF apart D.worded).toV),
    ("change:warns", fun _ => (breaksF apart 2).toV)] ++ Made.Kind.all.map fun k => (k.name, fun _ => k.maker.toV)

/-- Every definition of the schema's fact types. -/
def Source.definitions (D : Source) : List (String × (Unit → V)) := D.items.flatMap Item.definitions ++ D.following

end Core.Change
