/-
The paper's Theorem 2 (Generated-control representation), for the state-transition controls, in two readings.

First as the paper states it: the links the θ1 projection emits for an entity and a caller,
  links_c(e) = transitions(status(e)) ∩ auth_P(c), empty where P holds no fact of e,
are exactly the labels Definition 8 (i) calls operationally admissible.

Then as the command semantics reads it (Definition 5, Theorem 1): a label is among the links exactly when the command
whose trigger fact names it, entered for e by c, commits and fires a transition. Resolve adds the trigger fact; the
transition rule, guarded by that positive event, moves the status from a transition's source to its target; the
authorization constraint is alethic, so a trigger c is not authorized for is a violation and the state is unchanged.
So the generated controls are sound and complete for what a command would do, not only for a restatement of them.

The schema and population are kept abstract: what the theorem reads of them is the transition facts, which entities P
holds, the status of each, and the authorization P derives (a grant to the user, an access role, an organization or
any user, already closed under derivation), every label authorized when S declares no user.
-/
namespace Admissibility

abbrev Entity := String
abbrev Status := String
abbrev Label := String
abbrev Caller := String

structure Transition where
  label : Label
  source : Status
  target : Status
deriving DecidableEq, Repr

structure Schema where
  transitions : List Transition
  declaresUser : Bool

structure Population where
  holds : List Entity
  status : Entity → Option Status
  grants : List (Caller × Label)

/-- auth_P(c): whether P authorizes c for a label's operation; every label where S declares no user. -/
def authorized (S : Schema) (P : Population) (c : Caller) (l : Label) : Bool :=
  !S.declaresUser || P.grants.contains (c, l)

/-- transitions(s): the transition facts with source s, projected to their labels. -/
def transitionsFrom (S : Schema) (s : Status) : List Label :=
  (S.transitions.filter (·.source == s)).map (·.label)

/-- links_c(e), its transition part: transitions(status(e)) ∩ auth_P(c), and nothing where P holds no fact of e. -/
def links (S : Schema) (P : Population) (c : Caller) (e : Entity) : List Label :=
  if P.holds.contains e then
    match P.status e with
    | some s => (transitionsFrom S s).filter (authorized S P c)
    | none => []
  else []

/-- Definition 8 (i): a label is admissible for e and c when it names a transition whose source is status(e), P
authorizes c for it, and P still holds e. -/
def Adm (S : Schema) (P : Population) (e : Entity) (c : Caller) (l : Label) : Prop :=
  e ∈ P.holds ∧ ∃ t ∈ S.transitions, t.label = l ∧ P.status e = some t.source ∧ authorized S P c l = true

/-- Theorem 2, transition controls: the emitted links are exactly the operationally admissible labels. -/
theorem links_iff_adm (S : Schema) (P : Population) (c : Caller) (e : Entity) (l : Label) :
    l ∈ links S P c e ↔ Adm S P e c l := by
  unfold links Adm transitionsFrom
  by_cases h : e ∈ P.holds
  · have hc : P.holds.contains e = true := List.contains_iff_mem.mpr h
    simp only [hc, ite_true]
    cases hs : P.status e with
    | none => simp
    | some s =>
      simp only [List.mem_filter, List.mem_map, Option.some.injEq]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, ha⟩
        simp only [beq_iff_eq] at ht
        exact ⟨h, t, ht.1, rfl, ht.2.symm, ha⟩
      · rintro ⟨-, t, ht, rfl, hsrc, ha⟩
        exact ⟨⟨t, by simp [ht, hsrc], rfl⟩, ha⟩
  · simp [h]

/-- The command of a control: the trigger fact of a label, entered for an entity by a caller. -/
structure Command where
  label : Label
  entity : Entity
  caller : Caller

/-- What create_S does with a transition command: whether it commits, whether it fires a transition, and the state
after it. Resolve adds the trigger fact; the alethic authorization constraint rejects a trigger the caller is not
authorized for, and one naming an entity P holds no fact of; otherwise the command commits, and the transition rule
fires the first transition of the label whose source is the entity's status, moving it to the target. -/
structure Outcome where
  commits : Bool
  fires : Bool
  after : Population

def create (S : Schema) (P : Population) (k : Command) : Outcome :=
  if P.holds.contains k.entity && authorized S P k.caller k.label then
    match P.status k.entity with
    | some s =>
      match S.transitions.find? (fun t => t.label == k.label && t.source == s) with
      | some t => ⟨true, true, { P with status := fun x => if x = k.entity then some t.target else P.status x }⟩
      | none => ⟨true, false, P⟩
    | none => ⟨true, false, P⟩
  else ⟨false, false, P⟩

/-- Theorem 2 read through the command semantics: a label is among e's links for c exactly when its command, entered
for e by c, commits and fires a transition. -/
theorem links_iff_fires (S : Schema) (P : Population) (c : Caller) (e : Entity) (l : Label) :
    l ∈ links S P c e ↔ (create S P ⟨l, e, c⟩).fires = true := by
  rw [links_iff_adm]
  unfold Adm create
  by_cases h : e ∈ P.holds
  · have hc : P.holds.contains e = true := List.contains_iff_mem.mpr h
    by_cases ha : authorized S P c l = true
    · simp only [hc, ha, Bool.and_self, ite_true]
      cases hs : P.status e with
      | none => simp
      | some s =>
        cases hf : S.transitions.find? (fun t => t.label == l && t.source == s) with
        | none =>
          simp only [hf, Option.some.injEq]
          constructor
          · rintro ⟨-, t, ht, rfl, hsrc⟩
            have := List.find?_eq_none.mp hf t ht
            simp [hsrc] at this
          · simp
        | some t =>
          simp only [hf, Option.some.injEq, iff_true]
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact ⟨h, t, List.mem_of_find?_eq_some hf, hp.1, hp.2.symm, trivial⟩
    · have hf : authorized S P c l = false := by simpa using ha
      simp [hf]
  · simp [h]

/-- Theorem 1's commit rule for these commands: an unauthorized command does not commit, and the state is unchanged. -/
theorem unauthorized_is_refused (S : Schema) (P : Population) (k : Command)
    (h : authorized S P k.caller k.label = false) :
    (create S P k).commits = false ∧ (create S P k).after.holds = P.holds := by
  unfold create
  simp [h]

/-! ## The relational controls (Definition 8 (ii))

A declared fact type whose uniqueness spans one role makes that role's player functional in it: the relational map puts
it as a column of the player's table that refers to the other role's player. From an entity of the functional role's
type the fact type gives a peer control (to the entity referred to); from an entity of the other role's type it gives
child controls (the entities that refer to it) and their collection. Each is a label of its own kind, so the kinds are
disjoint by construction. -/

/-- A functional fact type: its uniqueness spans the role `subject` plays, so each subject has at most one `object`. -/
structure Functional where
  factType : String
  subject : String
  object : String

/-- A relational control: the peer a functional fact type refers to, or the children that refer to an entity, or
their collection. -/
inductive Nav where
  | peer (factType : String)
  | child (factType : String)
  | collection (factType : String)
deriving DecidableEq

def Nav.label : Nav → Label
  | .peer f => "peer:" ++ f
  | .child f => "child:" ++ f
  | .collection f => "collection:" ++ f

/-- nav(e): each declared functional fact type in which e's type plays a role, projected to its controls: the peer where
e's type is the functional role's player, the children and their collection where it is the other role's. -/
def nav (fs : List Functional) (ty : Option String) : List Nav :=
  match ty with
  | some t =>
    (fs.filter (·.subject == t)).map (fun f => .peer f.factType) ++
    (fs.filter (·.object == t)).flatMap (fun f => [.child f.factType, .collection f.factType])
  | none => []

/-- links_c(e), its relational part: nav(e) ∩ auth_P(c), and nothing where P holds no fact of e. -/
def navLinks (S : Schema) (P : Population) (fs : List Functional) (typeOf : Entity → Option String)
    (c : Caller) (e : Entity) : List Nav :=
  if P.holds.contains e then (nav fs (typeOf e)).filter (fun n => authorized S P c n.label) else []

/-- Definition 8 (ii): a relational control is admissible for e and c when a declared functional fact type induces it
in the direction its uniqueness determines (a peer from the functional role's side, children and their collection
from the other), P authorizes c for it, and P still holds e. -/
def AdmNav (S : Schema) (P : Population) (fs : List Functional) (typeOf : Entity → Option String)
    (e : Entity) (c : Caller) (n : Nav) : Prop :=
  e ∈ P.holds ∧ ∃ t, typeOf e = some t ∧ ∃ f ∈ fs,
    ((n = .peer f.factType ∧ f.subject = t) ∨
     ((n = .child f.factType ∨ n = .collection f.factType) ∧ f.object = t)) ∧
    authorized S P c n.label = true

/-- Theorem 2, relational controls: the emitted relational links are exactly the admissible relational controls. -/
theorem navLinks_iff_adm (S : Schema) (P : Population) (fs : List Functional) (typeOf : Entity → Option String)
    (c : Caller) (e : Entity) (n : Nav) :
    n ∈ navLinks S P fs typeOf c e ↔ AdmNav S P fs typeOf e c n := by
  unfold navLinks AdmNav nav
  by_cases h : e ∈ P.holds
  · have hc : P.holds.contains e = true := List.contains_iff_mem.mpr h
    simp only [hc, ite_true, List.mem_filter]
    cases ht : typeOf e with
    | none => simp
    | some t =>
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false, beq_iff_eq, Option.some.injEq]
      constructor
      · rintro ⟨hn | ⟨f, ⟨hf, hs⟩, hk⟩, ha⟩
        · obtain ⟨f, ⟨hf, hs⟩, rfl⟩ := hn
          exact ⟨h, t, rfl, f, hf, Or.inl ⟨rfl, hs⟩, ha⟩
        · exact ⟨h, t, rfl, f, hf, Or.inr ⟨hk, hs⟩, ha⟩
      · rintro ⟨-, t', rfl, f, hf, hk, ha⟩
        refine ⟨?_, ha⟩
        rcases hk with ⟨rfl, hs⟩ | ⟨hk, hs⟩
        · exact Or.inl ⟨f, ⟨hf, hs⟩, rfl⟩
        · exact Or.inr ⟨f, ⟨hf, hs⟩, hk⟩
  · simp [h]

/-- A control of either kind: a state transition's label, or a relational control. -/
inductive Control where
  | transition (l : Label)
  | relational (n : Nav)

/-- Theorem 2 whole: links_c(e) = (nav(e) ∪ transitions(status(e))) ∩ auth_P(c) is exactly Adm_{S,P}(e, c), each
control admissible in exactly one of Definition 8's two ways, by its kind. -/
def allLinks (S : Schema) (P : Population) (fs : List Functional) (typeOf : Entity → Option String)
    (c : Caller) (e : Entity) : List Control :=
  (links S P c e).map .transition ++ (navLinks S P fs typeOf c e).map .relational

def AdmAll (S : Schema) (P : Population) (fs : List Functional) (typeOf : Entity → Option String)
    (e : Entity) (c : Caller) : Control → Prop
  | .transition l => Adm S P e c l
  | .relational n => AdmNav S P fs typeOf e c n

theorem allLinks_iff_adm (S : Schema) (P : Population) (fs : List Functional) (typeOf : Entity → Option String)
    (c : Caller) (e : Entity) (k : Control) :
    k ∈ allLinks S P fs typeOf c e ↔ AdmAll S P fs typeOf e c k := by
  unfold allLinks AdmAll
  cases k with
  | transition l =>
    simp only [List.mem_append, List.mem_map, Control.transition.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, or_false]
    exact links_iff_adm S P c e l
  | relational n =>
    simp only [List.mem_append, List.mem_map, Control.relational.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, false_or]
    exact navLinks_iff_adm S P fs typeOf c e n

end Admissibility
