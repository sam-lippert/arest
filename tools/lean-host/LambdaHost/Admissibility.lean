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

The relational controls (Definition 8 (ii)) are each binary fact type's multiplicity read at the roles an entity's types
play (navLinks_iff_adm), and the two kinds together are Theorem 2 whole (allLinks_iff_adm) and Corollary 2 over both
(controlMap_nonredundant). The commands here are transitions alone: a relational control has no command, so its
admissibility is Definition 8 (ii)'s condition as stated, and what the theorem says of it is that the links compute that
condition.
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

A binary fact type's multiplicity is its uniqueness constraints: one that spans a role alone makes each player of that
role relate to at most one player of the other, and the relational map puts the fact type as a column of that player's
table referring to the other's player, the mapping's foreign key, and a one-to-one fact type, unique at both roles, as a
column of one of the two tables; a binary fact type with no uniqueness on one role alone is a table of its own, keyed by
both roles. Navigation reads the multiplicity at each role an entity's types play, oriented as Corollary 3 orients the
foreign key: from a player of role i the fact type gives the peer control where a uniqueness spans role i alone (the
entity refers to at most one), the child controls and their collection where one spans the other role alone (each player
of the other role refers to at most one, so those that refer to this entity are its children), and the collection where
neither does (each player relates to many of the other's). The proof of Theorem 2 words the peer's condition as a
uniqueness spanning the opposite role; Corollary 3, whose orientation this follows, puts it at the entity's own role. So
a many-to-one fact type gives its many side the peer and its one side the children and their collection; a one-to-one
fact type gives each side all three, which name the at most one entity it relates to, and makes each side's type a child
of the other's (childOf), so the two share a rank, as types on a cycle do in Corollary 3; and a many-to-many fact type
gives each side the collection. A control names its fact type and the role the entity plays, so each role of a ring fact
type gives its own, and the kinds are distinct constructors, so they are disjoint.

Controls follow the entity's types, not its facts: the peer control is offered where P holds no fact of the fact type
with the entity at that role, and then names no entity, and the child controls and their collection where none refers to
it; what a control navigates to is not modeled. A relational control reads what it navigates to, so the operation P must
authorize c for is reading, rd, whichever control it is. -/

/-- A binary fact type as navigation reads it: the types playing its first and second roles, and whether a uniqueness
spans each role alone. -/
structure Rel where
  factType : String
  first : String
  second : String
  uniqueFirst : Bool
  uniqueSecond : Bool
deriving DecidableEq

/-- The type playing role i of a binary fact type: the first at role 0, the second at the other. -/
def Rel.player (r : Rel) (i : Nat) : String := if i = 0 then r.first else r.second

/-- Whether a uniqueness spans role i of a binary fact type alone. -/
def Rel.unique (r : Rel) (i : Nat) : Bool := if i = 0 then r.uniqueFirst else r.uniqueSecond

/-- A relational control of a fact type, named by the role an entity plays in it and its kind: the peer, the at most one
entity the entity refers to; the children, the entities that refer to it; or their collection. It names no entity: what
it navigates to is not modeled. -/
inductive Nav where
  | peer (factType : String) (role : Nat)
  | child (factType : String) (role : Nat)
  | collection (factType : String) (role : Nat)
deriving DecidableEq, Repr

/-- The controls a binary fact type gives a player of role i, by its multiplicity: the peer where a uniqueness spans
role i alone, the children and their collection where one spans the other role alone, and the collection where neither
does. -/
def roleNav (r : Rel) (i : Nat) : List Nav :=
  (if r.unique i then [.peer r.factType i] else []) ++
  (if r.unique (1 - i) then [.child r.factType i, .collection r.factType i] else []) ++
  (if r.unique i || r.unique (1 - i) then [] else [.collection r.factType i])

/-- nav(e): for each binary fact type and each of its two roles that one of e's types plays, the controls the
multiplicity at that role gives. -/
def nav (rs : List Rel) (tys : List String) : List Nav :=
  rs.flatMap fun r => [0, 1].flatMap fun i => if tys.contains (r.player i) then roleNav r i else []

/-- links_c(e), its relational part: nav(e) where P authorizes c to read, and nothing where P holds no fact of e. -/
def navLinks (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String) (rd : Label)
    (c : Caller) (e : Entity) : List Nav :=
  if P.holds.contains e && authorized S P c rd then nav rs (typesOf e) else []

/-- Definition 8 (ii): a relational control is admissible for e and c when a binary fact type, at a role one of e's
types plays, induces it in the direction its multiplicity determines (the peer where a uniqueness spans that role alone,
the children and their collection where one spans the other role alone, the collection where neither does), P
authorizes c to read, and P still holds e. -/
def AdmNav (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String) (rd : Label)
    (e : Entity) (c : Caller) (n : Nav) : Prop :=
  e ∈ P.holds ∧ authorized S P c rd = true ∧ ∃ r ∈ rs, ∃ i, i < 2 ∧ r.player i ∈ typesOf e ∧
    ((n = .peer r.factType i ∧ r.unique i = true) ∨
     ((n = .child r.factType i ∨ n = .collection r.factType i) ∧ r.unique (1 - i) = true) ∨
     (n = .collection r.factType i ∧ r.unique i = false ∧ r.unique (1 - i) = false))

theorem mem_roleNav (r : Rel) (i : Nat) (n : Nav) :
    n ∈ roleNav r i ↔ (n = .peer r.factType i ∧ r.unique i = true) ∨
      ((n = .child r.factType i ∨ n = .collection r.factType i) ∧ r.unique (1 - i) = true) ∨
      (n = .collection r.factType i ∧ r.unique i = false ∧ r.unique (1 - i) = false) := by
  unfold roleNav
  cases r.unique i <;> cases r.unique (1 - i) <;> simp

theorem mem_nav (rs : List Rel) (tys : List String) (n : Nav) :
    n ∈ nav rs tys ↔ ∃ r ∈ rs, ∃ i, i < 2 ∧ r.player i ∈ tys ∧ n ∈ roleNav r i := by
  unfold nav
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨r, hr, i, hi, hn⟩
    by_cases ht : r.player i ∈ tys
    · exact ⟨r, hr, i, by omega, ht, by simpa [List.contains_iff_mem, ht] using hn⟩
    · simp [ht] at hn
  · rintro ⟨r, hr, i, hi, ht, hn⟩
    refine ⟨r, hr, i, by omega, ?_⟩
    simp [ht, hn]

/-- Theorem 2, relational controls: the relational links navLinks computes are exactly the admissible relational
controls. -/
theorem navLinks_iff_adm (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String) (rd : Label)
    (c : Caller) (e : Entity) (n : Nav) :
    n ∈ navLinks S P rs typesOf rd c e ↔ AdmNav S P rs typesOf rd e c n := by
  unfold navLinks AdmNav
  by_cases h : e ∈ P.holds
  · have hc : P.holds.contains e = true := List.contains_iff_mem.mpr h
    by_cases ha : authorized S P c rd = true
    · simp only [hc, ha, Bool.and_self, ite_true, mem_nav, mem_roleNav, h, true_and]
    · have hf : authorized S P c rd = false := by simpa using ha
      simp [hf]
  · simp [h]

/-- A many-to-one fact type gives its many side the peer, and its one side the children and their collection. -/
example : nav [⟨"OrderIsPlacedByCustomer", "Order", "Customer", true, false⟩] ["Order"] =
    [.peer "OrderIsPlacedByCustomer" 0] := by decide

example : nav [⟨"OrderIsPlacedByCustomer", "Order", "Customer", true, false⟩] ["Customer"] =
    [.child "OrderIsPlacedByCustomer" 1, .collection "OrderIsPlacedByCustomer" 1] := by decide

/-- A one-to-one fact type gives each side the peer, the child and its collection, which name the same entity where
there is one. -/
example : nav [⟨"CountryHasCapitalCity", "Country", "City", true, true⟩] ["City"] =
    [.peer "CountryHasCapitalCity" 1, .child "CountryHasCapitalCity" 1, .collection "CountryHasCapitalCity" 1] := by
  decide

example : nav [⟨"CountryHasCapitalCity", "Country", "City", true, true⟩] ["Country"] =
    [.peer "CountryHasCapitalCity" 0, .child "CountryHasCapitalCity" 0, .collection "CountryHasCapitalCity" 0] := by
  decide

/-- A many-to-many fact type gives each side the collection, and a ring fact type gives each of its roles its own. -/
example : nav [⟨"PersonKnowsPerson", "Person", "Person", false, false⟩] ["Person"] =
    [.collection "PersonKnowsPerson" 0, .collection "PersonKnowsPerson" 1] := by decide

/-- A control of either kind: a state transition's label, or a relational control. -/
inductive Control where
  | transition (l : Label)
  | relational (n : Nav)

/-- Theorem 2 whole: links_c(e) = (nav(e) ∪ transitions(status(e))) ∩ auth_P(c), each control kept where P authorizes c
for its operation (a transition's label, and reading for a relational control), is exactly Adm_{S,P}(e, c), each
control admissible in exactly one of Definition 8's two ways, by its kind. -/
def allLinks (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String) (rd : Label)
    (c : Caller) (e : Entity) : List Control :=
  (links S P c e).map .transition ++ (navLinks S P rs typesOf rd c e).map .relational

def AdmAll (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String) (rd : Label)
    (e : Entity) (c : Caller) : Control → Prop
  | .transition l => Adm S P e c l
  | .relational n => AdmNav S P rs typesOf rd e c n

theorem allLinks_iff_adm (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String) (rd : Label)
    (c : Caller) (e : Entity) (k : Control) :
    k ∈ allLinks S P rs typesOf rd c e ↔ AdmAll S P rs typesOf rd e c k := by
  unfold allLinks AdmAll
  cases k with
  | transition l =>
    simp only [List.mem_append, List.mem_map, Control.transition.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, or_false]
    exact links_iff_adm S P c e l
  | relational n =>
    simp only [List.mem_append, List.mem_map, Control.relational.injEq, exists_eq_right, reduceCtorEq, and_false,
      exists_false, false_or]
    exact navLinks_iff_adm S P rs typesOf rd c e n


/-! ## Corollary 2 (Control-map nonredundancy)

Any separately authored control map that holds every operationally admissible control and only those holds exactly
the generated links: it adds nothing the model does not already say. -/

theorem controlMap_nonredundant (S : Schema) (P : Population) (rs : List Rel) (typesOf : Entity → List String)
    (rd : Label) (H : Caller → Entity → List Control)
    (hH : ∀ c e k, k ∈ H c e ↔ AdmAll S P rs typesOf rd e c k) :
    ∀ c e k, k ∈ H c e ↔ k ∈ allLinks S P rs typesOf rd c e := by
  intro c e k
  rw [hH, allLinks_iff_adm]

/-! ## Corollary 3 (The view hierarchy)

f is a child of g when a functional fact type maps f to g (a uniqueness constraint on f's role alone, the mapping's
foreign key). Removing the parentless types round by round ranks every type; when removal stalls, the types left,
which lie on or under a cycle of the child relation, share the rank at which it stalled. A parent's rank is below its
child's, unless both stalled together. -/

section Hierarchy
variable {τ : Type} [DecidableEq τ] (par : τ → τ → Bool)

/-- The types of R with no parent in R. -/
def parentless (R : List τ) : List τ := R.filter fun t => !(R.any fun g => par t g)

/-- Each type with its rank and whether it was ranked when removal stalled. -/
def ranks : Nat → Nat → List τ → List (τ × Nat × Bool)
  | 0, k, R => R.map fun t => (t, k, true)
  | f + 1, k, R =>
    match R with
    | [] => []
    | _ :: _ =>
      let P0 := parentless par R
      if P0 = [] then R.map fun t => (t, k, true)
      else P0.map (fun t => (t, k, false)) ++ ranks f (k + 1) (R.filter fun t => !(P0.contains t))

omit [DecidableEq τ] in
theorem mem_parentless {R : List τ} {t : τ} :
    t ∈ parentless par R ↔ t ∈ R ∧ ∀ g ∈ R, par t g = false := by
  simp [parentless, List.mem_filter, List.any_eq_false]

/-- What the ranking says of the types it is given: each entry is one of them, at rank k or later; every one of them
has an entry (fuel allowing); and a parent among them is ranked below its child, or beside it when both stalled. -/
theorem ranks_spec : ∀ (f k : Nat) (R : List τ),
    (∀ e ∈ ranks par f k R, e.1 ∈ R ∧ k ≤ e.2.1) ∧
    (R.length ≤ f → ∀ t ∈ R, ∃ kt st, (t, kt, st) ∈ ranks par f k R) ∧
    (∀ t kt st, (t, kt, st) ∈ ranks par f k R → ∀ g ∈ R, par t g = true →
      ∀ kg sg, (g, kg, sg) ∈ ranks par f k R → kg < kt ∨ (kg = kt ∧ st = true ∧ sg = true)) := by
  intro f
  induction f with
  | zero =>
    intro k R
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [ranks, List.mem_map] at he
      obtain ⟨t, ht, rfl⟩ := he
      exact ⟨ht, Nat.le_refl _⟩
    · intro hl t ht
      have : R = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp at ht
    · intro t kt st ht g _ _ kg sg hg
      simp only [ranks, List.mem_map, Prod.mk.injEq] at ht hg
      obtain ⟨_, _, _, h1, h2⟩ := ht
      obtain ⟨_, _, _, h3, h4⟩ := hg
      exact Or.inr ⟨by omega, h2.symm, h4.symm⟩
  | succ f ih =>
    intro k R
    cases R with
    | nil => simp [ranks]
    | cons r rs =>
      by_cases h0 : parentless par (r :: rs) = []
      · -- removal stalls: every type left shares rank k
        have e : ranks par (f + 1) k (r :: rs) = (r :: rs).map fun t => (t, k, true) := by
          simp only [ranks, h0, ite_true]
        rw [e]
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          simp only [List.mem_map] at he
          obtain ⟨t, ht, rfl⟩ := he
          exact ⟨ht, Nat.le_refl _⟩
        · intro _ t ht
          exact ⟨k, true, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
        · intro t kt st ht g _ _ kg sg hg
          simp only [List.mem_map, Prod.mk.injEq] at ht hg
          obtain ⟨_, _, _, h1, h2⟩ := ht
          obtain ⟨_, _, _, h3, h4⟩ := hg
          exact Or.inr ⟨by omega, h2.symm, h4.symm⟩
      · -- the parentless types take rank k, the rest are ranked from k + 1
        obtain ⟨R, hR⟩ : ∃ R, R = r :: rs := ⟨_, rfl⟩
        obtain ⟨P0, hP0⟩ : ∃ P0, P0 = parentless par R := ⟨_, rfl⟩
        obtain ⟨R', hR'⟩ : ∃ R', R' = R.filter (fun t => !(P0.contains t)) := ⟨_, rfl⟩
        have h0' : P0 ≠ [] := by rw [hP0, hR]; exact h0
        have e : ranks par (f + 1) k (r :: rs) = P0.map (fun t => (t, k, false)) ++ ranks par f (k + 1) R' := by
          rw [hR', hP0, hR]; simp only [ranks, h0, ite_false]
        rw [e, ← hR]
        obtain ⟨ih1, ih2, ih3⟩ := ih (k + 1) R'
        have hR'sub : ∀ t ∈ R', t ∈ R := fun t ht => by rw [hR'] at ht; exact (List.mem_filter.mp ht).1
        have hR'not : ∀ t ∈ R', t ∉ P0 := fun t ht hp => by
          rw [hR'] at ht
          have h1 := (List.mem_filter.mp ht).2
          have hc : P0.contains t = true := List.contains_iff_mem.mpr hp
          rw [hc] at h1
          exact Bool.false_ne_true h1
        have hP0R : ∀ t ∈ P0, t ∈ R ∧ ∀ g ∈ R, par t g = false := fun t ht => by
          rw [hP0] at ht; exact (mem_parentless par).mp ht
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with he | he
          · simp only [List.mem_map] at he
            obtain ⟨t, ht, rfl⟩ := he
            exact ⟨(hP0R t ht).1, Nat.le_refl _⟩
          · have := ih1 e he
            exact ⟨hR'sub _ this.1, by omega⟩
        · intro hl t ht
          by_cases hp : t ∈ P0
          · exact ⟨k, false, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t, hp, rfl⟩))⟩
          · have ht' : t ∈ R' := by
              rw [hR']; exact List.mem_filter.mpr ⟨ht, by simp [hp]⟩
            have hlen : R'.length < R.length := by
              obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil P0 h0'
              have hxR : x ∈ R := (hP0R x hx).1
              rw [hR']
              apply List.length_filter_lt_length_iff_exists.mpr
              exact ⟨x, hxR, by simpa using hx⟩
            obtain ⟨kt, st, h⟩ := ih2 (by omega) t ht'
            exact ⟨kt, st, List.mem_append.mpr (Or.inr h)⟩
        · intro t kt st ht g hgR hpar kg sg hg
          rcases List.mem_append.mp ht with ht | ht
          · -- t was parentless in R: no parent of it lies in R
            simp only [List.mem_map, Prod.mk.injEq] at ht
            obtain ⟨t', ht', h1, _, _⟩ := ht
            rw [← h1] at hpar
            have := (hP0R t' ht').2 g hgR
            rw [hpar] at this; cases this
          · have htk := (ih1 _ ht).2
            rcases List.mem_append.mp hg with hg | hg
            · -- the parent was parentless, ranked k, before t
              simp only [List.mem_map, Prod.mk.injEq] at hg
              obtain ⟨_, _, _, h3, _⟩ := hg
              left; simp only at htk; omega
            · have hgR' : g ∈ R' := (ih1 _ hg).1
              exact ih3 t kt st ht g hgR' hpar kg sg hg

/-- The view hierarchy: every type is ranked within as many rounds as there are types, and a parent is ranked below
its child, or beside it when both lie where removal stalled. -/
theorem viewHierarchy (T : List τ) :
    (∀ t ∈ T, ∃ kt st, (t, kt, st) ∈ ranks par T.length 0 T) ∧
    (∀ t kt st, (t, kt, st) ∈ ranks par T.length 0 T → ∀ g ∈ T, par t g = true →
      ∀ kg sg, (g, kg, sg) ∈ ranks par T.length 0 T → kg < kt ∨ (kg = kt ∧ st = true ∧ sg = true)) :=
  let h := ranks_spec par T.length 0 T
  ⟨h.2.1 (Nat.le_refl _), h.2.2⟩

end Hierarchy

/-- The child relation of the hierarchy, from the binary fact types: f is a child of g when a uniqueness spans alone a
role f plays and g plays the other. -/
def childOf (rs : List Rel) (f g : String) : Bool :=
  rs.any fun r => (r.uniqueFirst && r.first == f && r.second == g) || (r.uniqueSecond && r.second == f && r.first == g)

/-- Rank 0 of an acyclic schema: a customer's orders and an order's lines rank below it, the customer at 0. -/
example : ranks (childOf [⟨"OrderIsPlacedByCustomer", "Order", "Customer", true, false⟩,
    ⟨"LineIsOfOrder", "Line", "Order", true, false⟩]) 3 0 ["Line", "Order", "Customer"] =
    [("Customer", 0, false), ("Order", 1, false), ("Line", 2, false)] := by decide

/-- A cycle stalls removal: two types that each map to the other share a rank, both marked stalled. -/
example : ranks (childOf [⟨"AIsOfB", "A", "B", true, false⟩, ⟨"BIsOfA", "B", "A", true, false⟩,
    ⟨"CIsOfA", "C", "A", true, false⟩]) 3 0 ["A", "B", "C"] = [("A", 0, true), ("B", 0, true), ("C", 0, true)] := by
  decide


/-! ## Proposition 2 (Single transition)

The live step of a state machine is one transition per triggering event, taken in arrival order: a command that commits
moves its entity's status by the first transition of its label from that status (create_step), and events entered as
commands, one per event in arrival order, move the entity to the live machine's state (enter_live). Reconstruction folds
the same transition over the event facts in the order of their occurrence time τ, a role of the event fact itself.
Replay is the live state wherever the events arrived in time order, ties included (machine_eq_live_ordered), and two
arrivals of the same events replay alike where no two share a time (machine_perm), a condition the paper leaves
implicit. A host stamps the time, so a store can hold two events of one instant; the order here then keeps them as they
arrived (an event is put before any of equal time that arrived after it), so such ties replay by arrival order, and the
replay of a store holding them is a function of the facts and their arrival, not of the facts alone. What the kernel
does with a tie is outside this model. -/

/-- A triggering event: when it occurred (τ, a role of the fact) and the label it triggers. -/
structure Event where
  time : Nat
  label : Label
deriving DecidableEq, Repr

/-- One transition: the first transition of the label whose source is the status, else the status as it was. -/
def step (S : Schema) (s : Status) (ev : Event) : Status :=
  match S.transitions.find? (fun t => t.label == ev.label && t.source == s) with
  | some t => t.target
  | none => s

/-- The live machine: one step per event, in arrival order. -/
def live (S : Schema) (s0 : Status) : List Event → Status
  | [] => s0
  | ev :: rest => live S (step S s0 ev) rest

/-- Events ordered by occurrence time. -/
def insertByTime (ev : Event) : List Event → List Event
  | [] => [ev]
  | x :: xs => if ev.time ≤ x.time then ev :: x :: xs else x :: insertByTime ev xs

def sortByTime : List Event → List Event
  | [] => []
  | ev :: rest => insertByTime ev (sortByTime rest)

/-- Reconstruction: the same step folded over the event facts in time order. -/
def machine (S : Schema) (s0 : Status) (E : List Event) : Status := (sortByTime E).foldl (step S) s0

/-- The live machine is the fold of single steps over the arrivals. -/
theorem live_eq_foldl (S : Schema) (s0 : Status) (E : List Event) : live S s0 E = E.foldl (step S) s0 := by
  induction E generalizing s0 with
  | nil => rfl
  | cons ev rest ih => simp [live, ih]

/-- The live step is the command: a command that commits moves its entity from its status to what step answers of the
label, the first transition of the label from that status, or leaves it there where there is none. -/
theorem create_step (S : Schema) (P : Population) (c : Caller) (e : Entity) (l : Label) (s : Status) (τ : Nat)
    (hs : P.status e = some s)
    (hc : (create S P ⟨l, e, c⟩).commits = true) :
    (create S P ⟨l, e, c⟩).after.status e = some (step S s ⟨τ, l⟩) := by
  unfold create at hc ⊢
  split
  · simp only [hs]
    unfold step
    cases hf : S.transitions.find? (fun t => t.label == l && t.source == s) <;> simp [hs]
  · rename_i h; simp only [h] at hc; simp at hc

/-- A command leaves which entities are held and the grants as they were. -/
theorem create_keeps (S : Schema) (P : Population) (k : Command) :
    (create S P k).after.holds = P.holds ∧ (create S P k).after.grants = P.grants := by
  unfold create
  split
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The events entered as commands for an entity by a caller, one per event, in arrival order. -/
def enter (S : Schema) (c : Caller) (e : Entity) : Population → List Event → Population
  | P, [] => P
  | P, ev :: E => enter S c e (create S P ⟨ev.label, e, c⟩).after E

/-- The live machine is the commands: entered one per event in arrival order, for an entity P holds and a caller
authorized for each event's label, they move the entity from its status to the live machine's state. -/
theorem enter_live (S : Schema) (c : Caller) (e : Entity) : ∀ (E : List Event) (P : Population) (s0 : Status),
    e ∈ P.holds → (∀ ev ∈ E, authorized S P c ev.label = true) → P.status e = some s0 →
      (enter S c e P E).status e = some (live S s0 E)
  | [], _, _, _, _, hs => hs
  | ev :: E, P, s0, he, ha, hs => by
    have hc : (create S P ⟨ev.label, e, c⟩).commits = true := by
      unfold create
      simp only [List.contains_iff_mem.mpr he, ha ev (by simp), Bool.and_self, ite_true, hs]
      split <;> rfl
    have hk := create_keeps S P ⟨ev.label, e, c⟩
    have hst := create_step S P c e ev.label s0 ev.time hs hc
    rw [enter, live]
    apply enter_live S c e E _ _ (by rw [hk.1]; exact he)
    · intro ev' hev'
      have := ha ev' (by simp [hev'])
      simpa [authorized, hk.2] using this
    · simpa using hst

theorem perm_insertByTime (ev : Event) (l : List Event) : (insertByTime ev l).Perm (ev :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold insertByTime
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap ev x xs)

theorem perm_sortByTime (l : List Event) : (sortByTime l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons ev rest ih => exact (perm_insertByTime ev _).trans (List.Perm.cons ev ih)

/-- Sorted by time, no two events at one time. -/
def Strict (l : List Event) : Prop := l.Pairwise fun x y => x.time < y.time

theorem strict_insertByTime (ev : Event) (l : List Event) (h : Strict l) (hd : ∀ x ∈ l, x.time ≠ ev.time) :
    Strict (insertByTime ev l) := by
  induction l with
  | nil => simp [insertByTime, Strict]
  | cons x xs ih =>
    unfold Strict at h
    rw [List.pairwise_cons] at h
    unfold insertByTime
    split
    · rename_i hle
      have hne := hd x (by simp)
      have hlt : ev.time < x.time := by omega
      unfold Strict
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hlt
      · exact Nat.lt_trans hlt (h.1 y hy)
    · rename_i hle
      have ih' := ih h.2 (fun y hy => hd y (by simp [hy]))
      unfold Strict
      rw [List.pairwise_cons]
      refine ⟨?_, ih'⟩
      intro y hy
      have := (perm_insertByTime ev xs).mem_iff.mp hy
      simp only [List.mem_cons] at this
      rcases this with rfl | hy
      · omega
      · exact h.1 y hy

theorem strict_sortByTime (l : List Event) (hn : (l.map Event.time).Nodup) : Strict (sortByTime l) := by
  induction l with
  | nil => simp [sortByTime, Strict]
  | cons ev rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    apply strict_insertByTime ev _ (ih hn.2)
    intro x hx e
    exact hn.1 ⟨x, (perm_sortByTime rest).mem_iff.mp hx, e⟩

/-- Two lists sorted strictly by time that hold the same events are one list. -/
theorem strict_perm_eq (l₁ l₂ : List Event) (h₁ : Strict l₁) (h₂ : Strict l₂) (hp : l₁.Perm l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hp
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hp.symm (by simp)
    | cons b t₂ =>
      unfold Strict at h₁ h₂
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: t₂ := hp.mem_iff.mp (by simp)
        have hb : b ∈ a :: t₁ := hp.mem_iff.mpr (by simp)
        simp only [List.mem_cons] at ha hb
        rcases ha with ha | ha
        · exact ha
        · rcases hb with hb | hb
          · exact hb.symm
          · have := h₂.1 a ha
            have := h₁.1 b hb
            omega
      subst hab
      rw [ih t₂ h₁.2 h₂.2 (List.Perm.cons_inv hp)]

/-- Proposition 2, reconstruction: replay is a function of the event facts. Two arrivals of the same events, no two at
one time, replay to one status. -/
theorem machine_perm (S : Schema) (s0 : Status) (E E' : List Event) (hp : E.Perm E')
    (hn : (E.map Event.time).Nodup) :
    machine S s0 E = machine S s0 E' := by
  have hn' : (E'.map Event.time).Nodup := (hp.map Event.time).nodup_iff.mp hn
  have he : sortByTime E = sortByTime E' :=
    strict_perm_eq _ _ (strict_sortByTime E hn) (strict_sortByTime E' hn')
      (((perm_sortByTime E).trans hp).trans (perm_sortByTime E').symm)
  simp [machine, he]

theorem sortByTime_strict (l : List Event) (h : Strict l) : sortByTime l = l :=
  have hn : (l.map Event.time).Nodup := by
    unfold Strict at h
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.pairwise_cons] at h
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨y, hy, e⟩ => by have := h.1 y hy; omega, ih h.2⟩
  strict_perm_eq _ _ (strict_sortByTime l hn) h (perm_sortByTime l)

/-- Where the events arrived in the order they occurred, no two at one time, replay is the live state; with ties,
machine_eq_live_ordered. -/
theorem machine_eq_live (S : Schema) (s0 : Status) (E : List Event) (h : Strict E) :
    machine S s0 E = live S s0 E := by
  simp [machine, sortByTime_strict E h, live_eq_foldl]

/-- Where they arrived out of order, replay still says what their occurrence order makes of them: the live state of
the same events arriving in time order. -/
theorem machine_eq_live_sorted (S : Schema) (s0 : Status) (E : List Event) :
    machine S s0 E = live S s0 (sortByTime E) := by
  simp [machine, live_eq_foldl]

/-- Events in time order, ties included, are sorted by time as they are. -/
theorem sortByTime_ordered : ∀ (l : List Event), l.Pairwise (fun x y => x.time ≤ y.time) → sortByTime l = l
  | [], _ => rfl
  | ev :: rest, h => by
    rw [List.pairwise_cons] at h
    simp only [sortByTime, sortByTime_ordered rest h.2]
    cases rest with
    | nil => rfl
    | cons x xs => simp [insertByTime, h.1 x (by simp)]

/-- Replay is the live state wherever the events arrived in time order, ties included. -/
theorem machine_eq_live_ordered (S : Schema) (s0 : Status) (E : List Event)
    (h : E.Pairwise (fun x y => x.time ≤ y.time)) : machine S s0 E = live S s0 E := by
  simp [machine, sortByTime_ordered E h, live_eq_foldl]

/-- An order placed then shipped, arriving shipped first: the live machine ignores the early ship and ends placed;
replay, in occurrence order, ends shipped. -/
example : live ⟨[⟨"place", "new", "placed"⟩, ⟨"ship", "placed", "shipped"⟩], false⟩ "new"
    [⟨2, "ship"⟩, ⟨1, "place"⟩] = "placed" := by decide
example : machine ⟨[⟨"place", "new", "placed"⟩, ⟨"ship", "placed", "shipped"⟩], false⟩ "new"
    [⟨2, "ship"⟩, ⟨1, "place"⟩] = "shipped" := by decide

end Admissibility
