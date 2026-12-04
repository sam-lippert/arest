/-
The paper's Definition 3 (Population) read three-valued, the two readings of negation in its Negation paragraph, and
its paragraph on an object type backed by an external system.

Definition 3: a ground fact g is true in P if g ∈ P, false if its paired explicit negation is in P, and unknown
otherwise; under the closed-world assumption on an object type, unknown collapses to false. Negation: ORM's negation is
open-world and explicit; a falsity known as such enters P as an explicit negation fact and is never inferred from
absence, while a negated role path is an inference from absence, a finite anti-join against a completed lower stratum.
External systems: an object type backed by an external system has its population fetched by a registered function and
its facts under the open-world assumption, so a deontic constraint over such facts is sound but not complete: a
reported violation is genuine, while the absence of one guarantees nothing.

What is modelled. Ground facts of a type α with decidable equality; each fact has an object type (ty) and an owning
entity (ent), the entity whose document an external fact is read from. A schema says of each object type whether it is
read under the closed world (cwa: the stored population is the whole truth of the type), the open world over a stored
population (owa), or the open world over an external system (ext). What is known is four lists read as sets: the
stored population P, the explicit negations N (the facts known false, held apart from P rather than as paired fact
types), the entities R whose documents were read, and the facts D read from them. A read is entity-complete: a
document read by its id is that entity's whole record, so for an external fact of an entity read, it was read exactly
when it is true. A ground fact's three-valued truth (val3) follows Definition 3, with the read entities' documents
standing for the external population; formulas (atoms, not, and, or) are evaluated in Kleene's strong three-valued
logic (eval3), and two-valued over a full truth T (eval2). A full truth is consistent with what is known when it holds
P, refutes N, agrees with P on the closed-world types, and agrees with the read on the entities read.

Proved: the three-valued answer is sound for every consistent full truth (sound); it is complete wherever every atom is
covered, being of a closed-world type, stored or negated, or external with its entity read (complete_on_cover);
reading more entities never changes a known answer (read_monotone); on a closed-world type "not" is the anti-join
against P, on an open-world type it is the explicit negation (anti_join_closed, negation_open_explicit). Exhibited:
reading unknown as false over an unread external fact answers "not" with true where a consistent full truth makes it
false (closed_world_misreading_unsound); a deontic constraint's reported violation is genuine under every consistent
full truth (deontic_violation_genuine), while no reported violation is consistent with one in fact
(deontic_absence_uninformative).

What is not modelled. Role paths and joins: formulas are ground, and a finite existential over a finite active domain
is the disjunction of its ground instances, which this language writes with or. The fetch itself: the registered
function, its latency and its failure (a failed read is an entity left out of R). Derivation and strata: a
closed-world type stands for a completed lower stratum, fixed while this is evaluated (Lemma 1, in
LambdaHost.Finiteness). Time: the full truth is one state, and the read is taken as of that state. The pairing of each
negatable fact type with its negation type in F: N is a separate list, and the consistency of P with N is had from the
existence of a consistent full truth.
-/
namespace OpenWorld

set_option linter.unusedSectionVars false

/-- How a schema reads an object type's facts. -/
inductive World where
  /-- closed world: the stored population is the whole truth of the type -/
  | cwa
  /-- open world over a stored population: absent is unknown unless explicitly negated -/
  | owa
  /-- open world over an external system: the population is read from its documents, one per entity -/
  | ext
deriving DecidableEq

/-- A schema: each fact's object type and owning entity, and how each object type is read. -/
structure Schema (α τ ε : Type) where
  ty : α → τ
  ent : α → ε
  world : τ → World

/-- What is known: the stored population, the explicit negations, the entities whose documents were read, and the
facts read from them. -/
structure Knowledge (α ε : Type) where
  P : List α
  N : List α
  R : List ε
  D : List α

variable {α τ ε : Type} [DecidableEq α] [DecidableEq ε]

/-- How a fact's object type is read. -/
def Schema.kind (S : Schema α τ ε) (g : α) : World := S.world (S.ty g)

/-- Definition 3, three-valued: true if stored or read, false if explicitly negated, absent from a closed-world type,
or absent from the document of an entity read; unknown otherwise. -/
def val3 (S : Schema α τ ε) (K : Knowledge α ε) (g : α) : Option Bool :=
  if g ∈ K.P ∨ (S.kind g = .ext ∧ g ∈ K.D) then some true
  else if g ∈ K.N ∨ (S.kind g = .cwa ∧ g ∉ K.P) ∨ (S.kind g = .ext ∧ S.ent g ∈ K.R ∧ g ∉ K.D) then some false
  else none

/-- Ground formulas. -/
inductive Form (α : Type) where
  | atom (g : α)
  | not (φ : Form α)
  | and (φ ψ : Form α)
  | or (φ ψ : Form α)

/-- The ground facts a formula mentions. -/
def atoms : Form α → List α
  | .atom g => [g]
  | .not φ => atoms φ
  | .and φ ψ => atoms φ ++ atoms ψ
  | .or φ ψ => atoms φ ++ atoms ψ

/-- Kleene's strong connectives, none for unknown. -/
def knot : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

def kand : Option Bool → Option Bool → Option Bool
  | some true, some true => some true
  | some false, _ => some false
  | _, some false => some false
  | _, _ => none

def kor : Option Bool → Option Bool → Option Bool
  | some false, some false => some false
  | some true, _ => some true
  | _, some true => some true
  | _, _ => none

/-- A formula's three-valued answer from what is known. -/
def eval3 (S : Schema α τ ε) (K : Knowledge α ε) : Form α → Option Bool
  | .atom g => val3 S K g
  | .not φ => knot (eval3 S K φ)
  | .and φ ψ => kand (eval3 S K φ) (eval3 S K ψ)
  | .or φ ψ => kor (eval3 S K φ) (eval3 S K ψ)

/-- A formula's two-valued truth over a full truth T: a fact is true iff T holds it. -/
def eval2 (T : α → Bool) : Form α → Bool
  | .atom g => T g
  | .not φ => !eval2 T φ
  | .and φ ψ => eval2 T φ && eval2 T ψ
  | .or φ ψ => eval2 T φ || eval2 T ψ

/-- A full truth consistent with what is known: it holds P, refutes N, agrees with P on the closed-world types, and
agrees with the read: each fact read is of an entity read, and an external fact of an entity read was read exactly
when it is true (the read is entity-complete). -/
structure Consistent (S : Schema α τ ε) (K : Knowledge α ε) (T : α → Bool) : Prop where
  stored : ∀ g ∈ K.P, T g = true
  negated : ∀ g ∈ K.N, T g = false
  closed : ∀ g, S.kind g = .cwa → (T g = true ↔ g ∈ K.P)
  within : ∀ g ∈ K.D, S.ent g ∈ K.R
  read : ∀ g, S.kind g = .ext → S.ent g ∈ K.R → (g ∈ K.D ↔ T g = true)

/-- A fact whose truth is known: of a closed-world type, stored, explicitly negated, or external with its entity's
document read. -/
def Covered (S : Schema α τ ε) (K : Knowledge α ε) (g : α) : Prop :=
  S.kind g = .cwa ∨ g ∈ K.P ∨ g ∈ K.N ∨ (S.kind g = .ext ∧ S.ent g ∈ K.R)

/-! ## Definition 3 and the two negations -/

/-- Definition 3 on a stored type: true if in P, false if explicitly negated, unknown otherwise, and under the closed
world unknown collapses to false. -/
theorem val3_stored (S : Schema α τ ε) (K : Knowledge α ε) (g : α) (h : S.kind g ≠ .ext) :
    val3 S K g = if g ∈ K.P then some true else if g ∈ K.N ∨ S.kind g = .cwa then some false else none := by
  by_cases hp : g ∈ K.P <;> by_cases hn : g ∈ K.N <;> simp [val3, hp, hn, h]

/-- On a closed-world type (a completed lower stratum) "not" is the anti-join: true exactly when the fact is absent
from P. -/
theorem anti_join_closed (S : Schema α τ ε) (K : Knowledge α ε) (g : α) (h : S.kind g = .cwa) :
    eval3 S K (.not (.atom g)) = some (decide (g ∉ K.P)) := by
  by_cases hp : g ∈ K.P <;> simp [eval3, val3, knot, hp, h]

/-- On an open-world stored type "not" is explicit: a fact absent from P is known false exactly when its negation is
stated, and is never inferred from absence. -/
theorem negation_open_explicit (S : Schema α τ ε) (K : Knowledge α ε) (g : α) (h : S.kind g = .owa)
    (hp : g ∉ K.P) : eval3 S K (.not (.atom g)) = some true ↔ g ∈ K.N := by
  by_cases hn : g ∈ K.N <;> simp [eval3, val3, knot, hp, hn, h]

/-! ## Atoms -/

theorem val3_sound {S : Schema α τ ε} {K : Knowledge α ε} {T : α → Bool} (hK : Consistent S K T) {g : α} {b : Bool}
    (h : val3 S K g = some b) : T g = b := by
  unfold val3 at h
  by_cases h1 : g ∈ K.P ∨ (S.kind g = .ext ∧ g ∈ K.D)
  · rw [ite_eq_left h1] at h
    injection h with h
    subst h
    rcases h1 with h1 | ⟨hx, hd⟩
    · exact hK.stored g h1
    · exact (hK.read g hx (hK.within g hd)).mp hd
  · rw [ite_eq_right h1] at h
    by_cases h2 : g ∈ K.N ∨ (S.kind g = .cwa ∧ g ∉ K.P) ∨ (S.kind g = .ext ∧ S.ent g ∈ K.R ∧ g ∉ K.D)
    · rw [ite_eq_left h2] at h
      injection h with h
      subst h
      rcases h2 with h2 | ⟨hc, hp⟩ | ⟨hx, hr, hd⟩
      · exact hK.negated g h2
      · cases ht : T g
        · rfl
        · exact absurd ((hK.closed g hc).mp ht) hp
      · cases ht : T g
        · rfl
        · exact absurd ((hK.read g hx hr).mpr ht) hd
    · rw [ite_eq_right h2] at h
      cases h

theorem val3_ne_none_of_covered {S : Schema α τ ε} {K : Knowledge α ε} {g : α} (hc : Covered S K g) :
    val3 S K g ≠ none := by
  unfold val3
  by_cases h1 : g ∈ K.P ∨ (S.kind g = .ext ∧ g ∈ K.D)
  · rw [ite_eq_left h1]; simp
  · by_cases h2 : g ∈ K.N ∨ (S.kind g = .cwa ∧ g ∉ K.P) ∨ (S.kind g = .ext ∧ S.ent g ∈ K.R ∧ g ∉ K.D)
    · rw [ite_eq_right h1, ite_eq_left h2]; simp
    · exfalso
      rcases hc with hc | hc | hc | ⟨hx, hr⟩
      · exact h2 (Or.inr (Or.inl ⟨hc, fun hp => h1 (Or.inl hp)⟩))
      · exact h1 (Or.inl hc)
      · exact h2 (Or.inl hc)
      · by_cases hd : g ∈ K.D
        · exact h1 (Or.inr ⟨hx, hd⟩)
        · exact h2 (Or.inr (Or.inr ⟨hx, hr, hd⟩))

/-- A covered fact's three-valued truth is its truth. -/
theorem val3_of_covered {S : Schema α τ ε} {K : Knowledge α ε} {T : α → Bool} (hK : Consistent S K T) {g : α}
    (hc : Covered S K g) : val3 S K g = some (T g) := by
  cases h : val3 S K g with
  | none => exact absurd h (val3_ne_none_of_covered hc)
  | some b => rw [val3_sound hK h]

/-- A fact whose truth is known is covered. -/
theorem covered_of_known {S : Schema α τ ε} {K : Knowledge α ε} {T : α → Bool} (hK : Consistent S K T) {g : α}
    (h : val3 S K g ≠ none) : Covered S K g := by
  unfold val3 at h
  by_cases h1 : g ∈ K.P ∨ (S.kind g = .ext ∧ g ∈ K.D)
  · rcases h1 with h1 | ⟨hx, hd⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hK.within g hd⟩))
  · by_cases h2 : g ∈ K.N ∨ (S.kind g = .cwa ∧ g ∉ K.P) ∨ (S.kind g = .ext ∧ S.ent g ∈ K.R ∧ g ∉ K.D)
    · rcases h2 with h2 | ⟨hc, _⟩ | ⟨hx, hr, _⟩
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inl hc
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hr⟩))
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact absurd rfl h

/-! ## Kleene's connectives against the two-valued ones -/

theorem kand_true {a c : Option Bool} : kand a c = some true ↔ a = some true ∧ c = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases c with _ | ⟨_ | _⟩ <;> decide

theorem kand_false {a c : Option Bool} : kand a c = some false ↔ a = some false ∨ c = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases c with _ | ⟨_ | _⟩ <;> decide

theorem kor_true {a c : Option Bool} : kor a c = some true ↔ a = some true ∨ c = some true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases c with _ | ⟨_ | _⟩ <;> decide

theorem kor_false {a c : Option Bool} : kor a c = some false ↔ a = some false ∧ c = some false := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases c with _ | ⟨_ | _⟩ <;> decide

theorem knot_some {a : Option Bool} {v : Bool} : knot a = some v ↔ a = some (!v) := by
  rcases a with _ | ⟨_ | _⟩ <;> cases v <;> decide

theorem knot_sound {a : Option Bool} {p v : Bool} (ha : ∀ x, a = some x → p = x) (h : knot a = some v) :
    (!p) = v := by
  rw [ha _ (knot_some.mp h)]; cases v <;> rfl

theorem kand_sound {a c : Option Bool} {p q v : Bool} (ha : ∀ x, a = some x → p = x)
    (hc : ∀ x, c = some x → q = x) (h : kand a c = some v) : (p && q) = v := by
  cases v
  · rcases kand_false.mp h with h | h
    · rw [ha _ h]; rfl
    · rw [hc _ h]; cases p <;> rfl
  · have h := kand_true.mp h
    rw [ha _ h.1, hc _ h.2]; rfl

theorem kor_sound {a c : Option Bool} {p q v : Bool} (ha : ∀ x, a = some x → p = x)
    (hc : ∀ x, c = some x → q = x) (h : kor a c = some v) : (p || q) = v := by
  cases v
  · have h := kor_false.mp h
    rw [ha _ h.1, hc _ h.2]; rfl
  · rcases kor_true.mp h with h | h
    · rw [ha _ h]; rfl
    · rw [hc _ h]; cases p <;> rfl

theorem knot_mono {a a' : Option Bool} (ha : ∀ x, a = some x → a' = some x) {v : Bool} (h : knot a = some v) :
    knot a' = some v :=
  knot_some.mpr (ha _ (knot_some.mp h))

theorem kand_mono {a c a' c' : Option Bool} (ha : ∀ x, a = some x → a' = some x)
    (hc : ∀ x, c = some x → c' = some x) {v : Bool} (h : kand a c = some v) : kand a' c' = some v := by
  cases v
  · rcases kand_false.mp h with h | h
    · exact kand_false.mpr (Or.inl (ha _ h))
    · exact kand_false.mpr (Or.inr (hc _ h))
  · have h := kand_true.mp h
    exact kand_true.mpr ⟨ha _ h.1, hc _ h.2⟩

theorem kor_mono {a c a' c' : Option Bool} (ha : ∀ x, a = some x → a' = some x)
    (hc : ∀ x, c = some x → c' = some x) {v : Bool} (h : kor a c = some v) : kor a' c' = some v := by
  cases v
  · have h := kor_false.mp h
    exact kor_false.mpr ⟨ha _ h.1, hc _ h.2⟩
  · rcases kor_true.mp h with h | h
    · exact kor_true.mpr (Or.inl (ha _ h))
    · exact kor_true.mpr (Or.inr (hc _ h))

/-! ## Soundness, completeness on a cover, monotonicity in the read -/

/-- Soundness: a known answer is the answer under every full truth consistent with what is known. -/
theorem sound (S : Schema α τ ε) (K : Knowledge α ε) (T : α → Bool) (hK : Consistent S K T) :
    ∀ (φ : Form α) (b : Bool), eval3 S K φ = some b → eval2 T φ = b := by
  intro φ
  induction φ with
  | atom g => intro b h; exact val3_sound hK h
  | not φ ih => intro b h; exact knot_sound ih h
  | and φ ψ ih₁ ih₂ => intro b h; exact kand_sound ih₁ ih₂ h
  | or φ ψ ih₁ ih₂ => intro b h; exact kor_sound ih₁ ih₂ h

/-- Completeness on a cover: where every atom is of a closed-world type, stored or negated, or external with its
entity's document read, the three-valued answer is known and is the truth. -/
theorem complete_on_cover (S : Schema α τ ε) (K : Knowledge α ε) (T : α → Bool) (hK : Consistent S K T) :
    ∀ φ : Form α, (∀ g ∈ atoms φ, Covered S K g) → eval3 S K φ = some (eval2 T φ) := by
  intro φ
  induction φ with
  | atom g => intro hc; exact val3_of_covered hK (hc g (by simp [atoms]))
  | not φ ih =>
    intro hc
    simp only [eval3, eval2, ih hc, knot]
  | and φ ψ ih₁ ih₂ =>
    intro hc
    have h₁ := ih₁ (fun g hg => hc g (List.mem_append.mpr (Or.inl hg)))
    have h₂ := ih₂ (fun g hg => hc g (List.mem_append.mpr (Or.inr hg)))
    simp only [eval3, eval2, h₁, h₂]
    cases eval2 T φ <;> cases eval2 T ψ <;> rfl
  | or φ ψ ih₁ ih₂ =>
    intro hc
    have h₁ := ih₁ (fun g hg => hc g (List.mem_append.mpr (Or.inl hg)))
    have h₂ := ih₂ (fun g hg => hc g (List.mem_append.mpr (Or.inr hg)))
    simp only [eval3, eval2, h₁, h₂]
    cases eval2 T φ <;> cases eval2 T ψ <;> rfl

/-- Monotonicity in the read: reading the documents of more entities, the stored population and the negations as
they were and each read entity-complete for the same full truth, never changes a known answer. -/
theorem read_monotone (S : Schema α τ ε) (K K' : Knowledge α ε) (T : α → Bool) (hP : K'.P = K.P) (hN : K'.N = K.N)
    (hR : ∀ e ∈ K.R, e ∈ K'.R) (hK : Consistent S K T) (hK' : Consistent S K' T) :
    ∀ (φ : Form α) (b : Bool), eval3 S K φ = some b → eval3 S K' φ = some b := by
  intro φ
  induction φ with
  | atom g =>
    intro b h
    have hc := covered_of_known hK (g := g) (by simp only [eval3] at h; rw [h]; simp)
    have hc' : Covered S K' g := by
      rcases hc with hc | hc | hc | ⟨hx, hr⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inl (hP ▸ hc))
      · exact Or.inr (Or.inr (Or.inl (hN ▸ hc)))
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hR _ hr⟩))
    simp only [eval3] at h ⊢
    rw [val3_of_covered hK' hc', val3_sound hK h]
  | not φ ih => intro b h; exact knot_mono ih h
  | and φ ψ ih₁ ih₂ => intro b h; exact kand_mono ih₁ ih₂ h
  | or φ ψ ih₁ ih₂ => intro b h; exact kor_mono ih₁ ih₂ h

/-! ## Deontic constraints over external facts -/

/-- The violations a deontic constraint reports: those instances of its offending formula known to hold. -/
def reported (S : Schema α τ ε) (K : Knowledge α ε) (offending : List (Form α)) : List (Form α) :=
  offending.filter fun φ => eval3 S K φ == some true

/-- Sound: a reported violation is genuine under every full truth consistent with what is known. -/
theorem deontic_violation_genuine (S : Schema α τ ε) (K : Knowledge α ε) (T : α → Bool) (hK : Consistent S K T)
    (offending : List (Form α)) : ∀ φ ∈ reported S K offending, eval2 T φ = true := by
  intro φ hφ
  simp only [reported, List.mem_filter, beq_iff_eq] at hφ
  exact sound S K T hK φ true hφ.2

/-- Reading unknown as false: the two-valued answer the closed world would give, an atom true only when known
true. -/
def misread (S : Schema α τ ε) (K : Knowledge α ε) (φ : Form α) : Bool :=
  eval2 (fun g => (val3 S K g).getD false) φ

/-! ## A ledger of Members and Passes -/

section Ledger

/-- Member m is admitted (stored, closed world); Member m holds Pass p (read from Member m's document on an external
ledger). -/
inductive Fact where
  | admitted (m : Nat)
  | holds (m p : Nat)
deriving DecidableEq

inductive Ty where
  | admitted
  | holds

def Fact.ty : Fact → Ty
  | .admitted _ => .admitted
  | .holds _ _ => .holds

/-- The Member a fact is about, whose ledger document an external fact is read from. -/
def Fact.member : Fact → Nat
  | .admitted m => m
  | .holds m _ => m

def ledger : Schema Fact Ty Nat where
  ty := Fact.ty
  ent := Fact.member
  world
    | .admitted => .cwa
    | .holds => .ext

/-- Member 1 is admitted, and no Member's ledger document has been read. -/
def unread : Knowledge Fact Nat := { P := [.admitted 1], N := [], R := [], D := [] }

/-- Member 1 is admitted and holds Pass 1. -/
def holdsT : Fact → Bool
  | .admitted m => m == 1
  | .holds m p => m == 1 && p == 1

/-- Member 1 is admitted and holds no Pass. -/
def lapsedT : Fact → Bool
  | .admitted m => m == 1
  | .holds _ _ => false

theorem unread_consistent_holds : Consistent ledger unread holdsT where
  stored := by decide
  negated := by decide
  closed := by
    intro g hc
    cases g with
    | admitted m => simp [holdsT, unread]
    | holds m p => simp [Schema.kind, ledger, Fact.ty] at hc
  within := by decide
  read := by intro g _ hr; simp [unread] at hr

theorem unread_consistent_lapsed : Consistent ledger unread lapsedT where
  stored := by decide
  negated := by decide
  closed := by
    intro g hc
    cases g with
    | admitted m => simp [lapsedT, unread]
    | holds m p => simp [Schema.kind, ledger, Fact.ty] at hc
  within := by decide
  read := by intro g _ hr; simp [unread] at hr

/-- Not knowing whether Member 1 holds Pass 1 is not knowing that Member 1 does not. -/
example : eval3 ledger unread (.not (.atom (.holds 1 1))) = none := by decide
/-- Once Member 1's document is read, the answer is known, whichever it says. -/
example : eval3 ledger { unread with R := [1], D := [.holds 1 1] } (.not (.atom (.holds 1 1))) = some false := by
  decide
example : eval3 ledger { unread with R := [1], D := [] } (.not (.atom (.holds 1 1))) = some true := by decide
/-- The admitted type is closed: a Member not stored is known not admitted. -/
example : eval3 ledger unread (.not (.atom (.admitted 2))) = some true := by decide

end Ledger

/-- The closed-world misreading is unsound: over an external fact whose entity's document was not read, reading
unknown as false answers "not" with true, while a full truth consistent with what is known makes it false (a Pass
not read answered as not held). -/
theorem closed_world_misreading_unsound :
    ∃ (S : Schema Fact Ty Nat) (K : Knowledge Fact Nat) (g : Fact) (T : Fact → Bool),
      S.kind g = .ext ∧ S.ent g ∉ K.R ∧ Consistent S K T ∧
      eval3 S K (.not (.atom g)) = none ∧
      misread S K (.not (.atom g)) = true ∧ eval2 T (.not (.atom g)) = false :=
  ⟨ledger, unread, .holds 1 1, holdsT, rfl, by decide, unread_consistent_holds, by decide, by decide, rfl⟩

/-- Not complete: a deontic constraint ("each admitted Member holds Pass 1", its offending instance "Member 1 is
admitted and it is not true that Member 1 holds Pass 1") reports no violation over an unread ledger, and the full
truths consistent with what is known include one with no violation and one with a genuine violation. -/
theorem deontic_absence_uninformative :
    ∃ (S : Schema Fact Ty Nat) (K : Knowledge Fact Nat) (offending : List (Form Fact)) (T T' : Fact → Bool),
      reported S K offending = [] ∧ Consistent S K T ∧ Consistent S K T' ∧
      (∀ φ ∈ offending, eval2 T φ = false) ∧ (∃ φ ∈ offending, eval2 T' φ = true) :=
  ⟨ledger, unread, [.and (.atom (.admitted 1)) (.not (.atom (.holds 1 1)))], holdsT, lapsedT,
    by decide, unread_consistent_holds, unread_consistent_lapsed, by decide, by decide⟩

end OpenWorld
