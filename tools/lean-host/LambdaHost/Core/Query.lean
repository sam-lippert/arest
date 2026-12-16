import LambdaHost.OpenWorldEval
import LambdaHost.Core.World
/-
A QUERY'S ANSWER, TWO-VALUED OVER THE STORE AND THREE-VALUED OVER WHAT IS KNOWN. LambdaHost.OpenWorldEval states the
recipes a query is written in (a population; the forms that take a row to rows, sel, starts, contains, cmp, proj,
calc, pairwith and flat; join and joinon; the union of a derived fact type's rules; minus; count, sum, min and max),
their two-valued meaning over a population (mem2), and their three-valued answer over what is known (val, ev3):
Definition 3 lifted from ground facts to rows, Kleene's strong logic over the forms. Here they are read over the app's
fact types, named by strings, with rows of values.

The core answers a query over its stored population read as the whole truth: each fact type's candidate rows are the
rows the store holds (candOf), and the answer is the candidate rows of the recipe its meaning holds (answer), so a fact
type's name answers its stored rows (mem_answer_atom). Where every fact type is read under the closed world, no fact is
both stored and explicitly negated, and every fact read from a document is of an entity read, the three-valued answer
decides every row, and decides it as the core's answer does (val_closed): over a closed world, the core's two-valued
answer is Definition 3's.

The rest is LambdaHost.OpenWorldEval's results at the app's types, as five propositions the app's root states:
Answers (the core's answer, and the three-valued answer bracketing the meaning in every completion of what is known),
Forms (the answer of each form), Coverage (what a row rests on, and the reads that decide it), Recursion (Fitting's
fixpoint for derived fact types defined in terms of themselves) and Shapes (the implementation's set-at-a-time forms).
-/
namespace Core.Query
open OpenWorldEval

/-- The app's recipes: over fact types named by strings, rows of values. -/
abbrev Rec := Recipe String String
/-- A ground fact of the app's recipes: a fact type and a row. -/
abbrev GF := GFact String String
/-- How the app reads each ground fact: the world of its type, and the entity it is about. -/
abbrev Sch := OpenWorld.Schema GF String String
/-- What the app knows: its stored population, explicit negations, entities read and facts read from them. -/
abbrev Kn := OpenWorld.Knowledge GF String

/-- Each fact type's candidate rows over a stored population: the rows the store holds. -/
def candOf (P : List Fact) (f : String) : List (List String) := ofType P f

/-- The rows a stored population holds of each fact type. -/
def popOf (P : List Fact) (f : String) (row : List String) : Bool := decide ((f, row) ∈ P)

/-- The core's answer to a query over a stored population: the candidate rows of its recipe that its meaning over the
population holds. -/
def answer (P : List Fact) (r : Rec) : List (List String) :=
  (cands (candOf P) r).filter (mem2 (candOf P) (popOf P) r)

theorem mem_answer {P : List Fact} {r : Rec} {row : List String} :
    row ∈ answer P r ↔ mem2 (candOf P) (popOf P) r row = true := by
  unfold answer
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem2_cands _ _ r row h, h⟩⟩

/-- A fact type's name, as a query, answers the rows the store holds of it. -/
theorem mem_answer_atom {P : List Fact} {f : String} {row : List String} :
    row ∈ answer P (.atom f) ↔ (f, row) ∈ P := by
  rw [mem_answer]
  simp only [mem2, popOf, candOf, Bool.and_eq_true, decide_eq_true_eq, mem_ofType, and_self]

/-- Over a population whose every fact type is read under the closed world, where no fact is both stored and
explicitly negated and every fact read from a document is of an entity read, the three-valued answer to a query decides
every row, and decides it as the core's answer does. -/
theorem val_closed (S : Sch) (K : Kn) (P : List Fact) (hP : ∀ g, g ∈ K.P ↔ (g.ft, g.row) ∈ P)
    (hN : ∀ g ∈ K.N, g ∉ K.P) (hD : ∀ g ∈ K.D, S.ent g ∈ K.R) (hc : ∀ g, S.kind g = .cwa) (r : Rec)
    (row : List String) : val (candOf P) (known S K) r row = some (decide (row ∈ answer P r)) := by
  let C : GF → Bool := fun g => decide ((g.ft, g.row) ∈ P)
  have hne : ∀ g, S.kind g ≠ .ext := fun g h => absurd ((hc g).symm.trans h) (by decide)
  have hK : OpenWorld.Consistent S K C :=
    { stored := fun g hg => decide_eq_true ((hP g).mp hg)
      negated := fun g hg => decide_eq_false fun hm => hN g hg ((hP g).mpr hm)
      closed := fun g _ => by simp only [C, decide_eq_true_eq]; exact (hP g).symm
      within := hD
      read := fun g h => absurd h (hne g) }
  have hC : Completion S K (candOf P) C :=
    completion_of_consistent S K (candOf P) hK fun g hg => mem_ofType.mpr (of_decide_eq_true hg)
  have hpop : pop C = popOf P := rfl
  rw [decided_of_read S K (candOf P) hC r row (fun g _ h => absurd h (hne g))
    (fun g _ h => absurd ((hc g).symm.trans h) (by decide)), hpop]
  cases h : mem2 (candOf P) (popOf P) r row <;> simp [mem_answer, h]

/-- The core's answer, and the three-valued answer over what is known: the core's answer is the recipe's meaning over
the store, a fact type's name answering its stored rows, and over a closed world the three-valued answer decides every
row as the core's does; in every completion of what is known (one built from any full truth consistent with it that
holds candidate rows alone) a population's meaning is its rows, the evaluator's lists of rows known true and unknown
bracket the meaning, the two lists are disjoint, and reading more never moves a row out of the first nor makes a row
known false unknown. -/
def Answers : Prop :=
  (∀ (P : List Fact) (r : Rec) (row : List String), row ∈ answer P r ↔ mem2 (candOf P) (popOf P) r row = true) ∧
  (∀ (P : List Fact) (f : String) (row : List String), row ∈ answer P (.atom f) ↔ (f, row) ∈ P) ∧
  (∀ (S : Sch) (K : Kn) (P : List Fact), (∀ g, g ∈ K.P ↔ (g.ft, g.row) ∈ P) → (∀ g ∈ K.N, g ∉ K.P) →
    (∀ g ∈ K.D, S.ent g ∈ K.R) → (∀ g, S.kind g = .cwa) → ∀ (r : Rec) (row : List String),
      val (candOf P) (known S K) r row = some (decide (row ∈ answer P r))) ∧
  (∀ (S : Sch) (K : Kn) (cand : String → List (List String)) (C : GF → Bool), OpenWorld.Consistent S K C →
    (∀ g, C g = true → g.row ∈ cand g.ft) → Completion S K cand C) ∧
  (∀ (S : Sch) (K : Kn) (cand : String → List (List String)) (C : GF → Bool), Completion S K cand C →
    ∀ (f : String) (row : List String), mem2 cand (pop C) (.atom f) row = C ⟨f, row⟩) ∧
  (∀ (S : Sch) (K : Kn) (cand : String → List (List String)) (C : GF → Bool), Completion S K cand C →
    ∀ r : Rec, Brackets (mem2 cand (pop C) r) (ev3 S K cand r).1 (ev3 S K cand r).2) ∧
  (∀ (S : Sch) (K : Kn) (cand : String → List (List String)) (r : Rec) (x : List String),
    x ∈ (ev3 S K cand r).1 → x ∉ (ev3 S K cand r).2) ∧
  (∀ (S : Sch) (K K' : Kn) (cand : String → List (List String)) (T : GF → Bool), K'.P = K.P → K'.N = K.N →
    (∀ e ∈ K.R, e ∈ K'.R) → OpenWorld.Consistent S K T → OpenWorld.Consistent S K' T → ∀ (r : Rec) (x : List String),
      (x ∈ (ev3 S K cand r).1 → x ∈ (ev3 S K' cand r).1) ∧
        (x ∉ (ev3 S K cand r).1 → x ∉ (ev3 S K cand r).2 → x ∉ (ev3 S K' cand r).1 ∧ x ∉ (ev3 S K' cand r).2))

theorem answers : Answers :=
  ⟨fun _ _ _ => mem_answer, fun _ _ _ => mem_answer_atom, fun S K P hP hN hD hc => val_closed S K P hP hN hD hc,
    fun S K cand _ hK hdom => completion_of_consistent S K cand hK hdom,
    fun S K cand _ hC => mem2_atom S K cand hC, fun S K cand _ hC => brackets_ev3 S K cand hC,
    fun S K cand => ev3_disjoint S K cand,
    fun S K K' cand T hP hN hR hK hK' => ev3_read_monotone S K cand K' T hP hN hR hK hK'⟩

/-- The three-valued answer of each form, Kleene's strong logic over rows: a row of a flat form is true where some row
it is made from is true, false where every one is false; a joined row is true where the two rows it joins are; a union
row is true where either is; a minus row is true where true of the first and false of the second, false where false of
the first or true of the second; and an aggregate row is known exactly where every candidate row of its group is. -/
def Forms : Prop :=
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool)
      (g : List String → List (List String)) (r : Rec) (row : List String),
    val cand ν (.flat g r) row = some true ↔ ∃ x ∈ cands cand r, row ∈ g x ∧ val cand ν r x = some true) ∧
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool)
      (g : List String → List (List String)) (r : Rec) (row : List String),
    val cand ν (.flat g r) row = some false ↔ ∀ x ∈ cands cand r, row ∈ g x → val cand ν r x = some false) ∧
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool)
      (θ : List String → List String → Bool) (r s : Rec) (row : List String),
    val cand ν (.join θ r s) row = some true ↔ ∃ a ∈ cands cand r, ∃ b ∈ cands cand s, θ a b = true ∧ a ++ b = row ∧
      val cand ν r a = some true ∧ val cand ν s b = some true) ∧
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool) (r s : Rec) (row : List String),
    val cand ν (.union r s) row = some true ↔ val cand ν r row = some true ∨ val cand ν s row = some true) ∧
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool) (r s : Rec) (row : List String),
    val cand ν (.minus r s) row = some true ↔ val cand ν r row = some true ∧ val cand ν s row = some false) ∧
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool) (r s : Rec) (row : List String),
    val cand ν (.minus r s) row = some false ↔ val cand ν r row = some false ∨ val cand ν s row = some true) ∧
  (∀ (cand : String → List (List String)) (ν : String → List String → Option Bool)
      (key : List String → List String) (fold : List (List String) → String) (r : Rec) (row : List String),
    (val cand ν (.agg key fold r) row).isSome = true ↔
      ∀ x ∈ cands cand r, key x = row.dropLast → (val cand ν r x).isSome = true)

theorem forms : Forms :=
  ⟨fun cand _ g r row => val_flat_true cand g r row, fun cand _ g r row => val_flat_false cand g r row,
    fun cand _ θ r s row => val_join_true cand θ r s row, fun cand _ r s row => val_union_true cand r s row,
    fun cand _ r s row => val_minus_true cand r s row, fun cand _ r s row => val_minus_false cand r s row,
    fun cand _ key fold r row => val_agg_known cand key fold r row⟩

/-- What decides a row: in two completions agreeing on the facts of every entity of a row's dependence set, the row's
meaning is the same; a row whose every fact of an external type is of an entity read, and whose every fact of an
open-world stored type is stored or explicitly negated, is decided, as its meaning in any completion; so is one each of
whose gaps under an earlier read is external and each entity of whose dependence set a walk over links, closed under
them and holding the seeds, reaches and reads; and a walk reaches only what the links reach from the seeds. Exhibited:
a row resting on a fact of an open-world stored type is left unknown though every entity of its dependence set is read,
since no read decides such a fact. -/
def Coverage : Prop :=
  (∀ (S : Sch) (K : Kn) (cand : String → List (List String)) (C C' : GF → Bool), Completion S K cand C →
    Completion S K cand C' → ∀ (r : Rec) (row : List String), (∀ g, S.ent g ∈ dep S K cand r row → C g = C' g) →
      mem2 cand (pop C) r row = mem2 cand (pop C') r row) ∧
  (∀ (S : Sch) (K : Kn) (cand : String → List (List String)) (C : GF → Bool), Completion S K cand C →
    ∀ (r : Rec) (row : List String), (∀ g ∈ rests cand r row, S.kind g = .ext → S.ent g ∈ K.R) →
      (∀ g ∈ rests cand r row, S.kind g = .owa → g ∈ K.P ∨ g ∈ K.N) →
        val cand (known S K) r row = some (mem2 cand (pop C) r row)) ∧
  (∀ (S : Sch) (K K₀ : Kn) (cand : String → List (List String)) (C : GF → Bool), Completion S K cand C →
    ∀ (links : String → List String) (seeds W : List String) (r : Rec) (row : List String),
      (∀ g, ILe (OpenWorld.val3 S K₀ g) (OpenWorld.val3 S K g)) →
      (∀ g ∈ rests cand r row, OpenWorld.val3 S K₀ g = none → S.kind g = .ext) →
      (∀ e ∈ dep S K₀ cand r row, Reach links seeds e) → (∀ e ∈ seeds, e ∈ W) →
      (∀ e ∈ W, ∀ e' ∈ links e, e' ∈ W) → (∀ e ∈ W, e ∈ K.R) →
        val cand (known S K) r row = some (mem2 cand (pop C) r row)) ∧
  (∀ (links : String → List String) (seeds : List String) (n : Nat) (e : String), e ∈ walk links seeds n →
    Reach links seeds e) ∧
  (dep schO knO cand1 (.atom .a) [1] = [1] ∧ (∀ e ∈ dep schO knO cand1 (.atom .a) [1], e ∈ knO.R) ∧
    val cand1 (known schO knO) (.atom .a) [1] = none)

theorem coverage : Coverage :=
  ⟨fun S K cand _ _ hC hC' => dep_semantic S K cand hC hC', fun S K cand _ hC => decided_of_read S K cand hC,
    fun S K K₀ cand _ hC => decided_of_walk S K cand K₀ hC, fun _ _ _ _ h => walk_sound h, dep_read_owa_undecided⟩

/-- Derived fact types defined in terms of themselves, each head's rules recipes over the populations and the heads:
Fitting's operator iterated from all unknown reaches a fixpoint, the least one in the information order, and it is
sound for every model of the rules over every completion of what is known; a head met again while it is evaluated,
answered unknown in every row an interpretation sound for the model does not know true, or unknown in every row, is
sound. Exhibited: under the rule that a head holds where it holds, the head's row is false in a model over a completion
and left unknown by the fixpoint, which is so not complete; answered by its two-valued rows as known true, a head met
again is not sound; and the fixpoint leaves that row unknown. -/
def Recursion : Prop :=
  (∀ (bcand : String → List (List String)) (hcand : String → List (List String))
      (rules : String → List (Recipe (String ⊕ String) String)) (νb : String → List String → Option Bool)
      (heads : List String), (∀ h, h ∈ heads) → ∀ (h : String) (row : List String),
    OpenWorldEval.step bcand hcand rules νb (lfp bcand hcand rules νb heads) h row =
      lfp bcand hcand rules νb heads h row) ∧
  (∀ (bcand : String → List (List String)) (hcand : String → List (List String))
      (rules : String → List (Recipe (String ⊕ String) String)) (νb : String → List String → Option Bool)
      (heads : List String) (J : String → List String → Option Bool),
    (∀ h row, OpenWorldEval.step bcand hcand rules νb J h row = J h row) → IntLe (lfp bcand hcand rules νb heads) J) ∧
  (∀ (S : Sch) (K : Kn) (bcand : String → List (List String)) (hcand : String → List (List String))
      (rules : String → List (Recipe (String ⊕ String) String)) (heads : List String) (C : GF → Bool),
    Completion S K bcand C → ∀ M : String → List String → Bool, IsModel bcand hcand rules (pop C) M →
      SoundFor (lfp bcand hcand rules (known S K) heads) M) ∧
  (∀ (bcand : String → List (List String)) (hcand : String → List (List String))
      (rules : String → List (Recipe (String ⊕ String) String)) (νb : String → List String → Option Bool)
      (μb : String → List String → Bool) (I : String → List String → Option Bool) (M : String → List String → Bool),
    LeafSound bcand νb μb → IsModel bcand hcand rules μb M → SoundFor I M →
      SoundFor (OpenWorldEval.step bcand hcand rules νb (keepTrue I)) M) ∧
  (∀ (bcand : String → List (List String)) (hcand : String → List (List String))
      (rules : String → List (Recipe (String ⊕ String) String)) (νb : String → List String → Option Bool)
      (μb : String → List String → Bool) (M : String → List String → Bool),
    LeafSound bcand νb μb → IsModel bcand hcand rules μb M →
      SoundFor (OpenWorldEval.step bcand hcand rules νb fun _ _ => none) M) ∧
  ((IsModel cand1 hcand1 (fun _ => [.atom (.inr ())]) (pop cE) fun _ _ => false) ∧
    lfp cand1 hcand1 (fun _ => [.atom (.inr ())]) (known sch kn) [()] () [1] = none) ∧
  (Completion sch kn cand1 cE ∧ (IsModel cand1 hcand1 rules1 (pop cE) fun _ _ => false) ∧
    (IsModel cand1 hcand1 rules1 (pop c0) fun _ row => decide (row = [1])) ∧
    OpenWorldEval.step cand1 hcand1 rules1 (known sch kn) (fun _ row => some (decide (row = [1]))) () [1] = some true ∧
    (fun (_ : Unit) (_ : Row Nat) => false) () [1] = false) ∧
  Completion sch kn cand1 c0 ∧ lfp cand1 hcand1 rules1 (known sch kn) [()] () [1] = none

theorem recursion : Recursion :=
  ⟨fun bcand hcand rules νb heads hall => lfp_fixpoint bcand hcand rules νb heads hall,
    fun bcand hcand rules νb heads J hJ => lfp_least bcand hcand rules νb heads J hJ,
    fun S K bcand hcand rules heads _ hC _ hM => fitting_sound S K bcand hcand rules heads hC hM,
    fun bcand hcand rules _ _ _ _ hb hM hI => meet_again_sound bcand hcand rules hb hM hI,
    fun bcand hcand rules _ _ _ hb hM => meet_again_bottom_sound bcand hcand rules hb hM, lfp_not_complete,
    meet_again_two_valued_unsound, completion_c0, lfp_exhibit⟩

/-- The implementation's forms, set at a time, each answering a term with the rows known true and the rest of those
true or unknown, as fed:ev3 does where it lists no entity: a flat form, a join, a union and a minus each keep the
bracket of the meaning their operands' lists keep, and so does a minus whose second operand's lists leave out a gap its
coverage asks of each row. Exhibited: an aggregate answered as fed:ag4 does, a group with an unknown row answered with
one unknown row folded from every row of the group, answers false a count a completion holds. -/
def Shapes : Prop :=
  (∀ (cand : String → List (List String)) (μ : String → List String → Bool) (g : List String → List (List String))
      (r : Rec) (T U : List (List String)), Brackets (mem2 cand μ r) T U →
    Brackets (mem2 cand μ (.flat g r)) (tu (T.flatMap g) ((T ++ U).flatMap g)).1
      (tu (T.flatMap g) ((T ++ U).flatMap g)).2) ∧
  (∀ (cand : String → List (List String)) (μ : String → List String → Bool) (θ : List String → List String → Bool)
      (r s : Rec) (T₁ U₁ T₂ U₂ : List (List String)), Brackets (mem2 cand μ r) T₁ U₁ → Brackets (mem2 cand μ s) T₂ U₂ →
    Brackets (mem2 cand μ (.join θ r s)) (tu (joinRows θ T₁ T₂) (joinRows θ (T₁ ++ U₁) (T₂ ++ U₂))).1
      (tu (joinRows θ T₁ T₂) (joinRows θ (T₁ ++ U₁) (T₂ ++ U₂))).2) ∧
  (∀ (cand : String → List (List String)) (μ : String → List String → Bool) (r s : Rec)
      (T₁ U₁ T₂ U₂ : List (List String)), Brackets (mem2 cand μ r) T₁ U₁ → Brackets (mem2 cand μ s) T₂ U₂ →
    Brackets (mem2 cand μ (.union r s)) (tu (T₁ ++ T₂) (T₁ ++ T₂ ++ U₁ ++ U₂)).1
      (tu (T₁ ++ T₂) (T₁ ++ T₂ ++ U₁ ++ U₂)).2) ∧
  (∀ (cand : String → List (List String)) (μ : String → List String → Bool) (r s : Rec)
      (T₁ U₁ T₂ U₂ : List (List String)), Brackets (mem2 cand μ r) T₁ U₁ → Brackets (mem2 cand μ s) T₂ U₂ →
    Brackets (mem2 cand μ (.minus r s)) (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂))
      ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).1
      (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂)) ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).2) ∧
  (∀ (cand : String → List (List String)) (μ : String → List String → Bool) (r s : Rec)
      (T₁ U₁ T₂ U₂ : List (List String)) (gap : List String → Bool), Brackets (mem2 cand μ r) T₁ U₁ →
    (∀ x ∈ T₂, mem2 cand μ s x = true) → (∀ x, mem2 cand μ s x = true → x ∈ T₂ ∨ x ∈ U₂ ∨ gap x = true) →
    Brackets (mem2 cand μ (.minus r s))
      (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂) && !gap x)
        ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).1
      (tu (T₁.filter fun x => !decide (x ∈ T₂) && !decide (x ∈ U₂) && !gap x)
        ((T₁ ++ U₁).filter fun x => !decide (x ∈ T₂))).2) ∧
  (Completion sch kn2 cand2 c2 ∧ ev3 sch kn2 cand2 (.atom .e) = ([[1, 1]], [[1, 2]]) ∧
    ag4 (fun x => x.take 1) (fun G => G.length) [[1, 1]] [[1, 2]] = ([], [[1, 2]]) ∧
    mem2 cand2 (pop c2) countE [1, 1] = true ∧ val cand2 (known sch kn2) countE [1, 1] = none)

theorem shapes : Shapes :=
  ⟨fun cand μ g r _ _ h => brackets_flat cand μ g r h,
    fun cand μ θ r s _ _ _ _ h₁ h₂ => brackets_join cand μ θ r s h₁ h₂,
    fun cand μ r s _ _ _ _ h₁ h₂ => brackets_union cand μ r s h₁ h₂,
    fun cand μ r s _ _ _ _ h₁ h₂ => brackets_minus cand μ r s h₁ h₂,
    fun cand μ r s _ _ _ _ gap h₁ h₂T h₂ => brackets_minus_gap cand μ r s gap h₁ h₂T h₂, ag4_unsound⟩

end Core.Query
