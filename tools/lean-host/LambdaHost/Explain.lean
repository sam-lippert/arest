import LambdaHost.Incremental

/-
EXPLANATION: ABDUCTION AND INDUCTION OVER THE LEAST MODEL.

Two relations between sets of facts, which FORML 2 has no sentence for because their arguments are populations, not
instances, and which arest's extension of FORML 2 says as "follows from" and "is consistent with":

  follows from: every fact of O is in the least model of the rules over the base facts (followsFrom; Incremental's
    model, Lemma 1's lfp). It is what deduction answers.
  is consistent with: the app's check passes over that least model (consistentWith; ok is Theorem 1's validity, the
    alethic constraints a commit is refused by).

An observation is what follows from events that are consistent. An explanation posits something and asks both of the
world it makes. Abduction posits facts H: H explains the
observations O over the background B when O follows from B with H and B with H is consistent (explainsF). Induction
posits a rule, as the clauses C its grounding gives: C explains O when O follows from B under the rules with C, and that
world is consistent (explainsR). The background is the population without the observations' facts (background): over
the whole population every observation follows trivially, from itself.

Among candidates the simplest is preferred, by description length: a candidate's cost is the facts of the target it
derives that were not observed, its hidden facts (cost), Occam's razor and MDL as the induction metamodel states them.
select answers the first candidate of least cost among those that explain; a candidate is answered, never adopted
silently, and adopting one is appending its clauses to the rules (Codd 1970 2.3: fallible attempts, so candidates and a
judge), after which the observations are deduced (learned_follows).

Proved.
  followsFrom_iff: follows from is inclusion in the least model.
  follows_mono_posits, follows_mono_rules: positing more facts, or more rules, takes no conclusion away.
  background_sub, background_excludes: the background lies in the population and holds no observed fact.
  explainsF_sound, explainsR_sound: an explanation makes every observation follow, over a consistent world.
  select_sound, select_minimal, select_none: the selected candidate explains, costs no more than any candidate that
    explains, and none is selected exactly when none explains.
  follows_iff_backward: a fact follows from a background with facts supposed exactly where working back from it,
    clause by clause, reaches some of those facts and no others, so working back finds every least set of them.
  exact_of_cost_zero: a candidate that explains at no cost derives of the target exactly what was observed.
  learned_follows: once the selected clauses are adopted, the observations follow from the background by deduction.
  inference_concludes, base_or_inferred: an inference is a clause whose body's facts are in the model, so its three
    statements are asserted together, the body, the clause and the head ("p, therefore q"); what it concludes is in
    the model, and every fact of the model is a base fact or what an inference concludes.
  implication_asserts_nothing: a clause alone asserts neither its body nor its head. Over base facts that lack a fact
    of its body the model is the base facts.
  The exhibits, by decide: induction preferring the rule with no hidden fact, a consistency check striking the
  cheaper rule, and abduction positing the fact that makes an observation follow.
-/

namespace Explain
open Finiteness Incremental

variable {α : Type} [DecidableEq α]

/-- O follows from the base facts B under the rules R: every fact of O is in their least model. -/
def followsFrom (U : List α) (R : List (Clause α)) (B O : List α) : Bool :=
  O.all fun x => decide (x ∈ model U R B)

theorem followsFrom_iff {U : List α} {R : List (Clause α)} {B O : List α} :
    followsFrom U R B O = true ↔ Finiteness.Sub O (model U R B) := by
  simp [followsFrom, List.all_eq_true, Finiteness.Sub]

/-- The world of B under R is consistent: the app's check passes over its least model. -/
def consistentWith (U : List α) (ok : List α → Bool) (R : List (Clause α)) (B : List α) : Bool :=
  ok (model U R B)

/-- The least model holds no less under more rules. -/
theorem model_mono_rules {U B : List α} {R R' : List (Clause α)} (hB : Finiteness.Sub B U) (hR : Finiteness.Sub R R') :
    Finiteness.Sub (model U R B) (model U R' B) :=
  (model_isModel R hB).least _ (model_isModel R' hB).base
    (fun c hc hU hb => (model_isModel R' hB).closed c (hR c hc) hU hb)

/-- The least model holds no less over more base facts. -/
theorem model_mono_base {U B B' : List α} {R : List (Clause α)} (hB' : Finiteness.Sub B' U) (h : Finiteness.Sub B B') :
    Finiteness.Sub (model U R B) (model U R B') :=
  (model_isModel R (Finiteness.Sub.trans h hB')).least _ (Finiteness.Sub.trans h (model_isModel R hB').base) (model_isModel R hB').closed

/-- Positing more facts takes no conclusion away. -/
theorem follows_mono_posits {U B H H' O : List α} {R : List (Clause α)} (hU : Finiteness.Sub (B ++ H') U) (h : Finiteness.Sub H H')
    (hf : followsFrom U R (B ++ H) O = true) : followsFrom U R (B ++ H') O = true := by
  rw [followsFrom_iff] at hf ⊢
  have hBH : Finiteness.Sub (B ++ H) (B ++ H') := sub_append (sub_append_left B H') (Finiteness.Sub.trans h (sub_append_right B H'))
  exact Finiteness.Sub.trans hf (model_mono_base hU hBH)

/-- Positing more rules takes no conclusion away. -/
theorem follows_mono_rules {U B O : List α} {R R' : List (Clause α)} (hB : Finiteness.Sub B U) (hR : Finiteness.Sub R R')
    (hf : followsFrom U R B O = true) : followsFrom U R' B O = true := by
  rw [followsFrom_iff] at hf ⊢
  exact Finiteness.Sub.trans hf (model_mono_rules hB hR)

/-- The background: the population without the observations' facts. -/
def background (P O : List α) : List α := P.filter fun x => decide (x ∉ O)

theorem background_sub (P O : List α) : Finiteness.Sub (background P O) P := sub_filter P _

theorem background_excludes (P O : List α) : ∀ o ∈ O, o ∉ background P O := by
  intro o ho h
  simp [background, List.mem_filter] at h
  exact h.2 ho

/-- Abduction: the posited facts H explain O over the background B under the rules R. -/
def explainsF (U : List α) (ok : List α → Bool) (R : List (Clause α)) (B H O : List α) : Bool :=
  followsFrom U R (B ++ H) O && consistentWith U ok R (B ++ H)

/-! ### Working back from an observation -/

/-- Working back from a fact w to facts H it can follow from, over what is known, M: w is known, and nothing is
supposed; w is supposed itself; or a clause concludes it, and H is what its body's facts suppose between them. -/
inductive Backward (U : List α) (R : List (Clause α)) (M : List α) : α → List α → Prop
  | known {w : α} : w ∈ M → Backward U R M w []
  | supposed (w : α) : Backward U R M w [w]
  | back {c : Clause α} (H : α → List α) : c ∈ R → c.head ∈ U → (∀ b ∈ c.body, Backward U R M b (H b)) →
      Backward U R M c.head (c.body.flatMap H)

/-- What working back supposes, the fact follows from. -/
theorem backward_sound {U B H : List α} {R : List (Clause α)} {w : α} (hU : Finiteness.Sub (B ++ H) U)
    (h : ∃ H', Finiteness.Sub H' H ∧ Backward U R (model U R B) w H') : w ∈ model U R (B ++ H) := by
  obtain ⟨H', hs, hb⟩ := h
  induction hb with
  | known hw => exact model_mono_base hU (sub_append_left B H) _ hw
  | supposed w => exact (model_isModel R hU).base _ (List.mem_append_right _ (hs w (List.mem_singleton.mpr rfl)))
  | back H'' hc hh _ ih =>
    exact (model_isModel R hU).closed _ hc hh fun b hb =>
      ih b hb fun x hx => hs x (List.mem_flatMap.mpr ⟨b, hb, hx⟩)

/-- Whatever a fact follows from with facts supposed, working back finds: some of those facts, reached from it through
the clauses that conclude it. -/
theorem backward_complete {U B H : List α} {R : List (Clause α)} {w : α} (hU : Finiteness.Sub (B ++ H) U)
    (h : w ∈ model U R (B ++ H)) : ∃ H', Finiteness.Sub H' H ∧ Backward U R (model U R B) w H' := by
  classical
  let Q := U.filter fun x => decide (∃ H', Finiteness.Sub H' H ∧ Backward U R (model U R B) x H')
  have hQ : ∀ {x}, x ∈ Q ↔ x ∈ U ∧ ∃ H', Finiteness.Sub H' H ∧ Backward U R (model U R B) x H' := by
    intro x; simp [Q, List.mem_filter]
  have hB : Finiteness.Sub B U := Finiteness.Sub.trans (sub_append_left B H) hU
  refine (hQ.mp ((model_isModel R hU).least Q ?_ ?_ w h)).2
  · intro x hx
    refine hQ.mpr ⟨hU x hx, ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨[], (fun _ h => by cases h), Backward.known ((model_isModel R hB).base x hx)⟩
    · exact ⟨[x], (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx), Backward.supposed x⟩
  · intro c hc hh hb
    refine hQ.mpr ⟨hh, ?_⟩
    have hf : ∀ b, ∃ H', b ∈ c.body → Finiteness.Sub H' H ∧ Backward U R (model U R B) b H' := fun b => by
      by_cases hm : b ∈ c.body
      · obtain ⟨H', h'⟩ := (hQ.mp (hb b hm)).2
        exact ⟨H', fun _ => h'⟩
      · exact ⟨[], fun h => absurd h hm⟩
    have hK := fun b => (hf b).choose_spec
    refine ⟨c.body.flatMap fun b => (hf b).choose, fun x hx => ?_, Backward.back _ hc hh fun b hm => (hK b hm).2⟩
    obtain ⟨b, hm, hx⟩ := List.mem_flatMap.mp hx
    exact (hK b hm).1 x hx

/-- A fact follows from a background with facts supposed exactly where working back from it, over what follows from the
background alone, reaches some of those facts and no others. So the least sets of facts a fact follows from are all
among those working back finds. -/
theorem follows_iff_backward {U B H : List α} {R : List (Clause α)} {w : α} (hU : Finiteness.Sub (B ++ H) U) :
    w ∈ model U R (B ++ H) ↔ ∃ H', Finiteness.Sub H' H ∧ Backward U R (model U R B) w H' :=
  ⟨backward_complete hU, backward_sound hU⟩

/-- Induction: the posited clauses C explain O over the background B under the rules R. -/
def explainsR (U : List α) (ok : List α → Bool) (R : List (Clause α)) (B : List α) (C : List (Clause α))
    (O : List α) : Bool :=
  followsFrom U (R ++ C) B O && consistentWith U ok (R ++ C) B

theorem explainsF_sound {U : List α} {ok : List α → Bool} {R : List (Clause α)} {B H O : List α}
    (h : explainsF U ok R B H O = true) : Finiteness.Sub O (model U R (B ++ H)) ∧ ok (model U R (B ++ H)) = true := by
  simp only [explainsF, Bool.and_eq_true, followsFrom_iff, consistentWith] at h
  exact h

theorem explainsR_sound {U : List α} {ok : List α → Bool} {R : List (Clause α)} {B : List α} {C : List (Clause α)}
    {O : List α} (h : explainsR U ok R B C O = true) :
    Finiteness.Sub O (model U (R ++ C) B) ∧ ok (model U (R ++ C) B) = true := by
  simp only [explainsR, Bool.and_eq_true, followsFrom_iff, consistentWith] at h
  exact h

/-- A candidate's hidden facts: what it derives of the target that was not observed. -/
def hidden (U : List α) (R : List (Clause α)) (B : List α) (target : α → Bool) (O : List α)
    (C : List (Clause α)) : List α :=
  (model U (R ++ C) B).filter fun x => target x && decide (x ∉ O)

/-- A candidate's description length: the number of its hidden facts. -/
def cost (U : List α) (R : List (Clause α)) (B : List α) (target : α → Bool) (O : List α)
    (C : List (Clause α)) : Nat :=
  (hidden U R B target O C).length

/-- The first member of least key. -/
def argmin {β : Type} (key : β → Nat) : List β → Option β
  | [] => none
  | c :: cs =>
    match argmin key cs with
    | none => some c
    | some b => if key c ≤ key b then some c else some b

theorem argmin_mem {β : Type} (key : β → Nat) : ∀ {l : List β} {c : β}, argmin key l = some c → c ∈ l
  | [], _, h => by simp [argmin] at h
  | x :: xs, c, h => by
    simp only [argmin] at h
    split at h
    · simp at h; simp [h]
    · rename_i b hb
      split at h
      · simp at h; simp [h]
      · simp at h; subst h; exact List.mem_cons_of_mem _ (argmin_mem key hb)

theorem argmin_le {β : Type} (key : β → Nat) :
    ∀ {l : List β} {c : β}, argmin key l = some c → ∀ c' ∈ l, key c ≤ key c'
  | [], _, h => by simp [argmin] at h
  | x :: xs, c, h => by
    simp only [argmin] at h
    split at h
    · rename_i hn
      simp at h; subst h
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact Nat.le_refl _
      · cases xs with
        | nil => simp at hc'
        | cons y ys =>
          exfalso
          simp only [argmin] at hn
          split at hn <;> (try split at hn) <;> simp at hn
    · rename_i b hb
      have ih := argmin_le key hb
      split at h
      · rename_i hle
        simp at h; subst h
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Nat.le_refl _
        · exact Nat.le_trans hle (ih c' hc')
      · rename_i hle
        simp at h; subst h
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Nat.le_of_lt (Nat.lt_of_not_le hle)
        · exact ih c' hc'

theorem argmin_none {β : Type} (key : β → Nat) : ∀ {l : List β}, argmin key l = none ↔ l = []
  | [] => by simp [argmin]
  | x :: xs => by
    constructor
    · intro h
      simp only [argmin] at h
      split at h <;> (try split at h) <;> simp at h
    · intro h; simp at h

/-- The candidate selected: the first of least cost among those that explain. -/
def select (U : List α) (ok : List α → Bool) (R : List (Clause α)) (B : List α) (target : α → Bool) (O : List α)
    (cands : List (List (Clause α))) : Option (List (Clause α)) :=
  argmin (cost U R B target O) (cands.filter fun C => explainsR U ok R B C O)

variable {U : List α} {ok : List α → Bool} {R : List (Clause α)} {B : List α} {target : α → Bool} {O : List α}
  {cands : List (List (Clause α))}

theorem select_sound {C : List (Clause α)} (h : select U ok R B target O cands = some C) :
    C ∈ cands ∧ explainsR U ok R B C O = true := by
  have := argmin_mem _ h
  simp [List.mem_filter] at this
  exact this

theorem select_minimal {C : List (Clause α)} (h : select U ok R B target O cands = some C) :
    ∀ C' ∈ cands, explainsR U ok R B C' O = true → cost U R B target O C ≤ cost U R B target O C' := by
  intro C' hC' he
  exact argmin_le _ h C' (List.mem_filter.mpr ⟨hC', he⟩)

theorem select_none : select U ok R B target O cands = none ↔ ∀ C ∈ cands, explainsR U ok R B C O = false := by
  unfold select
  rw [argmin_none, List.filter_eq_nil_iff]
  simp

/-- A candidate that explains at no cost derives of the target exactly what was observed. -/
theorem exact_of_cost_zero {C : List (Clause α)} (he : explainsR U ok R B C O = true)
    (h0 : cost U R B target O C = 0) :
    Finiteness.Sub O (model U (R ++ C) B) ∧ ∀ x ∈ model U (R ++ C) B, target x = true → x ∈ O := by
  refine ⟨(explainsR_sound he).1, ?_⟩
  intro x hx ht
  by_cases hn : x ∈ O
  · exact hn
  · exfalso
    have hmem : x ∈ hidden U R B target O C := by simp [hidden, List.mem_filter, hx, ht, hn]
    have he0 : hidden U R B target O C = [] := List.length_eq_zero_iff.mp h0
    rw [he0] at hmem
    simp at hmem

/-- Adopted, the selected clauses make the observations follow from the background by deduction. -/
theorem learned_follows {C : List (Clause α)} (h : select U ok R B target O cands = some C) :
    followsFrom U (R ++ C) B O = true := by
  have := (select_sound h).2
  simp only [explainsR, Bool.and_eq_true] at this
  exact this.1

/-! ### Inference -/

/-- An inference: a clause of the rules whose body's facts are all in the model. Its three statements are then asserted
together: the facts of the body, the clause, and the head, "p, therefore q". -/
def Inference (U : List α) (R : List (Clause α)) (B : List α) (c : Clause α) : Prop :=
  c ∈ R ∧ c.head ∈ U ∧ ∀ b ∈ c.body, b ∈ model U R B

/-- What an inference concludes is in the model. -/
theorem inference_concludes {U B : List α} {R : List (Clause α)} (hB : Finiteness.Sub B U) {c : Clause α}
    (h : Inference U R B c) : c.head ∈ model U R B :=
  (model_isModel R hB).closed c h.1 h.2.1 h.2.2

/-- Every fact of the model is a base fact or what an inference concludes. -/
theorem base_or_inferred {U B : List α} {R : List (Clause α)} (hB : Finiteness.Sub B U) {x : α}
    (h : x ∈ model U R B) : x ∈ B ∨ ∃ c, Inference U R B c ∧ c.head = x := by
  classical
  let Q := (model U R B).filter fun y => decide (y ∈ B ∨ ∃ c, Inference U R B c ∧ c.head = y)
  have hQ : ∀ {y}, y ∈ Q ↔ y ∈ model U R B ∧ (y ∈ B ∨ ∃ c, Inference U R B c ∧ c.head = y) := by
    intro y; simp [Q, List.mem_filter]
  refine (hQ.mp ((model_isModel R hB).least Q ?_ ?_ x h)).2
  · intro y hy
    exact hQ.mpr ⟨(model_isModel R hB).base y hy, .inl hy⟩
  · intro c hc hh hb
    have hm : ∀ b ∈ c.body, b ∈ model U R B := fun b hb' => (hQ.mp (hb b hb')).1
    exact hQ.mpr ⟨(model_isModel R hB).closed c hc hh hm, .inr ⟨c, ⟨hc, hh, hm⟩, rfl⟩⟩

/-- A clause alone asserts neither its body nor its head: over base facts that lack a fact of its body, the model is the
base facts. -/
theorem implication_asserts_nothing {U B : List α} {c : Clause α} (hB : Finiteness.Sub B U)
    (h : ∃ b ∈ c.body, b ∉ B) : Finiteness.Sub (model U [c] B) B := by
  refine (model_isModel [c] hB).least B (fun _ hx => hx) ?_
  intro c' hc' _ hb
  obtain rfl := List.mem_singleton.mp hc'
  obtain ⟨b, hbm, hbn⟩ := h
  exact absurd (hb b hbm) hbn

/-! ### Exhibits -/

/-- Facts 1 and 2 are the background, 3 is observed, and the target is every fact from 3 up. One candidate derives 3
from 1; the other also derives 4 from 2, a fact never observed. -/
def exU : List Nat := [1, 2, 3, 4]
def exTarget (x : Nat) : Bool := decide (3 ≤ x)
def exC1 : List (Clause Nat) := [⟨3, [1]⟩]
def exC2 : List (Clause Nat) := [⟨3, [1]⟩, ⟨4, [2]⟩]

/-- Induction prefers the rule with no hidden fact, wherever it stands among the candidates. -/
example : select exU (fun _ => true) [] [1, 2] exTarget [3] [exC2, exC1] = some exC1 := by decide

/-- A check that refuses any world holding 4 strikes the other rule, and a rule that derives nothing explains nothing. -/
example : select exU (fun M => !M.contains 3) [] [1, 2] exTarget [3] [exC2, exC1, []] = none := by decide

/-- Abduction: positing fact 1 makes 3 follow under the rule 3 if 1, over a background of 2 alone. -/
example : explainsF exU (fun _ => true) exC1 [2] [1] [3] = true := by decide
example : explainsF exU (fun _ => true) exC1 [2] [] [3] = false := by decide

end Explain
