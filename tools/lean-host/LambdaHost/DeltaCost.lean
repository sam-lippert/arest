import LambdaHost.Incremental
/-
WHAT A READINGS CHANGE COSTS, CALCULATED. An addition is installed by the semi-naive iteration from the old store
with the change's facts new (Incremental: insert_correct, the result is the full install). A round reads only the
clauses with a premise among the facts the round before made new, as a join driven by the delta does; its work is
counted as the number of those clauses.

Proved.
  roundCost_le: a round's work is at most the sum, over its new facts, of how many clauses read each one (deg).
  snCost_le: the work of every round together is at most the sum of deg over the change's facts and every fact the
    rounds add: nothing in it grows with the store, or with a fact the change does not reach.
  snIter_added: the store the rounds end with is the old store followed by exactly those added facts, so they are what
    the storage writes, one write each.
  unread_costs_nothing: where no clause reads any of the change's facts (a new fact type no rule reads), the rounds do
    no work and add nothing: the change costs its own writes alone.
  installCost_le: the whole cost, the writes of the change's facts and of the added ones at what each write costs plus
    the rounds' work, is at most the sum over those facts of what writing each costs and how many clauses read it.
-/
namespace Incremental

variable {α : Type} [DecidableEq α] {U : List α} {R : List (Clause α)}

/-- How many clauses read a fact. -/
def deg (R : List (Clause α)) (x : α) : Nat := (R.filter fun c => decide (x ∈ c.body)).length

/-- The sum of deg over a list of facts. -/
def sumDeg (R : List (Clause α)) (Δ : List α) : Nat := (Δ.map (deg R)).sum

/-- A round's work: the clauses with a premise among the new facts. -/
def roundCost (R : List (Clause α)) (Δ : List α) : Nat := (R.filter fun c => c.body.any fun x => decide (x ∈ Δ)).length

theorem sumDeg_append (R : List (Clause α)) (a b : List α) : sumDeg R (a ++ b) = sumDeg R a + sumDeg R b := by
  simp [sumDeg, List.map_append, List.sum_append]

theorem sumDeg_cons_clause (c : Clause α) (R : List (Clause α)) (Δ : List α) :
    sumDeg (c :: R) Δ = (Δ.map fun x => if x ∈ c.body then 1 else 0).sum + sumDeg R Δ := by
  induction Δ with
  | nil => simp [sumDeg]
  | cons x Δ ih =>
    simp only [sumDeg, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : x ∈ c.body <;> simp [deg, h] <;> omega

/-- A fact of Δ in the body counts at least one. -/
theorem one_le_count (c : Clause α) (Δ : List α) (h : ∃ x ∈ Δ, x ∈ c.body) :
    1 ≤ (Δ.map fun x => if x ∈ c.body then 1 else 0).sum := by
  induction Δ with
  | nil => obtain ⟨x, hx, _⟩ := h; simp at hx
  | cons y Δ ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hy : y ∈ c.body
    · simp [hy]
    · obtain ⟨x, hx, hxb⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxb hy
      · have := ih ⟨x, hx, hxb⟩
        simp [hy]; omega

/-- A round's work is at most the sum, over its new facts, of how many clauses read each. -/
theorem roundCost_le (R : List (Clause α)) (Δ : List α) : roundCost R Δ ≤ sumDeg R Δ := by
  induction R with
  | nil => simp [roundCost, sumDeg]
  | cons c R ih =>
    rw [sumDeg_cons_clause]
    simp only [roundCost, List.filter_cons] at ih ⊢
    by_cases h : c.body.any (fun x => decide (x ∈ Δ)) = true
    · simp only [h, ↓reduceIte, List.length_cons]
      have hex : ∃ x ∈ Δ, x ∈ c.body := by
        obtain ⟨x, hxb, hxΔ⟩ := List.any_eq_true.mp h
        exact ⟨x, by simpa using hxΔ, hxb⟩
      have := one_le_count c Δ hex
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The work of n rounds from the store S with Δ new. -/
def snCost (U : List α) (R : List (Clause α)) : Nat → List α → List α → Nat
  | 0, _, _ => 0
  | n + 1, S, Δ => roundCost R Δ + snCost U R n (S ++ snNew U R S Δ) (snNew U R S Δ)

/-- The facts n rounds add, in order. -/
def snAdded (U : List α) (R : List (Clause α)) : Nat → List α → List α → List α
  | 0, _, _ => []
  | n + 1, S, Δ => snNew U R S Δ ++ snAdded U R n (S ++ snNew U R S Δ) (snNew U R S Δ)

/-- The store the rounds end with is the old store followed by exactly the facts they add. -/
theorem snIter_added : ∀ (n : Nat) (S Δ : List α), (snIter U R n S Δ).1 = S ++ snAdded U R n S Δ
  | 0, S, Δ => by simp [snIter, snAdded]
  | n + 1, S, Δ => by
    simp only [snIter, snAdded]
    rw [snIter_added n, List.append_assoc]

/-- The work of every round together is at most the sum of deg over the change's facts and every fact the rounds
add. -/
theorem snCost_le : ∀ (n : Nat) (S Δ : List α), snCost U R n S Δ ≤ sumDeg R (Δ ++ snAdded U R n S Δ)
  | 0, S, Δ => by simp [snCost]
  | n + 1, S, Δ => by
    simp only [snCost, snAdded]
    have h1 := roundCost_le R Δ
    have h2 := snCost_le n (S ++ snNew U R S Δ) (snNew U R S Δ)
    rw [sumDeg_append, sumDeg_append] at *
    omega

/-- Where no clause reads any of the change's facts, a round adds nothing. -/
theorem snNew_unread {S Δ : List α} (h : ∀ x ∈ Δ, deg R x = 0) : snNew U R S Δ = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  obtain ⟨c, hc, ⟨⟨_, b, hb, hbΔ⟩, _⟩, _⟩ := mem_snNew.mp hy
  have h0 := h b hbΔ
  simp only [deg, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at h0
  exact h0 c hc hb

/-- Where no clause reads any of the change's facts (a new fact type no rule reads), the rounds do no work and add
nothing: the change costs its own writes alone. -/
theorem unread_costs_nothing (n : Nat) (S Δ : List α) (h : ∀ x ∈ Δ, deg R x = 0) :
    snCost U R n S Δ = 0 ∧ snAdded U R n S Δ = [] := by
  have hs : sumDeg R Δ = 0 := by
    simp only [sumDeg]
    induction Δ with
    | nil => rfl
    | cons x Δ ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    have hnew : snNew U R S Δ = [] := snNew_unread h
    have hr : roundCost R Δ = 0 := Nat.le_zero.mp (hs ▸ roundCost_le R Δ)
    simp only [snCost, snAdded, hnew, List.nil_append, List.append_nil]
    refine ⟨?_, ?_⟩
    · rw [hr, snCost_nil]
    · exact snAdded_nil n S
where
  snCost_nil : ∀ (m : Nat) (T : List α), snCost U R m T [] = 0
    | 0, _ => rfl
    | m + 1, T => by
      simp only [snCost]
      rw [snNew_nil, List.append_nil, snCost_nil m T]
      simp [roundCost]
  snAdded_nil : ∀ (m : Nat) (T : List α), snAdded U R m T [] = []
    | 0, _ => rfl
    | m + 1, T => by
      simp only [snAdded]
      rw [snNew_nil, List.append_nil, snAdded_nil m T]
      rfl

/-- The whole cost of installing an addition: each of the change's facts and each added fact written at what that write
costs (`w`, as measured on the storage), and the rounds' work. -/
def installCost (U : List α) (R : List (Clause α)) (w : α → Nat) (n : Nat) (S Δ : List α) : Nat :=
  ((Δ ++ snAdded U R n S Δ).map w).sum + snCost U R n S Δ

/-- It is at most the sum, over the change's facts and the added ones, of what writing each costs and how many clauses
read it. -/
theorem installCost_le (w : α → Nat) (n : Nat) (S Δ : List α) :
    installCost U R w n S Δ ≤ ((Δ ++ snAdded U R n S Δ).map fun x => w x + deg R x).sum := by
  have h := snCost_le (U := U) (R := R) n S Δ
  simp only [installCost, sumDeg] at *
  have : ∀ l : List α, (l.map fun x => w x + deg R x).sum = (l.map w).sum + (l.map (deg R)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [this]
  omega

end Incremental
