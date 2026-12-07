import LambdaHost.Core.Create
import LambdaHost.Finiteness
/-
A DERIVATION ROUND IS LEMMA 1'S OPERATOR. The core's round (stepSpec: the population followed by every rule's derived
facts) keeps what it is given, derives no fewer facts from more, and stays among the candidates: the population's facts
and each rule's head over the population's values, since a derived fact ⟨r, a, c⟩ takes a and c from facts already
there. So it is an Operator of LambdaHost.Finiteness over those candidates (stepOp), and the paper's Lemma 1 applies.

iterSpec_least: every number of rounds gives a population below every set above the start that a round leaves as it
is, so one that a round leaves as it is, as sets, is the least model of the rules; and from `rounds` on, the number of
distinct candidates, every iterate is one (iterSpec_fixed). A host need not run `rounds` rounds: it may stop at the
first round that adds no new fact, and what it commits is then the least model. `rounds` is the bound that such a round
comes; the iteration as specified appends a round's facts rather than taking their union, so a host that runs it to
the bound carries repeats it does not need.
-/
namespace Core
open Finiteness

/-- The distinct values the facts hold. -/
def vals (P : List Fact) : List String := (P.flatMap (·.2)).eraseDups

/-- The distinct candidates: the population's facts, and each rule's head over every two of its values. -/
def cand (R : List Rule) (P : List Fact) : List Fact :=
  (P ++ R.flatMap fun ru => (vals P).flatMap fun a => (vals P).map fun c => (ru.2.2, [a, c])).eraseDups

theorem mem_vals {P : List Fact} {v : String} : v ∈ vals P ↔ ∃ f ∈ P, v ∈ f.2 := by
  simp [vals, List.mem_eraseDups]

theorem mem_ofType {P : List Fact} {ft : String} {x : List String} : x ∈ ofType P ft ↔ (ft, x) ∈ P := by
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨f, y⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(ft, x), ⟨h, rfl⟩, rfl⟩

/-- A pair the join answers: the first of a fact of p, the last of a fact of q, joined on the middle. -/
theorem mem_joinSpec {P : List Fact} {p q : String} {a c : String} :
    (a, c) ∈ joinSpec P p q ↔ ∃ b, (p, [a, b]) ∈ P ∧ (q, [b, c]) ∈ P := by
  simp only [joinSpec, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    match x, y, h with
    | [a', b], [b', c'], h =>
      by_cases hb : b = b'
      · subst hb
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨b, mem_ofType.mp hx, mem_ofType.mp hy⟩
      · simp [hb] at h
  · rintro ⟨b, h1, h2⟩
    exact ⟨[a, b], mem_ofType.mpr h1, [b, c], mem_ofType.mpr h2, by simp⟩

theorem mem_stepSpec {R : List Rule} {P : List Fact} {x : Fact} :
    x ∈ stepSpec R P ↔ x ∈ P ∨ ∃ ru ∈ R, ∃ a c, x = (ru.2.2, [a, c]) ∧ (a, c) ∈ joinSpec P ru.1 ru.2.1 := by
  simp only [stepSpec, derivedOf, List.mem_append, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | ⟨ru, hru, ⟨a, c⟩, hac, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ru, hru, a, c, rfl, hac⟩
  · rintro (h | ⟨ru, hru, a, c, rfl, hac⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ru, hru, (a, c), hac, rfl⟩

theorem stepSpec_monotone (R : List Rule) (s t : List Fact) (h : Sub s t) : Sub (stepSpec R s) (stepSpec R t) := by
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨ru, hru, a, c, rfl, hac⟩
  · exact mem_stepSpec.mpr (Or.inl (h x hx))
  · obtain ⟨b, h1, h2⟩ := mem_joinSpec.mp hac
    exact mem_stepSpec.mpr (Or.inr ⟨ru, hru, a, c, rfl, mem_joinSpec.mpr ⟨b, h _ h1, h _ h2⟩⟩)

/-- The candidates hold no value the population does not. -/
theorem vals_cand (R : List Rule) (P : List Fact) {v : String} (h : v ∈ vals (cand R P)) : v ∈ vals P := by
  obtain ⟨f, hf, hv⟩ := mem_vals.mp h
  simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hf
  rcases hf with hf | ⟨ru, _, a, ha, c, hc, rfl⟩
  · exact mem_vals.mpr ⟨f, hf, hv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hc

theorem stepSpec_bounded (R : List Rule) (P s : List Fact) (h : Sub s (cand R P)) :
    Sub (stepSpec R s) (cand R P) := by
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨ru, hru, a, c, rfl, hac⟩
  · exact h x hx
  · obtain ⟨b, h1, h2⟩ := mem_joinSpec.mp hac
    have ha : a ∈ vals P := vals_cand R P (mem_vals.mpr ⟨_, h _ h1, by simp⟩)
    have hc : c ∈ vals P := vals_cand R P (mem_vals.mpr ⟨_, h _ h2, by simp⟩)
    simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨ru, hru, a, ha, c, hc, rfl⟩

/-- A derivation round as Lemma 1's operator over the candidates of a population. -/
def stepOp (R : List Rule) (P : List Fact) : Operator (cand R P) where
  F := stepSpec R
  inflationary := fun _ _ hx => mem_stepSpec.mpr (Or.inl hx)
  monotone := stepSpec_monotone R
  bounded := stepSpec_bounded R P

theorem iterSpec_iter (R : List Rule) (P : List Fact) : ∀ n, iterSpec R n P = iter (stepSpec R) n P
  | 0 => rfl
  | n + 1 => by
    show stepSpec R (iterSpec R n P) = stepSpec R (iter (stepSpec R) n P)
    rw [iterSpec_iter R P n]

/-- The bound on the rounds that reach the least model: the number of distinct candidates. -/
def rounds (R : List Rule) (P : List Fact) : Nat := (cand R P).length

theorem sub_cand (R : List Rule) (P : List Fact) : Sub P (cand R P) := fun x hx => by
  simp only [cand, List.mem_eraseDups, List.mem_append]; exact Or.inl hx

/-- Every number of rounds keeps the population it started from and stays below every set above it that a round
leaves as it is. -/
theorem iterSpec_least (R : List Rule) (P : List Fact) (n : Nat) :
    Sub P (iterSpec R n P) ∧ ∀ Q, Sub P Q → Sub (stepSpec R Q) Q → Sub (iterSpec R n P) Q := by
  rw [iterSpec_iter]
  refine ⟨P_sub_iter (stepOp R P) P n, fun Q hPQ hQ => ?_⟩
  induction n with
  | zero => exact hPQ
  | succ n ih => exact Sub.trans ((stepOp R P).monotone _ _ ih) hQ

/-- From the bound on, every number of rounds gives a population a round leaves as it is (Lemma 1). -/
theorem iterSpec_fixed (R : List Rule) (P : List Fact) (n : Nat) (hn : rounds R P ≤ n) :
    Sub (stepSpec R (iterSpec R n P)) (iterSpec R n P) := by
  rw [iterSpec_iter]
  exact fixed_from (stepOp R P) P _ (fixed_at_length (stepOp R P) P (sub_cand R P)) n hn

end Core
