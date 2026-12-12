import LambdaHost.Core.Create
import LambdaHost.Core.JoinCore
import LambdaHost.Finiteness
/-
A DERIVATION ROUND IS LEMMA 1'S OPERATOR. The core's round (stepSpec: the population followed by every rule's derived
facts) keeps what it is given, derives no fewer facts from more, and stays among the candidates: the population's facts
and each rule's head over the population's values and the values its consequent names, since a derived fact takes
each value from a fact already there or from the rule itself. That holds for a rule whose legs are said and whose
consequent's variables each occur in a leg (Join.Ok); a denied leg derives fewer facts from more, so rules with one are
run the same way but are not this operator. So it is an Operator of LambdaHost.Finiteness over those candidates (stepOp), and the paper's Lemma 1 applies.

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

/-- The values a rule's consequent names. -/
def outVals (r : Join.JRule) : List String :=
  r.out.filterMap fun a => match a with | .val c => some c | .var _ => none

/-- The values a candidate may hold: the population's, and those the rules' consequents name. -/
def cvals (R : List Join.JRule) (P : List Fact) : List String := (vals P ++ R.flatMap outVals).eraseDups

/-- The distinct candidates: the population's facts, and each rule's head over every two values a candidate may hold. -/
def cand (R : List Join.JRule) (P : List Fact) : List Fact :=
  (P ++ R.flatMap fun r => (cvals R P).flatMap fun a => (cvals R P).map fun c => (r.head, [a, c])).eraseDups

theorem mem_vals {P : List Fact} {v : String} : v ∈ vals P ↔ ∃ f ∈ P, v ∈ f.2 := by
  simp [vals, List.mem_eraseDups]

theorem mem_stepSpec {R : List Join.JRule} {P : List Fact} {x : Fact} :
    x ∈ stepSpec R P ↔ x ∈ P ∨ ∃ r ∈ R, x ∈ Join.derive P r := by
  simp [stepSpec, List.mem_append, List.mem_flatMap]

theorem stepSpec_monotone (R : List Join.JRule) (hok : Join.Ok R) (s t : List Fact) (h : Sub s t) :
    Sub (stepSpec R s) (stepSpec R t) := by
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hd⟩
  · exact mem_stepSpec.mpr (Or.inl (h x hx))
  · exact mem_stepSpec.mpr (Or.inr ⟨r, hr, Join.derive_mono (hok r hr).1 (hok r hr).2 h x hd⟩)

/-- The candidates hold no value a candidate may not. -/
theorem vals_cand (R : List Join.JRule) (P : List Fact) {v : String} (h : v ∈ vals (cand R P)) : v ∈ cvals R P := by
  obtain ⟨f, hf, hv⟩ := mem_vals.mp h
  simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hf
  rcases hf with hf | ⟨r, _, a, ha, c, hc, rfl⟩
  · simp only [cvals, List.mem_eraseDups, List.mem_append]
    exact Or.inl (mem_vals.mpr ⟨f, hf, hv⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hc

theorem ev_mem_of_vars {σ : Nat → String} : ∀ {as : List Join.Arg} {i : Nat}, i ∈ Join.vars as →
    σ i ∈ as.map (Join.ev σ)
  | [], _, h => by simp [Join.vars] at h
  | a :: as, i, h => by
    cases a with
    | var j =>
      simp only [Join.vars, List.filterMap_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp [Join.ev]
      · exact List.mem_cons_of_mem _ (ev_mem_of_vars h)
    | val c =>
      simp only [Join.vars, List.filterMap_cons] at h
      exact List.mem_cons_of_mem _ (ev_mem_of_vars h)

theorem stepSpec_bounded (R : List Join.JRule) (hok : Join.Ok R) (hR : RulesWF R) (P s : List Fact)
    (h : Sub s (cand R P)) : Sub (stepSpec R s) (cand R P) := by
  intro x hx
  rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hd⟩
  · exact h x hx
  · obtain ⟨σ, hl, _, rfl⟩ := (Join.mem_derive (hok r hr).1 (hok r hr).2 x).mp hd
    have hv : ∀ a ∈ r.out, Join.ev σ a ∈ cvals R P := by
      intro a ha
      cases a with
      | var i =>
        obtain ⟨l, hlm, hil⟩ := (hok r hr).2.1 i (by
          simp only [Join.vars, List.mem_filterMap]; exact ⟨_, ha, rfl⟩)
        exact vals_cand R P (mem_vals.mpr ⟨_, h _ (hl l hlm), ev_mem_of_vars hil⟩)
      | val c =>
        simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r, hr, by simp only [outVals, List.mem_filterMap]; exact ⟨_, ha, rfl⟩⟩
    have h2 := (hR r hr).2
    match hout : r.out, h2 with
    | [a, c], _ =>
      rw [hout] at hv
      simp only [List.map_cons, List.map_nil, cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
        List.mem_map]
      exact Or.inr ⟨r, hr, Join.ev σ a, hv a (by simp), Join.ev σ c, hv c (by simp), rfl⟩

/-- A derivation round as Lemma 1's operator over the candidates of a population. -/
def stepOp (R : List Join.JRule) (hok : Join.Ok R) (hR : RulesWF R) (P : List Fact) : Operator (cand R P) where
  F := stepSpec R
  inflationary := fun _ _ hx => mem_stepSpec.mpr (Or.inl hx)
  monotone := stepSpec_monotone R hok
  bounded := stepSpec_bounded R hok hR P

theorem iterSpec_iter (R : List Join.JRule) (P : List Fact) : ∀ n, iterSpec R n P = iter (stepSpec R) n P
  | 0 => rfl
  | n + 1 => by
    show stepSpec R (iterSpec R n P) = stepSpec R (iter (stepSpec R) n P)
    rw [iterSpec_iter R P n]

/-- The bound on the rounds that reach the least model: the number of distinct candidates. -/
def rounds (R : List Join.JRule) (P : List Fact) : Nat := (cand R P).length

theorem sub_cand (R : List Join.JRule) (P : List Fact) : Sub P (cand R P) := fun x hx => by
  simp only [cand, List.mem_eraseDups, List.mem_append]; exact Or.inl hx

/-- Every number of rounds keeps the population it started from and stays below every set above it that a round
leaves as it is. -/
theorem iterSpec_least (R : List Join.JRule) (hok : Join.Ok R) (hR : RulesWF R) (P : List Fact) (n : Nat) :
    Sub P (iterSpec R n P) ∧ ∀ Q, Sub P Q → Sub (stepSpec R Q) Q → Sub (iterSpec R n P) Q := by
  rw [iterSpec_iter]
  refine ⟨P_sub_iter (stepOp R hok hR P) P n, fun Q hPQ hQ => ?_⟩
  induction n with
  | zero => exact hPQ
  | succ n ih => exact Sub.trans ((stepOp R hok hR P).monotone _ _ ih) hQ

/-- From the bound on, every number of rounds gives a population a round leaves as it is (Lemma 1). -/
theorem iterSpec_fixed (R : List Join.JRule) (hok : Join.Ok R) (hR : RulesWF R) (P : List Fact) (n : Nat)
    (hn : rounds R P ≤ n) : Sub (stepSpec R (iterSpec R n P)) (iterSpec R n P) := by
  rw [iterSpec_iter]
  exact fixed_from (stepOp R hok hR P) P _ (fixed_at_length (stepOp R hok hR P) P (sub_cand R P)) n hn

end Core
