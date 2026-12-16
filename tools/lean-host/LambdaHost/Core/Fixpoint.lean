import LambdaHost.Core.Create
import LambdaHost.Core.JoinCore
import LambdaHost.Finiteness
/-
A DERIVATION ROUND IS LEMMA 1'S OPERATOR. The core's round (stepSpec: the population followed by every rule's derived
facts) keeps what it is given and stays among the candidates: the population's facts and each rule's head over the
population's values and the values its consequent names, since a derived fact takes each value from a fact already
there or from the rule itself (Join.derive_vals). A rule's denied leg derives fewer facts from more of its fact type,
so where every denied leg's fact type is one no rule derives (Join.DeniedFixed) the rules leave that fact type as the
population has it (iterSpec_underived), and a round that reads each denied fact type from the population it started
from (stepAt) derives what a round does over every iterate (iter_stepAt) and is monotone. So it is an Operator of
LambdaHost.Finiteness over those candidates (stepAtOp), and the paper's Lemma 1 applies.

iterSpec_least: every number of rounds gives a population below every set above the start that a round leaves as it is
and that holds, of each fact type a rule denies, only the start's facts. Where every denied leg's fact type is one no
rule derives, the iterates are such sets themselves (iterSpec_underived), so one that a round leaves as it is, as sets,
is the least such model of the rules, and where every leg is said it is the least model; where a rule derives a fact
type a rule denies, no set may be such a model, and the theorem says nothing of those rules. From `rounds` on, the
number of distinct candidates, every iterate is one (iterSpec_fixed). A host need not run `rounds` rounds: it may stop
at the first round that adds no new fact, and what it commits is then that model. `rounds` is the bound that such a
round comes; the iteration as specified appends a round's facts rather than taking their union, so a host that runs it
to the bound carries repeats it does not need: a derived fact once for each way each round derives it, a count that
multiplies through the joins under a rule that reads what it derives. Closing (Core.Close) adds each derived fact once,
in the round that first derives it, and is the app's create.
The stratum's rules, each denied fact type read from the population the stratum started from and kept among its
candidates, are one rule (roundIn), and the round is Finiteness.ofRule's operator of it from that population on
(ruleOp, iter_ruleOp): so the paper's reading of a rule as a subset constraint applies to the stratum, whose least
model is the least population above the start in which the rules, read as subset constraints, have no violation.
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

/-- Every list of n values, each one of vs. -/
def tuples (vs : List String) : Nat → List (List String)
  | 0 => [[]]
  | n + 1 => vs.flatMap fun v => (tuples vs n).map (v :: ·)

theorem mem_tuples {vs : List String} : ∀ {n : Nat} {xs : List String},
    xs ∈ tuples vs n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ vs
  | 0, xs => by cases xs <;> simp [tuples]
  | n + 1, [] => by simp [tuples]
  | n + 1, x :: xs => by
    simp only [tuples, List.mem_flatMap, List.mem_map, List.cons.injEq]
    constructor
    · rintro ⟨v, hv, ys, hys, rfl, rfl⟩
      obtain ⟨h1, h2⟩ := mem_tuples.mp hys
      exact ⟨by simp [h1], fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hv) (h2 y)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x, h2 x List.mem_cons_self, xs,
        mem_tuples.mpr ⟨by simpa using h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩, rfl, rfl⟩

/-- The distinct candidates: the population's facts, and each rule's head over every list of values a candidate may
hold, as many as its consequent has arguments. -/
def cand (R : List Join.JRule) (P : List Fact) : List Fact :=
  (P ++ R.flatMap fun r => (tuples (cvals R P) r.out.length).map fun vs => (r.head, vs)).eraseDups

theorem mem_vals {P : List Fact} {v : String} : v ∈ vals P ↔ ∃ f ∈ P, v ∈ f.2 := by
  simp [vals, List.mem_eraseDups]

theorem mem_stepSpec {R : List Join.JRule} {P : List Fact} {x : Fact} :
    x ∈ stepSpec R P ↔ x ∈ P ∨ ∃ r ∈ R, x ∈ Join.derive P r := by
  simp [stepSpec, List.mem_append, List.mem_flatMap]

/-- The candidates hold no value a candidate may not. -/
theorem vals_cand (R : List Join.JRule) (P : List Fact) {v : String} (h : v ∈ vals (cand R P)) : v ∈ cvals R P := by
  obtain ⟨f, hf, hv⟩ := mem_vals.mp h
  simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hf
  rcases hf with hf | ⟨r, _, vs, hvs, rfl⟩
  · simp only [cvals, List.mem_eraseDups, List.mem_append]
    exact Or.inl (mem_vals.mpr ⟨f, hf, hv⟩)
  · exact (mem_tuples.mp hvs).2 v hv

theorem iterSpec_iter (R : List Join.JRule) (P : List Fact) : ∀ n, iterSpec R n P = iter (stepSpec R) n P
  | 0 => rfl
  | n + 1 => by
    show stepSpec R (iterSpec R n P) = stepSpec R (iter (stepSpec R) n P)
    rw [iterSpec_iter R P n]

/-- The bound on the rounds that reach the least model: the number of distinct candidates. -/
def rounds (R : List Join.JRule) (P : List Fact) : Nat := (cand R P).length

theorem sub_cand (R : List Join.JRule) (P : List Fact) : Sub P (cand R P) := fun x hx => by
  simp only [cand, List.mem_eraseDups, List.mem_append]; exact Or.inl hx

/-- Whether a rule denies facts of a fact type. -/
def deniedFT (R : List Join.JRule) (ft : String) : Bool := R.any fun r => r.legs.any fun l => l.neg && l.ft == ft

theorem deniedFT_of {R : List Join.JRule} {r : Join.JRule} (hr : r ∈ R) {l : Join.Leg} (hl : l ∈ r.legs)
    (hn : l.neg = true) : deniedFT R l.ft = true := by
  simp only [deniedFT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨r, hr, l, hl, hn, rfl⟩

/-- s, with the facts of each denied fact type taken from P instead: what a round of stepAt reads. -/
def freeze (R : List Join.JRule) (P s : List Fact) : List Fact :=
  s.filter (fun f => !deniedFT R f.1) ++ P.filter (fun f => deniedFT R f.1)

/-- A round that reads each denied fact type from P: Lemma 1's operator for rules with denied legs. -/
def stepAt (R : List Join.JRule) (P s : List Fact) : List Fact := s ++ R.flatMap (Join.derive (freeze R P s))

theorem mem_freeze {R : List Join.JRule} {P s : List Fact} {f : Fact} :
    f ∈ freeze R P s ↔ (f ∈ s ∧ deniedFT R f.1 = false) ∨ (f ∈ P ∧ deniedFT R f.1 = true) := by
  simp [freeze, List.mem_append, List.mem_filter]

theorem freeze_denied {R : List Join.JRule} {P s : List Fact} :
    ∀ r ∈ R, ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ freeze R P s → (l.ft, v) ∈ P := by
  intro r hr l hl hn v hv
  rcases mem_freeze.mp hv with ⟨_, h⟩ | ⟨h, _⟩
  · rw [deniedFT_of hr hl hn] at h; cases h
  · exact h

theorem stepAt_monotone (R : List Join.JRule) (P s t : List Fact) (h : Sub s t) : Sub (stepAt R P s) (stepAt R P t) := by
  intro x hx
  simp only [stepAt, List.mem_append, List.mem_flatMap] at hx ⊢
  rcases hx with hx | ⟨r, hr, hd⟩
  · exact Or.inl (h x hx)
  · refine Or.inr ⟨r, hr, Join.derive_mono_denied ?_ ?_ x hd⟩
    · intro f hf
      rcases mem_freeze.mp hf with ⟨h1, h2⟩ | h1
      · exact mem_freeze.mpr (Or.inl ⟨h _ h1, h2⟩)
      · exact mem_freeze.mpr (Or.inr h1)
    · intro l hl hn v hv
      exact mem_freeze.mpr (Or.inr ⟨freeze_denied r hr l hl hn v hv, deniedFT_of hr hl hn⟩)

theorem stepAt_bounded (R : List Join.JRule) (P s : List Fact) (h : Sub s (cand R P)) :
    Sub (stepAt R P s) (cand R P) := by
  intro x hx
  simp only [stepAt, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨r, hr, hd⟩
  · exact h x hx
  · have hv : ∀ y ∈ x.2, y ∈ cvals R P := by
      intro y hy
      rcases Join.derive_vals hd y hy with ⟨g, hg, hyg⟩ | hy
      · have hgc : g ∈ cand R P := by
          rcases mem_freeze.mp hg with ⟨hg, _⟩ | ⟨hg, _⟩
          · exact h g hg
          · exact sub_cand R P g hg
        exact vals_cand R P (mem_vals.mpr ⟨g, hgc, hyg⟩)
      · simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r, hr, by simp only [outVals, List.mem_filterMap]; exact ⟨_, hy, rfl⟩⟩
    obtain ⟨h1, h2⟩ := derive_shape hd
    obtain ⟨ft, vs⟩ := x
    simp only at h1 h2 hv
    subst h1
    exact List.mem_eraseDups.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨vs, mem_tuples.mpr ⟨h2, hv⟩, rfl⟩⟩))

/-- A derivation round that reads each denied fact type from P, as Lemma 1's operator over P's candidates. -/
def stepAtOp (R : List Join.JRule) (P : List Fact) : Operator (cand R P) where
  F := stepAt R P
  inflationary := fun _ _ hx => List.mem_append_left _ hx
  monotone := stepAt_monotone R P
  bounded := stepAt_bounded R P

theorem sub_stepSpec (R : List Join.JRule) (s : List Fact) : Sub s (stepSpec R s) := fun _ hx =>
  mem_stepSpec.mpr (Or.inl hx)

theorem sub_iterSpec (R : List Join.JRule) (P : List Fact) : ∀ n, Sub P (iterSpec R n P)
  | 0 => Sub.refl P
  | n + 1 => by rw [iterSpec_iter] at *; exact Sub.trans (by rw [← iterSpec_iter]; exact sub_iterSpec R P n) (sub_stepSpec R _)

/-- The rules leave each fact type no rule derives as P has it. -/
theorem iterSpec_underived (R : List Join.JRule) (P : List Fact) {ft : String} (hft : ∀ r ∈ R, r.head ≠ ft) :
    ∀ n v, (ft, v) ∈ iterSpec R n P → (ft, v) ∈ P
  | 0, _, h => h
  | n + 1, v, h => by
    rw [iterSpec_iter] at h
    rcases mem_stepSpec.mp h with h | ⟨r, hr, hd⟩
    · rw [← iterSpec_iter] at h; exact iterSpec_underived R P hft n v h
    · exact absurd (derive_shape hd).1.symm (hft r hr)

theorem iterSpec_denied (R : List Join.JRule) (hok : Join.DeniedFixed R) (P : List Fact) (n : Nat) :
    ∀ f ∈ iterSpec R n P, deniedFT R f.1 = true → f ∈ P := by
  rintro ⟨ft, v⟩ hf hd
  simp only [deniedFT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨r, hr, l, hl, hn, rfl⟩ := hd
  exact iterSpec_underived R P (fun r' hr' => hok r hr l hl hn r' hr') n v hf

/-- Over the iterates, a round that reads each denied fact type from P derives what a round does. -/
theorem iter_stepAt (R : List Join.JRule) (hok : Join.DeniedFixed R) (P : List Fact) : ∀ n,
    Sub (iter (stepAt R P) n P) (iterSpec R n P) ∧ Sub (iterSpec R n P) (iter (stepAt R P) n P)
  | 0 => ⟨Sub.refl P, Sub.refl P⟩
  | n + 1 => by
    obtain ⟨hA, hB⟩ := iter_stepAt R hok P n
    have hden := iterSpec_denied R hok P n
    have hPB := sub_iterSpec R P n
    have hFB : Sub (freeze R P (iter (stepAt R P) n P)) (iterSpec R n P) := by
      intro f hf
      rcases mem_freeze.mp hf with ⟨hf, _⟩ | ⟨hf, _⟩
      · exact hA f hf
      · exact hPB f hf
    have hBF : Sub (iterSpec R n P) (freeze R P (iter (stepAt R P) n P)) := by
      intro f hf
      cases hd : deniedFT R f.1 with
      | false => exact mem_freeze.mpr (Or.inl ⟨hB f hf, hd⟩)
      | true => exact mem_freeze.mpr (Or.inr ⟨hden f hf hd, hd⟩)
    show Sub (stepAt R P (iter (stepAt R P) n P)) (iterSpec R (n + 1) P) ∧
      Sub (iterSpec R (n + 1) P) (stepAt R P (iter (stepAt R P) n P))
    rw [iterSpec_iter, show iter (stepSpec R) (n + 1) P = stepSpec R (iter (stepSpec R) n P) from rfl,
      ← iterSpec_iter]
    constructor
    · intro x hx
      simp only [stepAt, List.mem_append, List.mem_flatMap] at hx
      rcases hx with hx | ⟨r, hr, hd⟩
      · exact mem_stepSpec.mpr (Or.inl (hA x hx))
      · refine mem_stepSpec.mpr (Or.inr ⟨r, hr, Join.derive_mono_denied hFB ?_ x hd⟩)
        intro l hl hn v hv
        exact mem_freeze.mpr (Or.inr ⟨hden _ hv (deniedFT_of hr hl hn), deniedFT_of hr hl hn⟩)
    · intro x hx
      rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hd⟩
      · exact List.mem_append_left _ (hB x hx)
      · simp only [stepAt, List.mem_append, List.mem_flatMap]
        refine Or.inr ⟨r, hr, Join.derive_mono_denied hBF ?_ x hd⟩
        intro l hl hn v hv
        exact hPB _ (freeze_denied r hr l hl hn v hv)

/-- Every number of rounds keeps the population it started from and stays below every set above it that a round
leaves as it is and that holds, of each fact type a rule denies, only the facts the population holds. -/
theorem iterSpec_least (R : List Join.JRule) (P : List Fact) (n : Nat) :
    Sub P (iterSpec R n P) ∧ ∀ Q, Sub P Q → Join.DeniedIn R P Q → Sub (stepSpec R Q) Q → Sub (iterSpec R n P) Q := by
  refine ⟨sub_iterSpec R P n, fun Q hPQ hD hQ => ?_⟩
  induction n with
  | zero => exact hPQ
  | succ n ih =>
    rw [iterSpec_iter, show iter (stepSpec R) (n + 1) P = stepSpec R (iter (stepSpec R) n P) from rfl,
      ← iterSpec_iter]
    intro x hx
    rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hd⟩
    · exact ih x hx
    · refine hQ x (mem_stepSpec.mpr (Or.inr ⟨r, hr, Join.derive_mono_denied ih ?_ x hd⟩))
      intro l hl hn v hv
      exact sub_iterSpec R P n _ (hD r hr l hl hn v hv)

/-- From the bound on, every number of rounds gives a population a round leaves as it is (Lemma 1). -/
theorem iterSpec_fixed (R : List Join.JRule) (hok : Join.DeniedFixed R) (P : List Fact) (n : Nat)
    (hn : rounds R P ≤ n) : Sub (stepSpec R (iterSpec R n P)) (iterSpec R n P) := by
  have hfix := fixed_from (stepAtOp R P) P _ (fixed_at_length (stepAtOp R P) P (sub_cand R P)) n hn
  obtain ⟨hA, hB⟩ := iter_stepAt R hok P n
  intro x hx
  have h1 : x ∈ iterSpec R (n + 1) P := by
    rw [iterSpec_iter, show iter (stepSpec R) (n + 1) P = stepSpec R (iter (stepSpec R) n P) from rfl,
      ← iterSpec_iter]; exact hx
  have h2 : x ∈ stepAt R P (iter (stepAt R P) n P) := by
    obtain ⟨_, hB1⟩ := iter_stepAt R hok P (n + 1)
    exact hB1 x h1
  exact hA x (hfix x h2)

/-- What a round of the rules derives among P's candidates, each denied fact type read from P: the stratum's rules read
as one rule. -/
def roundIn (R : List Join.JRule) (P s : List Fact) : List Fact :=
  (R.flatMap (Join.derive (freeze R P s))).filter fun x => decide (x ∈ cand R P)

theorem roundIn_monotone (R : List Join.JRule) (P : List Fact) :
    ∀ s t, Sub s t → Sub (roundIn R P s) (roundIn R P t) := by
  intro s t h x hx
  simp only [roundIn, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hx ⊢
  obtain ⟨⟨r, hr, hd⟩, hc⟩ := hx
  refine ⟨⟨r, hr, Join.derive_mono_denied ?_ ?_ x hd⟩, hc⟩
  · intro f hf
    rcases mem_freeze.mp hf with ⟨h1, h2⟩ | h1
    · exact mem_freeze.mpr (Or.inl ⟨h _ h1, h2⟩)
    · exact mem_freeze.mpr (Or.inr h1)
  · intro l hl hn v hv
    exact mem_freeze.mpr (Or.inr ⟨freeze_denied r hr l hl hn v hv, deniedFT_of hr hl hn⟩)

theorem roundIn_bounded (R : List Join.JRule) (P : List Fact) : ∀ s, Sub (roundIn R P s) (cand R P) := by
  intro s x hx
  simp only [roundIn, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

/-- The stratum's rules as Finiteness's operator of one rule over P's candidates. -/
def ruleOp (R : List Join.JRule) (P : List Fact) : Operator (cand R P) :=
  ofRule (cand R P) (roundIn R P) (roundIn_monotone R P) (roundIn_bounded R P)

/-- Among P's candidates the rule's operator is the round. -/
theorem ruleOp_stepAt (R : List Join.JRule) (P s : List Fact) (h : Sub s (cand R P)) :
    (ruleOp R P).F s = stepAt R P s := by
  show s ++ roundIn R P s = s ++ R.flatMap (Join.derive (freeze R P s))
  congr 1
  unfold roundIn
  exact List.filter_eq_self.mpr fun x hx =>
    decide_eq_true (stepAt_bounded R P s h x (List.mem_append_right _ hx))

/-- From P on, the rule's operator takes the round's steps. -/
theorem iter_ruleOp (R : List Join.JRule) (P : List Fact) : ∀ n, iter (ruleOp R P).F n P = iter (stepAt R P) n P
  | 0 => rfl
  | n + 1 => by
    show (ruleOp R P).F (iter (ruleOp R P).F n P) = stepAt R P (iter (stepAt R P) n P)
    rw [iter_ruleOp R P n]
    exact ruleOp_stepAt R P _ (iter_sub_U (stepAtOp R P) (sub_cand R P) n)

/-- The rule's least model above P is the round's. -/
theorem lfp_ruleOp (R : List Join.JRule) (P : List Fact) : lfp (ruleOp R P) P = lfp (stepAtOp R P) P :=
  iter_ruleOp R P _

/-- Two populations that hold the same facts violate the rules, read as subset constraints, alike. -/
theorem roundIn_same {R : List Join.JRule} {P A B : List Fact} (h : ∀ x, x ∈ A ↔ x ∈ B)
    (hA : subsetViolations (roundIn R P) A = []) : subsetViolations (roundIn R P) B = [] := by
  have hf := (fixed_iff_no_violations (cand R P) (roundIn R P) (roundIn_monotone R P) (roundIn_bounded R P) A).mpr hA
  apply (fixed_iff_no_violations (cand R P) (roundIn R P) (roundIn_monotone R P) (roundIn_bounded R P) B).mp
  intro x hx
  change x ∈ B ++ roundIn R P B at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hx
  · exact (h x).mp (hf x (List.mem_append_right _ (roundIn_monotone R P B A (fun y hy => (h y).mpr hy) x hx)))

end Core
