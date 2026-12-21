import LambdaHost.Core.Local

/-! A leg can only observe facts agreeing with the constants in its
arguments. This applies to every occurrence of a relation separately,
including occurrences under denial and with repeated variables. -/
namespace Core.JoinSlice
open Finiteness Join

/-- Positions refer to the primary reading after role resolution. -/
def Matches (l : Leg) (xs : List String) : Prop :=
  ∀ (i : Nat) (n : String), l.args[i]? = some (.val n) → xs[i]? = some n

theorem matches_of_match {l : Leg} {xs : List String} {e e' : Env}
    (h : matchArgs e l.args xs = some e') : Matches l xs := by
  intro i n hi
  rw [← map_ev_total (matchArgs_sound h).2, List.getElem?_map, hi]
  rfl

private theorem step_sub {P Q : List Fact} {E D : List Env} {l : Leg}
    (h : ∀ xs, Matches l xs → ((l.ft, xs) ∈ P ↔ (l.ft, xs) ∈ Q))
    (prev : Sub E D) : Sub (step P E l) (step Q D l) := by
  intro e he
  cases hn : l.neg with
  | false =>
    obtain ⟨e₀, he₀, xs, hx, hm⟩ := (mem_step_pos hn).mp he
    have hq := (h xs (matches_of_match hm)).mp (mem_ofType.mp hx)
    exact (mem_step_pos hn).mpr ⟨e₀, prev _ he₀, xs, mem_ofType.mpr hq, hm⟩
  | true =>
    simp only [step, hn, ↓reduceIte, List.mem_filter, List.all_eq_true] at he ⊢
    refine ⟨prev _ he.1, ?_⟩
    intro xs hx
    cases hm : matchArgs e l.args xs with
    | none => rfl
    | some other =>
      have hp := (h xs (matches_of_match hm)).mpr (mem_ofType.mp hx)
      exact (hm ▸ he.2 xs (mem_ofType.mpr hp))

private theorem fold_sub {P Q : List Fact} : ∀ (legs : List Leg) (E D : List Env),
    (∀ l ∈ legs, ∀ xs, Matches l xs → ((l.ft, xs) ∈ P ↔ (l.ft, xs) ∈ Q)) →
    Sub E D → Sub (legs.foldl (step P) E) (legs.foldl (step Q) D)
  | [], _, _, _, prev => prev
  | l :: ls, _, _, h, prev =>
    fold_sub ls _ _ (fun m hm => h m (List.mem_cons_of_mem l hm))
      (step_sub (h l (List.mem_cons_self ..)) prev)

/-- Projection, comparisons and any mixture of positive and negative
legs preserve agreement as sets. This says nothing about the order of
rows or their multiplicities in a subsequent fold. -/
theorem derive_same (q : JRule) {P Q : List Fact}
    (h : ∀ l ∈ q.legs, ∀ xs, Matches l xs → ((l.ft, xs) ∈ P ↔ (l.ft, xs) ∈ Q)) :
    Same (derive P q) (derive Q q) := by
  have forward := fold_sub q.legs [[]] [[]] h (Sub.refl _)
  have backward := fold_sub (P := Q) (Q := P) q.legs [[]] [[]]
    (fun l hl xs hx => (h l hl xs hx).symm) (Sub.refl _)
  intro f
  simp only [derive, envsOf, List.mem_filterMap]
  exact ⟨fun ⟨e, he, hf⟩ => ⟨e, forward e he, hf⟩,
         fun ⟨e, he, hf⟩ => ⟨e, backward e he, hf⟩⟩

/-- Membership tests see the same overlay of literal relations on both sides. -/
theorem test_same (L : List Fact) (q : JRule) {P Q : List Fact}
    (h : ∀ l ∈ q.legs, ∀ xs, Matches l xs → ((l.ft, xs) ∈ P ↔ (l.ft, xs) ∈ Q)) :
    Same (derive (withLits L P) q) (derive (withLits L Q) q) := by
  apply derive_same
  intro l hl xs hx
  simp only [mem_withLits, h l hl xs hx]

/-- Participation is the union of all declared role populations. -/
def Plays (P : List Fact) (ps : List (String × Nat)) (x : String) : Prop :=
  ∃ p ∈ ps, ∃ row, (p.1, row) ∈ P ∧ row[p.2]? = some x

/-- A witness can be any row with this player in the mandatory role. -/
def Witness (P : List Fact) (k : String) (j : Nat) (x : String) : Prop :=
  ∃ row, (k, row) ∈ P ∧ row[j]? = some x

theorem violation (P : List Fact) (ps : List (String × Nat)) (k : String) (j : Nat) (x : String) :
    x ∈ mcSpec P ps k j ↔ Plays P ps x ∧ ¬ Witness P k j x := by
  simp only [mcSpec, List.mem_filter, List.mem_flatMap, List.mem_filterMap, mem_ofType,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, Plays, Witness]

/-- A new violation occurs precisely when a player now lacks a witness
and either just began participating or lost the last witness. This also
covers a replacement of one participating role by another in one edit. -/
theorem mandatory (P Q : List Fact) (ps : List (String × Nat)) (k : String) (j : Nat) (x : String) :
    (x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      Plays Q ps x ∧ ¬ Witness Q k j x ∧ (¬ Plays P ps x ∨ Witness P k j x) := by
  rw [violation, violation]
  constructor
  · rintro ⟨⟨now, missing⟩, old⟩
    refine ⟨now, missing, ?_⟩
    by_cases h : Plays P ps x
    · exact .inr (Classical.byContradiction fun hw => old ⟨h, hw⟩)
    · exact .inl h
  · rintro ⟨now, missing, prior⟩
    exact ⟨⟨now, missing⟩, fun old => prior.elim (· old.1) old.2⟩

/-- Thus at least one signed input position names the offending player,
even if the player occurs in multiple roles or has multiple witnesses. -/
theorem changed {P Q : List Fact} {ps : List (String × Nat)} {k : String} {j : Nat} {x : String}
    (h : x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) :
    (∃ p ∈ ps, ∃ r, (p.1, r) ∈ Q ∧ (p.1, r) ∉ P ∧ r[p.2]? = some x) ∨
    (∃ r, (k, r) ∈ P ∧ (k, r) ∉ Q ∧ r[j]? = some x) := by
  obtain ⟨⟨p, hp, row, hr, value⟩, missing, prior⟩ := (mandatory P Q ps k j x).mp h
  rcases prior with absent | ⟨r, hold, hx⟩
  · exact .inl ⟨p, hp, row, hr, fun old => absent ⟨p, hp, row, old, value⟩, value⟩
  · exact .inr ⟨r, hold, fun now => missing ⟨r, now, hx⟩, hx⟩

structure Correct : Prop where
  joins : ∀ (q : JRule) (P Q : List Fact),
    (∀ l ∈ q.legs, ∀ xs, Matches l xs → ((l.ft, xs) ∈ P ↔ (l.ft, xs) ∈ Q)) →
    Same (derive P q) (derive Q q)
  tests : ∀ L (q : JRule) (P Q : List Fact),
    (∀ l ∈ q.legs, ∀ xs, Matches l xs → ((l.ft, xs) ∈ P ↔ (l.ft, xs) ∈ Q)) →
    Same (derive (withLits L P) q) (derive (withLits L Q) q)
  mandatory : ∀ P Q ps k j x,
    (x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      Plays Q ps x ∧ ¬ Witness Q k j x ∧ (¬ Plays P ps x ∨ Witness P k j x)

theorem correct : Correct where
  joins := fun q _ _ => derive_same q
  tests := fun L q _ _ => test_same L q
  mandatory := mandatory

end Core.JoinSlice
