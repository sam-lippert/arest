import LambdaHost.Core.Compare
/-
THE GREATEST AND THE LEAST OF A GROUP. Halpin's aggregate functions take the greatest or the least of a bag of values
as they take its number or its sum. The order is a comparison's (Join.compareVal): numerals by value, any other value
as text, so an ISO date or timestamp orders as its text does. Over values of both kinds that order can run in a circle
("9" is less than "10", "10" than "1a", and "1a" than "9"), so here a numeral comes before any other value, and two
numerals of one value, as "2.5" and "2.50", in the order of their text (rank). So the order is total (rank_key), a
group has one greatest value and one least, and which it is does not depend on the order the group is read in
(extreme_perm): over values all numerals or all none it is the value none of the group's exceeds (extreme_iff,
rank_compareVal).

The fold is Backus's insert (11.2.4) of the form that answers the one of two values the order says (pickF).
-/

namespace Core.Compare
open Join

/-- The order the greatest and the least of a group are taken in: as a comparison's between two numerals or two values
that are none, a numeral before any other value, and values a comparison finds equal in the order of their text. -/
def rank (x y : String) : Ordering :=
  match (numParts x).isSome, (numParts y).isSome with
  | true, false => .lt
  | false, true => .gt
  | _, _ => match compareVal x y with
    | .eq => compare x y
    | o => o

/-- Between two numerals, or two values that are none, a value above another in a comparison is above it in rank. -/
theorem rank_compareVal {x y : String} (h : (numParts x).isSome = (numParts y).isSome) {o : Ordering} (ho : o ≠ .eq)
    (hc : compareVal x y = o) : rank x y = o := by
  unfold rank
  rw [← h]
  cases (numParts x).isSome <;> cases o <;> simp_all

/-- What a value ranks by: whether it is a numeral, its value at eighteen places, and its text. -/
def rankKey (x : String) : Nat × Int × String :=
  match decimal? x with
  | some (m, a) => (0, m * 10 ^ (18 - a), x)
  | none => (1, 0, x)

/-- Two keys compared: whether numerals, then by value, then by text. -/
def keyCmp : Nat × Int × String → Nat × Int × String → Ordering :=
  compareLex (compareOn (·.1)) (compareLex (compareOn (·.2.1)) (compareOn (·.2.2)))

theorem icompare_mul_right (a b c : Int) (h : 0 < c) : compare (a * c) (b * c) = compare a b := by
  rcases Int.lt_trichotomy a b with k | k | k
  · rw [Int.compare_eq_lt.mpr k, Int.compare_eq_lt.mpr (Int.mul_lt_mul_of_pos_right k h)]
  · subst k; rw [Int.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]
  · rw [Int.compare_eq_gt.mpr k, Int.compare_eq_gt.mpr (Int.mul_lt_mul_of_pos_right k h)]

theorem compare_scale (m n : Int) (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 18) :
    compare (m * 10 ^ b) (n * 10 ^ a) = compare (m * 10 ^ (18 - a)) (n * 10 ^ (18 - b)) := by
  have p : ∀ k : Nat, (0 : Int) < 10 ^ k := fun k => Int.pow_pos (by decide)
  have e : ∀ (k : Int) (i j : Nat), i ≤ 18 → k * 10 ^ j * 10 ^ 18 = k * 10 ^ (18 - i) * 10 ^ (i + j) := by
    intro k i j hi
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.pow_add, ← Int.pow_add]
    congr 2
    omega
  rw [← icompare_mul_right (m * 10 ^ b) (n * 10 ^ a) (10 ^ 18) (p 18), e m a b ha, e n b a hb, Nat.add_comm b a,
    icompare_mul_right _ _ _ (p _)]

theorem decimal_some {x : String} {m : Int} {a : Nat} (h : decimal? x = some (m, a)) :
    (numParts x).isSome = true ∧ a ≤ 18 := by
  unfold decimal? at h
  obtain ⟨⟨n, i, f⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact ⟨by rw [hp]; rfl, numParts_len hp⟩

theorem decimal_none {x : String} (h : decimal? x = none) : (numParts x).isSome = false := by
  unfold decimal? at h
  rw [Option.map_eq_none_iff.mp h]
  rfl

/-- The order of two values is their keys'. -/
theorem rank_key (x y : String) : rank x y = keyCmp (rankKey x) (rankKey y) := by
  unfold rank keyCmp rankKey compareLex compareOn
  cases hx : decimal? x with
  | none =>
    rw [decimal_none hx]
    cases hy : decimal? y with
    | none =>
      rw [decimal_none hy]
      simp only [compareVal, hx]
      have : compare (0 : Int) 0 = .eq := by decide
      have h1 : compare (1 : Nat) 1 = .eq := by decide
      simp only [this, h1, Ordering.then]
      cases compare x y <;> rfl
    | some q =>
      obtain ⟨n, b⟩ := q
      rw [(decimal_some hy).1]
      rfl
  | some p =>
    obtain ⟨m, a⟩ := p
    obtain ⟨hx1, ha⟩ := decimal_some hx
    rw [hx1]
    cases hy : decimal? y with
    | none =>
      rw [decimal_none hy]
      rfl
    | some q =>
      obtain ⟨n, b⟩ := q
      obtain ⟨hy1, hb⟩ := decimal_some hy
      rw [hy1]
      simp only [compareVal, hx, hy]
      rw [compare_scale m n a b ha hb]
      have h0 : compare (0 : Nat) 0 = .eq := by decide
      simp only [h0, Ordering.then]
      cases compare (m * 10 ^ (18 - a)) (n * 10 ^ (18 - b)) <;> rfl

instance : Std.TransCmp keyCmp := by unfold keyCmp; infer_instance

theorem rank_swap (x y : String) : rank y x = (rank x y).swap := by
  rw [rank_key, rank_key]
  exact Std.OrientedCmp.eq_swap

/-- Two values alike in rank are one value. -/
theorem rank_eq {x y : String} (h : rank x y = .eq) : x = y := by
  unfold rank at h
  split at h
  · cases h
  · cases h
  · split at h
    · exact Std.compare_eq_iff_eq.mp h
    · rename_i hn
      exact absurd h hn

theorem rank_self (x : String) : rank x x = .eq := by
  have := rank_swap x x
  cases h : rank x x <;> rw [h] at this <;> simp_all [Ordering.swap]

theorem rank_trans {x y z : String} {o : Ordering} (h1 : rank x y ≠ o) (h2 : rank y z ≠ o) (ho : o ≠ .eq) :
    rank x z ≠ o := by
  rw [rank_key] at *
  cases o with
  | eq => exact absurd rfl ho
  | gt =>
    have a : (keyCmp (rankKey x) (rankKey y)).isLE := by revert h1; cases keyCmp (rankKey x) (rankKey y) <;> simp
    have b : (keyCmp (rankKey y) (rankKey z)).isLE := by revert h2; cases keyCmp (rankKey y) (rankKey z) <;> simp
    have := Std.TransCmp.isLE_trans a b
    intro h
    rw [h] at this
    cases this
  | lt =>
    have a : (keyCmp (rankKey x) (rankKey y)).isGE := by revert h1; cases keyCmp (rankKey x) (rankKey y) <;> simp
    have b : (keyCmp (rankKey y) (rankKey z)).isGE := by revert h2; cases keyCmp (rankKey y) (rankKey z) <;> simp
    have := Std.TransCmp.isGE_trans a b
    intro h
    rw [h] at this
    cases this

/-- The one of two values that stands to the other as o says, else the second. -/
def pick (o : Ordering) (x y : String) : String := if rank x y = o then x else y

/-- A group's greatest value, where o is "above", or its least, where it is "below". -/
def extreme (o : Ordering) : List String → Option String
  | [] => none
  | [x] => some x
  | x :: y :: l => (extreme o (y :: l)).map (pick o x)

theorem extreme_some (o : Ordering) : ∀ (x : String) (l : List String), ∃ m, extreme o (x :: l) = some m
  | x, [] => ⟨x, rfl⟩
  | x, y :: l => by
    obtain ⟨m, hm⟩ := extreme_some o y l
    exact ⟨pick o x m, by simp [extreme, hm]⟩

theorem extreme_sound {o : Ordering} (ho : o ≠ .eq) : ∀ {xs : List String} {m : String}, extreme o xs = some m →
    m ∈ xs ∧ ∀ y ∈ xs, rank y m ≠ o
  | [], _, h => by cases h
  | [x], m, h => by
    cases h
    refine ⟨by simp, fun y hy => ?_⟩
    rw [List.mem_singleton.mp hy, rank_self]
    exact fun h => ho h.symm
  | x :: y :: l, m, h => by
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp (show (extreme o (y :: l)).map (pick o x) = some m from h)
    obtain ⟨hm, hle⟩ := extreme_sound ho hn
    unfold pick
    split
    · rename_i hx
      refine ⟨by simp, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [rank_self]; exact fun h => ho h.symm
      · refine rank_trans (hle z hz) ?_ ho
        rw [rank_swap, hx]
        cases o <;> simp_all [Ordering.swap]
    · rename_i hx
      refine ⟨List.mem_cons_of_mem _ hm, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hle z hz

/-- A group's greatest value is the one of its values that none of them is above, and its least the one that none is
below: there is just one. -/
theorem extreme_iff {o : Ordering} (ho : o ≠ .eq) {xs : List String} {m : String} :
    extreme o xs = some m ↔ m ∈ xs ∧ ∀ y ∈ xs, rank y m ≠ o := by
  refine ⟨extreme_sound ho, fun ⟨hm, hle⟩ => ?_⟩
  cases xs with
  | nil => cases hm
  | cons x l =>
    obtain ⟨n, hn⟩ := extreme_some o x l
    obtain ⟨hn', hle'⟩ := extreme_sound ho hn
    rw [hn]
    have h1 := hle n hn'
    have h2 := hle' m hm
    rw [rank_swap] at h1
    have : rank m n = .eq := by
      revert h1 h2
      cases o <;> cases rank m n <;> simp_all [Ordering.swap]
    rw [rank_eq this]

/-- A group's greatest and least do not depend on the order the group is read in. -/
theorem extreme_perm {o : Ordering} (ho : o ≠ .eq) {xs ys : List String} (h : xs.Perm ys) :
    extreme o xs = extreme o ys := by
  cases hx : extreme o xs with
  | some m =>
    obtain ⟨hm, hle⟩ := (extreme_iff ho).mp hx
    exact ((extreme_iff ho).mpr ⟨h.mem_iff.mp hm, fun y hy => hle y (h.mem_iff.mpr hy)⟩).symm
  | none =>
    cases xs with
    | nil => rw [List.nil_perm.mp h]; rfl
    | cons x l => obtain ⟨m, hm⟩ := extreme_some o x l; rw [hm] at hx; cases hx

/-! ### The fold as a form -/

/-- The order of two values on [[x, y], [parsed x, parsed y]], where both are numerals or neither is. -/
def alikeOrdF : Form := .cond (andF (fld 1 1) (fld 1 2)) numOrdF (.comp textOrdF (.sel 1))

/-- alikeOrdF, the text deciding between values a comparison finds equal. -/
def tieF : Form :=
  .comp (.cond (eqF (.sel 1) (.const (ordObj .eq))) (.comp textOrdF (.comp (.sel 1) (.sel 2))) (.sel 1))
    (.pair alikeOrdF (.prim "id"))

/-- The order of two values, as rank says it. -/
def rankF : Form :=
  .comp (.cond (fld 1 1) (.cond (fld 1 2) tieF (.const (ordObj .lt))) (.cond (fld 1 2) (.const (ordObj .gt)) tieF))
    (.pair (.prim "id") (.alpha parseF))

/-- The one of two values that stands to the other as o says, else the second. -/
def pickF (o : Ordering) : Form := .cond (eqF rankF (.const (ordObj o))) (.sel 1) (.sel 2)

/-- A group's greatest value: Backus's insert of the greater of two. -/
def maxF : Form := .insert (pickF .gt)

/-- A group's least value: Backus's insert of the lesser of two. -/
def minF : Form := .insert (pickF .lt)

theorem evF_rankF (x y : String) : evF rankF (.q [.a x, .a y]) = some (ordObj (rank x y)) := by
  obtain ⟨n1, I1, F1, a1, hpx, -⟩ := parsed_eq x
  obtain ⟨n2, I2, F2, a2, hpy, -⟩ := parsed_eq y
  have hX : evF (.pair (.prim "id") (.alpha parseF)) (.q [.a x, .a y]) =
      some (.q [.q [.a x, .a y], .q [parsed x, parsed y]]) := by
    simp [evF_pair, evF_prim, prim_id, evF_alpha, List.mapM_cons, evF_parseF]
  have hA : evF alikeOrdF (.q [.q [.a x, .a y], .q [parsed x, parsed y]]) = some (ordObj (compareVal x y)) := by
    have := evF_ordF x y
    rw [ordF, evF_comp, hX, Option.bind_some] at this
    exact this
  have hT : evF tieF (.q [.q [.a x, .a y], .q [parsed x, parsed y]]) =
      some (ordObj (match compareVal x y with | .eq => compare x y | o => o)) := by
    rw [tieF, evF_comp, evF_pair, hA, Option.bind_some, evF_prim, prim_id, Option.bind_some, Option.bind_some,
      evF_cond_tv (evF_eqF (u := ordObj (compareVal x y)) (v := ordObj .eq) rfl rfl)]
    cases compareVal x y
    · simp [ordObj, Obj.beq, evF_sel]
    · simp only [ordObj, Obj.beq, beq_self_eq_true, ite_true]
      rw [evF_comp]
      show (some (Obj.q [.a x, .a y])).bind (evF textOrdF) = _
      rw [Option.bind_some, evF_textOrdF]
      cases compare x y <;> rfl
    · simp [ordObj, Obj.beq, evF_sel]
  rw [rankF, evF_comp, hX, Option.bind_some]
  have h1 : evF (fld 1 1) (.q [.q [.a x, .a y], .q [parsed x, parsed y]]) = some (tv (numParts x).isSome) := by
    rw [hpx]; rfl
  have h2 : evF (fld 1 2) (.q [.q [.a x, .a y], .q [parsed x, parsed y]]) = some (tv (numParts y).isSome) := by
    rw [hpy]; rfl
  rw [evF_cond_tv h1]
  unfold rank
  cases (numParts x).isSome <;> cases hy : (numParts y).isSome <;> rw [hy] at h2 <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, evF_cond_tv h2, hT, evF_const]

theorem evF_pickF {o : Ordering} (x y : String) : evF (pickF o) (.q [.a x, .a y]) = some (.a (pick o x y)) := by
  rw [pickF, evF_cond_tv (evF_eqF (evF_rankF x y) rfl)]
  have hb : Obj.beq (ordObj (rank x y)) (ordObj o) = decide (rank x y = o) := by
    cases o <;> cases rank x y <;> simp [ordObj, Obj.beq]
  rw [hb]
  unfold pick
  split
  · rename_i h; rw [ite_eq_left (by simpa using h)]; rfl
  · rename_i h; rw [ite_eq_right (by simpa using h)]; rfl

/-- The fold answers the greatest of the values, or the least, and nothing for none. -/
theorem evF_extreme (o : Ordering) : ∀ xs : List String,
    evF (.insert (pickF o)) (.q (xs.map .a)) = (extreme o xs).map .a
  | [] => rfl
  | [x] => rfl
  | x :: y :: l => by
    have ih := evF_extreme o (y :: l)
    show insO (evF (pickF o)) (.a x :: .a y :: l.map .a) = _
    have ih' : insO (evF (pickF o)) (.a y :: l.map .a) = (extreme o (y :: l)).map .a := ih
    simp only [insO, ih', extreme]
    cases extreme o (y :: l) with
    | none => rfl
    | some m => simp [evF_pickF]

theorem evF_maxF (xs : List String) : evF maxF (.q (xs.map .a)) = (extreme .gt xs).map .a := evF_extreme .gt xs

theorem evF_minF (xs : List String) : evF minF (.q (xs.map .a)) = (extreme .lt xs).map .a := evF_extreme .lt xs

end Core.Compare
