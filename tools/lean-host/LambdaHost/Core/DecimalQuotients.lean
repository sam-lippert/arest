import LambdaHost.Core.DecimalProducts
/- DIVISION, BY LONG DIVISION. One digit is taken more than are kept, and it rounds them. -/
namespace Core.Decimals
open Mu Algebra

structure DivDefs (defs : Defs) : Prop extends DecDefs defs where
  fdigits : defs["dec:fdigits"]? = some L.«dec:fdigits»
  div_start : defs["dec:div_start"]? = some L.«dec:div_start»
  div_loop : defs["dec:div_loop"]? = some L.«dec:div_loop»
  div_quot : defs["dec:quot"]? = some L.«dec:quot»
  div_digits : defs["dec:div_digits"]? = some L.«dec:div_digits»
  div_round : defs["dec:div_round"]? = some L.«dec:div_round»
  div_sign : defs["dec:div_sign"]? = some L.«dec:div_sign»
  quot : defs["dec:div"]? = some L.«dec:div»

/-- The fraction digits that a quotient of whole part q keeps: fourteen digits in all, and fourteen where it is under 1. -/
def fraction (q : Nat) : Nat := if q = 0 then 14 else 14 - digits (q : Int)

/-- The fraction a / b in units of 10^-f, to the nearest, a half up. -/
def nearest (a b f : Nat) : Nat := (2 * (a * 10 ^ f) + b) / (2 * b)

/-- It is the nearest: a / b lies within half a unit of it. -/
theorem nearest_bounds (a b f : Nat) (hb : 0 < b) :
    2 * b * nearest a b f ≤ 2 * (a * 10 ^ f) + b ∧ 2 * (a * 10 ^ f) + b < 2 * b * (nearest a b f + 1) := by
  have h := Nat.div_add_mod (2 * (a * 10 ^ f) + b) (2 * b)
  have := Nat.mod_lt (2 * (a * 10 ^ f) + b) (show 0 < 2 * b by omega)
  rw [Nat.mul_add, nearest]
  omega

/-- The quotient of two decimals: of what an operation takes of each, in the finer of their scales. -/
def quotient (a b : Int × Nat) : Int × Nat :=
  let s := max (kept a).2 (kept b).2
  let m := (kept a).1 * 10 ^ (s - (kept a).2)
  let n := (kept b).1 * 10 ^ (s - (kept b).2)
  let f := fraction (m.natAbs / n.natAbs)
  let v := nearest m.natAbs n.natAbs f
  trim (if !(decide (m < 0) == decide (n < 0)) then -(v : Int) else v) f

/-- One digit more than are kept says which way they round. -/
theorem nearest_digit (x b : Nat) (hb : 0 < b) :
    x * 10 / b / 10 + (if 5 ≤ x * 10 / b % 10 then 1 else 0) = (2 * x + b) / (2 * b) := by
  have e := Nat.div_add_mod x b
  have hv := Nat.mod_lt x hb
  generalize x / b = u at *
  generalize x % b = v at *
  subst e
  have h1 : (b * u + v) * 10 / b = 10 * u + v * 10 / b := by
    rw [Nat.add_mul, show b * u * 10 = b * (10 * u) by ac_rfl, Nat.mul_add_div hb]
  have h2 : (2 * (b * u + v) + b) / (2 * b) = u + (2 * v + b) / (2 * b) := by
    rw [show 2 * (b * u + v) + b = 2 * b * u + (2 * v + b) by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc], Nat.mul_add_div (by omega)]
  have h3 : v * 10 / b < 10 := by rw [Nat.div_lt_iff_lt_mul hb]; omega
  have h4 : 5 ≤ v * 10 / b ↔ b ≤ 2 * v := by rw [Nat.le_div_iff_mul_le hb]; omega
  rw [h1, h2]
  generalize v * 10 / b = w at *
  rw [show (10 * u + w) / 10 = u by omega, show (10 * u + w) % 10 = w by omega]
  by_cases c : b ≤ 2 * v
  · have : 5 ≤ w := h4.mpr c
    have k : (2 * v + b) / (2 * b) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [ite_eq_left this, k]
  · have : ¬ 5 ≤ w := fun z => c (h4.mp z)
    rw [ite_eq_right this, Nat.div_eq_of_lt (by omega)]

theorem nearest_of (a b f : Nat) (hb : 0 < b) :
    a * 10 ^ (f + 1) / b / 10 + (if 5 ≤ a * 10 ^ (f + 1) / b % 10 then 1 else 0) = nearest a b f := by
  rw [Nat.pow_succ, ← Nat.mul_assoc]; exact nearest_digit _ b hb

/-- One step of the long division. -/
theorem step_div (a b : Nat) (hb : 0 < b) : a / b * 10 + a % b * 10 / b = a * 10 / b ∧ a % b * 10 - a % b * 10 / b * b = a * 10 % b := by
  have e := Nat.div_add_mod a b
  generalize a / b = u at *
  generalize a % b = v at *
  subst e
  have h1 : (b * u + v) * 10 = b * (u * 10) + v * 10 := by rw [Nat.add_mul, Nat.mul_assoc]
  refine ⟨by rw [h1, Nat.mul_add_div hb], ?_⟩
  rw [h1, Nat.mul_add_mod]
  have := Nat.div_add_mod (v * 10) b
  rw [Nat.mul_comm b] at this
  omega

/-- The whole part of a / b times ten to the n. -/
def whole (a b : Nat) (n : Int) : Nat := if 0 ≤ n then a * 10 ^ n.toNat / b else a / b / 10 ^ (-n).toNat

/-- Two mantissas in the finer of their scales have the quotient that the mantissas have with the point moved. -/
theorem whole_same (a b s t j : Nat) :
    whole a b ((t : Int) - s + j) = a * 10 ^ (max s t - s) * 10 ^ j / (b * 10 ^ (max s t - t)) := by
  have p : ∀ k : Nat, 0 < 10 ^ k := fun k => Nat.pow_pos (by omega)
  unfold whole
  split
  · rename_i h
    rcases Nat.le_total s t with c | c
    · rw [show max s t = t by omega, show t - t = 0 by omega, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc, ← Nat.pow_add,
        show ((t : Int) - s + j).toNat = t - s + j by omega]
    · rw [show max s t = s by omega, show s - s = 0 by omega, Nat.pow_zero, Nat.mul_one]
      have e : 10 ^ j = 10 ^ ((t : Int) - s + j).toNat * 10 ^ (s - t) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (p _)]
  · rename_i h
    rw [show max s t = s by omega, show s - s = 0 by omega, Nat.pow_zero, Nat.mul_one]
    have e : 10 ^ (s - t) = 10 ^ (-((t : Int) - s + j)).toNat * 10 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (p _), Nat.div_div_eq_div_mul]

/-- The digits taken are fewer than nineteen. -/
theorem quotient_small (a b : Nat) (hb : 0 < b) (h : a / b < 10 ^ 17) : a * 10 ^ (fraction (a / b) + 1) / b < 10 ^ 18 := by
  rw [Nat.div_lt_iff_lt_mul hb]
  by_cases h0 : a / b = 0
  · have hab : a < b := by rcases Nat.div_eq_zero_iff.mp h0 with c | c <;> omega
    rw [fraction, ite_eq_left h0, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab (by decide)) (Nat.mul_le_mul_right _ (by decide))
  · have k17 : digits ((a / b : Nat) : Int) ≤ 17 := (digits_le _ (by omega)).mpr (by rw [Int.natAbs_natCast]; exact h)
    have hk := (digits_le ((a / b : Nat) : Int) (digits_pos _)).mp (Nat.le_refl _)
    rw [Int.natAbs_natCast, Nat.div_lt_iff_lt_mul hb] at hk
    rw [fraction, ite_eq_right h0]
    generalize digits ((a / b : Nat) : Int) = k at *
    have hlt := Nat.mul_lt_mul_of_pos_right hk (show 0 < 10 ^ (14 - k + 1) from Nat.pow_pos (by omega))
    refine Nat.lt_of_lt_of_le hlt ?_
    rw [Nat.mul_right_comm, ← Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

section
variable {defs : Defs} {reg : Reg} (hd : DivDefs defs)
include hd

theorem over_n (a b : Nat) (hb : 0 < b) (ha : a < 2 ^ 63) : Den defs reg (.s "/") (.q #[.n a, .n b]) = some (.n (a / b : Nat)) := by
  have e : (a : Int).tdiv b = ((a / b : Nat) : Int) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  have h0 : (0 : Int) ≤ ((a / b : Nat) : Int) := Int.natCast_nonneg _
  have h1 : a / b ≤ a := Nat.div_le_self a b
  have := Den_over hd.toDecDefs (reg := reg) a b (by omega) (by rw [e]; simp only [MIN]; omega) (by rw [e]; simp only [MAX]; omega)
  rwa [e] at this

theorem times_n (a b : Nat) (h : a * b < 2 ^ 63) : Den defs reg (.s "*") (.q #[.n a, .n b]) = some (.n (a * b : Nat)) := by
  have := Den_times hd.toDecDefs (reg := reg) a b (by rw [← Int.natCast_mul]; simp only [MIN]; omega) (by rw [← Int.natCast_mul]; simp only [MAX]; omega)
  rwa [← Int.natCast_mul] at this

theorem plus_n (a b : Nat) (h : a + b < 2 ^ 63) : Den defs reg (.s "+") (.q #[.n a, .n b]) = some (.n (a + b : Nat)) := by
  have := Den_plus hd.toDedupDefs (reg := reg) a b (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rwa [← Int.natCast_add] at this

theorem minus_n (a b : Nat) (h : a < 2 ^ 63) (hb : b ≤ a) : Den defs reg (.s "-") (.q #[.n a, .n b]) = some (.n (a - b : Nat)) := by
  have := Den_minus hd.toDedupDefs (reg := reg) a b (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rwa [show (a : Int) - b = ((a - b : Nat) : Int) by omega] at this

theorem Den_fdigits (q : Nat) (hq : q < 2 ^ 63) : Den defs reg (.s "dec:fdigits") (.n q) = some (.n (fraction q)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.fdigits]
  obtain ⟨y, z, h1, h2, h3⟩ := written hD (reg := reg) q
  have hl := run3 hD h1 h2 h3
  have h18 : digits (q : Int) ≤ 19 := (digits_le _ (by omega)).mpr (by rw [Int.natAbs_natCast]; omega)
  refine when hD _ (run2 hD (both hD (eId hD.base _) (const hD (.n 0) _)) (Den_eq_v hD.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · rw [veq_iff] at c; injection c with c
    rw [fraction, ite_eq_left (by omega)]; exact const hD _ _
  · have h0 : q ≠ 0 := fun e => by rw [e, show veq (.n ((0 : Nat) : Int)) (.n 0) = true from (veq_iff _ _).mpr rfl] at c; exact absurd c (by decide)
    rw [fraction, ite_eq_right h0]
    refine when hD _ (run2 hD (both hD hl (const hD (.n 14) _)) (Den_lt_n hD.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      exact run2 hD (both hD (const hD _ _) hl) (minus_n hd 14 _ (by decide) (by omega))
    · have c := of_decide_eq_false c
      rw [show 14 - digits (q : Int) = 0 by omega]; exact const hD _ _

theorem Den_loop (b : Nat) (hb : 0 < b) (h10 : b * 10 < 2 ^ 63) (k : Nat) (hk : k < 2 ^ 62 + 16) :
    ∀ a : Nat, a * 10 ^ k / b < 2 ^ 63 → Den defs reg (.s "dec:div_loop") (.q #[.n (a / b : Nat), .n (a % b : Nat), .n b, .n k]) =
      some (.q #[.n (a * 10 ^ k / b : Nat), .n (a * 10 ^ k % b : Nat), .n b, .n 0]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.div_loop]
  have h4 : ∀ (j : Nat) (q r : Nat), Den defs reg (.n 4) (.q #[.n q, .n r, .n b, .n j]) = some (.n j) := fun j q r =>
    nth (defs := defs) (reg := reg) [.n (q : Int), .n (r : Int), .n b, .n (j : Int)] 3 (by simp)
  have test : ∀ (j : Nat) (q r : Nat), Den defs reg (lam% S(A("COMP"), A("gt"), S(A("CONS"), N(4), K(N(0))))) (.q #[.n q, .n r, .n b, .n j]) =
      some (Mu.tv (decide (0 < (j : Int)))) := fun j q r => run2 hD (both hD (h4 j q r) (const hD _ _)) (Den_gt_i hD _ _)
  induction k with
  | zero =>
    intro a _
    rw [Nat.pow_zero, Nat.mul_one]
    exact W_stop hD.while_ (b := Mu.tv false) (test 0 _ _) rfl
  | succ k ih =>
    intro a ha
    have hr := Nat.mod_lt a hb
    have e1 := (step_div a b hb).1
    have e2 : a % b * 10 % b = a * 10 % b := by rw [Nat.mul_mod a 10 b, Nat.mul_mod (a % b) 10 b, Nat.mod_mod]
    have hpow : a * 10 ^ (k + 1) = a * 10 * 10 ^ k := by rw [Nat.pow_succ]; ac_rfl
    rw [hpow] at ha ⊢
    have le : a * 10 / b ≤ a * 10 * 10 ^ k / b := Nat.div_le_div_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    have hbig : a * 10 / b < 2 ^ 63 := Nat.lt_of_le_of_lt le ha
    refine (W_step hD.while_ (b := Mu.tv true) (by rw [test (k + 1), decide_eq_true (by omega)]) rfl ?_).trans (ih (by omega) (a * 10) ha)
    have j4 := h4 (k + 1) (a / b) (a % b)
    rw [← e1, ← e2]
    rw [← e1] at hbig
    have hs : a / b * 10 ≤ a / b * 10 + a % b * 10 / b := Nat.le_add_right _ _
    generalize a / b = q at *
    generalize a % b = r at *
    have hr10 : r * 10 < 2 ^ 63 := by omega
    have t1 := run2 hD (both hD (one (reg := reg) (.n (q : Int)) [.n (r : Int), .n (b : Int), .n (k + 1 : Nat)]) (const hD (.n 10) _)) (times_n hd q 10 (Nat.lt_of_le_of_lt hs hbig))
    have t2 := run2 hD (both hD (two (reg := reg) (.n (q : Int)) (.n (r : Int)) [.n (b : Int), .n (k + 1 : Nat)]) (const hD (.n 10) _)) (times_n hd r 10 hr10)
    have t3 := run2 hD (both hD t2 (third _ _ _ [_])) (over_n hd (r * 10) b hb hr10)
    have t4 := run2 hD (both hD t2 (third _ _ _ [_])) (Den_mod hD (r * 10) b hb (by simp only [MAX]; omega))
    have t5 := minus_n hd (reg := reg) (k + 1) 1 (by omega) (by omega)
    exact four hD (run2 hD (both hD t1 t3) (plus_n hd _ _ hbig)) t4 (third _ _ _ [_]) (run2 hD (both hD j4 (const hD _ _)) t5)

/-- dec:quot is the whole part of a over b times ten to the n. -/
theorem Den_quot (a b : Nat) (n : Int) (hb : 0 < b) (h10 : b * 10 < 2 ^ 63) (ha : a < 2 ^ 63) (hn : n.natAbs < 2 ^ 62 + 16)
    (hw : whole a b n < 2 ^ 63) (xs : List V) :
    Den defs reg (.s "dec:quot") (.q (.n (a : Int) :: .n (b : Int) :: .n n :: xs).toArray) = some (.n (whole a b n)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.div_quot]
  have hab := both hD (one (reg := reg) (.n (a : Int)) (.n (b : Int) :: .n n :: xs)) (two (.n (a : Int)) (.n (b : Int)) (.n n :: xs))
  refine run2 hD (four hD (run2 hD hab (over_n hd a b hb ha)) (run2 hD hab (Den_mod hD a b hb (by simp only [MAX]; omega))) (two _ _ (_ :: xs)) (third _ _ _ xs)) ?_
  have h4 := nth (defs := defs) (reg := reg) [.n (a / b : Nat), .n (a % b : Nat), .n (b : Int), .n n] 3 (by simp)
  have hle : a / b ≤ a := Nat.div_le_self _ _
  refine when hD (decide (0 ≤ n)) (run2 hD (both hD h4 (const hD _ _)) (Den_ge_n hD.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    rw [whole, ite_eq_left c] at hw ⊢
    have := Den_loop hd (reg := reg) b hb h10 n.toNat (by omega) a hw
    rw [show ((n.toNat : Nat) : Int) = n by omega] at this
    exact run2 hD this (one _ [_, _, _])
  · have c := of_decide_eq_false c
    rw [whole, ite_eq_right c]
    refine when hD (decide (n < -18)) (run2 hD (both hD h4 (const hD _ _)) (Den_lt_n hD.toDedupDefs _ _)) (fun e => ?_) fun e => ?_
    · have e := of_decide_eq_true e
      have hp : 10 ^ 19 ≤ 10 ^ (-n).toNat := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hle (by omega))]; exact const hD _ _
    · have e := of_decide_eq_false e
      have hm := Den_minus hD.toDedupDefs (reg := reg) 0 n (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (0 : Int) - n = (((-n).toNat : Nat) : Int) by omega] at hm
      exact run2 hD (both hD (one _ [_, _, _]) (run2 hD (run2 hD (both hD (const hD _ _) h4) hm) (Den_ten_pow hD _ (by omega))))
        (over_n hd _ _ (Nat.pow_pos (by omega)) (by omega))

theorem Den_start (a b : Int × Nat) (ha : a.1.natAbs ≤ 10 ^ 14) (hb : b.1.natAbs ≤ 10 ^ 14) (hs : a.2 < 2 ^ 62) (ht : b.2 < 2 ^ 62) :
    Den defs reg (.s "dec:div_start") (.q #[obj a, obj b]) =
      some (.q #[.n a.1.natAbs, .n b.1.natAbs, .n ((b.2 : Int) - a.2), Mu.tv (!(decide (a.1 < 0) == decide (b.1 < 0)))]) := by
  have hD := hd.toDecDefs
  obtain ⟨m, s⟩ := a
  obtain ⟨n, t⟩ := b
  simp only at *
  have a2 := run2 hD (reg := reg) (one (obj (m, s)) [obj (n, t)]) (two (.s "decimal") (.n m) [.n (s : Int)])
  have a3 := run2 hD (reg := reg) (one (obj (m, s)) [obj (n, t)]) (third (.s "decimal") (.n m) (.n (s : Int)) [])
  have b2 := run2 hD (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (two (.s "decimal") (.n n) [.n (t : Int)])
  have b3 := run2 hD (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (third (.s "decimal") (.n n) (.n (t : Int)) [])
  rw [Den_def defs reg hd.div_start]
  have hne : veq (Mu.tv (decide (m < 0))) (Mu.tv (decide (n < 0))) = (decide (m < 0) == decide (n < 0)) := by
    cases decide (m < 0) <;> cases decide (n < 0) <;> decide
  have hv := Den_eq_v hD.toDedupDefs (reg := reg) (Mu.tv (decide (m < 0))) (Mu.tv (decide (n < 0)))
  rw [hne] at hv
  exact four hD (run2 hD a2 (Den_abs hD m (by simp only [MIN]; omega))) (run2 hD b2 (Den_abs hD n (by simp only [MIN]; omega)))
    (run2 hD (both hD b3 a3) (Den_minus hD.toDedupDefs _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)))
    (run3 hD (both hD (lt0 hD m a2) (lt0 hD n b2)) hv (Den_not_v hD.toDedupDefs _))

/-- dec:div is the quotient of its decimals, where the divisor is not 0 and the quotient has no more than seventeen digits
before the point. -/
theorem Den_div (a b : Int × Nat) (ha : Fits a) (hb : Fits b) (h0 : (kept b).1 ≠ 0)
    (hq : ((kept a).1 * 10 ^ (max (kept a).2 (kept b).2 - (kept a).2)).natAbs /
      ((kept b).1 * 10 ^ (max (kept a).2 (kept b).2 - (kept b).2)).natAbs < 10 ^ 17) :
    Den defs reg (.s "dec:div") (.q #[obj a, obj b]) = some (obj (quotient a b)) := by
  have hD := hd.toDecDefs
  have start := both hD (run2 hD (one (reg := reg) (obj a) [obj b]) (Den_of14 hD a ha)) (run2 hD (two (obj a) (obj b) []) (Den_of14 hD b hb))
  obtain ⟨ka, sa⟩ := kept_le ha
  obtain ⟨kb, sb⟩ := kept_le hb
  have sa2 := ha.2.2
  have sb2 := hb.2.2
  rw [Den_def defs reg hd.quot]
  simp only [quotient]
  generalize kept a = x at *
  generalize kept b = y at *
  have st := Den_start hd (reg := reg) x y ka kb (by omega) (by omega)
  have pos : ∀ j : Nat, (0 : Int) < 10 ^ j := fun j => Int.pow_pos (by decide)
  have sgn : ∀ (k : Int) (j : Nat), decide (k * 10 ^ j < 0) = decide (k < 0) := fun k j => decide_eq_decide.mpr
    ⟨fun h => Int.lt_of_not_ge fun z => absurd (Int.mul_nonneg z (Int.le_of_lt (pos j))) (by omega), fun h => Int.mul_neg_of_neg_of_pos h (pos j)⟩
  rw [sgn, sgn]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, show (10 : Int).natAbs = 10 from rfl] at hq ⊢
  generalize (!(decide (x.1 < 0) == decide (y.1 < 0))) = g at *
  have hB : 0 < y.1.natAbs := by omega
  generalize x.1.natAbs = A at *
  generalize y.1.natAbs = B at *
  have hN : 0 < B * 10 ^ (max x.2 y.2 - y.2) := Nat.mul_pos hB (Nat.pow_pos (by omega))
  have w0 := whole_same A B x.2 y.2 0
  rw [Nat.pow_zero, Nat.mul_one, show ((y.2 : Int) - x.2 + (0 : Nat)) = (y.2 : Int) - x.2 by omega] at w0
  have w1 := fun f => whole_same A B x.2 y.2 (f + 1)
  generalize A * 10 ^ (max x.2 y.2 - x.2) = M at *
  generalize B * 10 ^ (max x.2 y.2 - y.2) = N at *
  have f14 : fraction (M / N) ≤ 14 := by simp only [fraction]; split <;> omega
  have small := quotient_small M N hN hq
  rw [← w1 (fraction (M / N))] at small
  have q0 := Den_quot hd (reg := reg) A B ((y.2 : Int) - x.2) hB (by omega) (by omega) (by omega) (by rw [w0]; exact Nat.lt_of_lt_of_le hq (by decide)) [Mu.tv g]
  rw [w0] at q0
  have fd := Den_fdigits hd (reg := reg) (M / N) (Nat.lt_of_lt_of_le hq (by decide))
  have near := nearest_of M N (fraction (M / N)) hN
  rw [← w1 (fraction (M / N))] at near
  generalize fraction (M / N) = f at *
  generalize nearest M N f = v at *
  have q1 := Den_quot hd (reg := reg) A B ((y.2 : Int) - x.2 + (f + 1 : Nat)) hB (by omega) (by omega) (by omega) (Nat.lt_of_lt_of_le small (by decide)) []
  generalize whole A B ((y.2 : Int) - x.2 + (f + 1 : Nat)) = Q at *
  have up := Den_up hD (reg := reg) Q (Nat.lt_of_lt_of_le small (by decide))
  rw [near] at up
  have v18 : v ≤ 10 ^ 17 + 1 := by rw [← near]; split <;> omega
  have dg : Den defs reg (.s "dec:div_digits") (.q #[.n A, .n B, .n ((y.2 : Int) - x.2), Mu.tv g]) =
      some (.q #[.n A, .n B, .n ((y.2 : Int) - x.2), Mu.tv g, .n f]) := by
    rw [Den_def defs reg hd.div_digits]
    exact five hD (one _ [_, _, _]) (two _ _ [_, _]) (third _ _ _ [_]) (nth (defs := defs) (reg := reg) [.n (A : Int), .n (B : Int), .n ((y.2 : Int) - x.2), Mu.tv g] 3 (by simp))
      (run2 hD q0 fd)
  have rd : Den defs reg (.s "dec:div_round") (.q #[.n A, .n B, .n ((y.2 : Int) - x.2), Mu.tv g, .n f]) = some (.q #[.n v, .n f, Mu.tv g]) := by
    rw [Den_def defs reg hd.div_round]
    have h4 := nth (defs := defs) (reg := reg) [.n (A : Int), .n (B : Int), .n ((y.2 : Int) - x.2), Mu.tv g, .n (f : Int)] 3 (by simp)
    have h5 := nth (defs := defs) (reg := reg) [.n (A : Int), .n (B : Int), .n ((y.2 : Int) - x.2), Mu.tv g, .n (f : Int)] 4 (by simp)
    have s1 := run2 hD (both hD h5 (const hD (.n 1) _)) (plus_n hd f 1 (by omega))
    have s2 := run2 hD (both hD (third _ _ _ [_, _]) s1) (Den_plus hD.toDedupDefs ((y.2 : Int) - x.2) (f + 1 : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega))
    exact three hD (run3 hD (three hD (one _ [_, _, _, _]) (two _ _ [_, _, _]) s2) q1 up) h5 h4
  have sg : Den defs reg (.s "dec:div_sign") (.q #[.n v, .n f, Mu.tv g]) = some (.q #[.n (if g then -(v : Int) else v), .n f]) := by
    rw [Den_def defs reg hd.div_sign]
    have hneg := Den_minus hD.toDedupDefs (reg := reg) 0 v (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [Int.zero_sub] at hneg
    refine both hD (when hD g (third _ _ _ []) (fun c => ?_) fun c => ?_) (two _ _ [_])
    · rw [c]; exact run2 hD (both hD (const hD _ _) (one _ [_, _])) hneg
    · rw [c]; exact one _ [_, _]
  have hw : (if g then -(v : Int) else v : Int).natAbs ≤ 10 ^ 17 + 1 := by cases g <;> simp <;> omega
  exact run6 hD start st dg rd sg (Den_mk hD _ f (by omega) (by simp only [MIN]; omega) (by simp only [MAX]; omega))

end

/-- A decimal with at most k digits after the point. -/
def rounded (d : Int × Nat) (k : Nat) : Int × Nat := if d.2 ≤ k then d else trim (halved d.1 (d.2 - k)) k

theorem halved_bounds (m : Int) (k : Nat) (h₁ : MIN < m) (h₂ : m ≤ MAX) : MIN < halved m k ∧ halved m k ≤ MAX := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [halved_zero]; exact ⟨h₁, h₂⟩
  · have hq : m.natAbs / 10 ^ k ≤ m.natAbs / 10 := Nat.div_le_div_left (Nat.le_trans (by omega) (Nat.pow_le_pow_right (n := 10) (by omega) h)) (by omega)
    simp only [halved, MIN, MAX] at *
    generalize m.natAbs / 10 ^ k = q at *
    constructor <;> split <;> split <;> omega

/-- dec:round keeps so many digits after the point, and rounds by the rest. -/
theorem Den_round_to {defs : Defs} {reg : Reg} (hd : DecDefs defs) (hr : defs["dec:round"]? = some L.«dec:round») (m : Int) (s k : Nat)
    (h₁ : MIN < m) (h₂ : m ≤ MAX) (hs : s < 2 ^ 62) (hk : k < 2 ^ 62) :
    Den defs reg (.s "dec:round") (.q #[obj (m, s), .n k]) = some (obj (rounded (m, s) k)) := by
  have hof : Den defs reg (.s "dec:of") (obj (m, s)) = some (obj (m, s)) := by
    rw [Den_def defs reg hd.dec]
    exact when hd true (Den_is hd _ _) (fun _ => eId hd.base _) fun b => absurd b (by decide)
  have h3 := run2 hd (reg := reg) (one (obj (m, s)) [.n k]) (third (.s "decimal") (.n m) (.n (s : Int)) [])
  have h2 := run2 hd (reg := reg) (one (obj (m, s)) [.n k]) (two (.s "decimal") (.n m) [.n (s : Int)])
  rw [Den_def defs reg hr]
  refine run2 hd (both hd (run2 hd (one _ [_]) hof) (two _ _ [])) ?_
  refine when hd (decide ((s : Int) ≤ k)) (run2 hd (both hd h3 (two _ _ [])) (Den_le_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    rw [rounded, ite_eq_left (show s ≤ k by omega)]; exact one _ [_]
  · have c := of_decide_eq_false c
    rw [rounded, ite_eq_right (show ¬ s ≤ k by omega)]
    have hn := Den_minus hd.toDedupDefs (reg := reg) s k (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show (s : Int) - k = ((s - k : Nat) : Int) by omega] at hn
    obtain ⟨b1, b2⟩ := halved_bounds m (s - k) h₁ h₂
    exact run2 hd (both hd (run2 hd (both hd h2 (run2 hd (both hd h3 (two _ _ [])) hn)) (Den_half hd m (s - k) h₁ h₂ (by omega))) (two _ _ []))
      (Den_mk hd _ k hk (Int.le_of_lt b1) b2)

end Core.Decimals
