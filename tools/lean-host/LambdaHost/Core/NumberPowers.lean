import LambdaHost.Core.NumberValues
import LambdaHost.Core.DecimalRoots
import LambdaHost.Core.Naturals
/- THE ROOT AND THE POWER OF A RULE'S NUMBERS. value:root is the square root of a number, as Decimals.Den_sqrt has it, and
value:power a number to the power of a whole one. The power is reckoned by squares (raised): d to the power n is d squared
to the power of half n, times d where n is odd, so that a power of 360 is rounded at most seventeen times. Below zero it is
one over the power of the contrary. -/
namespace Core.Numerals
open Mu Algebra
open Core.Decimals (trim run2 run3 both three const when one two third nth lt0 eq_n mul_n div_n product kept)

structure PowerDefs (defs : Defs) : Prop extends NumDefs defs where
  root : defs["value:root"]? = some L.«value:root»
  power : defs["value:power"]? = some L.«value:power»
  powered : defs["value:powered"]? = some L.«value:powered»
  dpower : defs["dec:power"]? = some L.«dec:power»
  by_ : defs["dec:power_by"]? = some L.«dec:power_by»
  sq : defs["dec:power_sq"]? = some L.«dec:power_sq»

/-- A decimal to the power n, by squares. -/
def raised (d : Int × Nat) (n : Nat) : Int × Nat :=
  if n = 0 then (1, 0) else if n / 2 = 0 then d
  else if n = 2 * (n / 2) then raised (product d d) (n / 2) else product d (raised (product d d) (n / 2))
termination_by n
decreasing_by all_goals omega

/-- That a product has at most eighteen digits before the point, as Decimals.Den_mul asks of its factors. -/
def Reckons (a b : Int × Nat) : Prop :=
  Decimals.Fits a ∧ Decimals.Fits b ∧ a.2 + b.2 < 2 ^ 62 ∧ ((kept a).1 * (kept b).1).natAbs < 10 ^ ((kept a).2 + (kept b).2 + 18)

/-- That each product on the way to a power has. -/
inductive Raises : Int × Nat → Nat → Prop
  | zero (d) : Raises d 0
  | one (d) : Raises d 1
  | even (d) (n) : 0 < n → Reckons d d → Raises (product d d) n → Raises d (2 * n)
  | odd (d) (n) : 0 < n → Reckons d d → Raises (product d d) n → Reckons d (raised (product d d) n) → Raises d (2 * n + 1)

theorem product_le {a b : Int × Nat} (h : Reckons a b) : (product a b).1.natAbs ≤ 10 ^ 18 ∧ (product a b).2 < 2 ^ 62 := by
  obtain ⟨fa, fb, hs, h⟩ := h
  have ka := Decimals.kept_le fa
  have kb := Decimals.kept_le fb
  have r := Decimals.round14_top _ _ h
  show (trim (Decimals.round14 _ _).1 (Decimals.round14 _ _).2).1.natAbs ≤ 10 ^ 18 ∧ (trim (Decimals.round14 _ _).1 (Decimals.round14 _ _).2).2 < 2 ^ 62
  generalize Decimals.round14 _ _ = z at *
  have := Decimals.trim_le z.2 z.1
  omega

theorem raised_even (d : Int × Nat) (n : Nat) (h : 0 < n) : raised d (2 * n) = raised (product d d) n := by
  rw [raised, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 2 * n / 2 = n by omega]

theorem raised_odd (d : Int × Nat) (n : Nat) (h : 0 < n) : raised d (2 * n + 1) = product d (raised (product d d) n) := by
  rw [raised, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

theorem raised_zero (d : Int × Nat) : raised d 0 = (1, 0) := by rw [raised]; rfl

theorem raised_one (d : Int × Nat) : raised d 1 = d := by rw [raised]; rfl

theorem raised_le {d : Int × Nat} {n : Nat} (h : Raises d n) (hd : d.1.natAbs ≤ 10 ^ 18 ∧ d.2 < 2 ^ 62) :
    (raised d n).1.natAbs ≤ 10 ^ 18 ∧ (raised d n).2 < 2 ^ 62 := by
  induction h with
  | zero d => rw [raised_zero]; exact ⟨by decide, by decide⟩
  | one d => rw [raised_one]; exact hd
  | even d n hn r _ ih => rw [raised_even d n hn]; exact ih (product_le r)
  | odd d n hn _ _ r _ => rw [raised_odd d n hn]; exact product_le r

section
variable {defs : Defs} {reg : Reg} (hd : PowerDefs defs) (hM : Decimals.MulDefs defs)
include hd hM

/-- dec:power_sq: the square of a decimal to the power of half n. -/
theorem Den_squared {d : Int × Nat} {n h : Nat} {v : V} (r : Reckons d d)
    (ih : Den defs reg (.s "dec:power") (.q #[Decimals.obj (product d d), .n (h : Int)]) = some v) :
    Den defs reg (.s "dec:power_sq") (.q #[Decimals.obj d, .n (n : Int), .n (h : Int)]) = some v := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.sq]
  have i1 := one (defs := defs) (reg := reg) (Decimals.obj d) [.n (n : Int), .n (h : Int)]
  exact run2 hD (both hD (run2 hD (both hD i1 i1) (Decimals.Den_mul hM d d r.1 r.2.1 r.2.2.1 r.2.2.2))
    (third (Decimals.obj d) (.n (n : Int)) (.n (h : Int)) [])) ih

/-- dec:power: a decimal to the power of a number not below 0. -/
theorem Den_power {d : Int × Nat} {n : Nat} (h : Raises d n) (hn : n < 2 ^ 61) :
    Den defs reg (.s "dec:power") (.q #[Decimals.obj d, .n (n : Int)]) = some (Decimals.obj (raised d n)) := by
  have hD := hd.toDecDefs
  -- a power that isn't the first is reckoned with half of it
  have start : ∀ (d : Int × Nat) (n m : Nat) (v : V), 0 < n → n < 2 ^ 61 → n / 2 = m →
      Den defs reg (.s "dec:power_by") (.q #[Decimals.obj d, .n (n : Int), .n (m : Int)]) = some v →
      Den defs reg (.s "dec:power") (.q #[Decimals.obj d, .n (n : Int)]) = some v := by
    intro d n m v h0 hn hm h
    rw [Den_def defs reg hd.dpower]
    have z := eq_n hD (two (reg := reg) (Decimals.obj d) (.n (n : Int)) []) (const hD (.n ((0 : Nat) : Int)) _)
    rw [decide_eq_false (by omega)] at z
    have half := div_n hD (two (reg := reg) (Decimals.obj d) (.n (n : Int)) []) (const hD (.n ((2 : Nat) : Int)) _) (by omega) (by omega)
    rw [hm] at half
    exact when hD false z (fun z => absurd z (by decide)) fun _ =>
      run2 hD (three hD (one _ [_]) (two _ _ []) half) h
  induction h with
  | zero d =>
    rw [Den_def defs reg hd.dpower, raised_zero]
    have z := eq_n hD (two (reg := reg) (Decimals.obj d) (.n ((0 : Nat) : Int)) []) (const hD (.n ((0 : Nat) : Int)) _)
    exact when hD true z (fun _ => const hD _ _) fun z => absurd z (by decide)
  | one d =>
    refine start d 1 0 _ (by decide) hn (by decide) ?_
    rw [Den_def defs reg hd.by_, raised_one]
    have z := eq_n hD (third (defs := defs) (reg := reg) (Decimals.obj d) (.n ((1 : Nat) : Int)) (.n ((0 : Nat) : Int)) []) (const hD (.n ((0 : Nat) : Int)) _)
    exact when hD true z (fun _ => one _ [_, _]) fun z => absurd z (by decide)
  | even d n h0 r _ ih =>
    refine start d (2 * n) n _ (by omega) hn (by omega) ?_
    rw [Den_def defs reg hd.by_, raised_even d n h0]
    have t3 := third (defs := defs) (reg := reg) (Decimals.obj d) (.n ((2 * n : Nat) : Int)) (.n (n : Int)) []
    have z := eq_n hD t3 (const hD (.n ((0 : Nat) : Int)) _)
    rw [decide_eq_false (by omega)] at z
    have e := eq_n hD (two (reg := reg) (Decimals.obj d) (.n ((2 * n : Nat) : Int)) [.n (n : Int)]) (mul_n hD (const hD (.n ((2 : Nat) : Int)) _) t3 (by omega))
    rw [decide_eq_true rfl] at e
    exact when hD false z (fun z => absurd z (by decide)) fun _ =>
      when hD true e (fun _ => Den_squared hd hM r (ih (by omega))) fun z => absurd z (by decide)
  | odd d n h0 r _ r' ih =>
    refine start d (2 * n + 1) n _ (by omega) hn (by omega) ?_
    rw [Den_def defs reg hd.by_, raised_odd d n h0]
    have t3 := third (defs := defs) (reg := reg) (Decimals.obj d) (.n ((2 * n + 1 : Nat) : Int)) (.n (n : Int)) []
    have z := eq_n hD t3 (const hD (.n ((0 : Nat) : Int)) _)
    rw [decide_eq_false (by omega)] at z
    have e := eq_n hD (two (reg := reg) (Decimals.obj d) (.n ((2 * n + 1 : Nat) : Int)) [.n (n : Int)]) (mul_n hD (const hD (.n ((2 : Nat) : Int)) _) t3 (by omega))
    rw [decide_eq_false (by omega)] at e
    exact when hD false z (fun z => absurd z (by decide)) fun _ =>
      when hD false e (fun z => absurd z (by decide)) fun _ =>
        run2 hD (both hD (one _ [_, _]) (Den_squared hd hM r (ih (by omega)))) (Decimals.Den_mul hM _ _ r'.1 r'.2.1 r'.2.2.1 r'.2.2.2)

omit hM in
/-- What value:power first asks: both are numbers, and the second is whole. -/
theorem Den_whole_power (x y : V) (hx : Held x) (hy : Held y) (a b : Int × Nat) (ha : numeric x = some a) (hb : numeric y = some b) :
    Den defs reg (lam% S(A("COND"), A("value:numbers"), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), N(3), A("dec:of"), N(2)), K(N(0)))), K(A("F"))))
      (.q #[x, y]) = some (Mu.tv (decide (b.2 = 0))) := by
  have hD := hd.toDecDefs
  have n := Den_numbers hd.toNumDefs (reg := reg) x y hx hy
  rw [ha, hb] at n
  exact when hD true n (fun _ => eq_n hD (run3 hD (two x y []) (Den_of hd.toNumDefs y hy b hb) (third (.s "decimal") (.n b.1) (.n (b.2 : Int)) []))
    (const hD (.n ((0 : Nat) : Int)) _)) fun z => absurd z (by decide)

/-- **value:power**: a number to the power of a whole number not below 0, as it is written, and none where it has more than
400 digits after the point. -/
theorem Den_value_power (x y : V) (hx : Held x) (hy : Held y) (a : Int × Nat) (n : Nat) (ha : numeric x = some a)
    (hb : numeric y = some ((n : Int), 0)) (fa : Decimals.Fits a) (hn : n < 2 ^ 61) (h : Raises (kept a) n) :
    Den defs reg (.s "value:power") (.q #[x, y]) = some (if 400 < (raised (kept a) n).2 then .q #[]
      else .s (String.ofList (writing (raised (kept a) n).1 (raised (kept a) n).2))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.power]
  have w := Den_whole_power hd (reg := reg) x y hx hy a _ ha hb
  have k := Decimals.kept_le fa
  have ks := fa.2.2
  have le := raised_le h (by omega)
  refine when hD true w (fun _ => ?_) fun z => absurd z (by decide)
  refine run2 hD (both hD (run2 hD (one x [y]) (Den_of14 hd.toNumDefs x hx a ha fa))
    (run3 hD (two x y []) (Den_of hd.toNumDefs y hy _ hb) (two (.s "decimal") (.n (n : Int)) [.n ((0 : Nat) : Int)]))) ?_
  rw [Den_def defs reg hd.powered]
  have z := lt0 hD (reg := reg) (n : Int) (two (Decimals.obj (kept a)) (.n (n : Int)) [])
  rw [decide_eq_false (by omega)] at z
  refine when hD false z (fun z => absurd z (by decide)) fun _ => run2 hD (Den_power hd hM h hn) ?_
  refine when hD _ (run2 hD (both hD (third (.s "decimal") (.n _) (.n ((raised (kept a) n).2 : Int)) []) (const hD (.n 400) _))
    (Decimals.Den_gt_i hD _ _)) (fun c => ?_) fun c => ?_
  · rw [ite_eq_left (by have := of_decide_eq_true c; omega)]; exact const hD _ _
  · rw [ite_eq_right (by have := of_decide_eq_false c; omega)]
    exact Den_shown hd.toNumDefs _ _ le.2 (by simp only [MIN]; omega) (by simp only [MAX]; omega)

/-- Below 0 it is one over the power of the contrary. -/
theorem Den_value_power_below (hV : Decimals.DivDefs defs) (x y : V) (hx : Held x) (hy : Held y) (a : Int × Nat) (n : Nat)
    (ha : numeric x = some a) (hb : numeric y = some (-(n : Int), 0)) (fa : Decimals.Fits a) (h0 : 0 < n) (hn : n < 2 ^ 61)
    (ha0 : (kept a).1 ≠ 0) (h : Raises (kept a) n) (fr : Decimals.Fits (raised (kept a) n)) (r0 : (kept (raised (kept a) n)).1 ≠ 0)
    (hq : ((kept (1, 0)).1 * 10 ^ (max (kept (1, 0)).2 (kept (raised (kept a) n)).2 - (kept (1, 0)).2)).natAbs /
      ((kept (raised (kept a) n)).1 * 10 ^ (max (kept (1, 0)).2 (kept (raised (kept a) n)).2 - (kept (raised (kept a) n)).2)).natAbs < 10 ^ 17) :
    Den defs reg (.s "value:power") (.q #[x, y]) = some (.s (String.ofList
      (writing (Decimals.quotient (1, 0) (raised (kept a) n)).1 (Decimals.quotient (1, 0) (raised (kept a) n)).2))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.power]
  have w := Den_whole_power hd (reg := reg) x y hx hy a _ ha hb
  refine when hD true w (fun _ => ?_) fun z => absurd z (by decide)
  refine run2 hD (both hD (run2 hD (one x [y]) (Den_of14 hd.toNumDefs x hx a ha fa))
    (run3 hD (two x y []) (Den_of hd.toNumDefs y hy _ hb) (two (.s "decimal") (.n (-(n : Int))) [.n ((0 : Nat) : Int)]))) ?_
  rw [Den_def defs reg hd.powered]
  have t2 := two (defs := defs) (reg := reg) (Decimals.obj (kept a)) (.n (-(n : Int))) []
  have z := lt0 hD (reg := reg) (-(n : Int)) t2
  rw [decide_eq_true (by omega)] at z
  have e := run2 hD (both hD (run2 hD (one (reg := reg) (Decimals.obj (kept a)) [.n (-(n : Int))]) (two (.s "decimal") (.n (kept a).1) [.n ((kept a).2 : Int)])) (const hD (.n 0) _))
    (Den_eq_v hd.toDedupDefs _ _)
  rw [show veq (.n (kept a).1) (.n 0) = false by
    cases h : veq (.n (kept a).1) (.n 0)
    · rfl
    · exact absurd (V.n.inj ((veq_iff _ _).mp h)) ha0] at e
  have m := run2 hD (both hD (const hD (.n 0) _) t2) (Den_minus hd.toDedupDefs (reg := reg) 0 (-(n : Int)) (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  rw [show (0 : Int) - -(n : Int) = (n : Int) by omega] at m
  have le := quotient_bounds (1, 0) (raised (kept a) n) r0 hq
  have one_ : Decimals.Fits (1, 0) := ⟨by decide, by decide, by decide⟩
  exact when hD true z (fun _ => when hD false e (fun z => absurd z (by decide)) fun _ =>
    run3 hD (both hD (const hD (Decimals.obj (1, 0)) _) (run2 hD (both hD (one _ [_]) m) (Den_power hd hM h hn)))
      (Decimals.Den_div hV (1, 0) _ one_ fr r0 hq) (Den_shown hd.toNumDefs _ _ le.2.2 le.1 le.2.1)) fun z => absurd z (by decide)
end

section
variable {defs : Defs} {reg : Reg} (hd : PowerDefs defs)
include hd

/-- What value:root first asks: that it is a number not below 0. -/
theorem Den_not_below (x : V) (hx : Held x) (a : Int × Nat) (ha : numeric x = some a) :
    Den defs reg (lam% S(A("COND"), S(A("COMP"), A("value:numbers"), S(A("CONS"), A("id"), A("id"))),
      S(A("COMP"), A("not"), A("lt"), S(A("CONS"), S(A("COMP"), N(2), A("dec:of")), K(N(0)))), K(A("F")))) x = some (Mu.tv (!decide (a.1 < 0))) := by
  have hD := hd.toDecDefs
  have n := Den_numbers hd.toNumDefs (reg := reg) x x hx hx
  rw [ha] at n
  exact when hD true (run2 hD (both hD (eId hd.base x) (eId hd.base x)) n) (fun _ =>
    run3 hD (both hD (run2 hD (Den_of hd.toNumDefs x hx a ha) (two (.s "decimal") (.n a.1) [.n (a.2 : Int)])) (const hD (.n 0) _))
      (Den_lt_n hd.toDedupDefs _ _) (Den_not_v hd.toDedupDefs _)) fun z => absurd z (by decide)

/-- **value:root**: the square root of a number above 0, as it is written: the whole number of units 10^-f nearest to it. -/
theorem Den_value_root (hS : Decimals.SqrtDefs defs) (x : V) (hx : Held x) (a : Int × Nat) (ha : numeric x = some a) (fa : Decimals.Fits a)
    (h0 : 0 ≤ a.1) (hk : 0 < (kept a).1) :
    let m := (kept a).1.natAbs
    let f := Decimals.rootDigits m (kept a).2
    let N := m * 10 ^ (2 * f - (kept a).2)
    ∃ v : Nat, Den defs reg (.s "value:root") x = some (.s (String.ofList (writing (trim v f).1 (trim v f).2))) ∧
      4 * N < (2 * v + 1) * (2 * v + 1) ∧ (0 < v → (2 * v - 1) * (2 * v - 1) ≤ 4 * N) := by
  intro m f N
  have hD := hd.toDecDefs
  obtain ⟨v, e, n1, n2⟩ := Decimals.Den_sqrt hS (reg := reg) a [] fa hk
  refine ⟨v, ?_, n1, n2⟩
  have k := Decimals.kept_le fa
  have ks := fa.2.2
  have fl : f < 2 ^ 62 := Decimals.rootDigits_lt m (kept a).2 (by omega)
  have under : N < 10 ^ 29 := Decimals.under_root m (kept a).2 (by omega)
  have vl : v < 10 ^ 15 := by
    refine Nat.lt_of_not_le fun h => ?_
    have h1 : 0 < v := by omega
    have h2 := n2 h1
    have h3 : (2 * 10 ^ 15 - 1) * (2 * 10 ^ 15 - 1) ≤ (2 * v - 1) * (2 * v - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : 4 * N < 4 * 10 ^ 29 := Nat.mul_lt_mul_of_pos_left under (by decide)
    have h5 : (2 * v - 1) * (2 * v - 1) < 4 * 10 ^ 29 := Nat.lt_of_le_of_lt h2 h4
    have h6 := Nat.lt_of_le_of_lt h3 h5
    exact absurd h6 (by decide)
  have t := Decimals.trim_le f (v : Int)
  have small : (trim (v : Int) f).2 < 2 ^ 62 := by omega
  have low : MIN ≤ (trim (v : Int) f).1 := by simp only [MIN]; omega
  have high : (trim (v : Int) f).1 ≤ MAX := by simp only [MAX]; omega
  have w := Den_not_below hd (reg := reg) x hx a ha
  rw [decide_eq_false (by omega)] at w
  rw [Den_def defs reg hd.root]
  have lst : Den defs reg (.q #[.s "CONS", .s "dec:of"]) x = some (.q #[Decimals.obj a]) := by
    have := eS hd.base (reg := reg) [.s "dec:of"] x
    refine this.trans ?_
    simp [Den_of hd.toNumDefs (reg := reg) x hx a ha]
  exact when hD true w (fun _ => run3 hD lst e (Den_shown hd.toNumDefs _ _ small low high))
    fun z => absurd z (by decide)

/-- A number below 0 has no root, as no text that is no number has. -/
theorem Den_value_root_none (x : V) (hx : Held x) (h : ∀ a, numeric x = some a → a.1 < 0) :
    Den defs reg (.s "value:root") x = some (.q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.root]
  refine when hD false ?_ (fun z => absurd z (by decide)) fun _ => const hD _ _
  cases ha : numeric x with
  | some a =>
    have w := Den_not_below hd (reg := reg) x hx a ha
    rwa [decide_eq_true (h a ha)] at w
  | none =>
    have n := Den_numbers hd.toNumDefs (reg := reg) x x hx hx
    rw [ha] at n
    exact when hD false (run2 hD (both hD (eId hd.base x) (eId hd.base x)) n) (fun z => absurd z (by decide)) fun _ => const hD _ _
end
end Core.Numerals
