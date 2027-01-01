import LambdaHost.Core.DedupRuns
import LambdaHost.Core.Tables
/-
DECIMALS, AS LAMBDA/BASE CALCULATES THEM. A decimal is <decimal, m, s>: m whole units of 10^-s. Every operation keeps
at most 14 digits, as SQLite's own decimals in text do here, and rounds a half away from zero.
-/

namespace Core.Decimals
open Mu Algebra

/-- The definitions of decimal arithmetic in lambda/base, as written. -/
structure DecDefs (defs : Defs) : Prop extends DedupDefs defs where
  ten_pow : defs["dec:ten_pow"]? = some L.«dec:ten_pow»
  mod10 : defs["dec:mod10"]? = some L.«dec:mod10»
  abs : defs["dec:abs"]? = some L.«dec:abs»
  made : defs["dec:mk"]? = some L.«dec:mk»
  mod : defs["dec:mod"]? = some L.«dec:mod»
  half : defs["dec:half"]? = some L.«dec:half»
  up : defs["dec:up"]? = some L.«dec:up»
  half2 : defs["dec:half2"]? = some L.«dec:half2»
  digits : defs["dec:digits"]? = some L.«dec:digits»
  numtext : defs["system:numtext"]? = some L.«system:numtext»
  r14 : defs["dec:r14"]? = some L.«dec:r14»
  r14b : defs["dec:r14b"]? = some L.«dec:r14b»
  op14 : defs["dec:op14"]? = some L.«dec:op14»
  op14b : defs["dec:op14b"]? = some L.«dec:op14b»
  least : defs["dec:min"]? = some L.«dec:min»
  scale14 : defs["dec:scale14"]? = some L.«dec:scale14»
  scaled : defs["dec:at"]? = some L.«dec:at»
  align14 : defs["dec:align14"]? = some L.«dec:align14»
  isDec : defs["dec:is"]? = some L.«dec:is»
  isInt : defs["value:isint"]? = some L.«value:isint»
  dec : defs["dec:of"]? = some L.«dec:of»
  of14 : defs["dec:of14"]? = some L.«dec:of14»
  add : defs["dec:add"]? = some L.«dec:add»
  sub : defs["dec:sub"]? = some L.«dec:sub»
  sum : defs["dec:sum"]? = some L.«dec:sum»

/-- And those of a decimal's whole part, downwards. -/
structure FloorDefs (defs : Defs) : Prop extends DecDefs defs where
  floor : defs["dec:floor"]? = some L.«dec:floor»
  floor2 : defs["dec:floor2"]? = some L.«dec:floor2»
  ge' : defs["dec:ge"]? = some L.«dec:ge»

/-- m units of 10^-s without the zeros at its end, the scale never under 0. -/
def trim : Int → Nat → Int × Nat
  | m, 0 => (m, 0)
  | m, s + 1 => if m.tmod 10 = 0 then trim (m.tdiv 10) s else (m, s + 1)

/-- A decimal as lambda/base holds it. -/
def obj (d : Int × Nat) : V := .q #[.s "decimal", .n d.1, .n d.2]

/-- m divided by 10^k to the nearest whole, a half away from zero. -/
def halved (m : Int) (k : Nat) : Int :=
  let q := (m.natAbs / 10 ^ k + if 10 ^ k ≤ 2 * (m.natAbs % 10 ^ k) then 1 else 0 : Nat)
  if m < 0 then -q else q

/-- The digits that a number is written with. -/
def digits (m : Int) : Nat := (Nat.toDigits 10 m.natAbs).length

theorem digits_le (m : Int) {k : Nat} (hk : 0 < k) : digits m ≤ k ↔ m.natAbs < 10 ^ k :=
  Nat.length_toDigits_le_iff (by decide) hk

theorem halved_zero (m : Int) : halved m 0 = m := by
  simp only [halved, Nat.pow_zero, Nat.div_one, Nat.mod_one]
  split <;> simp <;> omega

/-- What is left of a number below 10^(k+14) has at most fourteen digits, or is 10^14. -/
theorem halved_le {m : Int} {k j : Nat} (h : m.natAbs < 10 ^ (k + j)) : (halved m k).natAbs ≤ 10 ^ j := by
  have hq : m.natAbs / 10 ^ k < 10 ^ j := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← Nat.pow_add, Nat.add_comm]; exact h
  simp only [halved]
  generalize m.natAbs / 10 ^ k = q at *
  split <;> split <;> omega

/-- m units of 10^-s with at most fourteen digits, the last a half away from zero. -/
def round14 (m : Int) (s : Nat) : Int × Nat :=
  if digits m - 14 ≤ s then (halved m (digits m - 14), s - (digits m - 14))
  else (halved m (digits m - 14) * 10 ^ (digits m - 14 - s), 0)

/-- m units of 10^-s, or of 10^-t. -/
def scaleTo (m : Int) (s t : Nat) : Int := if s ≤ t then m * 10 ^ (t - s) else halved m (s - t)

theorem tdiv_eq (m b : Int) : m.tdiv b = if m < 0 then -((-m) / b) else m / b := by
  split
  · rw [show m.tdiv b = -((-m).tdiv b) by rw [Int.neg_tdiv, Int.neg_neg], Int.tdiv_eq_ediv_of_nonneg (by omega)]
  · exact Int.tdiv_eq_ediv_of_nonneg (by omega)

theorem tmod_eq (m b : Int) : m.tmod b = if m < 0 then -((-m) % b) else m % b := by
  split
  · rw [show m.tmod b = -((-m).tmod b) by rw [Int.neg_tmod, Int.neg_neg], Int.tmod_eq_emod_of_nonneg (by omega)]
  · exact Int.tmod_eq_emod_of_nonneg (by omega)

theorem tdiv_bounds {m b : Int} (h₁ : MIN < m) (h₂ : m ≤ MAX) : MIN < m.tdiv b ∧ m.tdiv b ≤ MAX := by
  have h := Int.natAbs_tdiv_le_natAbs m b
  simp only [MIN, MAX] at *
  omega

section prims
variable {defs : Defs} {reg : Reg} (hd : DecDefs defs)
include hd

theorem Den_times (a b : Int) (h₁ : MIN ≤ a * b) (h₂ : a * b ≤ MAX) :
    Den defs reg (.s "*") (.q #[.n a, .n b]) = some (.n (a * b)) := by
  rw [eP hd.times (by decide)]
  have : ¬ (a * b < MIN ∨ a * b > MAX) := by omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, this]

theorem Den_over (a b : Int) (hb : b ≠ 0) (h₁ : MIN ≤ a.tdiv b) (h₂ : a.tdiv b ≤ MAX) :
    Den defs reg (.s "/") (.q #[.n a, .n b]) = some (.n (a.tdiv b)) := by
  rw [eP hd.div (by decide)]
  have : ¬ (a.tdiv b < MIN ∨ a.tdiv b > MAX) := by omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, this, hb]

theorem Den_gt_i (a b : Int) : Den defs reg (.s "gt") (.q #[.n a, .n b]) = some (Mu.tv (decide (b < a))) := by
  rw [eP hd.gt (by decide)]
  rcases Int.lt_trichotomy a b with h | h | h
  · simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, Int.compare_eq_lt.mpr h, Int.not_lt.mpr (Int.le_of_lt h)]
  · subst h; simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms]
  · simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, Int.compare_eq_gt.mpr h, h]

/-! ### One step of a composition after another -/

theorem run2 {f g x y z : V} (h : Den defs reg g x = some y) (k : Den defs reg f y = some z) :
    Den defs reg (.q #[.s "COMP", f, g]) x = some z := by
  have := eC hd.base (reg := reg) [f, g] x
  simpa [compL, h, k] using this

theorem run3 {f g e x y z w : V} (h : Den defs reg e x = some y) (k : Den defs reg g y = some z)
    (l : Den defs reg f z = some w) : Den defs reg (.q #[.s "COMP", f, g, e]) x = some w := by
  have := eC hd.base (reg := reg) [f, g, e] x
  simpa [compL, h, k, l] using this

theorem run4 {f g e d x y z w v : V} (h : Den defs reg d x = some y) (k : Den defs reg e y = some z)
    (l : Den defs reg g z = some w) (o : Den defs reg f w = some v) :
    Den defs reg (.q #[.s "COMP", f, g, e, d]) x = some v := by
  have := eC hd.base (reg := reg) [f, g, e, d] x
  simpa [compL, h, k, l, o] using this

theorem run5 {f g e d c x y z w v u : V} (h : Den defs reg c x = some y) (k : Den defs reg d y = some z)
    (l : Den defs reg e z = some w) (o : Den defs reg g w = some v) (p : Den defs reg f v = some u) :
    Den defs reg (.q #[.s "COMP", f, g, e, d, c]) x = some u := by
  have := eC hd.base (reg := reg) [f, g, e, d, c] x
  simpa [compL, h, k, l, o, p] using this

theorem run7 {f₁ f₂ f₃ f₄ f₅ f₆ f₇ x y₁ y₂ y₃ y₄ y₅ y₆ y₇ : V} (h₁ : Den defs reg f₁ x = some y₁) (h₂ : Den defs reg f₂ y₁ = some y₂)
    (h₃ : Den defs reg f₃ y₂ = some y₃) (h₄ : Den defs reg f₄ y₃ = some y₄) (h₅ : Den defs reg f₅ y₄ = some y₅)
    (h₆ : Den defs reg f₆ y₅ = some y₆) (h₇ : Den defs reg f₇ y₆ = some y₇) :
    Den defs reg (.q #[.s "COMP", f₇, f₆, f₅, f₄, f₃, f₂, f₁]) x = some y₇ := by
  have := eC hd.base (reg := reg) [f₇, f₆, f₅, f₄, f₃, f₂, f₁] x
  simpa [compL, h₁, h₂, h₃, h₄, h₅, h₆, h₇] using this

theorem run6 {f₁ f₂ f₃ f₄ f₅ f₆ x y₁ y₂ y₃ y₄ y₅ y₆ : V} (h₁ : Den defs reg f₁ x = some y₁) (h₂ : Den defs reg f₂ y₁ = some y₂)
    (h₃ : Den defs reg f₃ y₂ = some y₃) (h₄ : Den defs reg f₄ y₃ = some y₄) (h₅ : Den defs reg f₅ y₄ = some y₅)
    (h₆ : Den defs reg f₆ y₅ = some y₆) : Den defs reg (.q #[.s "COMP", f₆, f₅, f₄, f₃, f₂, f₁]) x = some y₆ := by
  have := eC hd.base (reg := reg) [f₆, f₅, f₄, f₃, f₂, f₁] x
  simpa [compL, h₁, h₂, h₃, h₄, h₅, h₆] using this

theorem single {f x y : V} (h : Den defs reg f x = some y) : Den defs reg (.q #[.s "CONS", f]) x = some (.q #[y]) := by
  have := eS hd.base (reg := reg) [f] x
  simpa [h] using this

theorem both {f g x y z : V} (h : Den defs reg f x = some y) (k : Den defs reg g x = some z) :
    Den defs reg (.q #[.s "CONS", f, g]) x = some (.q #[y, z]) := by
  have := eS hd.base (reg := reg) [f, g] x
  simpa [h, k] using this

theorem three {f g e x y z w : V} (h : Den defs reg f x = some y) (k : Den defs reg g x = some z)
    (l : Den defs reg e x = some w) : Den defs reg (.q #[.s "CONS", f, g, e]) x = some (.q #[y, z, w]) := by
  have := eS hd.base (reg := reg) [f, g, e] x
  simpa [h, k, l] using this

theorem five {f g e d c x y z w v u : V} (h : Den defs reg f x = some y) (k : Den defs reg g x = some z)
    (l : Den defs reg e x = some w) (o : Den defs reg d x = some v) (p : Den defs reg c x = some u) :
    Den defs reg (.q #[.s "CONS", f, g, e, d, c]) x = some (.q #[y, z, w, v, u]) := by
  have := eS hd.base (reg := reg) [f, g, e, d, c] x
  simpa [h, k, l, o, p] using this

theorem four {f g e d x y z w v : V} (h : Den defs reg f x = some y) (k : Den defs reg g x = some z)
    (l : Den defs reg e x = some w) (o : Den defs reg d x = some v) :
    Den defs reg (.q #[.s "CONS", f, g, e, d]) x = some (.q #[y, z, w, v]) := by
  have := eS hd.base (reg := reg) [f, g, e, d] x
  simpa [h, k, l, o] using this

theorem six {f g e d c b x y z w v u t : V} (h : Den defs reg f x = some y) (k : Den defs reg g x = some z)
    (l : Den defs reg e x = some w) (o : Den defs reg d x = some v) (p : Den defs reg c x = some u) (q : Den defs reg b x = some t) :
    Den defs reg (.q #[.s "CONS", f, g, e, d, c, b]) x = some (.q #[y, z, w, v, u, t]) := by
  have := eS hd.base (reg := reg) [f, g, e, d, c, b] x
  simpa [h, k, l, o, p, q] using this

theorem const (c x : V) : Den defs reg (.q #[.s "CONST", c]) x = some c := eK hd.base c x

theorem when {p f g x y : V} (b : Bool) (h : Den defs reg p x = some (Mu.tv b))
    (t : b = true → Den defs reg f x = some y) (e : b = false → Den defs reg g x = some y) :
    Den defs reg (.q #[.s "COND", p, f, g]) x = some y := by
  rw [eIf hd.base, h]
  cases b
  · simpa [Mu.tv, Mu.F, isT] using e rfl
  · simpa [Mu.tv, Mu.T, isT] using t rfl

omit hd in
theorem one (a : V) (l : List V) : Den defs reg (.n 1) (.q (a :: l).toArray) = some a := by
  rw [eN]; exact sel_v (a :: l) 0 (by simp)
omit hd in
theorem two (a b : V) (l : List V) : Den defs reg (.n 2) (.q (a :: b :: l).toArray) = some b := by
  rw [eN]; exact sel_v (a :: b :: l) 1 (by simp)
omit hd in
theorem third (a b c : V) (l : List V) : Den defs reg (.n 3) (.q (a :: b :: c :: l).toArray) = some c := by
  rw [eN]; exact sel_v (a :: b :: c :: l) 2 (by simp)

omit hd in
theorem nth (l : List V) (i : Nat) (h : i < l.length) : Den defs reg (.n ((i + 1 : Nat) : Int)) (.q l.toArray) = some l[i] := by
  rw [eN]; exact sel_v l i h

theorem lt0 (m : Int) {f x : V} (h : Den defs reg f x = some (.n m)) :
    Den defs reg (.q #[.s "COMP", .s "lt", .q #[.s "CONS", f, .q #[.s "CONST", .n 0]]]) x = some (Mu.tv (decide (m < 0))) :=
  run2 hd (both hd h (const hd _ _)) (Den_lt_n hd.toDedupDefs _ _)

/-- A number without its sign; the greatest for the least, whose own the mu doesn't hold. -/
theorem Den_absolute (m : Int) : Den defs reg (.s "dec:abs") (.n m) = some (.n (if m < MIN + 1 then MAX else m.natAbs)) := by
  rw [Den_def defs reg hd.abs]
  refine when hd (decide (m < 0)) (lt0 hd m (eId hd.base _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    refine when hd (decide (m < -9223372036854775807)) (run2 hd (both hd (eId hd.base _) (const hd _ _)) (Den_lt_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      rw [ite_eq_left (by simp only [MIN]; omega)]; exact const hd _ _
    · have c := of_decide_eq_false c
      rw [ite_eq_right (by simp only [MIN]; omega)]
      have n := Den_minus hd.toDedupDefs (reg := reg) 0 m (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (0 : Int) - m = m.natAbs by omega] at n
      exact run2 hd (both hd (const hd _ _) (eId hd.base _)) n
  · have b := of_decide_eq_false b
    rw [ite_eq_right (by simp only [MIN]; omega), show ((m.natAbs : Nat) : Int) = m by omega]; exact eId hd.base _

theorem Den_abs (m : Int) (h : MIN < m) : Den defs reg (.s "dec:abs") (.n m) = some (.n m.natAbs) := by
  rw [Den_absolute hd, ite_eq_right (by omega)]

omit hd in
/-- A tenth of a number that the mu holds. -/
theorem tenth {m : Int} (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) : MIN < m.tdiv 10 ∧ m.tdiv 10 ≤ MAX := by
  rw [tdiv_eq]; simp only [MIN, MAX] at *; split <;> omega

/-- The last digit of a number, with its sign. -/
theorem Den_mod10 (m : Int) (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) :
    Den defs reg (.s "dec:mod10") (.n m) = some (.n (m.tmod 10)) := by
  rw [Den_def defs reg hd.mod10]
  have hb := tenth h₁ h₂
  have hq := Den_over hd (reg := reg) m 10 (by omega) (Int.le_of_lt hb.1) hb.2
  have e : m.tdiv 10 * 10 = m - m.tmod 10 := by rw [tdiv_eq, tmod_eq]; split <;> omega
  have he : MIN < m - m.tmod 10 ∧ m - m.tmod 10 ≤ MAX ∧ MIN ≤ m.tmod 10 ∧ m.tmod 10 ≤ MAX := by
    rw [tmod_eq]; simp only [MIN, MAX] at *; split <;> omega
  have ht := Den_times hd (reg := reg) (m.tdiv 10) 10 (by rw [e]; omega) (by rw [e]; exact he.2.1)
  have hs := Den_minus hd.toDedupDefs (reg := reg) m (m.tdiv 10 * 10) (by rw [e]; omega) (by rw [e]; omega)
  rw [show m - m.tdiv 10 * 10 = m.tmod 10 by omega] at hs
  exact run2 hd (both hd (eId hd.base _) (run2 hd (both hd (run2 hd (both hd (eId hd.base _) (const hd _ _)) hq) (const hd _ _)) ht)) hs

/-- dec:ten_pow is the power of ten, where the mu holds it. -/
theorem Den_ten_pow (n : Nat) (h : n ≤ 18) : Den defs reg (.s "dec:ten_pow") (.n n) = some (.n (10 ^ n : Nat)) := by
  have run : ∀ (n : Nat) (p : Nat), n ≤ 18 → p * 10 ^ n ≤ 10 ^ 18 →
      Den defs reg (lam% S(A("WHILE"), S(A("COMP"), A("gt"), S(A("CONS"), N(2), K(N(0)))),
        S(A("CONS"), S(A("COMP"), A("*"), S(A("CONS"), N(1), K(N(10)))), S(A("COMP"), A("-"), S(A("CONS"), N(2), K(N(1)))))))
        (.q #[.n p, .n n]) = some (.q #[.n (p * 10 ^ n : Nat), .n 0]) := by
    intro n
    induction n with
    | zero =>
      intro p _ _
      rw [W_stop hd.while_ (b := Mu.tv false) (run2 hd (both hd (two _ _ []) (const hd _ _)) (Den_gt_i hd _ _)) rfl]
      simp
    | succ n ih =>
      intro p hn hp
      have hp' : p * 10 * 10 ^ n ≤ 10 ^ 18 := by rw [Nat.mul_assoc, ← Nat.pow_succ']; exact hp
      have h1 : p * 10 ≤ 10 ^ 18 := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) hp'
      have ht := Den_times hd (reg := reg) p 10 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      have hs := Den_minus hd.toDedupDefs (reg := reg) ((n + 1 : Nat) : Int) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show ((p : Int) * 10) = ((p * 10 : Nat) : Int) by omega] at ht
      rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega] at hs
      rw [W_step hd.while_ (b := Mu.tv true) (y := .q #[.n ((p * 10 : Nat) : Int), .n n]) ?_ rfl
        (both hd (run2 hd (both hd (one _ [_]) (const hd _ _)) ht) (run2 hd (both hd (two _ _ []) (const hd _ _)) hs)),
        ih _ (by omega) hp', Nat.mul_assoc, ← Nat.pow_succ']
      have hg := run2 hd (both hd (two (.n p) (.n ((n + 1 : Nat) : Int)) []) (const hd (.n 0) _)) (Den_gt_i hd (reg := reg) _ _)
      rwa [show decide ((0 : Int) < ((n + 1 : Nat) : Int)) = true by simp] at hg
  rw [Den_def defs reg hd.ten_pow]
  have := run n 1 h (by rw [Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) h)
  rw [Nat.one_mul] at this
  exact run3 hd (both hd (const hd _ _) (eId hd.base _)) this (one _ [_])

/-! ### A decimal without the zeros at its end -/

def trimF : V := lam% S(A("WHILE"), S(A("COMP"), A("and"), S(A("CONS"), S(A("COMP"), A("gt"), S(A("CONS"), N(2), K(N(0)))),
  S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("dec:mod10"), N(1)), K(N(0)))))),
  S(A("CONS"), S(A("COMP"), A("/"), S(A("CONS"), N(1), K(N(10)))), S(A("COMP"), A("-"), S(A("CONS"), N(2), K(N(1))))))

theorem trim_test (m : Int) (s : Nat) (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) :
    Den defs reg (lam% S(A("COMP"), A("and"), S(A("CONS"), S(A("COMP"), A("gt"), S(A("CONS"), N(2), K(N(0)))),
      S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("dec:mod10"), N(1)), K(N(0)))))))
      (.q #[.n m, .n s]) = some (Mu.tv (decide (0 < (s : Int)) && veq (.n (m.tmod 10)) (.n 0))) :=
  run2 hd (both hd (run2 hd (both hd (two _ _ []) (const hd _ _)) (Den_gt_i hd _ _))
    (run2 hd (both hd (run2 hd (one _ [_]) (Den_mod10 hd m h₁ h₂)) (const hd _ _)) (Den_eq_v hd.toDedupDefs _ _)))
    (Den_and_v hd.toDedupDefs _ _)

theorem Den_trim (s : Nat) (hs : s < 2 ^ 62) : ∀ m : Int, MIN ≤ m → m ≤ MAX →
    Den defs reg trimF (.q #[.n m, .n s]) = some (.q #[.n (trim m s).1, .n (trim m s).2]) := by
  induction s with
  | zero =>
    intro m h₁ h₂
    exact W_stop hd.while_ (b := Mu.tv false) (trim_test hd m 0 h₁ h₂) rfl
  | succ s ih =>
    intro m h₁ h₂
    have ht := trim_test hd (reg := reg) m (s + 1) h₁ h₂
    rw [show decide ((0 : Int) < ((s + 1 : Nat) : Int)) = true by simp, Bool.true_and] at ht
    by_cases hm : m.tmod 10 = 0
    · rw [hm, show veq (.n 0) (.n 0) = true by rw [veq_iff]] at ht
      have hb := tenth h₁ h₂
      have hn := Den_minus hd.toDedupDefs (reg := reg) ((s + 1 : Nat) : Int) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show ((s + 1 : Nat) : Int) - 1 = (s : Int) by omega] at hn
      have hg := both hd (run2 hd (both hd (one (.n m) [.n ((s + 1 : Nat) : Int)]) (const hd (.n 10) _))
        (Den_over hd (reg := reg) m 10 (by omega) (Int.le_of_lt hb.1) hb.2))
        (run2 hd (both hd (two (.n m) (.n ((s + 1 : Nat) : Int)) []) (const hd (.n 1) _)) hn)
      rw [show trim m (s + 1) = trim (m.tdiv 10) s by simp [trim, hm]]
      exact (W_step hd.while_ ht rfl hg).trans (ih (by omega) _ (Int.le_of_lt hb.1) hb.2)
    · rw [show veq (.n (m.tmod 10)) (.n 0) = false by
        cases h : veq (.n (m.tmod 10)) (.n 0) with
        | false => rfl
        | true => rw [veq_iff] at h; injection h with h; exact absurd h hm] at ht
      rw [show trim m (s + 1) = (m, s + 1) by simp [trim, hm]]
      exact W_stop hd.while_ ht rfl

/-- dec:mk makes of m units of 10^-s the decimal without the zeros at its end. -/
theorem Den_mk (m : Int) (s : Nat) (hs : s < 2 ^ 62) (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) :
    Den defs reg (.s "dec:mk") (.q #[.n m, .n s]) = some (obj (trim m s)) := by
  rw [Den_def defs reg hd.made]
  exact run2 hd (both hd (const hd _ _) (Den_trim hd s hs m h₁ h₂)) (Den_apndl_v hd.toDedupDefs _ [_, _])

/-! ### Rounding -/

theorem Den_mod (a b : Nat) (hb : 0 < b) (ha : (a : Int) ≤ MAX) :
    Den defs reg (.s "dec:mod") (.q #[.n a, .n b]) = some (.n (a % b : Nat)) := by
  rw [Den_def defs reg hd.mod]
  have hq : (a : Int).tdiv b = ((a / b : Nat) : Int) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  have h0 : (0 : Int) ≤ ((a / b : Nat) : Int) := Int.natCast_nonneg _
  have h1 : a / b ≤ a := Nat.div_le_self a b
  have h2 : a / b * b ≤ a := Nat.div_mul_le_self a b
  have h3 : a / b * b + a % b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have d := Den_over hd (reg := reg) a b (by omega) (by rw [hq]; simp only [MIN]; omega) (by rw [hq]; omega)
  rw [hq] at d
  have m := Den_times hd (reg := reg) ((a / b : Nat) : Int) b (by simp only [MIN]; rw [← Int.natCast_mul]; omega)
    (by rw [← Int.natCast_mul]; omega)
  rw [← Int.natCast_mul] at m
  have s := Den_minus hd.toDedupDefs (reg := reg) a ((a / b * b : Nat) : Int) (by simp only [MIN]; omega) (by omega)
  rw [show (a : Int) - ((a / b * b : Nat) : Int) = ((a % b : Nat) : Int) by omega] at s
  exact run2 hd (both hd (one _ [_]) (run2 hd (both hd (run2 hd (both hd (one _ [_]) (two _ _ [])) d) (two _ _ [])) m)) s

omit hd in
/-- One digit more than are kept says which way a number rounds. -/
theorem up_digit (m p : Nat) (hp : 0 < p) :
    m / p / 10 + (if 5 ≤ m / p % 10 then 1 else 0) = m / (p * 10) + (if p * 10 ≤ 2 * (m % (p * 10)) then 1 else 0) := by
  have e := Nat.div_add_mod m (p * 10)
  have hv := Nat.mod_lt m (show 0 < p * 10 by omega)
  generalize m / (p * 10) = u at *
  generalize m % (p * 10) = v at *
  subst e
  have h1 : (p * 10 * u + v) / p = 10 * u + v / p := by rw [Nat.mul_assoc, Nat.mul_add_div hp]
  have h3 : v / p < 10 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
  have h4 : 5 ≤ v / p ↔ p * 10 ≤ 2 * v := by rw [Nat.le_div_iff_mul_le hp]; omega
  rw [h1]
  generalize v / p = w at *
  rw [show (10 * u + w) / 10 = u by omega, show (10 * u + w) % 10 = w by omega]
  by_cases c : 5 ≤ w
  · rw [ite_eq_left c, ite_eq_left (h4.mp c)]
  · rw [ite_eq_right c, ite_eq_right fun z => c (h4.mpr z)]

theorem Den_up (x : Nat) (hx : x < 2 ^ 63) :
    Den defs reg (.s "dec:up") (.n x) = some (.n (x / 10 + (if 5 ≤ x % 10 then 1 else 0) : Nat)) := by
  rw [Den_def defs reg hd.up]
  have hdiv := Den_over hd (reg := reg) x 10 (by omega)
  rw [show (x : Int).tdiv 10 = ((x / 10 : Nat) : Int) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl] at hdiv
  have hm := Den_mod10 hd (reg := reg) (x : Int) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [show (x : Int).tmod 10 = ((x % 10 : Nat) : Int) by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; rfl] at hm
  have hup : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("ge"), S(A("CONS"), A("dec:mod10"), K(N(5)))), K(N(1)), K(N(0)))) (.n x) =
      some (.n ((if 5 ≤ x % 10 then 1 else 0 : Nat) : Int)) := by
    refine when hd _ (run2 hd (both hd hm (const hd (.n 5) _)) (Den_ge_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      rw [ite_eq_left (by omega)]; exact const hd _ _
    · have c := of_decide_eq_false c
      rw [ite_eq_right (by omega)]; exact const hd _ _
  have hs := Den_plus hd.toDedupDefs (reg := reg) ((x / 10 : Nat) : Int) ((if 5 ≤ x % 10 then 1 else 0 : Nat) : Int)
    (by simp only [MIN]; omega) (by simp only [MAX]; split <;> omega)
  rw [← Int.natCast_add] at hs
  exact run2 hd (both hd (run2 hd (both hd (eId hd.base _) (const hd (.n 10) _)) (hdiv (by simp only [MIN]; omega) (by simp only [MAX]; omega))) hup) hs

theorem Den_half2 (m : Int) (k : Nat) (h₁ : MIN < m) (h₂ : m ≤ MAX) :
    Den defs reg (.s "dec:half2") (.q #[.n m, .n (10 ^ k : Nat)]) = some (.n (halved m (k + 1))) := by
  rw [Den_def defs reg hd.half2]
  have hp : 0 < 10 ^ k := Nat.pow_pos (by omega)
  have hm : (m.natAbs : Int) ≤ MAX := by simp only [MIN, MAX] at *; omega
  have hd1 := up_digit m.natAbs (10 ^ k) hp
  rw [← Nat.pow_succ] at hd1
  have hle : m.natAbs / 10 ^ k ≤ m.natAbs := Nat.div_le_self _ _
  have hdiv := Den_over hd (reg := reg) m.natAbs (10 ^ k : Nat) (by omega)
  rw [show (m.natAbs : Int).tdiv (10 ^ k : Nat) = ((m.natAbs / 10 ^ k : Nat) : Int) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl] at hdiv
  generalize hx : m.natAbs / 10 ^ k = x at *
  have hx63 : x < 2 ^ 63 := by simp only [MAX] at hm; omega
  have hin := both hd (one (.n m) [.n (10 ^ k : Nat)]) (run3 hd (both hd (run2 hd (one _ [_]) (Den_abs hd m h₁)) (two _ _ []))
    (hdiv (by simp only [MIN]; omega) (by simp only [MAX]; omega)) (Den_up hd x hx63))
  have hv : halved m (k + 1) = if m < 0 then -((x / 10 + (if 5 ≤ x % 10 then 1 else 0) : Nat) : Int) else ((x / 10 + (if 5 ≤ x % 10 then 1 else 0) : Nat) : Int) := by
    rw [hd1]; rfl
  have hb : x / 10 + (if 5 ≤ x % 10 then 1 else 0) ≤ 10 ^ 18 := by split <;> omega
  rw [hv]
  generalize (x / 10 + (if 5 ≤ x % 10 then 1 else 0) : Nat) = v at *
  refine run2 hd hin (when hd (decide (m < 0)) (lt0 hd m (one _ [_])) (fun b => ?_) fun b => ?_)
  · rw [ite_eq_left (of_decide_eq_true b)]
    have hn := Den_minus hd.toDedupDefs (reg := reg) 0 v (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [Int.zero_sub] at hn
    exact run2 hd (both hd (const hd _ _) (two _ _ [])) hn
  · rw [ite_eq_right (of_decide_eq_false b)]; exact two _ _ []

/-- dec:half is a number over ten to the k, to the nearest. -/
theorem Den_half (m : Int) (k : Nat) (h₁ : MIN < m) (h₂ : m ≤ MAX) (hk : k < 2 ^ 62) :
    Den defs reg (.s "dec:half") (.q #[.n m, .n k]) = some (.n (halved m k)) := by
  rw [Den_def defs reg hd.half]
  refine when hd (decide ((k : Int) ≤ 0)) (run2 hd (both hd (two _ _ []) (const hd _ _)) (Den_le_n hd.toDedupDefs _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [show k = 0 by omega, halved_zero]
    exact one _ [_]
  · have b := of_decide_eq_false b
    refine when hd (decide ((19 : Int) < k)) (run2 hd (both hd (two _ _ []) (const hd _ _)) (Den_gt_i hd _ _)) (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      have hp : 10 ^ 20 ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hm : m.natAbs < 2 ^ 63 := by simp only [MIN, MAX] at *; omega
      have hz : halved m k = 0 := by
        simp only [halved]
        rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hn : ¬ 10 ^ k ≤ 2 * m.natAbs := by omega
        simp [hn]
      rw [hz]; exact const hd _ _
    · have c := of_decide_eq_false c
      have hn := Den_minus hd.toDedupDefs (reg := reg) k 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (k : Int) - 1 = ((k - 1 : Nat) : Int) by omega] at hn
      have h := Den_half2 hd (reg := reg) m (k - 1) h₁ h₂
      rw [show k - 1 + 1 = k by omega] at h
      exact run2 hd (both hd (one _ [_]) (run2 hd (run2 hd (both hd (two _ _ []) (const hd _ _)) hn) (Den_ten_pow hd (k - 1) (by omega)))) h

/-- A whole number as text, the characters of it, and how many they are. -/
theorem written (n : Nat) : ∃ y z, Den defs reg (.s "system:numtext") (.n n) = some y ∧ Den defs reg (.s "chars") y = some z ∧
    Den defs reg (.s "length") z = some (.n (digits (n : Int))) := by
  refine ⟨_, _, ?_, Den_chars hd.toDedupDefs (reg := reg) (toString n), ?_⟩
  · rw [Den_def defs reg hd.numtext]
    have := Den_implode hd.toDedupDefs (reg := reg) "" [.n n] (by simp [isAtomV])
    simp only [List.map_cons, List.map_nil, txt, String.intercalate_singleton] at this
    exact run2 hd (both hd (const hd _ _) (single hd (eId hd.base _))) this
  · have hl := Den_length_v hd.toDedupDefs (reg := reg) ((toString n).toList.map fun c => V.s (String.singleton c))
    rw [List.length_map, show (toString n).toList = Nat.toDigits 10 n from Nat.toList_repr] at hl
    rw [show (toString n).toList = Nat.toDigits 10 n from Nat.toList_repr]
    exact hl

/-- How many digits a number is written with. -/
theorem Den_digits (m : Int) (h : MIN < m) :
    Den defs reg (.s "dec:digits") (.n m) = some (.n (digits m)) := by
  rw [Den_def defs reg hd.digits]
  obtain ⟨y, z, h1, h2, h3⟩ := written hd (reg := reg) m.natAbs
  exact run4 hd (Den_abs hd m h) h1 h2 h3

theorem Den_r14b_up (m : Int) (j : Nat) (hj : 0 < j) (h : j ≤ 4) (hm : m.natAbs ≤ 10 ^ 14) :
    Den defs reg (.s "dec:r14b") (.q #[.n m, .n (-(j : Int))]) = some (.q #[.n (m * 10 ^ j), .n 0]) := by
  rw [Den_def defs reg hd.r14b]
  have hp : (10 ^ j : Nat) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by omega) h
  have hb : (m * (10 ^ j : Nat)).natAbs ≤ 10 ^ 18 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.mul_le_mul hm hp) (by decide)
  have hs := Den_minus hd.toDedupDefs (reg := reg) 0 (-(j : Int)) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [show 0 - -(j : Int) = (j : Int) by omega] at hs
  have ht := Den_times hd (reg := reg) m (10 ^ j : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [show m * ((10 ^ j : Nat) : Int) = m * 10 ^ j by rw [Int.natCast_pow]; rfl] at ht
  refine when hd (decide (-(j : Int) < 0)) (lt0 hd _ (two _ _ [])) (fun _ => ?_) fun b => absurd (of_decide_eq_false b) (by omega)
  exact both hd (run2 hd (both hd (one _ [_]) (run2 hd (run2 hd (both hd (const hd _ _) (two _ _ [])) hs) (Den_ten_pow hd j (by omega)))) ht) (const hd _ _)

theorem Den_r14b (m : Int) (s : Nat) : Den defs reg (.s "dec:r14b") (.q #[.n m, .n s]) = some (.q #[.n m, .n s]) := by
  rw [Den_def defs reg hd.r14b]
  refine when hd (decide ((s : Int) < 0)) (lt0 hd _ (two _ _ [])) (fun b => absurd (of_decide_eq_true b) (by omega)) fun _ => ?_
  exact eId hd.base _

/-- dec:r14 rounds to fourteen digits. -/
theorem Den_r14 (m : Int) (s : Nat) (hm : m.natAbs < 10 ^ 18) (hs : s < 2 ^ 62) :
    Den defs reg (.s "dec:r14") (.q #[.n m, .n s]) = some (.q #[.n (round14 m s).1, .n (round14 m s).2]) := by
  have h₁ : MIN < m := by simp only [MIN]; omega
  have h18 : digits m ≤ 18 := (digits_le m (by omega)).mpr hm
  rw [Den_def defs reg hd.r14]
  have hdg : Den defs reg (lam% S(A("COMP"), A("dec:digits"), N(1))) (.q #[.n m, .n s]) = some (.n (digits m)) :=
    run2 hd (one _ [_]) (Den_digits hd m h₁)
  by_cases h : 14 < digits m
  · have hk := Den_minus hd.toDedupDefs (reg := reg) (digits m) 14 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show (digits m : Int) - 14 = ((digits m - 14 : Nat) : Int) by omega] at hk
    have hkk := run2 hd (both hd hdg (const hd (.n 14) _)) hk
    have hc := Den_minus hd.toDedupDefs (reg := reg) s ((digits m - 14 : Nat) : Int) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have hl : (halved m (digits m - 14)).natAbs ≤ 10 ^ 14 := halved_le (by
      rw [show digits m - 14 + 14 = digits m by omega]; exact (digits_le m (by omega)).mp (Nat.le_refl _))
    refine run2 hd (when hd (decide ((14 : Int) < digits m)) (run2 hd (both hd hdg (const hd _ _)) (Den_gt_i hd _ _)) (fun _ => both hd
      (run2 hd (both hd (one _ [_]) hkk) (Den_half hd m _ (by simp only [MIN]; omega) (by simp only [MAX]; omega) (by omega))) (run2 hd (both hd (two _ _ []) hkk) hc))
      fun b => absurd (of_decide_eq_false b) (by omega)) ?_
    by_cases hle : digits m - 14 ≤ s
    · rw [show (s : Int) - ((digits m - 14 : Nat) : Int) = ((s - (digits m - 14) : Nat) : Int) by omega]
      simp only [round14, hle, ite_true]
      exact Den_r14b hd _ _
    · rw [show (s : Int) - ((digits m - 14 : Nat) : Int) = -((digits m - 14 - s : Nat) : Int) by omega]
      simp only [round14, hle, ite_false]
      exact Den_r14b_up hd _ _ (by omega) (by omega) hl
  · refine run2 hd (when hd (decide ((14 : Int) < digits m)) (run2 hd (both hd hdg (const hd _ _)) (Den_gt_i hd _ _))
      (fun b => absurd (of_decide_eq_true b) (by omega)) fun _ => eId hd.base _) ?_
    have hz : digits m - 14 = 0 := by omega
    simp only [round14, hz, Nat.zero_le, ite_true, halved_zero, Nat.sub_zero]
    exact Den_r14b hd _ _

end prims

/-- m units of 10^-s as an operation takes them: with at most fourteen digits, and 10^14 itself as 10^13 tens. -/
def kept (d : Int × Nat) : Int × Nat :=
  let r := round14 d.1 d.2
  if r.1.natAbs = 10 ^ 14 ∧ 0 < r.2 then (r.1.tdiv 10, r.2 - 1) else r

/-- Of a number with at most eighteen digits before the point. -/
theorem round14_top (m : Int) (s : Nat) (hm : m.natAbs < 10 ^ (s + 18)) :
    (round14 m s).1.natAbs ≤ 10 ^ 18 ∧ (round14 m s).2 ≤ s ∧ (0 < (round14 m s).2 → (round14 m s).1.natAbs ≤ 10 ^ 14) := by
  have h18 : digits m ≤ s + 18 := (digits_le m (by omega)).mpr hm
  have hl : (halved m (digits m - 14)).natAbs ≤ 10 ^ 14 := halved_le ((digits_le m (by omega)).mp (by omega))
  unfold round14
  split
  · exact ⟨Nat.le_trans hl (by decide), by simp, fun _ => hl⟩
  · refine ⟨?_, by simp, fun h => absurd h (by simp)⟩
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_trans (Nat.mul_le_mul hl (Nat.pow_le_pow_right (n := 10) (by omega) (show digits m - 14 - s ≤ 4 by omega))) (by decide)

theorem round14_le (m : Int) (s : Nat) (hm : m.natAbs < 10 ^ 18) :
    (round14 m s).1.natAbs ≤ 10 ^ 18 ∧ (round14 m s).2 ≤ s ∧ (0 < (round14 m s).2 → (round14 m s).1.natAbs ≤ 10 ^ 14) :=
  round14_top m s (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))

theorem trim_le (s : Nat) : ∀ m : Int, (trim m s).1.natAbs ≤ m.natAbs ∧ (trim m s).2 ≤ s := by
  induction s with
  | zero => intro m; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ s ih =>
    intro m
    unfold trim
    split
    · have := ih (m.tdiv 10)
      have h : (m.tdiv 10).natAbs ≤ m.natAbs := by rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
      omega
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩

section prims
variable {defs : Defs} {reg : Reg} (hd : DecDefs defs)
include hd

theorem Den_op14 (m : Int) (s : Nat) (hm : m.natAbs < 10 ^ 18) (hs : s < 2 ^ 62) :
    Den defs reg (.s "dec:op14") (obj (m, s)) = some (obj (kept (m, s))) := by
  obtain ⟨b1, b2, b3⟩ := round14_le m s hm
  have hr := Den_r14 hd (reg := reg) m s hm hs
  rw [Den_def defs reg hd.op14]
  have hb : Den defs reg (.s "dec:op14b") (.q #[.n (round14 m s).1, .n (round14 m s).2]) =
      some (.q #[.n (kept (m, s)).1, .n (kept (m, s)).2]) := by
    rw [Den_def defs reg hd.op14b]
    simp only [kept]
    generalize round14 m s = r at *
    obtain ⟨a, b⟩ := r
    simp only at *
    have a1 : MIN < a := by simp only [MIN]; omega
    have a2 : a ≤ MAX := by simp only [MAX]; omega
    have h := run2 hd (both hd (run2 hd (both hd (run2 hd (one (.n a) [.n b]) (Den_abs hd a a1)) (const hd (.n 100000000000000) _))
      (Den_eq_v hd.toDedupDefs _ _)) (run2 hd (both hd (two (.n a) (.n b) []) (const hd (.n 0) _)) (Den_gt_i hd (reg := reg) _ _)))
      (Den_and_v hd.toDedupDefs _ _)
    refine when hd _ h (fun c => ?_) fun c => ?_
    · rw [Bool.and_eq_true, veq_iff, decide_eq_true_eq] at c
      obtain ⟨c1, c2⟩ := c
      injection c1 with c1
      have hc : a.natAbs = 10 ^ 14 ∧ 0 < b := ⟨by omega, by omega⟩
      rw [ite_eq_left hc]
      have tb := tdiv_bounds (b := 10) a1 a2
      have hn := Den_minus hd.toDedupDefs (reg := reg) b 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (b : Int) - 1 = ((b - 1 : Nat) : Int) by omega] at hn
      exact both hd (run2 hd (both hd (one _ [_]) (const hd _ _)) (Den_over hd a 10 (by omega) (Int.le_of_lt tb.1) tb.2))
        (run2 hd (both hd (two _ _ []) (const hd _ _)) hn)
    · have hc : ¬ (a.natAbs = 10 ^ 14 ∧ 0 < b) := fun ⟨c1, c2⟩ => by
        rw [show (a.natAbs : Int) = 100000000000000 by omega, (veq_iff _ _).mpr rfl, decide_eq_true (by omega)] at c
        exact absurd c (by decide)
      rw [ite_eq_right hc]
      exact eId hd.base _
  exact run2 hd (both hd (const hd _ _) (run3 hd (both hd (two _ _ [_]) (third _ _ _ [])) hr hb)) (Den_apndl_v hd.toDedupDefs _ [_, _])

end prims

/-- A decimal that the mu adds: fewer than nineteen digits, no more than fourteen of them before the point. -/
def Fits (d : Int × Nat) : Prop := d.1.natAbs < 10 ^ 18 ∧ d.1.natAbs < 10 ^ (d.2 + 14) ∧ d.2 < 2 ^ 62

theorem kept_le {d : Int × Nat} (h : Fits d) : (kept d).1.natAbs ≤ 10 ^ 14 ∧ (kept d).2 ≤ d.2 := by
  obtain ⟨m, s⟩ := d
  obtain ⟨h1, h2, h3⟩ := h
  simp only at *
  have hk : digits m ≤ s + 14 := (digits_le m (by omega)).mpr h2
  have hl : (halved m (digits m - 14)).natAbs ≤ 10 ^ 14 := halved_le ((digits_le m (by omega)).mp (by omega))
  have hr : round14 m s = (halved m (digits m - 14), s - (digits m - 14)) := by
    unfold round14; rw [ite_eq_left (by omega)]
  simp only [kept, hr]
  split
  · have := Int.natAbs_tdiv_le_natAbs (halved m (digits m - 14)) 10
    exact ⟨by omega, by simp only; omega⟩
  · exact ⟨hl, by simp only; omega⟩

theorem digits_kept {d : Int × Nat} (h : Fits d) : digits (kept d).1 ≤ 15 :=
  (digits_le _ (by omega)).mpr (Nat.lt_of_le_of_lt (kept_le h).1 (by decide))

/-- The scale in which two decimals are added: the finer of the two, where neither needs more than fifteen digits. -/
def scale (a b : Int × Nat) : Nat := min (min (max a.2 b.2) (a.2 + 15 - digits a.1)) (b.2 + 15 - digits b.1)

section prims
variable {defs : Defs} {reg : Reg} (hd : DecDefs defs)
include hd

/-- The sum of two operands to fourteen digits: one of them where the other is 0, and otherwise what the two are in the
scale they share, added. -/
def summed (a b : Int × Nat) : Int × Nat :=
  if a.1 = 0 then trim b.1 b.2 else if b.1 = 0 then trim a.1 a.2 else
    let r := round14 (scaleTo a.1 a.2 (scale a b) + scaleTo b.1 b.2 (scale a b)) (scale a b)
    trim r.1 r.2

/-- The sum of two decimals: of what an operation takes of each. -/
def added (a b : Int × Nat) : Int × Nat := summed (kept a) (kept b)

/-- Their difference. -/
def taken (a b : Int × Nat) : Int × Nat := summed (kept a) (-(kept b).1, (kept b).2)

theorem Den_min (a b : Int) : Den defs reg (.s "dec:min") (.q #[.n a, .n b]) = some (.n (min a b)) := by
  rw [Den_def defs reg hd.least]
  refine when hd (decide (a < b)) (run2 hd (both hd (one _ [_]) (two _ _ [])) (Den_lt_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    rw [show min a b = a by omega]; exact one _ [_]
  · have c := of_decide_eq_false c
    rw [show min a b = b by omega]; exact two _ _ []

theorem Den_scale (a b : Int × Nat) (ha : MIN < a.1) (hb : MIN < b.1) (hs : a.2 < 2 ^ 62) (ht : b.2 < 2 ^ 62)
    (da : digits a.1 ≤ 15) (db : digits b.1 ≤ 15) :
    Den defs reg (.s "dec:scale14") (.q #[obj a, obj b]) = some (.n (scale a b)) := by
  obtain ⟨m, s⟩ := a
  obtain ⟨n, t⟩ := b
  simp only at *
  rw [Den_def defs reg hd.scale14]
  have a2 := run2 hd (reg := reg) (one (obj (m, s)) [obj (n, t)]) (two (.s "decimal") (.n m) [.n (s : Int)])
  have a3 := run2 hd (reg := reg) (one (obj (m, s)) [obj (n, t)]) (third (.s "decimal") (.n m) (.n (s : Int)) [])
  have b2 := run2 hd (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (two (.s "decimal") (.n n) [.n (t : Int)])
  have b3 := run2 hd (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (third (.s "decimal") (.n n) (.n (t : Int)) [])
  have hmax : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("lt"), S(A("CONS"), S(A("COMP"), N(3), N(1)), S(A("COMP"), N(3), N(2)))),
      S(A("COMP"), N(3), N(2)), S(A("COMP"), N(3), N(1)))) (.q #[obj (m, s), obj (n, t)]) = some (.n (max s t : Nat)) := by
    refine when hd (decide ((s : Int) < t)) (run2 hd (both hd a3 b3) (Den_lt_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      rw [show max s t = t by omega]; exact b3
    · have c := of_decide_eq_false c
      rw [show max s t = s by omega]; exact a3
  have room : ∀ (k : Int) (r : Nat) (f g x : V), MIN < k → r < 2 ^ 62 → digits k ≤ 15 → Den defs reg f x = some (.n r) →
      Den defs reg g x = some (.n k) → Den defs reg (.q #[.s "COMP", .s "-", .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS", f, .q #[.s "CONST", .n 15]]],
        .q #[.s "COMP", .s "dec:digits", g]]]) x = some (.n (r + 15 - digits k : Nat)) := by
    intro k r f g x hk hr dk hf hg
    have hp := Den_plus hd.toDedupDefs (reg := reg) r 15 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have hm := Den_minus hd.toDedupDefs (reg := reg) ((r : Int) + 15) (digits k) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show (r : Int) + 15 - digits k = ((r + 15 - digits k : Nat) : Int) by omega] at hm
    exact run2 hd (both hd (run2 hd (both hd hf (const hd _ _)) hp) (run2 hd hg (Den_digits hd k hk))) hm
  have h1 := Den_min hd (reg := reg) (max s t : Nat) (s + 15 - digits m : Nat)
  have h2 := Den_min hd (reg := reg) (min ((max s t : Nat) : Int) (s + 15 - digits m : Nat)) (t + 15 - digits n : Nat)
  rw [show min (min ((max s t : Nat) : Int) (s + 15 - digits m : Nat)) (t + 15 - digits n : Nat) = ((scale (m, s) (n, t) : Nat) : Int) by
    simp only [scale]; omega] at h2
  exact run2 hd (both hd (run2 hd (both hd hmax (room m s _ _ _ ha hs da a3 a2)) h1) (room n t _ _ _ hb ht db b3 b2)) h2

theorem Den_at (m : Int) (s t : Nat) (hm : m.natAbs < 10 ^ 18) (h : s ≤ t → t - s ≤ 18 ∧ m.natAbs * 10 ^ (t - s) ≤ 10 ^ 18)
    (ht : t < 2 ^ 62 + 16) (hs : s < 2 ^ 62) :
    Den defs reg (.s "dec:at") (.q #[.n m, .n s, .n t]) = some (.n (scaleTo m s t)) := by
  rw [Den_def defs reg hd.scaled]
  refine when hd (decide ((s : Int) ≤ t)) (run2 hd (both hd (two _ _ [_]) (third _ _ _ [])) (Den_le_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c : s ≤ t := by have := of_decide_eq_true c; omega
    obtain ⟨h1, h2⟩ := h c
    have hn := Den_minus hd.toDedupDefs (reg := reg) t s (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show (t : Int) - s = ((t - s : Nat) : Int) by omega] at hn
    have hb : (m * (10 ^ (t - s) : Nat)).natAbs ≤ 10 ^ 18 := by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact h2
    have ht := Den_times hd (reg := reg) m (10 ^ (t - s) : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show m * ((10 ^ (t - s) : Nat) : Int) = scaleTo m s t by simp only [scaleTo, c, ite_true, Int.natCast_pow]; rfl] at ht
    exact run2 hd (both hd (one _ [_, _]) (run2 hd (run2 hd (both hd (third _ _ _ []) (two _ _ [_])) hn) (Den_ten_pow hd _ h1))) ht
  · have c : ¬ s ≤ t := by have := of_decide_eq_false c; omega
    have hn := Den_minus hd.toDedupDefs (reg := reg) s t (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show (s : Int) - t = ((s - t : Nat) : Int) by omega] at hn
    rw [show scaleTo m s t = halved m (s - t) by simp only [scaleTo, c, ite_false]]
    exact run2 hd (both hd (one _ [_, _]) (run2 hd (both hd (two _ _ [_]) (third _ _ _ [])) hn)) (Den_half hd m _ (by simp only [MIN]; omega) (by simp only [MAX]; omega) (by omega))

omit hd in
theorem digits_operand {m : Int} (h : m.natAbs ≤ 10 ^ 14) : digits m ≤ 15 :=
  (digits_le _ (by omega)).mpr (Nat.lt_of_le_of_lt h (by decide))

/-- Two operands in the scale they are added in. -/
theorem Den_align (a b : Int × Nat) (la : a.1.natAbs ≤ 10 ^ 14) (lb : b.1.natAbs ≤ 10 ^ 14) (ha2 : a.2 < 2 ^ 62) (hb2 : b.2 < 2 ^ 62) :
    Den defs reg (.s "dec:align14") (.q #[obj a, obj b]) =
      some (.q #[.n (scaleTo a.1 a.2 (scale a b)), .n (scaleTo b.1 b.2 (scale a b)), .n (scale a b)]) := by
  have da := digits_operand la
  have db := digits_operand lb
  obtain ⟨m, s⟩ := a
  obtain ⟨n, t⟩ := b
  simp only at *
  have hsc := Den_scale hd (reg := reg) (m, s) (n, t) (by simp only [MIN]; omega) (by simp only [MIN]; omega) (by simp only; omega) (by simp only; omega) da db
  have hle : scale (m, s) (n, t) ≤ s + 15 - digits m ∧ scale (m, s) (n, t) ≤ t + 15 - digits n := by simp only [scale]; omega
  generalize scale (m, s) (n, t) = r at *
  have room : ∀ (k : Int) (j : Nat), digits k ≤ 15 → r ≤ j + 15 - digits k → j ≤ r → r - j ≤ 18 ∧ k.natAbs * 10 ^ (r - j) ≤ 10 ^ 18 := by
    intro k j hk hj hr
    refine ⟨by omega, ?_⟩
    have h1 : k.natAbs ≤ 10 ^ digits k := by
      rcases Nat.eq_zero_or_pos (digits k) with h | h
      · exact absurd h (by simp [digits])
      · exact Nat.le_of_lt ((digits_le k h).mp (Nat.le_refl _))
    refine Nat.le_trans (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (n := 10) (by omega) (show r - j ≤ 15 - digits k by omega))) ?_
    rw [← Nat.pow_add, show digits k + (15 - digits k) = 15 by omega]; decide
  have a2 := run2 hd (reg := reg) (one (obj (m, s)) [obj (n, t)]) (two (.s "decimal") (.n m) [.n (s : Int)])
  have a3 := run2 hd (reg := reg) (one (obj (m, s)) [obj (n, t)]) (third (.s "decimal") (.n m) (.n (s : Int)) [])
  have b2 := run2 hd (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (two (.s "decimal") (.n n) [.n (t : Int)])
  have b3 := run2 hd (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (third (.s "decimal") (.n n) (.n (t : Int)) [])
  have ea := Den_at hd (reg := reg) m s r (by omega) (room m s da hle.1) (by omega) (by omega)
  have eb := Den_at hd (reg := reg) n t r (by omega) (room n t db hle.2) (by omega) (by omega)
  rw [Den_def defs reg hd.align14]
  have h4 := nth (defs := defs) (reg := reg) [.n m, .n (s : Int), .n n, .n (t : Int), .n (r : Int)] 3 (by simp)
  have h5 := nth (defs := defs) (reg := reg) [.n m, .n (s : Int), .n n, .n (t : Int), .n (r : Int)] 4 (by simp)
  exact run2 hd (five hd a2 a3 b2 b3 hsc) (three hd (run2 hd (three hd (one _ [_, _, _, _]) (two _ _ [_, _, _]) h5) ea)
    (run2 hd (three hd (third _ _ _ [_, _]) h4 h5) eb) h5)

theorem Den_isint (n : Int) : Den defs reg (.s "value:isint") (.n n) = some (Mu.tv true) := by
  rw [Den_def defs reg hd.isInt]
  exact when hd true (Den_atom hd.toDedupDefs _) (fun _ => Den_isnum_n hd.toDedupDefs _) fun b => absurd b (by decide)

theorem Den_is (m n : Int) : Den defs reg (.s "dec:is") (.q #[.s "decimal", .n m, .n n]) = some (Mu.tv true) := by
  rw [Den_def defs reg hd.isDec]
  have hl := Den_length_v hd.toDedupDefs (reg := reg) [.s "decimal", .n m, .n n]
  refine when hd false ?_ (fun b => absurd b (by decide)) fun _ => when hd true ?_ (fun _ => when hd true ?_ (fun _ => when hd true ?_
    (fun _ => ?_) fun b => absurd b (by decide)) fun b => absurd b (by decide)) fun b => absurd b (by decide)
  · exact Den_atom hd.toDedupDefs _
  · exact run2 hd (both hd hl (const hd _ _)) (Den_eq_v hd.toDedupDefs _ _)
  · exact run2 hd (both hd (one _ [_, _]) (const hd _ _)) (Den_eq_v hd.toDedupDefs _ _)
  · exact run2 hd (two _ _ [_]) (Den_isint hd m)
  · exact run2 hd (third _ _ _ []) (Den_isint hd n)

/-- A decimal stays one as an operation takes it. -/
theorem Den_of14 (d : Int × Nat) (h : Fits d) : Den defs reg (.s "dec:of14") (obj d) = some (obj (kept d)) := by
  rw [Den_def defs reg hd.of14]
  refine run2 hd ?_ (Den_op14 hd d.1 d.2 h.1 h.2.2)
  rw [Den_def defs reg hd.dec]
  exact when hd true (Den_is hd _ _) (fun _ => eId hd.base _) fun b => absurd b (by decide)

omit hd in
theorem halved_near (m : Int) (k : Nat) : (halved m k).natAbs ≤ m.natAbs + 1 := by
  have h := Nat.div_le_self m.natAbs (10 ^ k)
  simp only [halved]
  generalize m.natAbs / 10 ^ k = q at *
  split <;> split <;> omega

omit hd in
/-- Neither of two decimals has more than fifteen digits in the scale they share. -/
theorem scaled_le (m : Int) (s r : Nat) (hm : m.natAbs ≤ 10 ^ 14) (hr : r ≤ s + 15 - digits m) :
    (scaleTo m s r).natAbs ≤ 10 ^ 15 := by
  unfold scaleTo
  split
  · have hd : digits m ≤ 15 := (digits_le _ (by omega)).mpr (Nat.lt_of_le_of_lt hm (by decide))
    have h1 : m.natAbs ≤ 10 ^ digits m := by
      rcases Nat.eq_zero_or_pos (digits m) with h | h
      · exact absurd h (by simp [digits])
      · exact Nat.le_of_lt ((digits_le m h).mp (Nat.le_refl _))
    rw [Int.natAbs_mul, Int.natAbs_pow]
    refine Nat.le_trans (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (n := 10) (by omega) (show r - s ≤ 15 - digits m by omega))) ?_
    rw [← Nat.pow_add, show digits m + (15 - digits m) = 15 by omega]; exact Nat.le_refl _
  · have := halved_near m (s - r); omega

omit hd in
/-- What the two are in the scale they share, and the scale. -/
theorem shared (a b : Int × Nat) (la : a.1.natAbs ≤ 10 ^ 14) (lb : b.1.natAbs ≤ 10 ^ 14) (ha2 : a.2 < 2 ^ 62) (hb2 : b.2 < 2 ^ 62) :
    (scaleTo a.1 a.2 (scale a b)).natAbs ≤ 10 ^ 15 ∧ (scaleTo b.1 b.2 (scale a b)).natAbs ≤ 10 ^ 15 ∧ scale a b < 2 ^ 62 := by
  have hle : scale a b ≤ a.2 + 15 - digits a.1 ∧ scale a b ≤ b.2 + 15 - digits b.1 ∧ scale a b ≤ max a.2 b.2 := by
    simp only [scale]; omega
  exact ⟨scaled_le _ _ _ la hle.1, scaled_le _ _ _ lb hle.2.1, by omega⟩

/-- dec:sum is the sum of its operands. -/
theorem Den_sum (a b : Int × Nat) (la : a.1.natAbs ≤ 10 ^ 14) (lb : b.1.natAbs ≤ 10 ^ 14) (ha2 : a.2 < 2 ^ 62) (hb2 : b.2 < 2 ^ 62) :
    Den defs reg (.s "dec:sum") (.q #[obj a, obj b]) = some (obj (summed a b)) := by
  rw [Den_def defs reg hd.sum]
  have part : ∀ (f : V) (d : Int × Nat), d.1.natAbs ≤ 10 ^ 14 → d.2 < 2 ^ 62 → Den defs reg f (.q #[obj a, obj b]) = some (obj d) →
      Den defs reg (.q #[.s "COMP", .s "dec:mk", .s "tl", f]) (.q #[obj a, obj b]) = some (obj (trim d.1 d.2)) := fun f d h h2 hf =>
    run3 hd hf (Den_tl_v hd.toDedupDefs _ [.n d.1, .n (d.2 : Int)]) (Den_mk hd d.1 d.2 h2 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  have zero : ∀ (f : V) (d : Int × Nat), Den defs reg f (.q #[obj a, obj b]) = some (obj d) →
      Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .q #[.s "COMP", .n 2, f], .q #[.s "CONST", .n 0]]]) (.q #[obj a, obj b]) =
        some (Mu.tv (veq (.n d.1) (.n 0))) := fun f d hf =>
    run2 hd (both hd (run2 hd hf (two _ _ [_])) (const hd _ _)) (Den_eq_v hd.toDedupDefs _ _)
  have is0 : ∀ m : Int, veq (.n m) (.n 0) = true ↔ m = 0 := fun m => by rw [veq_iff]; exact ⟨fun h => by injection h, fun h => by rw [h]⟩
  unfold summed
  refine when hd _ (zero (.n 1) a (one _ [_])) (fun c => ?_) fun c => ?_
  · rw [ite_eq_left ((is0 _).mp c)]; exact part (.n 2) b lb hb2 (two _ _ [])
  · rw [ite_eq_right fun z => by rw [(is0 _).mpr z] at c; exact absurd c (by decide)]
    refine when hd _ (zero (.n 2) b (two _ _ [])) (fun e => ?_) fun e => ?_
    · rw [ite_eq_left ((is0 _).mp e)]; exact part (.n 1) a la ha2 (one _ [_])
    · rw [ite_eq_right fun z => by rw [(is0 _).mpr z] at e; exact absurd e (by decide)]
      obtain ⟨h1, h2, h3⟩ := shared a b la lb ha2 hb2
      have hal := Den_align hd (reg := reg) a b la lb ha2 hb2
      generalize scaleTo a.1 a.2 (scale a b) = x at *
      generalize scaleTo b.1 b.2 (scale a b) = y at *
      generalize scale a b = s at *
      have hp := Den_plus hd.toDedupDefs (reg := reg) x y (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      have hx := both hd (run2 hd (both hd (one (.n x) [.n y, .n (s : Int)]) (two _ _ [_])) hp) (third _ _ _ [])
      obtain ⟨b1, b2, -⟩ := round14_le (x + y) s (by omega)
      exact run4 hd hal hx (Den_r14 hd (x + y) s (by omega) h3) (Den_mk hd _ _ (by omega) (by simp only [MIN]; omega) (by simp only [MAX]; omega))

/-- dec:add is the sum of its decimals, in the scale they share, to fourteen digits. -/
theorem Den_add (a b : Int × Nat) (ha : Fits a) (hb : Fits b) :
    Den defs reg (.s "dec:add") (.q #[obj a, obj b]) = some (obj (added a b)) := by
  have ka := kept_le ha
  have kb := kept_le hb
  have ha2 := ha.2.2
  have hb2 := hb.2.2
  rw [Den_def defs reg hd.add]
  exact run2 hd (both hd (run2 hd (one (obj a) [obj b]) (Den_of14 hd a ha)) (run2 hd (two (obj a) (obj b) []) (Den_of14 hd b hb)))
    (Den_sum hd _ _ ka.1 kb.1 (by omega) (by omega))

/-- dec:sub is their difference. -/
theorem Den_sub (a b : Int × Nat) (ha : Fits a) (hb : Fits b) :
    Den defs reg (.s "dec:sub") (.q #[obj a, obj b]) = some (obj (taken a b)) := by
  have ka := kept_le ha
  have kb := kept_le hb
  have ha2 := ha.2.2
  have hb2 := hb.2.2
  rw [Den_def defs reg hd.sub]
  have hn := Den_minus hd.toDedupDefs (reg := reg) 0 (kept b).1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [Int.zero_sub] at hn
  have hm := three hd (one (reg := reg) (.s "decimal") [.n (kept b).1, .n ((kept b).2 : Int)])
    (run2 hd (both hd (const hd (.n 0) _) (two (.s "decimal") (.n (kept b).1) [.n ((kept b).2 : Int)])) hn) (third (.s "decimal") (.n (kept b).1) (.n ((kept b).2 : Int)) [])
  exact run2 hd (both hd (run2 hd (one (obj a) [obj b]) (Den_of14 hd a ha)) (run3 hd (two (obj a) (obj b) []) (Den_of14 hd b hb) hm))
    (Den_sum hd _ (-(kept b).1, (kept b).2) ka.1 (by simp only [Int.natAbs_neg]; exact kb.1) (by omega) (by simp only; omega))

omit hd in
/-- What a sum answers the mu holds. -/
theorem summed_bounds (a b : Int × Nat) (la : a.1.natAbs ≤ 10 ^ 14) (lb : b.1.natAbs ≤ 10 ^ 14) (ha2 : a.2 < 2 ^ 62) (hb2 : b.2 < 2 ^ 62) :
    MIN ≤ (summed a b).1 ∧ (summed a b).1 ≤ MAX ∧ (summed a b).2 < 2 ^ 62 := by
  suffices (summed a b).1.natAbs ≤ 10 ^ 18 ∧ (summed a b).2 < 2 ^ 62 by simp only [MIN, MAX]; omega
  unfold summed
  split
  · have := trim_le b.2 b.1; omega
  · split
    · have := trim_le a.2 a.1; omega
    · obtain ⟨h1, h2, h3⟩ := shared a b la lb ha2 hb2
      obtain ⟨r1, r2, -⟩ := round14_le (scaleTo a.1 a.2 (scale a b) + scaleTo b.1 b.2 (scale a b)) (scale a b) (by omega)
      generalize round14 (scaleTo a.1 a.2 (scale a b) + scaleTo b.1 b.2 (scale a b)) (scale a b) = r at *
      have := trim_le r.2 r.1
      simp only
      omega

end prims

section floor
variable {defs : Defs} {reg : Reg} (hf : FloorDefs defs)
include hf

omit hf in
/-- The quotient cut towards 0, less 1 where it is above the number, is the greatest whole number below it. -/
theorem floor_cut (m : Int) (p : Nat) (hp : 0 < p) :
    (if m < m.tdiv p * p then m.tdiv p - 1 else m.tdiv p) = m / (p : Int) := by
  have e := Int.mul_ediv_add_emod m p
  have h0 := Int.emod_nonneg m (show (p : Int) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos m (show (0 : Int) < p by omega)
  rw [Int.tdiv_eq_ediv]
  by_cases h : 0 ≤ m ∨ (p : Int) ∣ m
  · rw [ite_eq_left h, Int.add_zero, Int.mul_comm]
    rw [ite_eq_right (by omega)]
  · have hr : m % p ≠ 0 := fun z => h (.inr (Int.dvd_of_emod_eq_zero z))
    have hm : (m / p + Int.sign p) * (p : Int) = p * (m / p) + p := by rw [Int.sign_eq_one_of_pos (by omega), Int.add_mul, Int.one_mul, Int.mul_comm]
    rw [ite_eq_right h, hm, ite_eq_left (by omega), Int.sign_eq_one_of_pos (by omega)]
    omega

/-- dec:floor is the whole part of a number over ten to the k, downwards. -/
theorem Den_floor (m : Int) (k : Nat) (h₁ : MIN < m) (h₂ : m ≤ MAX) :
    Den defs reg (.s "dec:floor") (.q #[.n m, .n k]) = some (.n (m / ((10 ^ k : Nat) : Int))) := by
  have hd := hf.toDecDefs
  rw [Den_def defs reg hf.floor]
  refine when hd (decide ((18 : Int) < k)) (run2 hd (both hd (two _ _ []) (const hd _ _)) (Den_gt_i hd _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    have hp : 10 ^ 19 ≤ 10 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [MIN, MAX] at h₁ h₂
    refine when hd (decide (m < 0)) (lt0 hd m (one _ [_])) (fun b => ?_) fun b => ?_
    · have b := of_decide_eq_true b
      rw [show m / ((10 ^ k : Nat) : Int) = -1 by
        rw [Int.ediv_eq_iff_of_pos (by omega)]; omega]
      exact const hd _ _
    · have b := of_decide_eq_false b
      rw [show m / ((10 ^ k : Nat) : Int) = 0 from Int.ediv_eq_zero_of_lt (by omega) (by omega)]
      exact const hd _ _
  · have c := of_decide_eq_false c
    have hp : 0 < 10 ^ k := Nat.pow_pos (by omega)
    have hp2 : 10 ^ k ≤ 10 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
    refine run2 hd (both hd (one _ [_]) (run2 hd (two _ _ []) (Den_ten_pow hd k (by omega)))) ?_
    rw [Den_def defs reg hf.floor2]
    generalize 10 ^ k = p at *
    have hq : (m.tdiv p).natAbs ≤ m.natAbs := Int.natAbs_tdiv_le_natAbs _ _
    have hmul : (m.tdiv p * p).natAbs ≤ m.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_tdiv, Int.natAbs_natCast]; exact Nat.div_mul_le_self _ _
    have hdiv := Den_over hd (reg := reg) m p (by omega) (by simp only [MIN, MAX] at *; omega) (by simp only [MIN, MAX] at *; omega)
    have hm := Den_times hd (reg := reg) (m.tdiv p) p (by simp only [MIN, MAX] at *; omega) (by simp only [MIN, MAX] at *; omega)
    rw [← floor_cut m p hp]
    refine run2 hd (three hd hdiv (one _ [_]) (two _ _ [])) ?_
    refine when hd (decide (m < m.tdiv p * p)) (run2 hd (both hd (run2 hd (both hd (one _ [_, _]) (third _ _ _ [])) hm) (two _ _ [_])) (Den_gt_i hd _ _))
      (fun b => ?_) fun b => ?_
    · have b := of_decide_eq_true b
      rw [ite_eq_left b]
      refine run2 hd (both hd (one _ [_, _]) (const hd _ _)) (Den_minus hd.toDedupDefs _ 1
        (by simp only [MIN, MAX] at *; omega) (by simp only [MIN, MAX] at *; omega))
    · rw [ite_eq_right (of_decide_eq_false b)]; exact one _ [_, _]

/-- dec:ge says which of two decimals is the greater, whatever their scales. -/
theorem Den_ge (m n : Int) (s t : Nat) (hs : s < 2 ^ 62) (ht : t < 2 ^ 62) (a₁ : MIN < m) (a₂ : m ≤ MAX) (b₁ : MIN < n) (b₂ : n ≤ MAX) :
    Den defs reg (.s "dec:ge") (.q #[obj (m, s), obj (n, t)]) = some (Mu.tv (decide (n * 10 ^ s ≤ m * 10 ^ t))) := by
  have hd := hf.toDecDefs
  have a2 := run2 hd (reg := reg) (one (obj (m, s)) [obj (n, t)]) (two (.s "decimal") (.n m) [.n (s : Int)])
  have a3 := run2 hd (reg := reg) (one (obj (m, s)) [obj (n, t)]) (third (.s "decimal") (.n m) (.n (s : Int)) [])
  have b2 := run2 hd (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (two (.s "decimal") (.n n) [.n (t : Int)])
  have b3 := run2 hd (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (third (.s "decimal") (.n n) (.n (t : Int)) [])
  have hof : ∀ (k : Int) (j : Nat), Den defs reg (.s "dec:of") (obj (k, j)) = some (obj (k, j)) := by
    intro k j
    rw [Den_def defs reg hd.dec]
    exact when hd true (Den_is hd _ _) (fun _ => eId hd.base _) fun b => absurd b (by decide)
  have neg : ∀ (k : Int) (f : V), MIN < k → k ≤ MAX → Den defs reg f (.q #[obj (m, s), obj (n, t)]) = some (.n k) →
      Den defs reg (.q #[.s "COMP", .s "-", .q #[.s "CONS", .q #[.s "CONST", .n 0], f]]) (.q #[obj (m, s), obj (n, t)]) = some (.n (-k)) := by
    intro k f h₁ h₂ hf
    have := Den_minus hd.toDedupDefs (reg := reg) 0 k (by simp only [MIN, MAX] at *; omega) (by simp only [MIN, MAX] at *; omega)
    rw [Int.zero_sub] at this
    exact run2 hd (both hd (const hd _ _) hf) this
  have tens : ∀ i j : Nat, j ≤ i → (10 : Int) ^ i = ((10 ^ (i - j) : Nat) : Int) * 10 ^ j := by
    intro i j h
    rw [Int.natCast_pow, show ((10 : Nat) : Int) = 10 from rfl, ← Int.pow_add, show i - j + j = i by omega]
  rw [Den_def defs reg hf.ge']
  refine run3 hd (both hd (run2 hd (one (obj (m, s)) [obj (n, t)]) (hof m s)) (run2 hd (two (obj (m, s)) (obj (n, t)) []) (hof n t)))
    (z := .q #[.n (if t ≤ s then m / ((10 ^ (s - t) : Nat) : Int) else -n / ((10 ^ (t - s) : Nat) : Int)), .n (if t ≤ s then n else -m)]) ?_ ?_
  · refine when hd (decide ((t : Int) ≤ s)) (run2 hd (both hd a3 b3) (Den_ge_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · have c := of_decide_eq_true c
      have hn := Den_minus hd.toDedupDefs (reg := reg) s t (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (s : Int) - t = ((s - t : Nat) : Int) by omega] at hn
      rw [ite_eq_left (show t ≤ s by omega), ite_eq_left (show t ≤ s by omega)]
      exact both hd (run2 hd (both hd a2 (run2 hd (both hd a3 b3) hn)) (Den_floor hf m _ a₁ a₂)) b2
    · have c := of_decide_eq_false c
      have hn := Den_minus hd.toDedupDefs (reg := reg) t s (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (t : Int) - s = ((t - s : Nat) : Int) by omega] at hn
      rw [ite_eq_right (show ¬ t ≤ s by omega), ite_eq_right (show ¬ t ≤ s by omega)]
      exact both hd (run2 hd (both hd (neg n _ b₁ b₂ b2) (run2 hd (both hd b3 a3) hn)) (Den_floor hf (-n) _ (by simp only [MIN, MAX] at *; omega) (by simp only [MIN, MAX] at *; omega)))
        (neg m _ a₁ a₂ a2)
  · rw [Den_ge_n hd.toDedupDefs]
    refine congrArg (fun z => some (Mu.tv z)) (decide_eq_decide.mpr ?_)
    have pos : ∀ j : Nat, (0 : Int) < 10 ^ j := fun j => Int.pow_pos (by decide)
    have npos : ∀ j : Nat, (0 : Int) < ((10 ^ j : Nat) : Int) := fun j => by have := Nat.pow_pos (n := j) (show 0 < 10 by omega); omega
    by_cases c : t ≤ s
    · rw [ite_eq_left c, ite_eq_left c, Int.le_ediv_iff_mul_le (npos _), tens s t c, ← Int.mul_assoc]
      exact (Int.mul_le_mul_iff_of_pos_right (pos t)).symm
    · rw [ite_eq_right c, ite_eq_right c, Int.le_ediv_iff_mul_le (npos _), tens t s (by omega), ← Int.mul_assoc, Int.neg_mul]
      rw [show (-(m * ((10 ^ (t - s) : Nat) : Int)) ≤ -n) = (n ≤ m * ((10 ^ (t - s) : Nat) : Int)) from propext ⟨fun h => by omega, fun h => by omega⟩]
      exact (Int.mul_le_mul_iff_of_pos_right (pos s)).symm

end floor

theorem digits_pos (m : Int) : 0 < digits m := Nat.length_toDigits_pos

/-- A number of at most fourteen digits is taken as it is. -/
theorem kept_self {d : Int × Nat} (h : d.1.natAbs < 10 ^ 14) : kept d = d := by
  obtain ⟨m, s⟩ := d
  have hk : digits m - 14 = 0 := by have := (digits_le m (k := 14) (by omega)).mpr h; omega
  have hr : round14 m s = (m, s) := by simp [round14, hk, halved_zero]
  simp only at h
  simp only [kept, hr]
  rw [ite_eq_right (by omega)]

/-- Zeros at the end of a number and as many places more of its scale leave it the same. -/
theorem trim_tens (m : Int) (s k : Nat) : trim (m * 10 ^ k) (s + k) = trim m s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : m * 10 ^ (k + 1) = m * 10 ^ k * 10 := by rw [Int.pow_succ, Int.mul_assoc]
    rw [← ih, e, show s + (k + 1) = s + k + 1 by omega]
    simp [trim]

/-- A number that is under 10^14 with k zeros after it has room for them: its digits and they are no more than fourteen. -/
theorem digits_room {m : Int} {k : Nat} (h0 : m ≠ 0) (h : (m * 10 ^ k).natAbs < 2 * 10 ^ 14) : k + digits m ≤ 15 := by
  have hd := digits_pos m
  have hlow : 10 ^ (digits m - 1) ≤ m.natAbs := by
    rcases Nat.lt_or_ge 1 (digits m) with c | c
    · refine Nat.le_of_not_lt fun l => ?_
      have := (digits_le m (k := digits m - 1) (by omega)).mpr l
      omega
    · rw [show digits m - 1 = 0 by omega, Nat.pow_zero]; omega
  rw [Int.natAbs_mul, Int.natAbs_pow] at h
  have h1 : 10 ^ (digits m - 1 + k) < 10 ^ 15 := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hlow) (Nat.lt_of_lt_of_le h (by decide))
  have := (Nat.pow_lt_pow_iff_right (show 1 < 10 by omega)).mp h1
  omega

/-- **A sum is exact where fourteen digits hold it.** Two numbers of at most fourteen digits have their exact sum where one
of them is 0, or where the sum has no more than fourteen digits in the finer of the two scales. -/
theorem added_exact (a b : Int × Nat) (ha : a.1.natAbs < 10 ^ 14) (hb : b.1.natAbs < 10 ^ 14)
    (h : a.1 = 0 ∨ b.1 = 0 ∨ (a.1 * 10 ^ (max a.2 b.2 - a.2) + b.1 * 10 ^ (max a.2 b.2 - b.2)).natAbs < 10 ^ 14) :
    added a b = trim (a.1 * 10 ^ (max a.2 b.2 - a.2) + b.1 * 10 ^ (max a.2 b.2 - b.2)) (max a.2 b.2) := by
  rw [added, kept_self ha, kept_self hb, summed]
  have ta := trim_tens a.1 a.2 (max a.2 b.2 - a.2)
  have tb := trim_tens b.1 b.2 (max a.2 b.2 - b.2)
  rw [show a.2 + (max a.2 b.2 - a.2) = max a.2 b.2 by omega] at ta
  rw [show b.2 + (max a.2 b.2 - b.2) = max a.2 b.2 by omega] at tb
  by_cases za : a.1 = 0
  · rw [ite_eq_left za, za, Int.zero_mul, Int.zero_add, tb]
  by_cases zb : b.1 = 0
  · rw [ite_eq_right za, ite_eq_left zb, zb, Int.zero_mul, Int.add_zero, ta]
  rw [ite_eq_right za, ite_eq_right zb]
  have h := (h.resolve_left za).resolve_left zb
  -- the one of the finer scale is as it was, so the other has one digit more than the sum at most
  have low : max a.2 b.2 - a.2 = 0 ∨ max a.2 b.2 - b.2 = 0 := by omega
  have small : (a.1 * 10 ^ (max a.2 b.2 - a.2)).natAbs < 2 * 10 ^ 14 ∧ (b.1 * 10 ^ (max a.2 b.2 - b.2)).natAbs < 2 * 10 ^ 14 := by
    rcases low with c | c <;> rw [c, Int.pow_zero, Int.mul_one] at h ⊢ <;> omega
  have ra := digits_room za small.1
  have rb := digits_room zb small.2
  have hs : scale a b = max a.2 b.2 := by simp only [scale]; omega
  have e1 : scaleTo a.1 a.2 (max a.2 b.2) = a.1 * 10 ^ (max a.2 b.2 - a.2) := by simp only [scaleTo]; rw [ite_eq_left (by omega)]
  have e2 : scaleTo b.1 b.2 (max a.2 b.2) = b.1 * 10 ^ (max a.2 b.2 - b.2) := by simp only [scaleTo]; rw [ite_eq_left (by omega)]
  simp only [hs, e1, e2]
  generalize a.1 * 10 ^ (max a.2 b.2 - a.2) + b.1 * 10 ^ (max a.2 b.2 - b.2) = r at *
  have hk : digits r - 14 = 0 := by have := (digits_le r (k := 14) (by omega)).mpr h; omega
  simp [round14, hk, halved_zero]

/-- It is the same number: m / 10^s = m' / 10^s', with nothing left to trim. -/
theorem trim_same (m : Int) (s : Nat) : ∃ k, s = (trim m s).2 + k ∧ m = (trim m s).1 * 10 ^ k ∧
    ((trim m s).2 = 0 ∨ (trim m s).1.tmod 10 ≠ 0) := by
  induction s generalizing m with
  | zero => exact ⟨0, rfl, by simp [trim], .inl rfl⟩
  | succ s ih =>
    by_cases hm : m.tmod 10 = 0
    · obtain ⟨k, h1, h2, h3⟩ := ih (m.tdiv 10)
      rw [show trim m (s + 1) = trim (m.tdiv 10) s by simp [trim, hm]]
      refine ⟨k + 1, by omega, ?_, h3⟩
      rw [Int.pow_succ, ← Int.mul_assoc, ← h2]
      have := Int.tmod_add_mul_tdiv m 10
      omega
    · rw [show trim m (s + 1) = (m, s + 1) by simp [trim, hm]]
      exact ⟨0, rfl, by simp, .inr hm⟩

end Core.Decimals
