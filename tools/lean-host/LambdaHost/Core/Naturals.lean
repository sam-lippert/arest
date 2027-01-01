import LambdaHost.Core.DecimalQuotients
/-
NUMBERS FROM 0 UP, AS LAMBDA/BASE'S DEFINITIONS RECKON WITH THEM: a sum, a difference, a product, a quotient and the comparisons of two
functions' values, and the length of a sequence, each as a natural number far from the bounds of 64 bits.
-/
namespace Core.Decimals
open Mu Algebra

theorem insL_on {g : V → V → Option V} {f a v : V} {l : List V} (hl : l ≠ []) (h : insL g f l = some v) : insL g f (a :: l) = g f (.q #[a, v]) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [insL, h]; rfl

section
variable {defs : Defs} {reg : Reg} (hd : DecDefs defs)
include hd

theorem add_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h : a + b < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "+", .q #[.s "CONS", f, g]]) x = some (.n (a + b : Nat)) :=
  run2 hd (both hd hf hg) (Den_plus hd.toDedupDefs a b (by simp only [MIN]; omega) (by simp only [MAX]; omega))
theorem sub_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h : b ≤ a) (ha : a < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "-", .q #[.s "CONS", f, g]]) x = some (.n (a - b : Nat)) := by
  have := run2 hd (both hd hf hg) (Den_minus hd.toDedupDefs a b (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  rwa [show (a : Int) - b = ((a - b : Nat) : Int) by omega] at this
theorem mul_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h : a * b < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "*", .q #[.s "CONS", f, g]]) x = some (.n (a * b : Nat)) := by
  have c : (a : Int) * b = ((a * b : Nat) : Int) := (Int.natCast_mul a b).symm
  have := run2 hd (both hd hf hg) (Den_times hd a b (by rw [c]; simp only [MIN]; omega) (by rw [c]; simp only [MAX]; omega))
  rwa [c] at this
theorem gt_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) :
    Den defs reg (.q #[.s "COMP", .s "gt", .q #[.s "CONS", f, g]]) x = some (Mu.tv (decide (b < a))) := by
  have := run2 hd (both hd hf hg) (Den_gt_i hd _ _)
  rwa [show decide ((b : Int) < a) = decide (b < a) from decide_eq_decide.mpr (by omega)] at this
theorem lt_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) :
    Den defs reg (.q #[.s "COMP", .s "lt", .q #[.s "CONS", f, g]]) x = some (Mu.tv (decide (a < b))) := by
  have := run2 hd (both hd hf hg) (Den_lt_n hd.toDedupDefs _ _)
  rwa [show decide ((a : Int) < b) = decide (a < b) from decide_eq_decide.mpr (by omega)] at this
theorem le_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) :
    Den defs reg (.q #[.s "COMP", .s "le", .q #[.s "CONS", f, g]]) x = some (Mu.tv (decide (a ≤ b))) := by
  have := run2 hd (both hd hf hg) (Den_le_n hd.toDedupDefs _ _)
  rwa [show decide ((a : Int) ≤ b) = decide (a ≤ b) from decide_eq_decide.mpr (by omega)] at this
theorem eq_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", f, g]]) x = some (Mu.tv (decide (a = b))) := by
  have := run2 hd (both hd hf hg) (Den_eq_v hd.toDedupDefs _ _)
  rwa [show veq (V.n a) (V.n b) = decide (a = b) by rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]; exact ⟨fun h => by have := V.n.inj h; omega, fun h => by rw [h]⟩] at this
theorem len_n {f x : V} {l : List V} (h : Den defs reg f x = some (.q l.toArray)) : Den defs reg (.q #[.s "COMP", .s "length", f]) x = some (.n l.length) :=
  run2 hd h (Den_length_v hd.toDedupDefs l)
/-- A whole number written where a function may stand. -/
theorem num (x : V) (k : Nat) : Den defs reg (.q #[.s "CONST", .n k]) x = some (.n k) := const hd _ _

theorem Den_quotient (a b : Nat) (ha : a < 2 ^ 62) (hb : 0 < b) : Den defs reg (.s "/") (.q #[.n a, .n b]) = some (.n (a / b : Nat)) := by
  have e : (a : Int).tdiv b = ((a / b : Nat) : Int) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  have l := Nat.div_le_self a b
  have z : (0 : Int) ≤ ((a / b : Nat) : Int) := Int.natCast_nonneg _
  generalize a / b = q at *
  have := Den_over hd (reg := reg) a b (by omega) (by rw [e]; simp only [MIN]; omega) (by rw [e]; simp only [MAX]; omega)
  rwa [e] at this

theorem div_n {f g x : V} {a b : Nat} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (ha : a < 2 ^ 62) (hb : 0 < b) :
    Den defs reg (.q #[.s "COMP", .s "/", .q #[.s "CONS", f, g]]) x = some (.n (a / b : Nat)) :=
  run2 hd (both hd hf hg) (Den_quotient hd a b ha hb)

end
end Core.Decimals
