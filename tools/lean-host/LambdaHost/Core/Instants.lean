import LambdaHost.Core.NumberTable
import LambdaHost.Core.Calendar
/-
AN INSTANT IS A TEXT, AND A CALCULATION WITH IT COUNTS SECONDS. What a text writes is instant?: a date, or a date and a time of
day, in UTC or at the offset that it says. isoText writes one from its seconds, and what it writes is read back as the same
instant (instant_iso). time:shift answers the instant that is a number of days, hours, minutes or seconds after another
(Den_timeshift), in lambda/base as it stands (OnBase.dateDefs), and so does the rule that reads one (days_after).
-/
namespace Core.Dates
open Mu Algebra
open Core.Decimals (Den_times Den_over Den_gt_i run2 run3 run4 run5 both three four five const when one two third nth)
open Core.Numerals (NumDefs ch chs)

structure DateDefs (defs : Defs) : Prop extends NumDefs defs where
  imod : defs["tpl:imod"]? = some L.«tpl:imod»
  pad2 : defs["tpl:pad2"]? = some L.«tpl:pad2»
  pad4 : defs["tpl:pad4"]? = some L.«tpl:pad4»
  cv1 : defs["tpl:cv1"]? = some L.«tpl:cv1»
  cv2 : defs["tpl:cv2"]? = some L.«tpl:cv2»
  cv3 : defs["tpl:cv3"]? = some L.«tpl:cv3»
  cv4 : defs["tpl:cv4"]? = some L.«tpl:cv4»
  cv5 : defs["tpl:cv5"]? = some L.«tpl:cv5»
  civil : defs["tpl:civil"]? = some L.«tpl:civil»
  iso : defs["tpl:iso_fmt"]? = some L.«tpl:iso_fmt»
  days : defs["time:days"]? = some L.«time:days»
  date : defs["time:date"]? = some L.«time:date»
  secs : defs["time:secs"]? = some L.«time:secs»
  instant : defs["time:is"]? = some L.«time:is»
  is_date : defs["time:is_date"]? = some L.«time:is_date»
  is_clock : defs["time:is_clock"]? = some L.«time:is_clock»
  zone : defs["time:zone"]? = some L.«time:zone»
  past : defs["time:past_fraction"]? = some L.«time:past_fraction»
  in_digits : defs["time:in_digits"]? = some L.«time:in_digits»
  written : defs["time:written"]? = some L.«time:written»
  plus_at : defs["time:plus_at"]? = some L.«time:plus_at»
  later : defs["time:plus"]? = some L.«time:plus»
  shifted : defs["time:shift"]? = some L.«time:shift»

section
variable {defs : Defs} {reg : Reg} (hd : DateDefs defs)
include hd

/-! ### One operation on two whole numbers, each far from the bounds of 64 bits -/

theorem add_i {f g x : V} {a b : Int} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h : (a + b).natAbs < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "+", .q #[.s "CONS", f, g]]) x = some (.n (a + b)) :=
  run2 hd.toDecDefs (both hd.toDecDefs hf hg) (Den_plus hd.toDedupDefs a b (by simp only [MIN]; omega) (by simp only [MAX]; omega))
theorem sub_i {f g x : V} {a b : Int} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h : (a - b).natAbs < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "-", .q #[.s "CONS", f, g]]) x = some (.n (a - b)) :=
  run2 hd.toDecDefs (both hd.toDecDefs hf hg) (Den_minus hd.toDedupDefs a b (by simp only [MIN]; omega) (by simp only [MAX]; omega))
theorem mul_i {f g x : V} {a b : Int} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h : (a * b).natAbs < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "*", .q #[.s "CONS", f, g]]) x = some (.n (a * b)) :=
  run2 hd.toDecDefs (both hd.toDecDefs hf hg) (Den_times hd.toDecDefs a b (by simp only [MIN]; omega) (by simp only [MAX]; omega))

omit hd in
theorem div_small {a b : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 62) (hb : 0 < b) : 0 ≤ a / b ∧ a / b < 2 ^ 62 :=
  ⟨Int.ediv_nonneg h0 (by omega), Int.lt_of_le_of_lt (Int.ediv_le_self _ h0) h1⟩

theorem Den_quo {a b : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 62) (hb : 0 < b) : Den defs reg (.s "/") (.q #[.n a, .n b]) = some (.n (a / b)) := by
  have s := div_small h0 h1 hb
  have e := Int.tdiv_eq_ediv_of_nonneg (b := b) h0
  have := Den_over hd.toDecDefs (reg := reg) a b (by omega) (by rw [e]; simp only [MIN]; omega) (by rw [e]; simp only [MAX]; omega)
  rwa [e] at this

theorem div_i {f g x : V} {a b : Int} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h0 : 0 ≤ a) (h1 : a < 2 ^ 62) (hb : 0 < b) :
    Den defs reg (.q #[.s "COMP", .s "/", .q #[.s "CONS", f, g]]) x = some (.n (a / b)) :=
  run2 hd.toDecDefs (both hd.toDecDefs hf hg) (Den_quo hd h0 h1 hb)

/-- tpl:imod is the remainder of a number not below 0. -/
theorem mod_i {f g x : V} {a b : Int} (hf : Den defs reg f x = some (.n a)) (hg : Den defs reg g x = some (.n b)) (h0 : 0 ≤ a) (h1 : a < 2 ^ 62) (hb : 0 < b) :
    Den defs reg (.q #[.s "COMP", .s "tpl:imod", .q #[.s "CONS", f, g]]) x = some (.n (a % b)) := by
  have hD := hd.toDecDefs
  refine run2 hD (both hD hf hg) ?_
  rw [Den_def defs reg hd.imod]
  have s := div_small h0 h1 hb
  have m0 := Int.emod_nonneg a (show b ≠ 0 by omega)
  have m1 := Int.emod_lt_of_pos a hb
  have e := Int.mul_ediv_add_emod a b
  have e2 : a / b * b = a - a % b := by rw [Int.mul_comm]; omega
  have hm : a % b ≤ a := by have := Int.mul_nonneg (show 0 ≤ b by omega) s.1; omega
  have hq := run2 hD (eId hd.base (.q #[.n a, .n b])) (Den_quo hd (reg := reg) h0 h1 hb)
  have := sub_i hd (reg := reg) (one (.n a) [.n b]) (mul_i hd hq (two (.n a) (.n b) []) (by omega)) (by omega)
  rwa [show a - a / b * b = a % b by omega] at this

/-- **tpl:civil is the calendar's date of a day** (civil_zero, civil_next), from 1 March of the year -400 on. -/
theorem Den_civil (x : Int) (h0 : -865565 ≤ x) (h1 : x < 2 ^ 40) :
    Den defs reg (.s "tpl:civil") (.n x) = some (.q #[.n (civil x).1, .n (civil x).2.1, .n (civil x).2.2]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.civil]
  have e0 := Int.emod_nonneg (x + 719468) (show (146097 : Int) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos (x + 719468) (show (0 : Int) < 146097 by omega)
  obtain ⟨y0, y1, -, -⟩ := yearOf_range _ e0 e1
  obtain ⟨r0, r1⟩ := rest_range _ e0 e1
  obtain ⟨p0, p1, p2, -⟩ := monthOf_range _ r0 r1
  have g0 : 0 ≤ (x + 719468) / 146097 + 1 ∧ (x + 719468) / 146097 < 2 ^ 30 := by omega
  have c1 : Den defs reg (.s "tpl:cv1") (.n x) = some (.q #[.n ((x + 719468) / 146097 + 1), .n ((x + 719468) % 146097)]) := by
    rw [Den_def defs reg hd.cv1, show (x + 719468) / 146097 + 1 = (x + 865565) / 146097 by omega, show (x + 719468) % 146097 = (x + 865565) % 146097 by omega]
    exact run2 hD (add_i hd (eId hd.base _) (const hD _ _) (by omega))
      (both hD (div_i hd (eId hd.base _) (const hD _ _) (by omega) (by omega) (by omega)) (mod_i hd (eId hd.base _) (const hD _ _) (by omega) (by omega) (by omega)))
  unfold civil
  simp only
  generalize (x + 719468) / 146097 = era at *
  generalize (x + 719468) % 146097 = e at *
  have c2 : Den defs reg (.s "tpl:cv2") (.q #[.n (era + 1), .n e]) = some (.q #[.n (era + 1), .n e, .n (yearOf e)]) := by
    rw [Den_def defs reg hd.cv2]
    have E := two (reg := reg) (defs := defs) (.n (era + 1)) (.n e) []
    have D := fun (k : Int) (hk : 0 < k) => div_i hd (reg := reg) E (const hD (.n k) _) e0 (by omega) hk
    unfold yearOf at *
    exact three hD (one _ [_]) E (div_i hd (sub_i hd (add_i hd (sub_i hd E (D 1460 (by omega)) (by omega)) (D 36524 (by omega)) (by omega)) (D 146096 (by omega)) (by omega)) (const hD _ _)
      (by omega) (by omega) (by omega))
  have c3 : Den defs reg (.s "tpl:cv3") (.q #[.n (era + 1), .n e, .n (yearOf e)]) = some (.q #[.n (era + 1), .n (yearOf e), .n (e - before (yearOf e))]) := by
    rw [Den_def defs reg hd.cv3]
    have Y := third (reg := reg) (defs := defs) (.n (era + 1)) (.n e) (.n (yearOf e)) []
    generalize yearOf e = y at *
    unfold before at *
    exact three hD (one _ [_, _]) Y (sub_i hd (two _ _ [_]) (sub_i hd (add_i hd (mul_i hd (const hD _ _) Y (by omega)) (div_i hd Y (const hD _ _) y0 (by omega) (by omega)) (by omega))
      (div_i hd Y (const hD _ _) y0 (by omega) (by omega)) (by omega)) (by omega))
  generalize yearOf e = y at *
  generalize e - before y = r at *
  have c4 : Den defs reg (.s "tpl:cv4") (.q #[.n (era + 1), .n y, .n r]) = some (.q #[.n (era + 1), .n y, .n r, .n (monthOf r)]) := by
    rw [Den_def defs reg hd.cv4]
    have R := third (reg := reg) (defs := defs) (.n (era + 1)) (.n y) (.n r) []
    exact four hD (one _ [_, _]) (two _ _ [_]) R (div_i hd (add_i hd (mul_i hd (const hD _ _) R (by omega)) (const hD _ _) (by omega)) (const hD _ _) (by omega) (by omega) (by omega))
  generalize monthOf r = p at *
  refine run5 hD c1 c2 c3 c4 ?_
  rw [Den_def defs reg hd.cv5]
  have P := nth (reg := reg) (defs := defs) [.n (era + 1), .n y, .n r, .n p] 3 (by simp)
  have lt := run2 hD (both hD P (const hD (.n 10) _)) (Den_lt_n hd.toDedupDefs p 10)
  unfold passed at p2 ⊢
  refine three hD ?_ ?_ (add_i hd (sub_i hd (third _ _ _ [_]) (div_i hd (add_i hd (mul_i hd (const hD _ _) P (by omega)) (const hD _ _) (by omega)) (const hD _ _) (by omega) (by omega) (by omega))
    (by omega)) (const hD _ _) (by omega))
  · have c : Den defs reg (.q #[.s "COND", .q #[.s "COMP", .s "lt", .q #[.s "CONS", .n 4, .q #[.s "CONST", .n 10]]], .q #[.s "CONST", .n (-400)], .q #[.s "CONST", .n (-399)]])
        (.q #[.n (era + 1), .n y, .n r, .n p]) = some (.n (if p < 10 then -400 else -399)) := by
      refine when hD _ lt (fun b => ?_) fun b => ?_
      · rw [ite_eq_left (of_decide_eq_true b)]; exact const hD _ _
      · rw [ite_eq_right (of_decide_eq_false b)]; exact const hD _ _
    have := add_i hd (add_i hd (two (.n (era + 1)) (.n y) [_, _]) (mul_i hd (one (.n (era + 1)) [_, _, _]) (const hD (.n 400) _) (by omega)) (by omega)) c (by split <;> omega)
    rw [show y + (era + 1) * 400 + (if p < 10 then (-400 : Int) else -399) = y + era * 400 + (if p < 10 then 0 else 1) by split <;> omega] at this
    exact this
  · refine when hD _ lt (fun b => ?_) fun b => ?_
    · rw [ite_eq_left (of_decide_eq_true b)]; exact add_i hd P (const hD _ _) (by omega)
    · rw [ite_eq_right (of_decide_eq_false b)]; exact sub_i hd P (const hD _ _) (by omega)

/-- **time:days counts the days to a date.** -/
theorem Den_days (y m d : Int) (y0 : 0 ≤ y) (y1 : y < 2 ^ 30) (m0 : 0 ≤ m) (m1 : m < 2 ^ 30) (d0 : 0 ≤ d) (d1 : d < 2 ^ 30) :
    Den defs reg (.s "time:days") (.q #[.n y, .n m, .n d]) = some (.n (daysTo y m d)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.days]
  have M := two (reg := reg) (defs := defs) (.n y) (.n m) [.n d]
  have Y := one (reg := reg) (defs := defs) (.n y) [.n m, .n d]
  have lt := run2 hD (both hD M (const hD (.n 2) _)) (Den_gt_i hD m 2)
  have hp : 0 ≤ (if m < 3 then m + 9 else m - 3) ∧ (if m < 3 then m + 9 else m - 3) < 2 ^ 31 := by split <;> omega
  have hy : 0 ≤ y - (if m < 3 then 1 else 0) + 400 ∧ y - (if m < 3 then 1 else 0) + 400 < 2 ^ 31 := by split <;> omega
  refine run3 hD (y := .q #[.n (y - (if m < 3 then 1 else 0) + 400), .n (if m < 3 then m + 9 else m - 3), .n d])
    (z := .q #[.n ((y - (if m < 3 then 1 else 0) + 400) / 400), .n ((y - (if m < 3 then 1 else 0) + 400) % 400), .n (passed (if m < 3 then m + 9 else m - 3) + d - 1)]) ?_ ?_ ?_
  · refine three hD ?_ ?_ (third _ _ _ [])
    rotate_left
    · refine when hD _ lt (fun b => ?_) fun b => ?_
      · rw [ite_eq_right (by have := of_decide_eq_true b; omega)]; exact sub_i hd M (const hD _ _) (by omega)
      · rw [ite_eq_left (by have := of_decide_eq_false b; omega)]; exact add_i hd M (const hD _ _) (by omega)
    · refine when hD _ lt (fun b => ?_) fun b => ?_
      · rw [ite_eq_right (by have := of_decide_eq_true b; omega), Int.sub_zero]; exact add_i hd Y (const hD _ _) (by omega)
      · rw [ite_eq_left (by have := of_decide_eq_false b; omega), show y - 1 + 400 = y + 399 by omega]; exact add_i hd Y (const hD _ _) (by omega)
  · generalize y - (if m < 3 then 1 else 0) + 400 = y' at *
    generalize (if m < 3 then m + 9 else m - 3 : Int) = p at *
    have P := two (reg := reg) (defs := defs) (.n y') (.n p) [.n d]
    have Y' := one (reg := reg) (defs := defs) (.n y') [.n p, .n d]
    exact three hD (div_i hd Y' (const hD _ _) hy.1 (by omega) (by omega)) (mod_i hd Y' (const hD _ _) hy.1 (by omega) (by omega))
      (sub_i hd (add_i hd (div_i hd (add_i hd (mul_i hd (const hD _ _) P (by omega)) (const hD _ _) (by omega)) (const hD _ _) (by omega) (by omega) (by omega)) (third _ _ _ [])
        (by unfold passed; omega)) (const hD _ _) (by unfold passed; omega))
  unfold daysTo
  simp only
  rw [show (y - (if m < 3 then 1 else 0)) / 400 = (y - (if m < 3 then 1 else 0) + 400) / 400 - 1 by omega,
    show (y - (if m < 3 then 1 else 0)) % 400 = (y - (if m < 3 then 1 else 0) + 400) % 400 by omega]
  generalize y - (if m < 3 then 1 else 0) + 400 = y' at *
  generalize (if m < 3 then m + 9 else m - 3 : Int) = p at *
  have hq : -1 ≤ passed p + d - 1 ∧ passed p + d - 1 < 2 ^ 38 := by unfold passed; omega
  have he : 0 ≤ y' / 400 ∧ y' / 400 < 2 ^ 31 := by omega
  have hn : 0 ≤ y' % 400 ∧ y' % 400 < 400 := by omega
  rw [show passed p + d - 1 = passed p + d - 1 from rfl]
  generalize passed p + d - 1 = q at *
  generalize y' / 400 = g at *
  generalize y' % 400 = n at *
  have N := two (reg := reg) (defs := defs) (.n g) (.n n) [.n q]
  have := sub_i hd (add_i hd (mul_i hd (one (.n g) [.n n, .n q]) (const hD (.n 146097) _) (by omega)) (add_i hd (sub_i hd (add_i hd (mul_i hd N (const hD (.n 365) _) (by omega))
    (div_i hd N (const hD (.n 4) _) hn.1 (by omega) (by omega)) (by omega)) (div_i hd N (const hD (.n 100) _) hn.1 (by omega) (by omega)) (by omega)) (third (.n g) (.n n) (.n q) []) (by omega)) (by omega))
    (const hD (.n 865565) _) (by omega)
  rw [show g * 146097 + (n * 365 + n / 4 - n / 100 + q) - 865565 = (g - 1) * 146097 + (before n + q) - 719468 by unfold before; omega] at this
  exact this

/-! ## How an instant is written -/

omit hd in
/-- A digit. -/
def dig (n : Nat) : Char := Nat.digitChar (n % 10)

/-- Two digits, and four. -/
def d2 (n : Nat) : List Char := [dig (n / 10), dig n]
def d4 (n : Nat) : List Char := [dig (n / 1000), dig (n / 100), dig (n / 10), dig n]

omit hd in
theorem repr_step (n : Nat) (h : 10 ≤ n) : Nat.toDigits 10 n = Nat.toDigits 10 (n / 10) ++ [dig n] := by
  rw [Nat.toDigits_of_base_le (by decide) h]; rfl
omit hd in
theorem repr_one (n : Nat) (h : n < 10) : Nat.toDigits 10 n = [dig n] := by
  rw [Nat.toDigits_of_lt_base h, dig, Nat.mod_eq_of_lt h]

omit hd in
theorem text_of (n : Nat) : toString ((n : Nat) : Int) = String.ofList (Nat.toDigits 10 n) := by
  apply String.toList_injective; rw [Numerals.int_written, String.toList_ofList]; simp

/-- tpl:pad2 writes a number below 100 in two digits. -/
theorem Den_pad2 (n : Nat) (h : n < 100) : Den defs reg (.s "tpl:pad2") (.n n) = some (.s (String.ofList (d2 n))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.pad2]
  have nt := Numerals.Den_numtext hd.toNumDefs (reg := reg) n
  rw [text_of] at nt
  refine when hD _ (run2 hD (both hD (eId hd.base _) (const hD (.n 10) _)) (Den_lt_n hd.toDedupDefs n 10)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    refine (run2 hD (both hD (const hD _ _) (both hD (const hD _ _) nt)) (Den_implode hd.toDedupDefs "" [.s "0", .s _] (by simp [isAtomV]))).trans ?_
    rw [repr_one n (by omega)]
    congr 2; apply String.toList_injective
    simp [txt, d2, show n / 10 = 0 by omega, dig]
  · have b := of_decide_eq_false b
    rw [nt, repr_step n (by omega), repr_one (n / 10) (by omega)]; rfl

/-- tpl:pad4 writes a number below 10000 in four digits. -/
theorem Den_pad4 (n : Nat) (h : n < 10000) : Den defs reg (.s "tpl:pad4") (.n n) = some (.s (String.ofList (d4 n))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.pad4]
  have nt := Numerals.Den_numtext hd.toNumDefs (reg := reg) n
  rw [text_of] at nt
  have lt := fun k : Int => run2 hD (both hD (eId hd.base (.n (n : Nat))) (const hD (reg := reg) (.n k) _)) (Den_lt_n hd.toDedupDefs n k)
  refine when hD _ (lt 100) (fun b => ?_) fun b => when hD _ (lt 1000) (fun c => ?_) fun c => ?_
  · have b := of_decide_eq_true b
    refine (run2 hD (both hD (const hD _ _) (both hD (const hD _ _) (Den_pad2 hd n (by omega)))) (Den_implode hd.toDedupDefs "" [.s "00", .s _] (by simp [isAtomV]))).trans ?_
    congr 2; apply String.toList_injective
    simp [txt, d2, d4, show n / 1000 = 0 by omega, show n / 100 = 0 by omega, dig]
  · have b := of_decide_eq_false b
    have c := of_decide_eq_true c
    refine (run2 hD (both hD (const hD _ _) (both hD (const hD _ _) nt)) (Den_implode hd.toDedupDefs "" [.s "0", .s _] (by simp [isAtomV]))).trans ?_
    rw [repr_step n (by omega), repr_step (n / 10) (by omega), repr_one (n / 10 / 10) (by omega), show n / 10 / 10 = n / 100 by omega]
    have z : n / 1000 = 0 := by omega
    have e : dig (n / 1000) = '0' := by rw [z]; rfl
    refine congrArg (fun s => some (V.s s)) (String.toList_injective ?_)
    unfold d4; rw [e]
    simp [txt]
  · have b := of_decide_eq_false b
    have c := of_decide_eq_false c
    rw [nt, repr_step n (by omega), repr_step (n / 10) (by omega), repr_step (n / 10 / 10) (by omega), repr_one (n / 10 / 10 / 10) (by omega),
      show n / 10 / 10 / 10 = n / 1000 by omega, show n / 10 / 10 = n / 100 by omega]; rfl

/-- The text of an instant, its seconds counted from 1970-01-01T00:00:00Z: its date in the calendar, then its time of day. -/
def isoText (s : Int) : List Char :=
  let c := civil (s / 86400)
  let r := (s % 86400).toNat
  d4 c.1.toNat ++ '-' :: d2 c.2.1.toNat ++ '-' :: d2 c.2.2.toNat ++ 'T' :: d2 (r / 3600) ++ ':' :: d2 (r % 3600 / 60) ++ ':' :: d2 (r % 60) ++ ['Z']

omit hd in
/-- The days of the years 0 to 9999. -/
theorem civil_year (x : Int) (h0 : -719528 ≤ x) (h1 : x ≤ 2932896) : 0 ≤ (civil x).1 ∧ (civil x).1 ≤ 9999 := by
  have e0 := Int.emod_nonneg (x + 719468) (show (146097 : Int) ≠ 0 by omega)
  have e1 := Int.emod_lt_of_pos (x + 719468) (show (0 : Int) < 146097 by omega)
  have e2 := Int.mul_ediv_add_emod (x + 719468) 146097
  obtain ⟨y0, y1, y2, y3⟩ := yearOf_range _ e0 e1
  obtain ⟨r0, r1⟩ := rest_range _ e0 e1
  have b9 : before 399 = 145731 := by decide
  have top : yearOf ((x + 719468) % 146097) ≤ 398 → (x + 719468) % 146097 < 145731 := fun h => by
    have := before_mono (show yearOf ((x + 719468) % 146097) + 1 ≤ 399 by omega)
    rcases y3 with y3 | y3 <;> omega
  simp only [civil]
  have hp : ∀ r : Int, monthOf r < 10 ↔ r < 306 := fun r => by unfold monthOf; omega
  generalize (x + 719468) % 146097 = e at *
  generalize (x + 719468) / 146097 = era at *
  by_cases c : yearOf e = 399
  · rw [c, b9] at *
    have := hp (e - 145731)
    by_cases q : monthOf (e - 145731) < 10
    · rw [ite_eq_left q]; omega
    · rw [ite_eq_right q]; omega
  · have := top (by omega)
    split <;> omega

/-- **tpl:iso_fmt writes an instant** of the years 0000 to 9999 with its date in the calendar and its time of day, in UTC. -/
theorem Den_iso (s : Int) (h0 : -62167219200 ≤ s) (h1 : s ≤ 253402300799) :
    Den defs reg (.s "tpl:iso_fmt") (.n s) = some (.s (String.ofList (isoText s))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.iso]
  have q0 := Int.emod_nonneg s (show (86400 : Int) ≠ 0 by omega)
  have q1 := Int.emod_lt_of_pos s (show (0 : Int) < 86400 by omega)
  have y := civil_year (s / 86400) (by omega) (by omega)
  obtain ⟨m0, m1, d0, d1⟩ := civil_valid (s / 86400)
  have d9 : (civil (s / 86400)).2.2 ≤ 31 := Int.le_trans d1 (by unfold monthDays; repeat' split <;> omega)
  have c := Den_civil hd (reg := reg) (s / 86400) (by omega) (by omega)
  unfold isoText
  simp only
  have nat : ∀ k : Int, 0 ≤ k → V.n k = V.n (k.toNat : Nat) := fun k h => by rw [Int.toNat_of_nonneg h]
  generalize civil (s / 86400) = t at *
  obtain ⟨y', m, d⟩ := t
  simp only at *
  have s1 := both hD (sub_i hd (div_i hd (eId hd.base (reg := reg) (.n (s + 74784816000))) (const hD (.n 86400) _) (by omega) (by omega) (by omega)) (const hD (.n 865565) _) (by omega))
    (mod_i hd (eId hd.base (reg := reg) (.n (s + 74784816000))) (const hD (.n 86400) _) (by omega) (by omega) (by omega))
  rw [show (s + 74784816000) / 86400 - 865565 = s / 86400 by omega, show (s + 74784816000) % 86400 = s % 86400 by omega] at s1
  generalize s / 86400 = x at *
  generalize s % 86400 = r at *
  have R := two (reg := reg) (defs := defs) (.n x) (.n r) []
  have s2 := four hD (run2 hD (one (reg := reg) (.n x) [.n r]) c) (div_i hd R (const hD (.n 3600) _) q0 (by omega) (by omega))
    (div_i hd (mod_i hd R (const hD (.n 3600) _) q0 (by omega) (by omega)) (const hD (.n 60) _) (by omega) (by omega) (by omega)) (mod_i hd R (const hD (.n 60) _) q0 (by omega) (by omega))
  refine run2 hD (run3 hD (add_i hd (eId hd.base _) (const hD _ _) (by omega)) s1 s2) ?_
  rw [nat y' y.1, nat m (by omega), nat d (by omega), nat (r / 3600) (by omega), nat (r % 3600 / 60) (by omega), nat (r % 60) (by omega),
    show (r / 3600).toNat = r.toNat / 3600 by omega, show (r % 3600 / 60).toNat = r.toNat % 3600 / 60 by omega, show (r % 60).toNat = r.toNat % 60 by omega]
  have P4 := Den_pad4 hd (reg := reg) y'.toNat (by omega)
  have Pm := Den_pad2 hd (reg := reg) m.toNat (by omega)
  have Pd := Den_pad2 hd (reg := reg) d.toNat (by omega)
  have Ph := Den_pad2 hd (reg := reg) (r.toNat / 3600) (by omega)
  have Pi := Den_pad2 hd (reg := reg) (r.toNat % 3600 / 60) (by omega)
  have Ps := Den_pad2 hd (reg := reg) (r.toNat % 60) (by omega)
  generalize y'.toNat = y' at *
  generalize m.toNat = m at *
  generalize d.toNat = d at *
  generalize r.toNat / 3600 = h at *
  generalize r.toNat % 3600 / 60 = mi at *
  generalize r.toNat % 60 = se at *
  have F := one (reg := reg) (defs := defs) (.q #[.n (y' : Nat), .n (m : Nat), .n (d : Nat)]) [.n (h : Nat), .n (mi : Nat), .n (se : Nat)]
  have c1 := Decimals.six hD (run3 hD F (one _ [_, _]) P4) (const hD (.s "-") _) (run3 hD F (two _ _ [_]) Pm) (const hD (.s "-") _) (run3 hD F (third _ _ _ []) Pd) (const hD (.s "T") _)
  have c2 := Decimals.six hD (run2 hD (two (reg := reg) (.q #[.n (y' : Nat), .n (m : Nat), .n (d : Nat)]) (.n (h : Nat)) [.n (mi : Nat), .n (se : Nat)]) Ph) (const hD (.s ":") _)
    (run2 hD (third (reg := reg) (.q #[.n (y' : Nat), .n (m : Nat), .n (d : Nat)]) (.n (h : Nat)) (.n (mi : Nat)) [.n (se : Nat)]) Pi) (const hD (.s ":") _)
    (run2 hD (nth (reg := reg) (defs := defs) [.q #[.n (y' : Nat), .n (m : Nat), .n (d : Nat)], .n (h : Nat), .n (mi : Nat), .n (se : Nat)] 3 (by simp)) Ps) (const hD (.s "Z") _)
  refine (run2 hD (both hD (const hD _ _) (run2 hD (both hD c1 c2) (Den_cat_v hd.toDedupDefs [_, _, _, _, _, _] [_, _, _, _, _, _])))
    (Den_implode hd.toDedupDefs "" _ (by simp [isAtomV]))).trans ?_
  refine congrArg (fun s => some (V.s s)) (String.toList_injective ?_)
  simp [txt, d2, d4]

/-! ## How one is read -/

omit hd in
/-- The characters at some places of a text. -/
def pick (cs : List Char) (is : List Nat) : List Char := is.map fun i => cs.getD i ' '

/-- The number that they spell, and whether each is a digit. -/
def val (cs : List Char) (is : List Nat) : Nat := Join.digitsVal (pick cs is)
def digs (cs : List Char) (is : List Nat) : Bool := (pick cs is).all Char.isDigit

omit hd in
theorem val_lt (cs : List Char) (is : List Nat) (h : digs cs is = true) : val cs is < 10 ^ is.length := by
  have := Compare.digitsVal_lt (pick cs is) (List.all_eq_true.mp h)
  rwa [show (pick cs is).length = is.length by simp [pick]] at this

omit hd in
theorem Den_at (cs : List Char) (i : Nat) (h : i < cs.length) : Den defs reg (.n ((i + 1 : Nat) : Int)) (chs cs) = some (ch (cs.getD i ' ')) := by
  have := nth (reg := reg) (defs := defs) (cs.map ch) i (by simpa using h)
  rw [this]; simp [List.getD_eq_getElem?_getD, h]

theorem Den_pick (cs : List Char) (is : List Nat) (h : ∀ i ∈ is, i < cs.length) :
    Den defs reg (.q (.s "CONS" :: is.map fun i => V.n ((i + 1 : Nat) : Int)).toArray) (chs cs) = some (chs (pick cs is)) := by
  rw [eS hd.base]
  have : (is.map fun i => V.n ((i + 1 : Nat) : Int)).mapM (fun f => Den defs reg f (chs cs)) = some ((pick cs is).map ch) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.map_cons, List.mapM_cons, Den_at cs i (h i (by simp)), ih fun j hj => h j (by simp [hj])]; rfl
  rw [this]; rfl

theorem Den_digs (cs : List Char) (is : List Nat) (h : ∀ i ∈ is, i < cs.length) :
    Den defs reg (.q #[.s "COMP", .s "read:rule_isdigits", .q (.s "CONS" :: is.map fun i => V.n ((i + 1 : Nat) : Int)).toArray]) (chs cs) = some (Mu.tv (digs cs is)) :=
  run2 hd.toDecDefs (Den_pick hd cs is h) (Numerals.Den_isdigits hd.toNumDefs _)

theorem Den_val (cs : List Char) (is : List Nat) (h : ∀ i ∈ is, i < cs.length) (hg : digs cs is = true) (small : is.length ≤ 4) :
    Den defs reg (.q #[.s "COMP", .s "read:kind_int", .q (.s "CONS" :: is.map fun i => V.n ((i + 1 : Nat) : Int)).toArray]) (chs cs) = some (.n (val cs is)) := by
  refine run2 hd.toDecDefs (Den_pick hd cs is h) (Numerals.Den_int hd.toNumDefs _ (List.all_eq_true.mp hg) ?_)
  have a := val_lt cs is hg
  have b : 10 ^ is.length ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) small
  unfold val at a; omega

omit hd in
theorem ch_eq (a b : Char) : veq (ch a) (ch b) = (a == b) := by
  rw [Bool.eq_iff_iff, veq_iff, beq_iff_eq]
  exact ⟨fun h => by have := congrArg String.toList (V.s.inj h); simpa using this, fun h => by rw [h]⟩

theorem Den_has (cs : List Char) (i : Nat) (c : Char) (h : i < cs.length) :
    Den defs reg (.q #[.s "COMP", .s "eq", .q #[.s "CONS", .n ((i + 1 : Nat) : Int), .q #[.s "CONST", ch c]]]) (chs cs) = some (Mu.tv (cs.getD i ' ' == c)) := by
  rw [← ch_eq]; exact run2 hd.toDecDefs (both hd.toDecDefs (Den_at cs i h) (const hd.toDecDefs _ _)) (Den_eq_v hd.toDedupDefs _ _)

/-- One test after another, the second asked where the first holds. -/
theorem also {f g x : V} {a b : Bool} (ha : Den defs reg f x = some (Mu.tv a)) (hb : a = true → Den defs reg g x = some (Mu.tv b)) :
    Den defs reg (.q #[.s "COND", f, g, .q #[.s "CONST", .s "F"]]) x = some (Mu.tv (a && b)) := by
  refine when hd.toDecDefs a ha (fun h => ?_) fun h => ?_
  · rw [hb h, h]; rfl
  · rw [h]; exact const hd.toDecDefs _ _

instance (y m d : Int) : Decidable (Valid y m d) := by unfold Valid; infer_instance

omit hd in
theorem valid_iff (y m d : Int) : Valid y m d ↔ civil (daysTo y m d) = (y, m, d) :=
  ⟨civil_daysTo, fun h => by have := civil_valid (daysTo y m d); rwa [h] at this⟩

/-- The year, the month and the day that a text's first ten characters write, and whether they write one of the calendar. -/
def year (cs : List Char) : Nat := val cs [0, 1, 2, 3]
def month (cs : List Char) : Nat := val cs [5, 6]
def day (cs : List Char) : Nat := val cs [8, 9]
def isDate (cs : List Char) : Bool :=
  digs cs [0, 1, 2, 3, 5, 6, 8, 9] && (cs.getD 4 ' ' == '-' && (cs.getD 7 ' ' == '-')) && decide (Valid (year cs) (month cs) (day cs))

omit hd in
theorem digs_sub {cs : List Char} {is js : List Nat} (h : digs cs is = true) (s : ∀ j ∈ js, j ∈ is) : digs cs js = true := by
  unfold digs pick at *
  rw [List.all_eq_true] at *
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
  exact h _ (List.mem_map.mpr ⟨j, s j hj, rfl⟩)

theorem Den_date (cs : List Char) (h : 10 ≤ cs.length) (g : digs cs [0, 1, 2, 3, 5, 6, 8, 9] = true) :
    Den defs reg (.s "time:date") (chs cs) = some (.q #[.n (year cs), .n (month cs), .n (day cs)]) := by
  rw [Den_def defs reg hd.date]
  exact three hd.toDecDefs (Den_val hd cs [0, 1, 2, 3] (by simp; omega) (digs_sub g (by decide)) (by decide))
    (Den_val hd cs [5, 6] (by simp; omega) (digs_sub g (by decide)) (by decide)) (Den_val hd cs [8, 9] (by simp; omega) (digs_sub g (by decide)) (by decide))

omit hd in
theorem date_small {cs : List Char} (g : digs cs [0, 1, 2, 3, 5, 6, 8, 9] = true) : year cs < 10000 ∧ month cs < 100 ∧ day cs < 100 :=
  ⟨val_lt cs [0, 1, 2, 3] (digs_sub g (by decide)), val_lt cs [5, 6] (digs_sub g (by decide)), val_lt cs [8, 9] (digs_sub g (by decide))⟩

omit hd in
theorem daysTo_small (y m d : Nat) (hy : y < 10000) (hm : m < 100) (hdd : d < 100) : -865565 ≤ daysTo y m d ∧ daysTo y m d < 2 ^ 23 := by
  unfold daysTo before passed
  by_cases h : (m : Int) < 3
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]; omega

/-- time:is_date: whether the first ten characters write a date that the calendar has. -/
theorem Den_isdate (cs : List Char) (h : 10 ≤ cs.length) : Den defs reg (.s "time:is_date") (chs cs) = some (Mu.tv (isDate cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.is_date]
  have t := also hd (Den_digs hd (reg := reg) cs [0, 1, 2, 3, 5, 6, 8, 9] (by simp; omega)) fun _ => also hd (Den_has hd cs 4 '-' (by omega)) fun _ => Den_has hd cs 7 '-' (by omega)
  refine also hd t fun g => ?_
  have g := (Bool.and_eq_true_iff.mp g).1
  obtain ⟨y1, m1, d1⟩ := date_small g
  have b := daysTo_small _ _ _ y1 m1 d1
  refine (run3 hD (Den_date hd cs h g) (both hD (eId hd.base _) (run2 hD (Den_days hd _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (Den_civil hd _ (by omega) (by omega))))
    (Den_eq_v hd.toDedupDefs _ _)).trans ?_
  refine congrArg (fun b => some (Mu.tv b)) ?_
  rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq, valid_iff]
  generalize civil _ = c
  obtain ⟨c1, c2, c3⟩ := c
  simp only [V.q.injEq, Prod.mk.injEq]
  constructor
  · intro h; simp at h; omega
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem Den_indigits (cs : List Char) : Den defs reg (.s "time:in_digits") (chs cs) = some (Mu.tv (cs.head?.any Char.isDigit)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.in_digits]
  refine when hD cs.isEmpty (by have := Den_null_v hd.toDedupDefs (reg := reg) (cs.map ch); simpa using this) (fun h => ?_) fun h => ?_
  · obtain rfl : cs = [] := by simpa using h
    exact const hD _ _
  · cases cs with
    | nil => cases h
    | cons c cs => exact run2 hD (one _ _) (Numerals.Den_isdigit hd.toNumDefs c)

omit hd in
/-- What stands after a fraction of a second, where there is one. -/
def unfraction : List Char → List Char
  | '.' :: c :: cs => if c.isDigit then cs.dropWhile Char.isDigit else '.' :: c :: cs
  | cs => cs

theorem Den_digits_past (cs : List Char) :
    Den defs reg (.q #[.s "WHILE", .s "time:in_digits", .s "tl"]) (chs cs) = some (chs (cs.dropWhile Char.isDigit)) := by
  induction cs with
  | nil => exact W_stop hd.while_ (Den_indigits hd []) rfl
  | cons c cs ih =>
    have p := Den_indigits hd (reg := reg) (c :: cs)
    by_cases h : c.isDigit = true
    · rw [W_step hd.while_ p (by simp [h, Mu.tv, Mu.T, isT]) (Den_tl_v hd.toDedupDefs _ _), List.dropWhile_cons, ite_eq_left h]
      exact ih
    · rw [W_stop hd.while_ p (by simp [h, Mu.tv, Mu.F, isT]), List.dropWhile_cons, ite_eq_right h]

theorem Den_unfraction (cs : List Char) : Den defs reg (.s "time:past_fraction") (chs cs) = some (chs (unfraction cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.past]
  have nul := Den_null_v hd.toDedupDefs (reg := reg) (cs.map ch)
  cases cs with
  | nil => exact when hD false (when hD true nul (fun _ => const hD _ _) fun z => absurd z (by decide)) (fun z => absurd z (by decide)) fun _ => eId hd.base _
  | cons c cs =>
    have pt := Den_has hd (reg := reg) (c :: cs) 0 '.' (by simp)
    refine when hD _ (when hD false nul (fun z => absurd z (by decide)) fun _ => pt) (fun h => ?_) fun h => ?_
    · obtain rfl : c = '.' := by simpa using h
      have tl := Den_tl_v hd.toDedupDefs (reg := reg) (ch '.') (cs.map ch)
      refine when hD _ (run2 hD tl (Den_indigits hd cs)) (fun g => ?_) fun g => ?_
      · cases cs with
        | nil => cases g
        | cons d cs =>
          have g : d.isDigit = true := by simpa using g
          have := run2 hD tl (Den_digits_past hd (reg := reg) (d :: cs))
          refine this.trans ?_
          rw [unfraction, ite_eq_left g, List.dropWhile_cons, ite_eq_left g]
      · rw [eId hd.base]
        cases cs with
        | nil => rfl
        | cons d cs => rw [unfraction, ite_eq_right (by simpa using g)]
    · have h : c ≠ '.' := by simpa using h
      rw [eId hd.base, unfraction]
      intro _ _ e; injection e with e _; exact h e

/-- The seconds by which the clock of an instant is ahead of UTC, as its text says it after the seconds. -/
def offset (cs : List Char) : Bool :=
  decide (cs.length = 6) && ((cs.getD 0 ' ' == '+' || cs.getD 0 ' ' == '-') && (cs.getD 3 ' ' == ':' && (digs cs [1, 2, 4, 5] &&
    (decide (val cs [1, 2] < 24) && decide (val cs [4, 5] < 60)))))
def ahead (cs : List Char) : Option Int :=
  let e := unfraction cs
  if e = [] ∨ e = ['Z'] then some 0 else
  if offset e then some (if e.getD 0 ' ' == '-' then -((val e [1, 2] * 3600 + val e [4, 5] * 60 : Nat) : Int) else (val e [1, 2] * 3600 + val e [4, 5] * 60 : Nat)) else none

/-- As lambda has it, the empty sequence where it says none. -/
def may : Option Int → V
  | some z => .n z
  | none => .q #[]

theorem Den_zone (cs : List Char) : Den defs reg (.s "time:zone") (chs cs) = some (may (ahead cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.zone]
  refine run2 hD (Den_unfraction hd cs) ?_
  unfold ahead
  simp only
  generalize unfraction cs = e
  have len := Den_length_v hd.toDedupDefs (reg := reg) (e.map ch)
  rw [List.length_map] at len
  refine when hD e.isEmpty (by have := Den_null_v hd.toDedupDefs (reg := reg) (e.map ch); simpa using this) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left (.inl (by simpa using h))]; exact const hD _ _
  have h : e ≠ [] := by simpa using h
  refine when hD (decide (e = ['Z'])) ?_ (fun g => ?_) fun g => ?_
  · refine (run2 hD (both hD (eId hd.base _) (const hD (chs ['Z']) _)) (Den_eq_v hd.toDedupDefs _ _)).trans ?_
    refine congrArg (fun b => some (Mu.tv b)) ?_
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
    constructor
    · intro q
      have q := congrArg Array.toList (V.q.inj q)
      simp only at q
      cases e with
      | nil => exact absurd rfl h
      | cons c e =>
        injection q with q1 r
        cases e with
        | nil =>
          have := ch_eq c 'Z'
          rw [(veq_iff _ _).mpr q1] at this
          rw [beq_iff_eq.mp this.symm]
        | cons d e => cases r
    · rintro rfl; rfl
  · rw [ite_eq_left (.inr (of_decide_eq_true g))]; exact const hD _ _
  rw [ite_eq_right (fun z => z.elim h (of_decide_eq_false g))]
  have eqn := Den_eq_v hd.toDedupDefs (reg := reg) (.n e.length) (.n 6)
  have l6 : veq (.n (e.length : Nat)) (.n 6) = decide (e.length = 6) := by
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]; exact ⟨fun q => by have := V.n.inj q; omega, fun q => by rw [q]; rfl⟩
  rw [l6] at eqn
  have num := fun (is : List Nat) (hi : ∀ i ∈ is, i < 6) (hl : is.length ≤ 4) (len : e.length = 6) (g : digs e is = true) => Den_val hd (reg := reg) e is (by rw [len]; exact hi) g hl
  have two' : ∀ (is : List Nat), is.length = 2 → digs e is = true → val e is < 100 := fun is hl g => by have := val_lt e is g; rwa [hl] at this
  refine when hD (offset e) ?_ (fun o => ?_) fun o => ?_
  · refine also hd (run2 hD (both hD len (const hD _ _)) eqn) fun n => ?_
    have n := of_decide_eq_true n
    refine also hd (run2 hD (both hD (Den_has hd e 0 '+' (by omega)) (Den_has hd e 0 '-' (by omega))) (Numerals.Den_or2 hd.toNumDefs _ _)) fun _ => also hd (Den_has hd e 3 ':' (by omega)) fun _ =>
      also hd (Den_digs hd e [1, 2, 4, 5] (by rw [n]; decide)) fun g => also hd ?_ fun _ => ?_
    · have := run2 hD (both hD (num [1, 2] (by decide) (by decide) n (digs_sub g (by decide))) (const hD (.n 24) _)) (Den_lt_n hd.toDedupDefs _ _)
      rwa [show decide (((val e [1, 2] : Nat) : Int) < 24) = decide (val e [1, 2] < 24) from decide_eq_decide.mpr (by omega)] at this
    · have := run2 hD (both hD (num [4, 5] (by decide) (by decide) n (digs_sub g (by decide))) (const hD (.n 60) _)) (Den_lt_n hd.toDedupDefs _ _)
      rwa [show decide (((val e [4, 5] : Nat) : Int) < 60) = decide (val e [4, 5] < 60) from decide_eq_decide.mpr (by omega)] at this
  · rw [ite_eq_left o]
    simp only [offset, Bool.and_eq_true, decide_eq_true_eq] at o
    obtain ⟨n, -, -, g, v1, v2⟩ := o
    have N := add_i hd (mul_i hd (num [1, 2] (by decide) (by decide) n (digs_sub g (by decide))) (const hD (.n 3600) _) (by omega))
      (mul_i hd (num [4, 5] (by decide) (by decide) n (digs_sub g (by decide))) (const hD (.n 60) _) (by omega)) (by omega)
    refine run2 hD (both hD (Den_has hd e 0 '-' (by omega)) N) ?_
    have T := two (reg := reg) (defs := defs) (Mu.tv (e.getD 0 ' ' == '-')) (.n ((val e [1, 2] : Nat) * 3600 + (val e [4, 5] : Nat) * 60)) []
    refine when hD _ (one _ [_]) (fun m => ?_) fun m => ?_
    · rw [ite_eq_left m]
      have := sub_i hd (const hD (reg := reg) (.n 0) _) T (by omega)
      rw [this]; simp [may]
    · rw [ite_eq_right (by rw [m]; decide), T]; simp [may]
  · rw [ite_eq_right (by rw [o]; decide)]; exact const hD _ _

/-- Whether the characters from the eleventh on write a time of day, and its seconds. -/
def isClock (cs : List Char) : Bool :=
  digs cs [11, 12, 14, 15, 17, 18] && ((cs.getD 10 ' ' == 'T' || cs.getD 10 ' ' == ' ') && (cs.getD 13 ' ' == ':' && (cs.getD 16 ' ' == ':' &&
    (decide (val cs [11, 12] < 24) && (decide (val cs [14, 15] < 60) && (decide (val cs [17, 18] < 60) && (ahead (cs.drop 19)).isSome))))))
def clock (cs : List Char) : Int := val cs [11, 12] * 3600 + (val cs [14, 15] * 60 + val cs [17, 18])

omit hd in
theorem ahead_small {cs : List Char} {z : Int} (h : ahead cs = some z) : -86400 < z ∧ z < 86400 := by
  unfold ahead at h
  simp only at h
  split at h
  · cases h; omega
  · split at h
    · rename_i o
      simp only [offset, Bool.and_eq_true, decide_eq_true_eq] at o
      have h := Option.some.inj h
      split at h <;> omega
    · cases h

theorem Den_ahead (cs : List Char) (h : 19 ≤ cs.length) (big : cs.length < 2 ^ 62) :
    Den defs reg (.q #[.s "COMP", .s "time:zone", .s "theta:drop", .q #[.s "CONS", .s "id", .q #[.s "CONST", .n 19]]]) (chs cs) = some (may (ahead (cs.drop 19))) := by
  have hD := hd.toDecDefs
  have d := Den_drop hd.toDedupDefs (reg := reg) (cs.map ch) 19 (by simpa using h) (by simp only [List.length_map]; omega)
  rw [← List.map_drop] at d
  exact run3 hD (both hD (eId hd.base _) (const hD _ _)) d (Den_zone hd _)

theorem Den_isclock (cs : List Char) (h : 19 ≤ cs.length) (big : cs.length < 2 ^ 62) : Den defs reg (.s "time:is_clock") (chs cs) = some (Mu.tv (isClock cs)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.is_clock]
  have below : ∀ (is : List Nat) (k : Nat), (∀ i ∈ is, i < 19) → is.length ≤ 4 → digs cs is = true →
      Den defs reg (.q #[.s "COMP", .s "lt", .q #[.s "CONS", .q #[.s "COMP", .s "read:kind_int", .q (.s "CONS" :: is.map fun i => V.n ((i + 1 : Nat) : Int)).toArray], .q #[.s "CONST", .n (k : Nat)]]])
        (chs cs) = some (Mu.tv (decide (val cs is < k))) := fun is k hi hl g => by
    have := run2 hD (both hD (Den_val hd (reg := reg) cs is (fun i m => by have := hi i m; omega) g hl) (const hD (.n (k : Nat)) _)) (Den_lt_n hd.toDedupDefs _ _)
    rwa [show decide (((val cs is : Nat) : Int) < (k : Nat)) = decide (val cs is < k) from decide_eq_decide.mpr (by omega)] at this
  refine also hd (Den_digs hd cs [11, 12, 14, 15, 17, 18] (by simp; omega)) fun g => also hd (run2 hD (both hD (Den_has hd cs 10 'T' (by omega)) (Den_has hd cs 10 ' ' (by omega))) (Numerals.Den_or2 hd.toNumDefs _ _)) fun _ =>
    also hd (Den_has hd cs 13 ':' (by omega)) fun _ => also hd (Den_has hd cs 16 ':' (by omega)) fun _ => also hd (below [11, 12] 24 (by decide) (by decide) (digs_sub g (by decide))) fun _ =>
    also hd (below [14, 15] 60 (by decide) (by decide) (digs_sub g (by decide))) fun _ => also hd (below [17, 18] 60 (by decide) (by decide) (digs_sub g (by decide))) fun _ => ?_
  have hnull : Den defs reg (.s "null") (may (ahead (cs.drop 19))) = some (Mu.tv !(ahead (cs.drop 19)).isSome) := by
    cases ahead (cs.drop 19) with
    | none => exact Den_null_v hd.toDedupDefs []
    | some z => rw [eP hd.null (by decide)]; rfl
  have := Den_ahead hd (reg := reg) cs h big
  refine (run5 hD (both hD (eId hd.base _) (const hD _ _)) (Den_drop hd.toDedupDefs (reg := reg) (cs.map ch) 19 (by simpa using h) (by simp only [List.length_map]; omega))
    (by rw [← List.map_drop]; exact Den_zone hd _) hnull (Den_not_v hd.toDedupDefs _)).trans ?_
  rw [Bool.not_not]

/-- **The instant that a text writes**, in seconds from 1970-01-01T00:00:00Z: a date's midnight, or a date and a time of day, less what its
clock is ahead of UTC. -/
def instant? (cs : List Char) : Option Int :=
  if cs.length = 10 then (if isDate cs then some (daysTo (year cs) (month cs) (day cs) * 86400) else none)
  else if 19 ≤ cs.length ∧ isDate cs = true ∧ isClock cs = true then
    (ahead (cs.drop 19)).map fun z => daysTo (year cs) (month cs) (day cs) * 86400 + clock cs - z
  else none

omit hd in
theorem instant_small {cs : List Char} {s : Int} (h : instant? cs = some s) : s.natAbs < 2 ^ 50 := by
  have date : isDate cs = true → -865565 ≤ daysTo (year cs) (month cs) (day cs) ∧ daysTo (year cs) (month cs) (day cs) < 2 ^ 23 := fun d => by
    obtain ⟨y1, m1, d1⟩ := date_small (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d).1).1
    exact daysTo_small _ _ _ y1 m1 d1
  unfold instant? at h
  split at h
  · split at h
    · rename_i d; cases h; have := date d; omega
    · cases h
  · split at h
    · rename_i c
      obtain ⟨l, d, k⟩ := c
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have zs := ahead_small hz
      have := date d
      simp only [isClock, Bool.and_eq_true, decide_eq_true_eq] at k
      obtain ⟨-, -, -, -, v1, v2, v3, -⟩ := k
      unfold clock; omega
    · cases h

/-- time:is: whether a text writes an instant. -/
theorem Den_isinstant (t : String) (big : t.toList.length < 2 ^ 62) : Den defs reg (.s "time:is") (.s t) = some (Mu.tv (instant? t.toList).isSome) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.instant]
  refine run2 hD (Numerals.Den_chs hd.toNumDefs t) ?_
  generalize t.toList = cs at *
  have len := Den_length_v hd.toDedupDefs (reg := reg) (cs.map ch)
  rw [List.length_map] at len
  have lt := fun k : Int => run2 hD (both hD len (const hD (reg := reg) (.n k) _)) (Den_lt_n hd.toDedupDefs _ k)
  have eq10 := run2 hD (both hD len (const hD (reg := reg) (.n 10) _)) (Den_eq_v hd.toDedupDefs _ _)
  rw [show veq (.n (cs.length : Nat)) (.n 10) = decide (cs.length = 10) by
    rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]; exact ⟨fun q => by have := V.n.inj q; omega, fun q => by rw [q]; rfl⟩] at eq10
  unfold instant?
  refine when hD _ (lt 10) (fun a => ?_) fun a => when hD _ eq10 (fun b => ?_) fun b => when hD _ (lt 19) (fun c => ?_) fun c => ?_
  · have a := of_decide_eq_true a
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact const hD _ _
  · have b := of_decide_eq_true b
    rw [ite_eq_left b, Den_isdate hd cs (by omega)]
    cases isDate cs <;> rfl
  · have b := of_decide_eq_false b
    have c := of_decide_eq_true c
    rw [ite_eq_right b, ite_eq_right (by omega)]; exact const hD _ _
  · have b := of_decide_eq_false b
    have c := of_decide_eq_false c
    refine (also hd (Den_isdate hd cs (by omega)) fun _ => Den_isclock hd cs (by omega) big).trans ?_
    refine congrArg (fun b => some (Mu.tv b)) ?_
    rw [ite_eq_right b]
    by_cases d : isDate cs = true
    · by_cases e : isClock cs = true
      · rw [ite_eq_left ⟨by omega, d, e⟩, d, e, Option.isSome_map]
        have e2 := e
        simp only [isClock, Bool.and_eq_true] at e2
        exact e2.2.2.2.2.2.2.2.symm
      · rw [ite_eq_right (fun z => e z.2.2), Bool.eq_false_iff.mpr e, Bool.and_false]; rfl
    · rw [ite_eq_right (fun z => d z.2.1), Bool.eq_false_iff.mpr d, Bool.false_and]; rfl

/-- time:secs: the instant that it writes. -/
theorem Den_secs (t : String) (big : t.toList.length < 2 ^ 62) (s : Int) (h : instant? t.toList = some s) :
    Den defs reg (.s "time:secs") (.s t) = some (.n s) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.secs]
  refine run2 hD (Numerals.Den_chs hd.toNumDefs t) ?_
  generalize t.toList = cs at *
  have len := Den_length_v hd.toDedupDefs (reg := reg) (cs.map ch)
  rw [List.length_map] at len
  have date : 10 ≤ cs.length → isDate cs = true → -865565 ≤ daysTo (year cs) (month cs) (day cs) ∧ daysTo (year cs) (month cs) (day cs) < 2 ^ 23 ∧
      Den defs reg (.q #[.s "COMP", .s "time:days", .s "time:date"]) (chs cs) = some (.n (daysTo (year cs) (month cs) (day cs))) := fun l d => by
    have g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d).1).1
    obtain ⟨y1, m1, d1⟩ := date_small g
    have b := daysTo_small _ _ _ y1 m1 d1
    exact ⟨b.1, b.2, run2 hD (Den_date hd cs l g) (Den_days hd _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
  refine when hD _ (run2 hD (both hD len (const hD (.n 10) _)) (Den_gt_i hD _ _)) (fun a => ?_) fun a => ?_
  · have a := of_decide_eq_true a
    unfold instant? at h
    rw [ite_eq_right (by omega)] at h
    split at h
    · rename_i c
      obtain ⟨l, d, k⟩ := c
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have zs := ahead_small hz
      obtain ⟨b1, b2, dd⟩ := date (by omega) d
      have k2 := k
      simp only [isClock, Bool.and_eq_true, decide_eq_true_eq] at k2
      obtain ⟨g, -, -, -, v1, v2, v3, -⟩ := k2
      have num := fun (is : List Nat) (hi : ∀ i ∈ is, i < 19) (hl : is.length ≤ 4) (g : digs cs is = true) => Den_val hd (reg := reg) cs is (fun i m => by have := hi i m; omega) g hl
      have za := Den_ahead hd (reg := reg) cs l big
      rw [hz] at za
      unfold clock
      exact sub_i hd (add_i hd (mul_i hd dd (const hD (.n 86400) _) (by omega)) (add_i hd (mul_i hd (num [11, 12] (by decide) (by decide) (digs_sub g (by decide))) (const hD (.n 3600) _) (by omega))
        (add_i hd (mul_i hd (num [14, 15] (by decide) (by decide) (digs_sub g (by decide))) (const hD (.n 60) _) (by omega)) (num [17, 18] (by decide) (by decide) (digs_sub g (by decide))) (by omega)) (by omega)) (by omega)) za (by omega)
    · cases h
  · have a := of_decide_eq_false a
    unfold instant? at h
    split at h
    · rename_i l
      split at h
      · rename_i d
        cases h
        obtain ⟨b1, b2, dd⟩ := date (by omega) d
        exact mul_i hd dd (const hD (.n 86400) _) (by omega)
      · cases h
    · rw [ite_eq_right (by omega)] at h; cases h

/-! ## A while after an instant -/

/-- Whether four digits write the year of an instant. -/
def inYears (s : Int) : Bool := decide (-62167219200 ≤ s) && decide (s ≤ 253402300799)

/-- time:written: an instant's text, where four digits write its year. -/
theorem Den_written (s : Int) : Den defs reg (.s "time:written") (.n s) = some (if inYears s then .s (String.ofList (isoText s)) else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.written]
  refine when hD (inYears s) (run2 hD (both hD (run2 hD (both hD (eId hd.base _) (const hD (.n (-62167219200)) _)) (Den_ge_n hd.toDedupDefs _ _))
    (run2 hD (both hD (eId hd.base _) (const hD (.n 253402300799) _)) (Den_le_n hd.toDedupDefs _ _))) (Den_and_v hd.toDedupDefs _ _)) (fun h => ?_) fun h => ?_
  · rw [ite_eq_left h]
    have h := Bool.and_eq_true_iff.mp h
    exact Den_iso hd s (of_decide_eq_true h.1) (of_decide_eq_true h.2)
  · rw [ite_eq_right (by rw [h]; decide)]; exact const hD _ _

omit hd in
/-- A number of no more than 10^12 keeps no more than 10^13 in fourteen digits. -/
theorem kept_value {a : Int × Nat} (h : a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2) : (Decimals.kept a).1.natAbs ≤ 10 ^ 13 * 10 ^ (Decimals.kept a).2 := by
  obtain ⟨m, s⟩ := a
  simp only at h
  have hk : Decimals.digits m ≤ s + 13 := (Decimals.digits_le m (by omega)).mpr (by
    rw [show s + 13 = 12 + s + 1 by omega, Nat.pow_succ, Nat.pow_add]
    have : 0 < 10 ^ 12 * 10 ^ s := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    omega)
  have hl : (Decimals.halved m (Decimals.digits m - 14)).natAbs ≤ 10 ^ 14 := Decimals.halved_le ((Decimals.digits_le m (by omega)).mp (by omega))
  have hr : Decimals.round14 m s = (Decimals.halved m (Decimals.digits m - 14), s - (Decimals.digits m - 14)) := by
    unfold Decimals.round14; rw [ite_eq_left (by omega)]
  unfold Decimals.kept
  simp only [hr]
  split
  · rename_i c
    have : ((Decimals.halved m (Decimals.digits m - 14)).tdiv 10).natAbs = 10 ^ 13 := by rw [Int.natAbs_tdiv, c.1]; decide
    simp only [this]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  · simp only
    by_cases z : s - (Decimals.digits m - 14) = 0
    · rw [z]
      have : Decimals.digits m - 14 = 0 := by omega
      have s0 : s = 0 := by omega
      subst s0
      rw [this, Decimals.halved_zero]; omega
    · have : 10 ^ 1 ≤ 10 ^ (s - (Decimals.digits m - 14)) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_left (10 ^ 13) this
      omega

/-- The seconds in a count of units of k seconds, to the nearest. -/
def inSeconds (a : Int × Nat) (k : Nat) : Int := (Decimals.rounded (Decimals.product a ((k : Int), 0)) 0).1

omit hd in
theorem halved_small (m : Int) (k : Nat) : (Decimals.halved m k).natAbs ≤ m.natAbs := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [Decimals.halved_zero]; exact Nat.le_refl _
  · have p : 10 ≤ 10 ^ k := Nat.pow_le_pow_right (n := 10) (i := 1) (by omega) h
    have q : m.natAbs / 10 ^ k ≤ m.natAbs / 10 := Nat.div_le_div_left p (by omega)
    have r : m.natAbs % 10 ^ k ≤ m.natAbs := Nat.mod_le _ _
    simp only [Decimals.halved]
    generalize 10 ^ k = w at *
    generalize m.natAbs / w = u at *
    generalize m.natAbs % w = v at *
    split <;> split <;> omega

omit hd in
/-- The product of a number of no more than 10^12 and the seconds of a unit. -/
theorem units_small {a : Int × Nat} (fa : Decimals.Fits a) (small : a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2) {k : Nat} (hk : k ≤ 86400) :
    ((Decimals.kept a).1 * (Decimals.kept ((k : Int), 0)).1).natAbs < 10 ^ ((Decimals.kept a).2 + (Decimals.kept ((k : Int), 0)).2 + 18) ∧
      (Decimals.product a ((k : Int), 0)).1.natAbs ≤ 10 ^ 18 ∧ (Decimals.product a ((k : Int), 0)).2 < 2 ^ 62 ∧ (inSeconds a k).natAbs ≤ 10 ^ 18 := by
  have kk : Decimals.kept ((k : Int), 0) = ((k : Int), 0) := Decimals.kept_self (by simp only; omega)
  have v := kept_value small
  have ka := Decimals.kept_le fa
  have fa2 := fa.2.2
  have b : ((Decimals.kept a).1 * (k : Int)).natAbs < 10 ^ ((Decimals.kept a).2 + 0 + 18) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.add_zero, Nat.pow_add]
    have p := Nat.pow_pos (n := (Decimals.kept a).2) (show 0 < 10 by decide)
    have := Nat.mul_le_mul v hk
    generalize 10 ^ (Decimals.kept a).2 = p at *
    omega
  have r := Decimals.round14_top ((Decimals.kept a).1 * (k : Int)) ((Decimals.kept a).2 + 0) b
  have tl := Decimals.trim_le (Decimals.round14 ((Decimals.kept a).1 * (k : Int)) ((Decimals.kept a).2 + 0)).2 (Decimals.round14 ((Decimals.kept a).1 * (k : Int)) ((Decimals.kept a).2 + 0)).1
  have pb : (Decimals.product a ((k : Int), 0)).1.natAbs ≤ 10 ^ 18 ∧ (Decimals.product a ((k : Int), 0)).2 < 2 ^ 62 := by
    unfold Decimals.product; rw [kk]; simp only; omega
  refine ⟨by rw [kk]; exact b, pb.1, pb.2, ?_⟩
  unfold inSeconds Decimals.rounded
  split
  · exact pb.1
  · exact Nat.le_trans (Decimals.trim_le 0 _).1 (Nat.le_trans (halved_small _ _) pb.1)

theorem Den_plus_at (hM : Decimals.MulDefs defs) (hr : defs["dec:round"]? = some L.«dec:round») (t : String) (big : t.toList.length < 2 ^ 62) (s : Int)
    (h : instant? t.toList = some s) (hs : s.natAbs < 2 ^ 50) (x : V) (hx : Numerals.Held x) (a : Int × Nat) (ha : Numerals.numeric x = some a) (fa : Decimals.Fits a)
    (small : a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2) (k : Nat) (hk : k ≤ 86400) :
    Den defs reg (.s "time:plus_at") (.q #[.s t, x, .n k]) =
      some (if inYears (s + inSeconds a k) then .s (String.ofList (isoText (s + inSeconds a k))) else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.plus_at]
  obtain ⟨b, p1, p2, n1⟩ := units_small fa small hk
  have dec := Numerals.Den_asdec hd.toNumDefs (reg := reg) x hx.1 hx.2
  rw [ha] at dec
  have hkh : Numerals.Held (.n (k : Nat)) := ⟨rfl, fun m e => by have := V.n.inj e; simp only [MIN, MAX]; omega⟩
  have fk : Decimals.Fits ((k : Int), 0) := ⟨by simp only; omega, by simp only; omega, by simp⟩
  have args := three hD (one (reg := reg) (.s t) [x, .n (k : Nat)]) (run2 hD (two (reg := reg) (.s t) x [.n (k : Nat)]) dec) (third (reg := reg) (.s t) x (.n (k : Nat)) [])
  have unit := run2 hD (third (reg := reg) (defs := defs) (.s t) (Decimals.obj a) (.n (k : Nat)) []) (Numerals.Den_of hd.toNumDefs (.n (k : Nat)) hkh ((k : Int), 0) rfl)
  have mul := run2 hD (both hD (two (reg := reg) (.s t) (Decimals.obj a) [.n (k : Nat)]) unit) (Decimals.Den_mul hM (reg := reg) a ((k : Int), 0) fa fk (by have := fa.2.2; simp only; omega) b)
  have rnd := Decimals.Den_round_to hD hr (reg := reg) (Decimals.product a ((k : Int), 0)).1 (Decimals.product a ((k : Int), 0)).2 0 (by simp only [MIN]; omega) (by simp only [MAX]; omega) p2 (by decide)
  have n := run3 hD (both hD mul (const hD (.n 0) _)) rnd (two (.s "decimal") (.n _) [.n _])
  exact run3 hD args (add_i hd (run2 hD (one (.s t) [Decimals.obj a, .n (k : Nat)]) (Den_secs hd t big s h)) n (by change (s + inSeconds a k).natAbs < _; omega)) (Den_written hd _)

theorem Den_joined (l : List Char) : Den defs reg (.s "implode") (.q #[.s "", chs l]) = some (.s (String.ofList l)) := by
  have := Theta.Den_implode_run hd.toDedupDefs (reg := reg) l
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eK hd.base, eId hd.base, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, Option.map_some] at this
  exact this

/-- time:plus, of a text that writes an instant and a number: nothing where the number is above 10^12, for in any unit that leads past
the year 9999 or before 0000. -/
theorem Den_later (hM : Decimals.MulDefs defs) (hf : Decimals.FloorDefs defs) (hr : defs["dec:round"]? = some L.«dec:round») (t : String) (big : t.toList.length < 2 ^ 62) (s : Int)
    (h : instant? t.toList = some s) (hs : s.natAbs < 2 ^ 50) (x : V) (hx : Numerals.Held x) (a : Int × Nat) (ha : Numerals.numeric x = some a) (fa : Decimals.Fits a)
    (k : Nat) (hk : k ≤ 86400) :
    Den defs reg (.s "time:plus") (.q #[.s t, x, .n k]) =
      some (if a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2 ∧ inYears (s + inSeconds a k) = true then
        .s (String.ofList (if t.toList.length = 10 then (isoText (s + inSeconds a k)).take 10 else isoText (s + inSeconds a k))) else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.later]
  have dec := Numerals.Den_asdec hd.toNumDefs (reg := reg) x hx.1 hx.2
  rw [ha] at dec
  have dec2 := run2 hD (two (reg := reg) (.s t) x [.n (k : Nat)]) dec
  have f1 := fa.1
  have f3 := fa.2.2
  have up := run2 hD (both hD (const hD (Decimals.obj (10 ^ 12, 0)) _) dec2) (Decimals.Den_ge hf (reg := reg) (10 ^ 12) a.1 0 a.2 (by decide) f3 (by decide) (by decide) (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  have dn := run2 hD (both hD dec2 (const hD (Decimals.obj (-10 ^ 12, 0)) _)) (Decimals.Den_ge hf (reg := reg) a.1 (-10 ^ 12) a.2 0 f3 (by decide) (by simp only [MIN]; omega) (by simp only [MAX]; omega) (by decide) (by decide))
  have test := run2 hD (both hD up dn) (Den_and_v hd.toDedupDefs _ _)
  have cast : ((10 : Int) ^ 12 * 10 ^ a.2) = ((10 ^ 12 * 10 ^ a.2 : Nat) : Int) := by rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]; rfl
  have b : (decide (a.1 * 10 ^ 0 ≤ 10 ^ 12 * 10 ^ a.2) && decide (-10 ^ 12 * 10 ^ a.2 ≤ a.1 * 10 ^ 0)) = decide (a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, Int.pow_zero, Int.mul_one, Int.neg_mul, cast]
    omega
  rw [b] at test
  refine when hD _ test (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    have plus := Den_plus_at hd hM hr (reg := reg) t big s h hs x hx a ha fa c k hk
    have len := Den_length_v hd.toDedupDefs (reg := reg) (t.toList.map ch)
    rw [List.length_map] at len
    have long := run2 hD (both hD (run3 hD (one (reg := reg) (.s t) [x, .n (k : Nat)]) (Numerals.Den_chs hd.toNumDefs t) len) (const hD (.n 10) _)) (Den_gt_i hD _ _)
    refine run2 hD (both hD plus long) ?_
    by_cases y : inYears (s + inSeconds a k) = true
    · rw [ite_eq_left y, ite_eq_left ⟨c, y⟩]
      have nul : Den defs reg (.s "null") (.s (String.ofList (isoText (s + inSeconds a k)))) = some (Mu.tv false) := by rw [eP hd.null (by decide)]; rfl
      refine when hD _ (run2 hD (both hD (run2 hD (one _ [_]) nul) (two _ _ [])) (Numerals.Den_or2 hd.toNumDefs _ _)) (fun l => ?_) fun l => ?_
      · have l : 10 < ((t.toList.length : Nat) : Int) := by simpa using l
        rw [ite_eq_right (by omega)]; exact one _ [_]
      · have l : ¬ 10 < ((t.toList.length : Nat) : Int) := by simpa using l
        have ten : t.toList.length = 10 := by
          unfold instant? at h
          split at h
          · assumption
          · split at h
            · omega
            · cases h
        rw [ite_eq_left ten]
        have tk := Den_take hd.onBase (reg := reg) ((isoText (s + inSeconds a k)).map ch) 10 (by simp [isoText, d2, d4])
        rw [← List.map_take] at tk
        have cs := Numerals.Den_chs hd.toNumDefs (reg := reg) (String.ofList (isoText (s + inSeconds a k)))
        rw [String.toList_ofList] at cs
        exact run2 hD (both hD (const hD _ _) (run2 hD (both hD (run2 hD (one _ [_]) cs) (const hD (.n 10) _)) tk)) (Den_joined hd _)
    · rw [ite_eq_right y, ite_eq_right (fun z => y z.2)]
      exact when hD true (run2 hD (both hD (run2 hD (one _ [_]) (Den_null_v hd.toDedupDefs [])) (two _ _ [])) (Numerals.Den_or2 hd.toNumDefs _ _)) (fun _ => one _ [_]) fun z => absurd z (by decide)
  · rw [ite_eq_right (fun z => of_decide_eq_false c z.1)]; exact const hD _ _

/-- **time:shift.** The instant that is a number of units of k seconds after the one that a text writes: written as that is, a date
for a date, and nothing where the text writes no instant, where the other isn't a number, or past the years 0000 to 9999. -/
theorem Den_timeshift (hM : Decimals.MulDefs defs) (hf : Decimals.FloorDefs defs) (hr : defs["dec:round"]? = some L.«dec:round») (t : String) (big : t.toList.length < 2 ^ 62)
    (x : V) (hx : Numerals.Held x) (fa : ∀ a, Numerals.numeric x = some a → Decimals.Fits a) (k : Nat) (hk : k ≤ 86400) :
    Den defs reg (.s "time:shift") (.q #[.s t, x, .n k]) = some (match instant? t.toList, Numerals.numeric x with
      | some s, some a => if a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2 ∧ inYears (s + inSeconds a k) = true then
          .s (String.ofList (if t.toList.length = 10 then (isoText (s + inSeconds a k)).take 10 else isoText (s + inSeconds a k))) else .q #[]
      | _, _ => .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.shifted]
  have dec := Numerals.Den_asdec hd.toNumDefs (reg := reg) x hx.1 hx.2
  have isn : Den defs reg (.q #[.s "COMP", .s "dec:is", .s "value:as_dec", .n 2]) (.q #[.s t, x, .n (k : Nat)]) = some (Mu.tv (Numerals.numeric x).isSome) := by
    refine run3 hD (two (reg := reg) (.s t) x [.n (k : Nat)]) dec ?_
    cases Numerals.numeric x with
    | none => exact Numerals.Den_isdec_atom hd.toNumDefs x hx.1
    | some a => exact Decimals.Den_is hD _ _
  have test := run2 hD (both hD (run2 hD (one (reg := reg) (.s t) [x, .n (k : Nat)]) (Den_isinstant hd t big)) isn) (Den_and_v hd.toDedupDefs _ _)
  cases h : instant? t.toList with
  | none => rw [h] at test; exact when hD false test (fun z => absurd z (by decide)) fun _ => const hD _ _
  | some s =>
    cases ha : Numerals.numeric x with
    | none => rw [h, ha] at test; exact when hD false test (fun z => absurd z (by decide)) fun _ => const hD _ _
    | some a =>
      rw [h, ha] at test
      exact when hD true test (fun _ => Den_later hd hM hf hr t big s h (instant_small h) x hx a ha (fa a ha) k hk) fun z => absurd z (by decide)

/-! ## What is written is read back -/

omit hd in
theorem dig_digit (n : Nat) : (dig n).isDigit = true ∧ Join.digitVal (dig n) = n % 10 :=
  (by decide : ∀ m < 10, (Nat.digitChar m).isDigit = true ∧ Join.digitVal (Nat.digitChar m) = m) (n % 10) (Nat.mod_lt _ (by decide))

omit hd in
theorem two_digits (n : Nat) (h : n < 100) : Join.digitsVal [dig (n / 10), dig n] = n := by
  simp only [Join.digitsVal, List.foldl, (dig_digit _).2]; omega

omit hd in
/-- **The instant that an instant's text writes is that one**, from the year 0000 to the year 9999. -/
theorem instant_iso (s : Int) (h : inYears s = true) : instant? (isoText s) = some s := by
  have h := Bool.and_eq_true_iff.mp h
  have h0 := of_decide_eq_true h.1
  have h1 := of_decide_eq_true h.2
  have cy := civil_year (s / 86400) (by omega) (by omega)
  have cv := civil_valid (s / 86400)
  have back := daysTo_civil (s / 86400)
  have ml : monthDays (civil (s / 86400)).1 (civil (s / 86400)).2.1 ≤ 31 := by unfold monthDays; repeat' split <;> omega
  unfold isoText
  generalize civil (s / 86400) = c at *
  obtain ⟨y, m, d⟩ := c
  simp only at *
  obtain ⟨m1, m2, d1, d2'⟩ := id cv
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le cy.1
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by omega)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s % 86400 by omega)
  rw [hr]
  simp only [Int.toNat_natCast]
  have r1 : r < 86400 := by omega
  have H := two_digits (r / 3600) (by omega)
  have I := two_digits (r % 3600 / 60) (by omega)
  have S := two_digits (r % 60) (by omega)
  have M := two_digits m (by omega)
  have D := two_digits d (by omega)
  have Y : Join.digitsVal (d4 y) = y := by
    simp only [Join.digitsVal, d4, List.foldl, (dig_digit _).2]; omega
  generalize hcs : d4 y ++ '-' :: d2 m ++ '-' :: d2 d ++ 'T' :: d2 (r / 3600) ++ ':' :: d2 (r % 3600 / 60) ++ ':' :: d2 (r % 60) ++ ['Z'] = cs
  have vy : year cs = y := by subst hcs; exact Y
  have vm : month cs = m := by subst hcs; exact M
  have vd : day cs = d := by subst hcs; exact D
  have vh : val cs [11, 12] = r / 3600 := by subst hcs; exact H
  have vi : val cs [14, 15] = r % 3600 / 60 := by subst hcs; exact I
  have vs : val cs [17, 18] = r % 60 := by subst hcs; exact S
  have len : cs.length = 20 := by subst hcs; rfl
  have past : cs.drop 19 = ['Z'] := by subst hcs; rfl
  have g1 : digs cs [0, 1, 2, 3, 5, 6, 8, 9] = true := by
    subst hcs; simp [digs, pick, d4, d2, dig_digit]
  have g2 : digs cs [11, 12, 14, 15, 17, 18] = true := by
    subst hcs; simp [digs, pick, d4, d2, dig_digit]
  have p4 : cs.getD 4 ' ' = '-' := by subst hcs; rfl
  have p7 : cs.getD 7 ' ' = '-' := by subst hcs; rfl
  have p10 : cs.getD 10 ' ' = 'T' := by subst hcs; rfl
  have p13 : cs.getD 13 ' ' = ':' := by subst hcs; rfl
  have p16 : cs.getD 16 ' ' = ':' := by subst hcs; rfl
  have az : ahead ['Z'] = some 0 := by decide
  have isd : isDate cs = true := by
    unfold isDate; rw [g1, p4, p7, vy, vm, vd]
    simpa using cv
  have isc : isClock cs = true := by
    unfold isClock; rw [g2, p10, p13, p16, vh, vi, vs, past, az]
    simp; omega
  unfold instant?
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, isd, isc⟩, past, az, vy, vm, vd, back]
  unfold clock
  rw [vh, vi, vs]
  simp only [Option.map_some, Option.some.injEq]
  omega

end
DEFS_OF("../../../../lambda/base", "time:add_days", "time:add_hours", "time:add_minutes", "time:add_seconds");

section
variable {defs : Defs} {reg : Reg} (hd : DateDefs defs)
include hd

/-- An instant some units after another, by the definition that names the unit: time:add_days, time:add_hours, time:add_minutes and time:add_seconds. -/
theorem Den_added {n : String} {k : Nat} (h : defs[n]? = some (.q #[.s "COMP", .s "time:plus", .q #[.s "CONS", .n 1, .n 2, .q #[.s "CONST", .n k]]])) (t x : V) :
    Den defs reg (.s n) (.q #[t, x]) = Den defs reg (.s "time:plus") (.q #[t, x, .n k]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg h, eC hd.base]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [three hD (one t [x]) (two t x []) (const hD (.n k) _), Option.bind_some]

omit hd in
theorem units_named : L.«time:add_days» = .q #[.s "COMP", .s "time:plus", .q #[.s "CONS", .n 1, .n 2, .q #[.s "CONST", .n (86400 : Nat)]]] ∧
    L.«time:add_hours» = .q #[.s "COMP", .s "time:plus", .q #[.s "CONS", .n 1, .n 2, .q #[.s "CONST", .n (3600 : Nat)]]] ∧
    L.«time:add_minutes» = .q #[.s "COMP", .s "time:plus", .q #[.s "CONS", .n 1, .n 2, .q #[.s "CONST", .n (60 : Nat)]]] ∧
    L.«time:add_seconds» = .q #[.s "COMP", .s "time:plus", .q #[.s "CONS", .n 1, .n 2, .q #[.s "CONST", .n (1 : Nat)]]] := ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## In lambda/base as it stands -/

set_option maxRecDepth 8000 in
private theorem held1 :
    coreTable["tpl:imod"]? = some L.«tpl:imod» ∧
    coreTable["tpl:pad2"]? = some L.«tpl:pad2» ∧
    coreTable["tpl:pad4"]? = some L.«tpl:pad4» ∧
    coreTable["tpl:cv1"]? = some L.«tpl:cv1» ∧
    coreTable["tpl:cv2"]? = some L.«tpl:cv2» ∧
    coreTable["tpl:cv3"]? = some L.«tpl:cv3» ∧
    coreTable["tpl:cv4"]? = some L.«tpl:cv4» ∧
    coreTable["tpl:cv5"]? = some L.«tpl:cv5» ∧
    coreTable["tpl:civil"]? = some L.«tpl:civil» ∧
    coreTable["tpl:iso_fmt"]? = some L.«tpl:iso_fmt» ∧
    coreTable["time:days"]? = some L.«time:days» ∧
    coreTable["time:date"]? = some L.«time:date» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

set_option maxRecDepth 8000 in
private theorem held2 :
    coreTable["time:secs"]? = some L.«time:secs» ∧
    coreTable["time:is"]? = some L.«time:is» ∧
    coreTable["time:is_date"]? = some L.«time:is_date» ∧
    coreTable["time:is_clock"]? = some L.«time:is_clock» ∧
    coreTable["time:zone"]? = some L.«time:zone» ∧
    coreTable["time:past_fraction"]? = some L.«time:past_fraction» ∧
    coreTable["time:in_digits"]? = some L.«time:in_digits» ∧
    coreTable["time:written"]? = some L.«time:written» ∧
    coreTable["time:plus_at"]? = some L.«time:plus_at» ∧
    coreTable["time:plus"]? = some L.«time:plus» ∧
    coreTable["time:shift"]? = some L.«time:shift» := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> core_get

theorem _root_.Core.OnBase.dateDefs {defs : Defs} (h : OnBase defs) : DateDefs defs :=
  { toNumDefs := h.numDefs,
    imod := ext_some h held1.1, pad2 := ext_some h held1.2.1, pad4 := ext_some h held1.2.2.1, cv1 := ext_some h held1.2.2.2.1,
    cv2 := ext_some h held1.2.2.2.2.1, cv3 := ext_some h held1.2.2.2.2.2.1, cv4 := ext_some h held1.2.2.2.2.2.2.1,
    cv5 := ext_some h held1.2.2.2.2.2.2.2.1, civil := ext_some h held1.2.2.2.2.2.2.2.2.1,
    iso := ext_some h held1.2.2.2.2.2.2.2.2.2.1, days := ext_some h held1.2.2.2.2.2.2.2.2.2.2.1,
    date := ext_some h held1.2.2.2.2.2.2.2.2.2.2.2, secs := ext_some h held2.1, instant := ext_some h held2.2.1,
    is_date := ext_some h held2.2.2.1, is_clock := ext_some h held2.2.2.2.1, zone := ext_some h held2.2.2.2.2.1,
    past := ext_some h held2.2.2.2.2.2.1, in_digits := ext_some h held2.2.2.2.2.2.2.1,
    written := ext_some h held2.2.2.2.2.2.2.2.1, plus_at := ext_some h held2.2.2.2.2.2.2.2.2.1,
    later := ext_some h held2.2.2.2.2.2.2.2.2.2.1, shifted := ext_some h held2.2.2.2.2.2.2.2.2.2.2 }

set_option maxRecDepth 8000 in
/-- **The instant a number of units after another**, as a rule answers it: where t writes the instant s and u spells a number a, what
time:shift answers is the text of s and that many seconds, rounded to the nearest, a date for a date, or the empty sequence where a is above
10^12 or that year is not one of four digits. -/
theorem shifted (t u : String) (big : t.toList.length < 2 ^ 62) (s : Int) (h : instant? t.toList = some s) (a : Int × Nat)
    (ha : Numerals.numeric (.s u) = some a) (fa : Decimals.Fits a) (k : Nat) (hk : k ≤ 86400) (v : Obj)
    (hv : prim "time:shift" (.q [.a t, .a u, .n k]) = some v) :
    v.toV = if a.1.natAbs ≤ 10 ^ 12 * 10 ^ a.2 ∧ inYears (s + inSeconds a k) = true then
      .s (String.ofList (if t.toList.length = 10 then (isoText (s + inSeconds a k)).take 10 else isoText (s + inSeconds a k))) else .q #[] := by
  have on := onBase_core
  have g := den_given (reg := fun _ => none) on.baseDefs "time:shift" (by decide) (.q [.a t, .a u, .n k]) v (by rw [← hv]; simp [prim, givenNames])
  have hr : coreTable["dec:round"]? = some L.«dec:round» := by core_get
  have run := Den_timeshift on.dateDefs (reg := fun _ => none) on.mulDefs on.floorDefs hr t big (.s u) ⟨rfl, fun _ h => by cases h⟩
    (fun b hb => by rw [ha] at hb; cases hb; exact fa) k hk
  rw [h, ha] at run
  exact Option.some.inj (g.symm.trans run)

end Core.Dates
