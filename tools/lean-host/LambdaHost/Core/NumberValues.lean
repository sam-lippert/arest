import LambdaHost.Core.Numerals
/-
NUMBERS IN RULES. A value is a number where it is one that 64 bits hold or a text that spells a decimal, in exponent notation
or without (numeric). value:plus, value:minus, value:times, value:over and value:rounded answer of two numbers the text of the
decimal that dec:add and the others make of theirs, and the empty sequence where either is no number (Den_unoperated) or the
divisor is 0 (Den_value_over_zero).
-/
namespace Core.Numerals
open Mu Algebra
open Core.Decimals (trim Den_times run2 run3 run4 both three const when one two third nth)
open Core.Join (digitVal digitsVal signSplit)
open Core.Compare (digitVal_lt foldl_digits digitsVal_lt digitsVal_append isDigit_cases)

/-! ## Exponents, and a value as a decimal -/

section values
variable {defs : Defs} {reg : Reg} (hd : NumDefs defs)
include hd

theorem Den_or2 (a b : Bool) : Den defs reg (.s "fp:or2") (.q #[Mu.tv a, Mu.tv b]) = some (Mu.tv (a || b)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.or2]
  refine when hD a (one _ [_]) (fun h => ?_) fun h => ?_
  · rw [h]; exact const hD _ _
  · rw [h]; exact two _ _ []

omit hd in
/-- A whole number that 64 bits hold, or a plain decimal. -/
def plain (t : String) : Bool := whole t || pointed (signSplit t.toList).2

/-- value:is_mantlex. -/
theorem Den_plain (t : String) : Den defs reg (.s "value:is_mantlex") (.s t) = some (Mu.tv (plain t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.mantlex]
  exact run2 hD (both hD (Den_isint hd t) (Den_isdec hd t)) (Den_or2 hd _ _)

omit hd in
/-- A text cut at its first e: what stands before it, and after it without a plus sign. -/
def cut (t : String) : String × String :=
  (String.ofList (t.toList.take (t.toList.idxOf 'e')), unplus (String.ofList (t.toList.drop (t.toList.idxOf 'e' + 1))))

/-- value:exp_parts. -/
theorem Den_parts (t : String) (hl : t.toList.length < 2 ^ 62) : Den defs reg (.s "value:exp_parts") (.s t) =
    some (if 'e' ∈ t.toList then .q #[.s (cut t).1, .s (cut t).2] else .q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.parts]
  refine run3 hD (Den_chs hd t) (both hD (run2 hD (both hD (const hD (.s "e") _) (eId hd.base _)) (Den_idx hd 'e' t.toList (by omega))) (eId hd.base _)) ?_
  unfold cut place
  generalize t.toList = cs at *
  have p1 : ∀ p : Nat, Den defs reg (.n 1) (.q #[.n p, chs cs]) = some (.n p) := fun p => one _ [_]
  have q : ∀ p : Nat, Den defs reg (lam% S(A("COMP"), A("eq"), S(A("CONS"), N(1), K(N(0))))) (.q #[.n p, chs cs]) = some (Mu.tv (decide (p = 0))) := fun p => by
    have := run2 hD (both hD (p1 p) (const hD (.n 0) _)) (Den_eq_v hd.toDedupDefs _ _)
    rwa [show veq (.n (p : Nat)) (.n 0) = decide (p = 0) by
      rw [Bool.eq_iff_iff, veq_iff, decide_eq_true_eq]
      exact ⟨fun h => by have := V.n.inj h; omega, fun h => by rw [h]; rfl⟩] at this
  by_cases h : 'e' ∈ cs
  · rw [ite_eq_left h, ite_eq_left h]
    have hi := List.idxOf_lt_length_iff.mpr h
    generalize cs.idxOf 'e' = i at *
    refine when hD _ (q (i + 1)) (fun b => absurd (of_decide_eq_true b) (by omega)) fun _ => ?_
    have p2 := two (defs := defs) (reg := reg) (.n (i + 1 : Nat)) (chs cs) []
    have m := Den_minus hd.toDedupDefs (reg := reg) (i + 1 : Nat) 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show ((i + 1 : Nat) : Int) - 1 = (i : Nat) by omega] at m
    have f := run2 hD (both hD (run2 hD (both hD (p1 (i + 1)) (const hD _ _)) m) p2) (Den_firstn hd (reg := reg) (cs.map ch) i (by rw [List.length_map]; omega))
    have g := Den_dropn hd (reg := reg) (i + 1) (cs.map ch) (by rw [List.length_map]; omega) (by omega)
    rw [← List.map_take] at f
    rw [← List.map_drop] at g
    exact both hD (run2 hD (both hD (const hD _ _) f) (Den_joined hd _))
      (run2 hD (run2 hD (both hD (const hD _ _) g) (Den_joined hd _)) (Den_unplus hd _))
  · rw [ite_eq_right h, ite_eq_right h]
    exact when hD _ (q 0) (fun _ => const hD _ _) fun b => absurd b (by decide)

omit hd in
/-- Whether 64 bits hold a decimal times ten to the x. -/
def fitting (d : Int × Nat) (x : Int) : Bool :=
  if (d.2 : Int) < x then decide (x - d.2 ≤ 18) && decide ((d.1.natAbs : Int) ≤ MAX / 10 ^ (x - d.2).toNat) else decide (-400 ≤ x)

/-- value:exp_fits. -/
theorem Den_fitting (d : Int × Nat) (x : Int) (h₁ : MIN ≤ d.1) (h₂ : d.1 ≤ MAX) (hx : x ≤ MAX) :
    Den defs reg (.s "value:exp_fits") (.q #[Decimals.obj d, .n x]) = some (Mu.tv (fitting d x)) := by
  have hD := hd.toDecDefs
  obtain ⟨m, s⟩ := d
  simp only at h₁ h₂
  rw [Den_def defs reg hd.fits]
  have o1 := one (defs := defs) (reg := reg) (Decimals.obj (m, s)) [.n x]
  have o2 := two (defs := defs) (reg := reg) (Decimals.obj (m, s)) (.n x) []
  have sc := run2 hD o1 (third (.s "decimal") (.n m) (.n (s : Nat)) [])
  have mt := run2 hD o1 (two (.s "decimal") (.n m) [.n (s : Nat)])
  unfold fitting
  refine when hD (decide ((s : Int) < x)) (run2 hD (both hD o2 sc) (Decimals.Den_gt_i hD _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [ite_eq_left (show ((m, s).2 : Int) < x from b)]
    simp only
    have mi := Den_minus hd.toDedupDefs (reg := reg) x s (by simp only [MIN]; omega) (by omega)
    obtain ⟨k, hk⟩ : ∃ k : Nat, x - s = k := ⟨(x - s).toNat, by omega⟩
    rw [hk] at mi
    have g := run2 hD (both hD o2 sc) mi
    rw [hk]
    refine when hD (decide ((k : Int) ≤ 18)) (run2 hD (both hD g (const hD _ _)) (Den_le_n hd.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · have hk18 : k ≤ 18 := by have := of_decide_eq_true c; omega
      rw [c, Bool.true_and]
      have hp : (0 : Int) < 10 ^ k := Int.pow_pos (by omega)
      have hq : MAX.tdiv ((10 ^ k : Nat) : Int) = MAX / 10 ^ k := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by decide), Int.natCast_pow]; rfl
      have hq1 : (0 : Int) ≤ MAX / 10 ^ k := Int.ediv_nonneg (by decide) (Int.le_of_lt hp)
      have hq2 : MAX / 10 ^ k * 10 ≤ MAX := by
        have h10 : (10 : Int) ≤ 10 ^ k := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Int.pow_succ]; have : (0 : Int) < 10 ^ j := Int.pow_pos (by omega)
          omega
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h10 hq1) (Int.ediv_mul_le _ (by omega))
      have ov := Decimals.Den_over hD (reg := reg) MAX ((10 ^ k : Nat) : Int) (by rw [Int.natCast_pow]; simp only [Int.cast_ofNat_Int]; omega) (by rw [hq]; simp only [MIN]; omega) (by rw [hq]; omega)
      rw [hq] at ov
      have al := run2 hD (both hD (run2 hD mt (Decimals.Den_absolute hD m)) (run2 hD (both hD (const hD _ _) (run2 hD g (Decimals.Den_ten_pow hD k hk18))) ov)) (Den_le_n hd.toDedupDefs _ _)
      rw [Int.toNat_natCast]
      refine al.trans (congrArg (fun z => some (Mu.tv z)) (decide_eq_decide.mpr ?_))
      generalize MAX / 10 ^ k = q at *
      by_cases z : m < MIN + 1
      · rw [ite_eq_left z]; simp only [MIN, MAX] at *; omega
      · rw [ite_eq_right z]
    · rw [c, Bool.false_and]; exact const hD _ _
  · have b := of_decide_eq_false b
    rw [ite_eq_right (show ¬ ((m, s).2 : Int) < x from b)]
    exact run2 hD (both hD o2 (const hD _ _)) (Den_ge_n hd.toDedupDefs _ _)

omit hd in
/-- A decimal times ten to the x. -/
def shifted (d : Int × Nat) (x : Int) : Int × Nat :=
  if (d.2 : Int) < x then (d.1 * 10 ^ (x - d.2).toNat, 0) else trim d.1 (d.2 - x).toNat

/-- dec:shift, where 64 bits hold the outcome. -/
theorem Den_shift (d : Int × Nat) (x : Int) (h₁ : MIN ≤ d.1) (h₂ : d.1 ≤ MAX) (hs : d.2 < 2 ^ 61) (hx : x ≤ MAX) (h : fitting d x = true) :
    Den defs reg (.s "dec:shift") (.q #[Decimals.obj d, .n x]) = some (Decimals.obj (shifted d x)) := by
  have hD := hd.toDecDefs
  obtain ⟨m, s⟩ := d
  simp only at h₁ h₂ hs
  rw [Den_def defs reg hd.shift]
  have o1 := one (defs := defs) (reg := reg) (Decimals.obj (m, s)) [.n x]
  have o2 := two (defs := defs) (reg := reg) (Decimals.obj (m, s)) (.n x) []
  have sc := run2 hD o1 (third (.s "decimal") (.n m) (.n (s : Nat)) [])
  have mt := run2 hD o1 (two (.s "decimal") (.n m) [.n (s : Nat)])
  unfold fitting at h
  unfold shifted
  have hx0 : -400 ≤ x := by split at h <;> simp at h <;> omega
  have mi := run2 hD (both hD sc o2) (Den_minus hd.toDedupDefs (reg := reg) s x (by simp only [MIN, MAX] at *; omega) (by simp only [MAX]; omega))
  refine when hD (decide ((0 : Int) ≤ s - x)) (run2 hD (both hD mi (const hD _ _)) (Den_ge_n hd.toDedupDefs _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [ite_eq_right (show ¬ ((m, s).2 : Int) < x from by simp only; omega)]
    have e : ((s : Int) - x) = ((s : Int) - x).toNat := by omega
    rw [e] at mi
    exact run2 hD (both hD mt mi) (Decimals.Den_mk hD m _ (by omega) h₁ h₂)
  · have b := of_decide_eq_false b
    have c : ((m, s).2 : Int) < x := by simp only; omega
    rw [ite_eq_left c] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨k, hk⟩ : ∃ k : Nat, x - s = k := ⟨(x - s).toNat, by omega⟩
    rw [hk] at h ⊢
    rw [Int.toNat_natCast] at h ⊢
    have g := run2 hD (both hD o2 sc) (Den_minus hd.toDedupDefs (reg := reg) x s (by simp only [MIN]; omega) (by omega))
    rw [hk] at g
    have hp : (0 : Int) < 10 ^ k := Int.pow_pos (by omega)
    have hb : (m.natAbs : Int) * 10 ^ k ≤ MAX := Int.le_trans (Int.mul_le_mul_of_nonneg_right h.2 (Int.le_of_lt hp)) (Int.ediv_mul_le _ (by omega))
    have hm : ((m * 10 ^ k).natAbs : Int) = m.natAbs * 10 ^ k := by rw [Int.natAbs_mul, Int.natCast_mul]; congr 1
    rw [← hm] at hb
    have tm := Decimals.Den_times hD (reg := reg) m ((10 ^ k : Nat) : Int) (by rw [Int.natCast_pow]; simp only [MIN, MAX, Int.cast_ofNat_Int] at *; omega) (by rw [Int.natCast_pow]; simp only [MAX, Int.cast_ofNat_Int] at *; omega)
    rw [show ((10 ^ k : Nat) : Int) = 10 ^ k from Int.natCast_pow _ _] at tm
    have mk := Decimals.Den_mk hD (reg := reg) (m * 10 ^ k) 0 (by omega) (by simp only [MIN, MAX] at *; omega) (by simp only [MAX] at *; omega)
    have tp := Decimals.Den_ten_pow hD (reg := reg) k (by omega)
    rw [show ((10 ^ k : Nat) : Int) = 10 ^ k from Int.natCast_pow _ _] at tp
    exact run2 hD (both hD (run2 hD (both hD mt (run2 hD g tp)) tm) (const hD _ _)) mk

omit hd in
/-- A mantissa, an e and a whole number, in thirty characters or fewer, that 64 bits hold. -/
def powered (t : String) : Bool :=
  decide (t.toList.length ≤ 30) && decide ('e' ∈ t.toList) && plain (cut t).1 && whole (cut t).2 && fitting (decimal (cut t).1) (number (cut t).2)

omit hd in
theorem number_bounds (t : String) (h : whole t = true) : MIN ≤ number t ∧ number t ≤ MAX := by
  have h : (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
    decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h := h.2
  show MIN ≤ (if (signSplit t.toList).1 then -(digitsVal (signSplit t.toList).2 : Int) else digitsVal (signSplit t.toList).2) ∧
    (if (signSplit t.toList).1 then -(digitsVal (signSplit t.toList).2 : Int) else digitsVal (signSplit t.toList).2) ≤ MAX
  generalize digitsVal (signSplit t.toList).2 = v at *
  generalize (signSplit t.toList).1 = g at h ⊢
  simp only [MIN, MAX]
  cases g
  · simp only [Bool.false_eq_true, ite_false] at h ⊢; omega
  · simp only [ite_true] at h ⊢; omega

omit hd in
theorem plain_short (t : String) (h : plain t = true) : t.toList.length ≤ 20 := by
  have : (signSplit t.toList).2.length ≤ 19 := by
    unfold plain at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have h : (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
        decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)) = true := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2
    · simp only [pointed, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  rcases split_cases t.toList with ⟨-, z⟩ | ⟨-, z⟩
  · rw [z, List.length_cons]; omega
  · rw [z] at this; omega

omit hd in
/-- What a plain text spells, 64 bits hold. -/
theorem decimal_bounds (t : String) (h : plain t = true) : MIN ≤ (decimal t).1 ∧ (decimal t).1 ≤ MAX ∧ (decimal t).2 < 2 ^ 61 := by
  show MIN ≤ (if '.' ∈ t.toList then trim (if (signSplit t.toList).1 then -(mantissa (signSplit t.toList).2 : Int) else mantissa (signSplit t.toList).2)
    (scale (signSplit t.toList).2) else (number t, 0)).1 ∧ (if '.' ∈ t.toList then trim (if (signSplit t.toList).1 then -(mantissa (signSplit t.toList).2 : Int) else mantissa (signSplit t.toList).2)
    (scale (signSplit t.toList).2) else (number t, 0)).1 ≤ MAX ∧ (if '.' ∈ t.toList then trim (if (signSplit t.toList).1 then -(mantissa (signSplit t.toList).2 : Int) else mantissa (signSplit t.toList).2)
    (scale (signSplit t.toList).2) else (number t, 0)).2 < 2 ^ 61
  have hw : whole t = true → '.' ∉ t.toList := fun h b => by
    have h : (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
      decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)) = true := h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have : '.' ∈ (signSplit t.toList).2 := by
      rcases split_cases t.toList with ⟨-, z⟩ | ⟨-, z⟩
      · rw [z] at b; simpa using b
      · rwa [z]
    exact absurd (h.1.2 _ this) (by decide)
  have hp : pointed (signSplit t.toList).2 = true → '.' ∈ t.toList := fun h => by
    have : '.' ∈ (signSplit t.toList).2 := by
      simp only [pointed, Bool.and_eq_true, decide_eq_true_eq] at h
      exact List.idxOf_lt_length_iff.mp (by omega)
    rcases split_cases t.toList with ⟨-, z⟩ | ⟨-, z⟩
    · rw [z]; exact List.mem_cons_of_mem _ this
    · rwa [z] at this
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [ite_eq_right (hw h)]
    exact ⟨(number_bounds t h).1, (number_bounds t h).2, Nat.pow_pos (by omega)⟩
  · rw [ite_eq_left (hp h)]
    have hm := mantissa_lt h
    have hs : scale (signSplit t.toList).2 ≤ 19 := by
      unfold scale; rw [List.length_drop]
      simp only [pointed, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    generalize scale (signSplit t.toList).2 = s at *
    generalize mantissa (signSplit t.toList).2 = m at *
    have b := Decimals.trim_le s (if (signSplit t.toList).1 then -(m : Int) else m)
    have c : (if (signSplit t.toList).1 then -(m : Int) else m).natAbs = m := by split <;> omega
    rw [c] at b
    simp only [MIN, MAX]; omega

/-- value:is_explex. -/
theorem Den_powered (t : String) : Den defs reg (.s "value:is_explex") (.s t) = some (Mu.tv (powered t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.explex]
  have len := run2 hD (Den_chs hd (reg := reg) t) (Den_length_v hd.toDedupDefs (t.toList.map ch))
  rw [List.length_map] at len
  unfold powered
  refine when hD (decide ((30 : Int) < t.toList.length)) (run2 hD (both hD len (const hD _ _)) (Decimals.Den_gt_i hD _ _)) (fun b => ?_) fun b => ?_
  · have b := of_decide_eq_true b
    rw [decide_eq_false (by omega)]; simp only [Bool.false_and]; exact const hD _ _
  have b := of_decide_eq_false b
  rw [decide_eq_true (show t.toList.length ≤ 30 by omega), Bool.true_and]
  refine run2 hD (Den_parts hd t (by omega)) ?_
  by_cases he : 'e' ∈ t.toList
  · rw [ite_eq_left he, decide_eq_true he, Bool.true_and]
    generalize (cut t).1 = a
    generalize (cut t).2 = b
    have pa := one (defs := defs) (reg := reg) (.s a) [.s b]
    have pb := two (defs := defs) (reg := reg) (.s a) (.s b) []
    refine when hD false (Den_null_v hd.toDedupDefs [_, _]) (fun z => absurd z (by decide)) fun _ => ?_
    refine when hD _ (run2 hD pa (Den_plain hd a)) (fun h1 => ?_) fun h1 => ?_
    · rw [h1, Bool.true_and]
      refine when hD _ (run2 hD pb (Den_isint hd b)) (fun h2 => ?_) fun h2 => ?_
      · rw [h2, Bool.true_and]
        have db := decimal_bounds a h1
        exact run2 hD (both hD (run2 hD pa (Den_parse hd a (Bool.or_eq_true_iff.mp h1) (by have := plain_short a h1; omega))) (run2 hD pb (Den_number hd b h2)))
          (Den_fitting hd _ _ db.1 db.2.1 (number_bounds b h2).2)
      · rw [h2, Bool.false_and]; exact const hD _ _
    · rw [h1]; simp only [Bool.false_and]; exact const hD _ _
  · rw [ite_eq_right he, decide_eq_false he]; simp only [Bool.false_and]
    exact when hD true (Den_null_v hd.toDedupDefs []) (fun _ => const hD _ _) fun z => absurd z (by decide)

omit hd in
/-- Whether a text spells a decimal. -/
def spelled (t : String) : Bool := plain t || powered t

omit hd in
/-- The decimal that it spells. -/
def spelling (t : String) : Int × Nat :=
  if powered t then shifted (decimal (cut t).1) (number (cut t).2) else decimal t

/-- value:is_declex. -/
theorem Den_spelled (t : String) : Den defs reg (.s "value:is_declex") (.s t) = some (Mu.tv (spelled t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.declex]
  exact run2 hD (both hD (Den_plain hd t) (Den_powered hd t)) (Den_or2 hd _ _)

/-- value:dec_lex. -/
theorem Den_spelling (t : String) (h : spelled t = true) :
    Den defs reg (.s "value:dec_lex") (.s t) = some (Decimals.obj (spelling t)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.declexed]
  unfold spelling
  refine when hD _ (Den_powered hd t) (fun p => ?_) fun p => ?_
  · rw [ite_eq_left p]
    simp only [powered, Bool.and_eq_true, decide_eq_true_eq] at p
    obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := p
    rw [Den_def defs reg hd.parseexp]
    have pt := Den_parts hd (reg := reg) t (by omega)
    rw [ite_eq_left p2] at pt
    have db := decimal_bounds _ p3
    exact run2 hD (both hD (run3 hD pt (one _ [_]) (Den_parse hd _ (Bool.or_eq_true_iff.mp p3) (by have := plain_short _ p3; omega)))
      (run3 hD pt (two _ _ []) (Den_number hd _ p4))) (Den_shift hd _ _ db.1 db.2.1 db.2.2 (number_bounds _ p4).2 p5)
  · rw [ite_eq_right (by rw [p]; decide)]
    have q : plain t = true := by unfold spelled at h; rwa [p, Bool.or_false] at h
    exact Den_parse hd t (Bool.or_eq_true_iff.mp q) (by have := plain_short t q; omega)

omit hd in
/-- An atom as the decimal that it is, if it is one. -/
def numeric : V → Option (Int × Nat)
  | .s t => if spelled t then some (spelling t) else none
  | .n m => some (m, 0)
  | .q _ => none

omit hd in
theorem unpowered (t : String) (h : plain t = true) : powered t = false := by
  have : 'e' ∉ t.toList := fun e => by
    have : 'e' ∈ (signSplit t.toList).2 := by
      rcases split_cases t.toList with ⟨-, z⟩ | ⟨-, z⟩
      · rw [z] at e; simpa using e
      · rwa [z]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · have h : (!(signSplit t.toList).2.isEmpty && decide ((signSplit t.toList).2.length ≤ 19) && (signSplit t.toList).2.all Char.isDigit &&
        decide (digitsVal (signSplit t.toList).2 ≤ if (signSplit t.toList).1 then 2 ^ 63 else 2 ^ 63 - 1)) = true := h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact absurd (h.1.2 _ this) (by decide)
    · simp only [pointed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, h5⟩ := h
      generalize (signSplit t.toList).2 = ds at *
      have sp : ds = ds.take (ds.idxOf '.') ++ '.' :: ds.drop (ds.idxOf '.' + 1) := by
        have e := List.getElem_idxOf (show ds.idxOf '.' < ds.length by omega)
        conv => lhs; rw [← List.take_append_drop (ds.idxOf '.') ds, List.drop_eq_getElem_cons (show ds.idxOf '.' < ds.length by omega), e]
      rw [sp] at this
      rcases List.mem_append.mp this with z | z
      · exact absurd (h4 _ z) (by decide)
      · rcases List.mem_cons.mp z with z | z
        · exact absurd z (by decide)
        · exact absurd (h5 _ z) (by decide)
  unfold powered
  rw [decide_eq_false this]; simp

theorem Den_isdec_atom (x : V) (h : isAtomV x = true) : Den defs reg (.s "dec:is") x = some (Mu.tv false) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.isDec]
  refine when hD true ?_ (fun _ => const hD _ _) fun z => absurd z (by decide)
  have := Den_atom hd.toDedupDefs (reg := reg) x
  cases x with
  | q l => simp [isAtomV] at h
  | s t => exact this
  | n m => exact this

/-- value:as_dec, of an atom that 64 bits hold: the decimal that it is, or itself. -/
theorem Den_asdec (x : V) (h : isAtomV x = true) (hn : ∀ m, x = .n m → MIN ≤ m ∧ m ≤ MAX) :
    Den defs reg (.s "value:as_dec") x = some (match numeric x with | some d => Decimals.obj d | none => x) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.asdec]
  refine when hD false (Den_isdec_atom hd x h) (fun z => absurd z (by decide)) fun _ => ?_
  have lex : ∀ y, x = y → Den defs reg (.s "value:lexof") y = some (match y with | .n m => .s (toString m) | _ => y) := fun y e => by
    subst e
    rw [Den_def defs reg hd.lexof]
    cases x with
    | q l => simp [isAtomV] at h
    | s t => exact when hD false (Den_isnum_s hd.toDedupDefs t) (fun z => absurd z (by decide)) fun _ => eId hd.base _
    | n m => exact when hD true (Den_isnum_n hd.toDedupDefs m) (fun _ => Den_numtext hd m) fun z => absurd z (by decide)
  have lx := lex x rfl
  have at_ := Den_atom hd.toDedupDefs (reg := reg) x
  cases x with
  | q l => simp [isAtomV] at h
  | s t =>
    refine when hD true at_ (fun _ => ?_) fun z => absurd z (by decide)
    refine when hD _ (run2 hD lx (Den_spelled hd t)) (fun p => ?_) fun p => ?_
    · rw [show numeric (.s t) = some (spelling t) from ite_eq_left p]; exact run2 hD lx (Den_spelling hd t p)
    · rw [show numeric (.s t) = none from ite_eq_right (by rw [p]; decide)]; exact eId hd.base _
  | n m =>
    refine when hD true at_ (fun _ => ?_) fun z => absurd z (by decide)
    have w := whole_back m (hn m rfl).1 (hn m rfl).2
    have pl : plain (toString m) = true := by unfold plain; rw [w.1]; rfl
    have up := unpowered _ pl
    have sp : spelled (toString m) = true := by unfold spelled; rw [pl]; rfl
    have dc := (decimal_back m 0 (fun _ => hn m rfl) (fun z => absurd z (by omega))).2
    simp only [writing, ite_true, String.ofList_toList] at dc
    have s2 := Den_spelling hd (reg := reg) _ sp
    unfold spelling at s2
    rw [up, ite_eq_right (by decide), dc] at s2
    refine when hD _ (run2 hD lx (Den_spelled hd _)) (fun _ => run2 hD lx s2) fun z => ?_
    rw [sp] at z; exact absurd z (by decide)

/-- value:text: a decimal as it is written, and an atom as itself. -/
theorem Den_shown (m : Int) (s : Nat) (hs : s < 2 ^ 62) (h₁ : MIN ≤ m) (h₂ : m ≤ MAX) :
    Den defs reg (.s "value:text") (Decimals.obj (m, s)) = some (.s (String.ofList (writing m s))) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.shown]
  exact when hD true (Decimals.Den_is hD _ _) (fun _ => Den_text hd m s hs h₁ h₂) fun z => absurd z (by decide)

/-! ## Arithmetic on values -/

omit hd in
/-- An atom that the mu holds: a text, or a number of 64 bits. -/
def Held (x : V) : Prop := isAtomV x = true ∧ ∀ m, x = .n m → MIN ≤ m ∧ m ≤ MAX

/-- dec:of, of a value that is a number. -/
theorem Den_of (x : V) (h : Held x) (d : Int × Nat) (hd' : numeric x = some d) : Den defs reg (.s "dec:of") x = some (Decimals.obj d) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.dec]
  refine when hD false (Den_isdec_atom hd x h.1) (fun z => absurd z (by decide)) fun _ => ?_
  have := Den_asdec hd (reg := reg) x h.1 h.2
  rwa [hd'] at this

/-- value:numbers: whether both are numbers. -/
theorem Den_numbers (x y : V) (hx : Held x) (hy : Held y) :
    Den defs reg (.s "value:numbers") (.q #[x, y]) = some (Mu.tv ((numeric x).isSome && (numeric y).isSome)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.numbers]
  have each : ∀ z, Held z → Den defs reg (.q #[.s "COMP", .s "value:is_declex", .s "value:lexof"]) z = some (Mu.tv (numeric z).isSome) := fun z hz => by
    have lx := hd.lexof
    cases z with
    | q l => exact absurd hz.1 (by simp [isAtomV])
    | s t =>
      have l : Den defs reg (.s "value:lexof") (.s t) = some (.s t) := by
        rw [Den_def defs reg lx]; exact when hD false (Den_isnum_s hd.toDedupDefs t) (fun z => absurd z (by decide)) fun _ => eId hd.base _
      refine (run2 hD l (Den_spelled hd t)).trans ?_
      cases h : spelled t
      · rw [show numeric (.s t) = none from ite_eq_right (by rw [h]; decide)]; rfl
      · rw [show numeric (.s t) = some (spelling t) from ite_eq_left h]; rfl
    | n m =>
      have l : Den defs reg (.s "value:lexof") (.n m) = some (.s (toString m)) := by
        rw [Den_def defs reg lx]; exact when hD true (Den_isnum_n hd.toDedupDefs m) (fun _ => Den_numtext hd m) fun z => absurd z (by decide)
      have w := whole_back m (hz.2 m rfl).1 (hz.2 m rfl).2
      have sp : spelled (toString m) = true := by unfold spelled plain; rw [w.1]; rfl
      exact (run2 hD l (Den_spelled hd _)).trans (by rw [sp]; rfl)
  have al : Den defs reg (.q #[.s "ALPHA", .q #[.s "COMP", .s "value:is_declex", .s "value:lexof"]]) (.q #[x, y]) =
      some (.q #[Mu.tv (numeric x).isSome, Mu.tv (numeric y).isSome]) := by
    have := Theta.Den_each hd.toBaseDefs (reg := reg) (.q #[.s "COMP", .s "value:is_declex", .s "value:lexof"]) id (fun z => Mu.tv (numeric z).isSome) [x, y]
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact each _ hx
        · rw [List.mem_singleton.mp hz]; exact each _ hy)
    exact this
  exact run3 hD (both hD (one _ [_]) (two _ _ [])) al (Den_and_v hd.toDedupDefs _ _)

omit hd in
/-- What an operation of two values is written as: value:plus, value:minus, value:times. -/
def operated (op : String) : V := .q #[.s "COND", .s "value:numbers", .q #[.s "COMP", .s "value:text", .s op], .q #[.s "CONST", .q #[]]]

/-- An operation on two numbers answers the decimal of its outcome as it is written. -/
theorem Den_operated (op : String) (x y : V) (hx : Held x) (hy : Held y) (a b r : Int × Nat) (ha : numeric x = some a) (hb : numeric y = some b)
    (h : Den defs reg (.s op) (.q #[x, y]) = some (Decimals.obj r)) (h₁ : MIN ≤ r.1) (h₂ : r.1 ≤ MAX) (hs : r.2 < 2 ^ 62) :
    Den defs reg (operated op) (.q #[x, y]) = some (.s (String.ofList (writing r.1 r.2))) := by
  have hD := hd.toDecDefs
  have n := Den_numbers hd (reg := reg) x y hx hy
  rw [ha, hb] at n
  exact when hD true n (fun _ => run2 hD h (Den_shown hd r.1 r.2 hs h₁ h₂)) fun z => absurd z (by decide)

/-- And one where either is no number answers none. -/
theorem Den_unoperated (op : String) (x y : V) (hx : Held x) (hy : Held y) (h : numeric x = none ∨ numeric y = none) :
    Den defs reg (operated op) (.q #[x, y]) = some (.q #[]) := by
  have hD := hd.toDecDefs
  have n := Den_numbers hd (reg := reg) x y hx hy
  have e : ((numeric x).isSome && (numeric y).isSome) = false := by rcases h with h | h <;> rw [h] <;> simp
  rw [e] at n
  exact when hD false n (fun z => absurd z (by decide)) fun _ => const hD _ _

/-- An operand that is a number is taken as its decimal. -/
theorem Den_of14 (x : V) (h : Held x) (d : Int × Nat) (e : numeric x = some d) (f : Decimals.Fits d) :
    Den defs reg (.s "dec:of14") x = some (Decimals.obj (Decimals.kept d)) := by
  rw [Den_def defs reg hd.of14]
  exact run2 hd.toDecDefs (Den_of hd x h d e) (Decimals.Den_op14 hd.toDecDefs d.1 d.2 f.1 f.2.2)

/-- An operation takes its two operands as decimals first, so that it answers of two numbers what it answers of their decimals. -/
theorem taken_first {op : String} {rest : List V} {body : V} (hb : defs[op]? = some body)
    (hc : body = .q ((V.s "COMP" :: rest) ++ [V.q #[.s "CONS", .q #[.s "COMP", .s "dec:of14", .n 1], .q #[.s "COMP", .s "dec:of14", .n 2]]]).toArray)
    (x y : V) (hx : Held x) (hy : Held y) (a b : Int × Nat) (ha : numeric x = some a) (hb' : numeric y = some b) (fa : Decimals.Fits a) (fb : Decimals.Fits b) :
    Den defs reg (.s op) (.q #[x, y]) = Den defs reg (.s op) (.q #[Decimals.obj a, Decimals.obj b]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hb, hc]
  have h1 := both hD (run2 hD (one (reg := reg) x [y]) (Den_of14 hd x hx a ha fa)) (run2 hD (two x y []) (Den_of14 hd y hy b hb' fb))
  have h2 := both hD (run2 hD (one (reg := reg) (Decimals.obj a) [Decimals.obj b]) (Decimals.Den_of14 hD a fa)) (run2 hD (two (Decimals.obj a) (Decimals.obj b) []) (Decimals.Den_of14 hD b fb))
  generalize (V.q #[.s "CONS", .q #[.s "COMP", .s "dec:of14", .n 1], .q #[.s "COMP", .s "dec:of14", .n 2]]) = g at *
  have last : ∀ (l : List V) (z w : V), Den defs reg g z = Den defs reg g w → compL (Den defs reg) (l ++ [g]) z = compL (Den defs reg) (l ++ [g]) w := by
    intro l z w h
    induction l with
    | nil => simpa [compL] using h
    | cons f l ih =>
      cases l with
      | nil => simp only [List.nil_append, List.cons_append, compL] at ih ⊢; rw [ih]
      | cons f' l => simp only [List.cons_append, compL] at ih ⊢; rw [ih]
  rw [List.cons_append, eC hd.base, eC hd.base]
  exact last rest _ _ (h1.trans h2.symm)

/-- value:plus: the sum of two numbers, as it is written. -/
theorem Den_value_plus (x y : V) (hx : Held x) (hy : Held y) (a b : Int × Nat) (ha : numeric x = some a) (hb : numeric y = some b) (fa : Decimals.Fits a) (fb : Decimals.Fits b) :
    Den defs reg (.s "value:plus") (.q #[x, y]) = some (.s (String.ofList (writing (Decimals.added a b).1 (Decimals.added a b).2))) := by
  have ka := Decimals.kept_le fa
  have kb := Decimals.kept_le fb
  have ha2 := fa.2.2
  have hb2 := fb.2.2
  have le := Decimals.summed_bounds (Decimals.kept a) (Decimals.kept b) ka.1 kb.1 (by omega) (by omega)
  rw [Den_def defs reg hd.vplus]
  exact Den_operated hd "dec:add" x y hx hy a b (Decimals.added a b) ha hb
    ((taken_first hd hd.add (rest := [.s "dec:sum"]) rfl x y hx hy a b ha hb fa fb).trans (Decimals.Den_add hd.toDecDefs a b fa fb)) le.1 le.2.1 le.2.2

/-- value:minus: their difference. -/
theorem Den_value_minus (x y : V) (hx : Held x) (hy : Held y) (a b : Int × Nat) (ha : numeric x = some a) (hb : numeric y = some b) (fa : Decimals.Fits a) (fb : Decimals.Fits b) :
    Den defs reg (.s "value:minus") (.q #[x, y]) = some (.s (String.ofList (writing (Decimals.taken a b).1 (Decimals.taken a b).2))) := by
  have hD := hd.toDecDefs
  have ka := Decimals.kept_le fa
  have kb := Decimals.kept_le fb
  have ha2 := fa.2.2
  have hb2 := fb.2.2
  have le := Decimals.summed_bounds (Decimals.kept a) (-(Decimals.kept b).1, (Decimals.kept b).2) ka.1 (by simp only [Int.natAbs_neg]; exact kb.1) (by omega) (by simp only; omega)
  rw [Den_def defs reg hd.vminus]
  refine Den_operated hd "dec:sub" x y hx hy a b (Decimals.taken a b) ha hb (Eq.trans ?_ (Decimals.Den_sub hD (reg := reg) a b fa fb)) le.1 le.2.1 le.2.2
  rw [Den_def defs reg hd.sub]
  have h1 := Den_of14 hd (reg := reg) x hx a ha fa
  have h2 := Den_of14 hd (reg := reg) y hy b hb fb
  have h3 := Decimals.Den_of14 hD (reg := reg) a fa
  have h4 := Decimals.Den_of14 hD (reg := reg) b fb
  show Den defs reg (lam% S(A("COMP"), A("dec:sum"), S(A("CONS"), S(A("COMP"), A("dec:of14"), N(1)), S(A("COMP"), S(A("CONS"), N(1),
    S(A("COMP"), A("-"), S(A("CONS"), K(N(0)), N(2))), N(3)), A("dec:of14"), N(2))))) _ =
    Den defs reg (lam% S(A("COMP"), A("dec:sum"), S(A("CONS"), S(A("COMP"), A("dec:of14"), N(1)), S(A("COMP"), S(A("CONS"), N(1),
    S(A("COMP"), A("-"), S(A("CONS"), K(N(0)), N(2))), N(3)), A("dec:of14"), N(2))))) _
  simp only [eC hd.base, compL, eS hd.base, List.mapM_cons, List.mapM_nil, eN1, eN2, h1, h2, h3, h4, Option.bind_some, Option.bind_eq_bind, Option.pure_def]

/-- value:times: their product, where it has no more than eighteen digits before the point. -/
theorem Den_value_times (hM : Decimals.MulDefs defs) (x y : V) (hx : Held x) (hy : Held y) (a b : Int × Nat) (ha : numeric x = some a) (hb : numeric y = some b)
    (fa : Decimals.Fits a) (fb : Decimals.Fits b) (hs : a.2 + b.2 < 2 ^ 62)
    (h : ((Decimals.kept a).1 * (Decimals.kept b).1).natAbs < 10 ^ ((Decimals.kept a).2 + (Decimals.kept b).2 + 18)) :
    Den defs reg (.s "value:times") (.q #[x, y]) = some (.s (String.ofList (writing (Decimals.product a b).1 (Decimals.product a b).2))) := by
  have ka := Decimals.kept_le fa
  have kb := Decimals.kept_le fb
  have r := Decimals.round14_top _ _ h
  have le : MIN ≤ (Decimals.product a b).1 ∧ (Decimals.product a b).1 ≤ MAX ∧ (Decimals.product a b).2 < 2 ^ 62 := by
    show MIN ≤ (trim (Decimals.round14 _ _).1 (Decimals.round14 _ _).2).1 ∧ (trim (Decimals.round14 _ _).1 (Decimals.round14 _ _).2).1 ≤ MAX ∧
      (trim (Decimals.round14 _ _).1 (Decimals.round14 _ _).2).2 < 2 ^ 62
    generalize Decimals.round14 _ _ = z at *
    have := Decimals.trim_le z.2 z.1
    simp only [MIN, MAX]; omega
  rw [Den_def defs reg hd.vtimes]
  exact Den_operated hd "dec:mul" x y hx hy a b (Decimals.product a b) ha hb
    ((taken_first hd hM.mul (rest := [.s "dec:mk", .s "dec:mul_sign", .s "dec:mul_top", .s "dec:mul_limbs", .s "dec:mul_halves", .s "dec:mul_parts"]) rfl
      x y hx hy a b ha hb fa fb).trans (Decimals.Den_mul hM a b fa fb hs h)) le.1 le.2.1 le.2.2

omit hd in
theorem quotient_bounds (a b : Int × Nat) (h0 : (Decimals.kept b).1 ≠ 0)
    (hq : ((Decimals.kept a).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept a).2)).natAbs /
      ((Decimals.kept b).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept b).2)).natAbs < 10 ^ 17) :
    MIN ≤ (Decimals.quotient a b).1 ∧ (Decimals.quotient a b).1 ≤ MAX ∧ (Decimals.quotient a b).2 < 2 ^ 62 := by
  have hn : 0 < ((Decimals.kept b).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept b).2)).natAbs :=
    Int.natAbs_pos.mpr (Int.mul_ne_zero h0 (Int.pow_ne_zero (by decide)))
  unfold Decimals.quotient
  simp only
  generalize (Decimals.kept a).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept a).2) = m at *
  generalize (Decimals.kept b).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept b).2) = n at *
  have sm := Decimals.quotient_small m.natAbs n.natAbs hn hq
  have hf : Decimals.fraction (m.natAbs / n.natAbs) ≤ 14 := by unfold Decimals.fraction; split <;> omega
  generalize Decimals.fraction (m.natAbs / n.natAbs) = f at *
  have nd := Decimals.nearest_digit (m.natAbs * 10 ^ f) n.natAbs hn
  rw [Nat.pow_succ, ← Nat.mul_assoc] at sm
  have hv : Decimals.nearest m.natAbs n.natAbs f ≤ 10 ^ 17 := by
    unfold Decimals.nearest; rw [← nd]
    generalize m.natAbs * 10 ^ f * 10 / n.natAbs = z at *
    split <;> omega
  generalize Decimals.nearest m.natAbs n.natAbs f = v at *
  have c : (if (!(decide (m < 0) == decide (n < 0))) = true then -(v : Int) else v).natAbs = v := by split <;> omega
  have := Decimals.trim_le f (if (!(decide (m < 0) == decide (n < 0))) = true then -(v : Int) else v)
  rw [c] at this
  simp only [MIN, MAX]; omega

/-- value:over: their quotient, where the divisor isn't 0. -/
theorem Den_value_over (hM : Decimals.DivDefs defs) (x y : V) (hx : Held x) (hy : Held y) (a b : Int × Nat) (ha : numeric x = some a) (hb : numeric y = some b)
    (fa : Decimals.Fits a) (fb : Decimals.Fits b) (hb0 : b.1 ≠ 0) (h0 : (Decimals.kept b).1 ≠ 0)
    (hq : ((Decimals.kept a).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept a).2)).natAbs /
      ((Decimals.kept b).1 * 10 ^ (max (Decimals.kept a).2 (Decimals.kept b).2 - (Decimals.kept b).2)).natAbs < 10 ^ 17) :
    Den defs reg (.s "value:over") (.q #[x, y]) = some (.s (String.ofList (writing (Decimals.quotient a b).1 (Decimals.quotient a b).2))) := by
  have hD := hd.toDecDefs
  have le := quotient_bounds a b h0 hq
  rw [Den_def defs reg hd.vover]
  have n := Den_numbers hd (reg := reg) x y hx hy
  rw [ha, hb] at n
  have v : veq (.n b.1) (.n 0) = false := by
    cases h : veq (.n b.1) (.n 0)
    · rfl
    · exact absurd (V.n.inj ((veq_iff _ _).mp h)) hb0
  have nz := run3 hD (both hD (run3 hD (two (reg := reg) x y []) (Den_of hd y hy b hb) (two (.s "decimal") (.n b.1) [.n (b.2 : Nat)])) (const hD (.n 0) _))
    (Den_eq_v hd.toDedupDefs _ _) (Den_not_v hd.toDedupDefs _)
  rw [v] at nz
  refine when hD true (when hD true n (fun _ => nz) fun z => absurd z (by decide)) (fun _ => ?_) fun z => absurd z (by decide)
  refine run2 hD ((taken_first hd hM.quot (rest := [.s "dec:mk", .s "dec:div_sign", .s "dec:div_round", .s "dec:div_digits", .s "dec:div_start"]) rfl
      x y hx hy a b ha hb fa fb).trans (Decimals.Den_div hM a b fa fb h0 hq)) (Den_shown hd _ _ le.2.2 le.1 le.2.1)

/-- And by 0 there is none. -/
theorem Den_value_over_zero (x y : V) (hx : Held x) (hy : Held y) (b : Int × Nat) (hb : numeric y = some b) (h0 : b.1 = 0) :
    Den defs reg (.s "value:over") (.q #[x, y]) = some (.q #[]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.vover]
  have n := Den_numbers hd (reg := reg) x y hx hy
  have nz := run3 hD (both hD (run3 hD (two (reg := reg) x y []) (Den_of hd y hy b hb) (two (.s "decimal") (.n b.1) [.n (b.2 : Nat)])) (const hD (.n 0) _))
    (Den_eq_v hd.toDedupDefs _ _) (Den_not_v hd.toDedupDefs _)
  rw [h0, show veq (.n 0) (.n 0) = true from (veq_iff _ _).mpr rfl] at nz
  refine when hD false (when hD _ n (fun _ => nz) fun _ => const hD _ _) (fun z => absurd z (by decide)) fun _ => const hD _ _

/-- value:rounded: a number with at most k digits after the point. -/
theorem Den_value_rounded (hr : defs["dec:round"]? = some L.«dec:round») (x y : V) (hx : Held x) (hy : Held y) (a : Int × Nat) (k : Nat)
    (ha : numeric x = some a) (hk : numeric y = some ((k : Int), 0)) (h₁ : MIN < a.1) (h₂ : a.1 ≤ MAX) (hs : a.2 < 2 ^ 62) (hk2 : k < 2 ^ 62) :
    Den defs reg (.s "value:rounded") (.q #[x, y]) = some (.s (String.ofList (writing (Decimals.rounded a k).1 (Decimals.rounded a k).2))) := by
  have hD := hd.toDecDefs
  have n := Den_numbers hd (reg := reg) x y hx hy
  rw [ha, hk] at n
  have le : MIN ≤ (Decimals.rounded a k).1 ∧ (Decimals.rounded a k).1 ≤ MAX ∧ (Decimals.rounded a k).2 < 2 ^ 62 := by
    unfold Decimals.rounded
    split
    · omega
    · have hb := Decimals.halved_bounds a.1 (a.2 - k) h₁ h₂
      have := Decimals.trim_le k (Decimals.halved a.1 (a.2 - k))
      simp only [MIN, MAX] at *; omega
  rw [Den_def defs reg hd.vrounded]
  exact when hD true n (fun _ => run3 hD (both hD (run2 hD (one _ [_]) (Den_of hd x hx a ha)) (run3 hD (two _ _ []) (Den_of hd y hy _ hk) (two _ _ [_])))
    (Decimals.Den_round_to hD hr a.1 a.2 k h₁ h₂ hs hk2) (Den_shown hd _ _ le.2.2 le.1 le.2.1)) fun z => absurd z (by decide)

end values

end Core.Numerals
