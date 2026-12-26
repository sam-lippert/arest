import Ast.Says.Solve
/-! Numbers as they are written: that a natural number is read from its digits, and that numbers are ordered by their size. -/
namespace Ast
open Sq

theorem toString_ne (n : Nat) : toString n ≠ "" := by
  intro h
  have := congrArg String.toList h
  rw [show toString n = n.repr from rfl, Nat.toList_repr] at this
  exact Nat.toDigits_ne_nil this
theorem codes_toString (n : Nat) : Text.codes (toString n) = (Nat.toDigits 10 n).map (·.toNat) := by
  rw [Text.codes, show toString n = n.repr from rfl, Nat.toList_repr]
theorem digit_code {c : Char} (h : c.isDigit = true) : Text.digit c.toNat = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Text.digit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1, h.2⟩
theorem allDigits_toString (n : Nat) : Text.allDigits (toString n) = true := by
  simp only [Text.allDigits, Bool.and_eq_true, bne_iff_ne, ne_eq, all_eq, List.all_eq_true, codes_toString, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨toString_ne n, fun c hc => digit_code (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)⟩
theorem toNat_toString (n : Nat) : Text.toNat (toString n) = n := by
  rw [Text.toNat, codes_toString, fold_eq, List.foldl_map]
  refine Eq.trans ?_ (Nat.ofDigitChars_ten_toDigits (n := n))
  rw [Nat.ofDigitChars_eq_foldl]
  exact congrArg (fun f => List.foldl f 0 (Nat.toDigits 10 n)) (funext fun a => funext fun c => by rw [Nat.mul_comm]; rfl)

theorem numeral_nat (n : Nat) : numeral (.ofNat n) = some (false, n, "") := by
  have s : (Ob.ofNat n).shown = toString n := rfl
  simp only [numeral, show (Ob.ofNat n).atomic = true from rfl, s, allDigits_toString, toNat_toString]
  rfl
theorem before_two (x y : Ob) : beforeAll [x] [y] = if x == y then false else beforeAtom x y := by
  unfold beforeAll
  have : find? (fun p : Ob × Ob => !(p.1 == p.2)) (zip [x] [y]) = if x == y then none else some (x, y) := by
    simp only [zip, find?, keep_eq, List.filter_cons, List.filter_nil]; cases h : (x == y) <;> simp
  rw [show (find? (fun (x, y) => !(x == y)) (zip [x] [y])) = find? (fun p : Ob × Ob => !(p.1 == p.2)) (zip [x] [y]) from rfl, this]
  cases x == y <;> simp
/-- The one of two numbers that is less comes first. -/
theorem before_nat (a b : Nat) : before (.ofNat a) (.ofNat b) = decide (a < b) := by
  have same : (Ob.ofNat a == Ob.ofNat b) = decide (a = b) := by
    rw [Bool.eq_iff_iff, Ob.beq_iff, Ob.den_ofNat, Ob.den_ofNat, decide_eq_true_eq, Obj.atom.injEq]
    exact Nat.repr_inj
  rw [before, show atoms (.ofNat a) = [.ofNat a] from rfl, show atoms (.ofNat b) = [.ofNat b] from rfl, before_two, same]
  by_cases e : a = b
  · subst e; simp
  · rw [decide_eq_false e]
    simp only [beforeAtom, numeral_nat, smaller]
    simp [Text.less]

end Ast
