import LambdaHost.Core.JoinCore
/-
CHARACTERS AND NUMBERS IN FORMS. What the forms that read a text are made of: a character as the atom that chars answers,
and the mu's comparisons, sums and conditions, each with what it answers.
-/
namespace Core.Compare
open Core.Join

/-! ### Characters as the mu's atoms -/

/-- A character as the core reads it: the one-character atom chars answers. -/
def chObj (c : Char) : Obj := .a (String.singleton c)

theorem singleton_inj {c d : Char} (h : String.singleton c = String.singleton d) : c = d := by
  have := congrArg String.toList h
  simpa using this

theorem beq_singleton (c d : Char) : (String.singleton c == String.singleton d) = (c == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨singleton_inj, fun e => e ▸ rfl⟩

theorem isDigit_cases {c : Char} (h : c.isDigit = true) :
    c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨ c = '5' ∨ c = '6' ∨ c = '7' ∨ c = '8' ∨ c = '9' := by
  have hb : 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 := by
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2⟩
  have hc : c = Char.ofNat c.toNat := (Char.ofNat_toNat c).symm
  have : c.toNat = c.val.toNat := rfl
  rw [this] at hc
  generalize c.val.toNat = n at hc hb
  subst hc
  rcases (by omega : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Forms over numbers -/

/-- Whether two forms answer the same object. -/
def eqF (a b : Form) : Form := .comp (.prim "eq") (.pair a b)
/-- Greater than: the mu's own gt, which lambda/base calls and never defines. -/
def gtF (a b : Form) : Form := .comp (.prim "gt") (.pair a b)
/-- Less than, as gt with its arguments swapped: lambda/base defines lt, so a form that names it would mean
lambda/base's definition wherever that table is read. -/
def ltF (a b : Form) : Form := gtF b a
/-- A sum, which the mu answers below 2^63; every sum the comparison makes is below 10^18. -/
def addF (a b : Form) : Form := .comp (.prim "+") (.pair a b)
/-- A product, which the mu answers below 2^63; every product the scan and the padding make is below 10^18. -/
def mulF (a b : Form) : Form := .comp (.prim "*") (.pair a b)
/-- Both of two truth values. -/
def andF (a b : Form) : Form := .comp (.prim "and") (.pair a b)
/-- A number. -/
def nF (k : Nat) : Form := .const (.n k)

theorem evF_eqF {a b : Form} {x u v : Obj} (ha : evF a x = some u) (hb : evF b x = some v) :
    evF (eqF a b) x = some (tv (Obj.beq u v)) := by
  simp [eqF, evF_comp, evF_pair, ha, hb, evF_prim, prim_eq]

theorem evF_ltF_n {a b : Form} {x : Obj} {j k : Nat} (ha : evF a x = some (.n j)) (hb : evF b x = some (.n k)) :
    evF (ltF a b) x = some (tv (decide (j < k))) := by
  simp [ltF, gtF, evF_comp, evF_pair, ha, hb, evF_prim, prim_gt_n]

theorem evF_gtF_a {a b : Form} {x : Obj} {s t : String} (ha : evF a x = some (.a s)) (hb : evF b x = some (.a t)) :
    evF (gtF a b) x = some (tv (compare s t == .gt)) := by
  simp [gtF, evF_comp, evF_pair, ha, hb, evF_prim, prim_gt_a]

theorem evF_addF {a b : Form} {x : Obj} {j k : Nat} (ha : evF a x = some (.n j)) (hb : evF b x = some (.n k))
    (h : j + k < 2 ^ 63) : evF (addF a b) x = some (.n (j + k)) := by
  simp [addF, evF_comp, evF_pair, ha, hb, evF_prim, prim_plus _ _ h]

theorem evF_mulF {a b : Form} {x : Obj} {j k : Nat} (ha : evF a x = some (.n j)) (hb : evF b x = some (.n k))
    (h : j * k < 2 ^ 63) : evF (mulF a b) x = some (.n (j * k)) := by
  simp [mulF, evF_comp, evF_pair, ha, hb, evF_prim, prim_times _ _ h]

theorem evF_andF {a b : Form} {x : Obj} {p q : Bool} (ha : evF a x = some (tv p)) (hb : evF b x = some (tv q)) :
    evF (andF a b) x = some (tv (p && q)) := by
  simp [andF, evF_comp, evF_pair, ha, hb, evF_prim, prim_and]

theorem evF_cond_tv {p f g : Form} {x : Obj} {b : Bool} (h : evF p x = some (tv b)) :
    evF (.cond p f g) x = if b then evF f x else evF g x := by
  cases b
  · exact evF_cond_F _ _ _ _ h
  · exact evF_cond_T _ _ _ _ h

end Core.Compare
