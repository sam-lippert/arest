import LambdaHost.Core.JoinCore
/-
COMPARISONS ARE FORMS. A rule's comparison ("Timestamp1 < Timestamp2", "Span Size is at most 3") holds of two values
as Join.holds says: as decimal numbers where both are numerals of at most eighteen digits, as text otherwise
(Join.compareVal). holdsF is that comparison as one form of the core, over the mu's primitives (chars, gt, +, *, eq,
and, apndl, id, null, tl) and lambda/base's member, and evF_holdsF proves it answers Join.holds for any two values,
each an atom of text.

A value is read as a numeral by a scan of its characters after the sign, nineteen steps at most, since a numeral has at
most eighteen digits and a point. The scan accumulates digits only while fewer than eighteen are read, so every number
it makes is below 10^18, within the mu's 64 bits; read to the end, it finds a numeral exactly where Join.numParts does,
with the same values (scan_numParts). Two numerals are ordered by sign, then integer part, then fraction, the shorter
fraction padded with zeros to the longer's length (compareVal_parts): each quantity stays below 10^18, where the cross
products the spec compares would reach 10^36.
-/
namespace Core.Compare
open Core.Join

/-! ### The order of two numerals by their parts -/

theorem foldl_digits (b : List Char) : ∀ n, b.foldl (fun n c => n * 10 + digitVal c) n = n * 10 ^ b.length + digitsVal b := by
  induction b with
  | nil => intro n; simp [digitsVal]
  | cons c b ih =>
    intro n
    simp only [List.foldl_cons, digitsVal, List.length_cons]
    rw [ih, ih (0 * 10 + digitVal c)]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
    rw [Nat.add_mul, ← Nat.add_assoc]
    congr 1
    rw [Nat.mul_comm (10 ^ b.length) 10, ← Nat.mul_assoc]

theorem digitsVal_append (a b : List Char) : digitsVal (a ++ b) = digitsVal a * 10 ^ b.length + digitsVal b := by
  rw [digitsVal, List.foldl_append, foldl_digits]; rfl

theorem digitVal_lt {c : Char} (h : c.isDigit = true) : digitVal c < 10 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [digitVal]
  have a : c.val.toNat ≤ 57 := h2
  have b : 48 ≤ c.val.toNat := h1
  show c.val.toNat - 48 < 10
  omega

theorem foldl_digits_lt : ∀ (cs : List Char) (n : Nat), (∀ c ∈ cs, c.isDigit = true) →
    cs.foldl (fun n c => n * 10 + digitVal c) n < (n + 1) * 10 ^ cs.length
  | [], n, _ => by simp
  | c :: cs, n, h => by
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have hc := digitVal_lt (h c (by simp))
    have ih := foldl_digits_lt cs (n * 10 + digitVal c) (fun x hx => h x (by simp [hx]))
    have : (n * 10 + digitVal c + 1) * 10 ^ cs.length ≤ (n + 1) * (10 ^ cs.length * 10) := by
      rw [Nat.mul_comm (10 ^ cs.length) 10, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem digitsVal_lt (cs : List Char) (h : ∀ c ∈ cs, c.isDigit = true) : digitsVal cs < 10 ^ cs.length := by
  have := foldl_digits_lt cs 0 h
  simpa [digitsVal] using this

/-- Lexicographic on (high, low) is the order of high * B + low, the lows under B. -/
theorem compare_lex (I1 I2 P1 P2 B : Nat) (h1 : P1 < B) (h2 : P2 < B) :
    compare (I1 * B + P1) (I2 * B + P2) = (match compare I1 I2 with | .eq => compare P1 P2 | o => o) := by
  rcases Nat.lt_trichotomy I1 I2 with h | h | h
  · have : I1 * B + P1 < I2 * B + P2 := by
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    rw [Nat.compare_eq_lt.mpr this, Nat.compare_eq_lt.mpr h]
  · subst h
    rw [show compare I1 I1 = .eq from Nat.compare_eq_eq.mpr rfl]
    rcases Nat.lt_trichotomy P1 P2 with k | k | k
    · rw [Nat.compare_eq_lt.mpr k, Nat.compare_eq_lt.mpr (by omega)]
    · subst k; rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
    · rw [Nat.compare_eq_gt.mpr k, Nat.compare_eq_gt.mpr (by omega)]
  · have : I2 * B + P2 < I1 * B + P1 := by
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    rw [Nat.compare_eq_gt.mpr this, Nat.compare_eq_gt.mpr h]

theorem compare_mul_right (a b c : Nat) (h : 0 < c) : compare (a * c) (b * c) = compare a b := by
  rcases Nat.lt_trichotomy a b with k | k | k
  · rw [Nat.compare_eq_lt.mpr k, Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right k h)]
  · subst k; rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr k, Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right k h)]

/-- Two numerals at their own scales compared at a common one: integer parts first, then the fractions padded. -/
theorem compare_scaled (I1 F1 a1 I2 F2 a2 : Nat) (h1 : F1 < 10 ^ a1) (h2 : F2 < 10 ^ a2) :
    compare ((I1 * 10 ^ a1 + F1) * 10 ^ a2) ((I2 * 10 ^ a2 + F2) * 10 ^ a1) =
      (match compare I1 I2 with
        | .eq => compare (F1 * 10 ^ (max a1 a2 - a1)) (F2 * 10 ^ (max a1 a2 - a2))
        | o => o) := by
  have hc : ∀ (I F a b : Nat), (I * 10 ^ a + F) * 10 ^ b =
      (I * 10 ^ (max a b) + F * 10 ^ (max a b - a)) * 10 ^ (min a b) := by
    intro I F a b
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add,
      ← Nat.pow_add, ← Nat.pow_add]
    congr 3 <;> omega
  rw [hc I1 F1 a1 a2, hc I2 F2 a2 a1, Nat.max_comm a2 a1, Nat.min_comm a2 a1,
    compare_mul_right _ _ _ (Nat.pow_pos (by decide))]
  apply compare_lex
  · have := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (n := max a1 a2 - a1) (by decide : 0 < 10))
    rwa [← Nat.pow_add, show a1 + (max a1 a2 - a1) = max a1 a2 by omega] at this
  · have := Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (n := max a1 a2 - a2) (by decide : 0 < 10))
    rwa [← Nat.pow_add, show a2 + (max a1 a2 - a2) = max a1 a2 by omega] at this

/-- The order of two magnitudes, each an integer part and a fraction at a common length. -/
def ordMag (I1 P1 I2 P2 : Nat) : Ordering := match compare I1 I2 with | .eq => compare P1 P2 | o => o

/-- The order of two numerals by their parts: sign first, a zero being of neither sign, then magnitude, reversed where
both are below zero. -/
def ordNum (n1 : Bool) (I1 F1 a1 : Nat) (n2 : Bool) (I2 F2 a2 : Nat) : Ordering :=
  let P1 := F1 * 10 ^ (max a1 a2 - a1)
  let P2 := F2 * 10 ^ (max a1 a2 - a2)
  match n1 && !(I1 == 0 && F1 == 0), n2 && !(I2 == 0 && F2 == 0) with
  | false, false => ordMag I1 P1 I2 P2
  | true, true => ordMag I2 P2 I1 P1
  | true, false => .lt
  | false, true => .gt

theorem fracOf_digits : ∀ {r f : List Char}, fracOf r = some f → ∀ c ∈ f, c.isDigit = true
  | [], f, h => by simp [fracOf] at h; subst h; simp
  | c :: r, f, h => by
    unfold fracOf at h
    split at h
    · contradiction
    · rename_i g heq
      injection heq with _ heq; subst heq
      split at h
      · rename_i hg
        injection h with h; subst h
        simp only [Bool.and_eq_true, List.all_eq_true] at hg
        exact hg.2
      · cases h
    · cases h

theorem numParts_frac {s : String} {n : Bool} {i f : List Char} (h : numParts s = some (n, i, f)) :
    ∀ c ∈ f, c.isDigit = true := by
  unfold numParts at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨f', hf', h⟩ := h
  split at h
  · cases h
  · injection h with h; injection h with _ h; injection h with _ h; subst h
    exact fracOf_digits hf'

theorem compare_cast (a b : Nat) : compare (a : Int) (b : Int) = compare a b := by
  rcases Nat.lt_trichotomy a b with k | k | k
  · rw [Nat.compare_eq_lt.mpr k, Int.compare_eq_lt.mpr (by omega)]
  · subst k; rw [Nat.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr k, Int.compare_eq_gt.mpr (by omega)]

theorem compare_neg (a b : Int) : compare (-a) (-b) = compare b a := by
  rcases Int.lt_trichotomy a b with k | k | k
  · rw [Int.compare_eq_gt.mpr (by omega), Int.compare_eq_gt.mpr k]
  · subst k; rw [Int.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]
  · rw [Int.compare_eq_lt.mpr (by omega), Int.compare_eq_lt.mpr k]

/-- compareVal is ordNum on two numerals' parts, and the order of text otherwise. -/
theorem compareVal_parts (x y : String) : compareVal x y =
    match numParts x, numParts y with
    | some (n1, i1, f1), some (n2, i2, f2) =>
      ordNum n1 (digitsVal i1) (digitsVal f1) f1.length n2 (digitsVal i2) (digitsVal f2) f2.length
    | _, _ => compare x y := by
  unfold compareVal decimal?
  cases hx : numParts x with
  | none => simp
  | some px =>
    cases hy : numParts y with
    | none => simp
    | some py =>
      obtain ⟨n1, i1, f1⟩ := px
      obtain ⟨n2, i2, f2⟩ := py
      simp only [Option.map_some]
      have hf1 := digitsVal_lt f1 (numParts_frac hx)
      have hf2 := digitsVal_lt f2 (numParts_frac hy)
      rw [digitsVal_append, digitsVal_append]
      generalize digitsVal i1 = I1 at *
      generalize digitsVal i2 = I2 at *
      generalize digitsVal f1 = F1 at *
      generalize digitsVal f2 = F2 at *
      generalize f1.length = a1 at *
      generalize f2.length = a2 at *
      have hp1 : 0 < 10 ^ a1 := Nat.pow_pos (by decide)
      have hp2 : 0 < 10 ^ a2 := Nat.pow_pos (by decide)
      have hz : ∀ (I F a : Nat), 0 < 10 ^ a → (I * 10 ^ a + F = 0 ↔ (I == 0 && F == 0) = true) := by
        intro I F a ha
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          have hF : F = 0 := by omega
          subst hF
          simp only [Nat.add_zero, Nat.mul_eq_zero] at h
          exact ⟨h.resolve_right (by omega), rfl⟩
        · rintro ⟨rfl, rfl⟩; simp
      have key := compare_scaled I1 F1 a1 I2 F2 a2 hf1 hf2
      have key' := compare_scaled I2 F2 a2 I1 F1 a1 hf2 hf1
      rw [Nat.max_comm a2 a1] at key'
      unfold ordNum ordMag
      have e1 : ((I1 * 10 ^ a1 + F1 : Nat) : Int) * 10 ^ a2 = ((I1 * 10 ^ a1 + F1) * 10 ^ a2 : Nat) := by
        push_cast; rfl
      have e2 : ((I2 * 10 ^ a2 + F2 : Nat) : Int) * 10 ^ a1 = ((I2 * 10 ^ a2 + F2) * 10 ^ a1 : Nat) := by
        push_cast; rfl
      have pos : ∀ (I F a : Nat), 0 < 10 ^ a → (I == 0 && F == 0) = false → 0 < I * 10 ^ a + F := by
        intro I F a ha h
        rcases Nat.eq_zero_or_pos (I * 10 ^ a + F) with k | k
        · exact absurd ((hz I F a ha).mp k) (by simp [h])
        · exact k
      have mpos : ∀ (M c : Nat), 0 < M → 0 < c → (0 : Int) < (M : Int) * (c : Int) := by
        intro M c hM hc
        have := Nat.mul_pos hM hc
        exact_mod_cast this
      cases n1 <;> cases n2 <;> simp only [Bool.false_and, Bool.true_and, ite_false, ite_true, Bool.false_eq_true]
      · rw [e1, e2, compare_cast, key]
      · cases h2 : (I2 == 0 && F2 == 0) <;> simp only [Bool.not_false, Bool.not_true]
        · have := mpos _ _ (pos I2 F2 a2 hp2 h2) (Nat.pow_pos (n := a1) (by decide : 0 < 10))
          apply Int.compare_eq_gt.mpr
          have h0 : (0 : Int) ≤ ((I1 * 10 ^ a1 + F1 : Nat) : Int) * 10 ^ a1 * 0 + ((I1 * 10 ^ a1 + F1 : Nat) : Int) * 10 ^ a2 :=
            by rw [Int.mul_zero, Int.zero_add]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
          push_cast at this h0 ⊢
          rw [Int.neg_mul]
          omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rw [show ((0 * 10 ^ a2 + 0 : Nat) : Int) = 0 by simp, Int.neg_zero, e1, show (0 : Int) * 10 ^ a1 = ((0 * 10 ^ a2 + 0) * 10 ^ a1 : Nat) by simp, compare_cast, key]
      · cases h1 : (I1 == 0 && F1 == 0) <;> simp only [Bool.not_false, Bool.not_true]
        · have := mpos _ _ (pos I1 F1 a1 hp1 h1) (Nat.pow_pos (n := a2) (by decide : 0 < 10))
          apply Int.compare_eq_lt.mpr
          have h0 : (0 : Int) ≤ ((I2 * 10 ^ a2 + F2 : Nat) : Int) * 10 ^ a1 :=
            Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by decide))
          push_cast at this h0 ⊢
          rw [Int.neg_mul]
          omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rw [show ((0 * 10 ^ a1 + 0 : Nat) : Int) = 0 by simp, Int.neg_zero, e2, show (0 : Int) * 10 ^ a2 = ((0 * 10 ^ a1 + 0) * 10 ^ a2 : Nat) by simp, compare_cast, key]
      · cases h1 : (I1 == 0 && F1 == 0) <;> cases h2 : (I2 == 0 && F2 == 0) <;>
          simp only [Bool.not_false, Bool.not_true]
        · rw [Int.neg_mul, Int.neg_mul, compare_neg, e1, e2, compare_cast, key']
        · simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have := mpos _ _ (pos I1 F1 a1 hp1 h1) (Nat.pow_pos (n := a2) (by decide : 0 < 10))
          apply Int.compare_eq_lt.mpr
          push_cast at this ⊢
          simp only [Int.neg_mul, Int.zero_mul, Int.zero_add, Int.neg_zero]
          omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have := mpos _ _ (pos I2 F2 a2 hp2 h2) (Nat.pow_pos (n := a1) (by decide : 0 < 10))
          apply Int.compare_eq_gt.mpr
          push_cast at this ⊢
          simp only [Int.neg_mul, Int.zero_mul, Int.zero_add, Int.neg_zero]
          omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h1
          obtain ⟨rfl, rfl⟩ := h2
          simp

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

/-! ### A digit's value -/

/-- A chain of tests: the k-th character listed answers k, any other ten. -/
def dvF : Nat → List Char → Form
  | _, [] => .const (.n 10)
  | k, d :: ds => .cond (eqF (.prim "id") (.const (chObj d))) (.const (.n k)) (dvF (k + 1) ds)

/-- A character's digit value, or ten where it is no digit. -/
def digitF : Form := dvF 0 ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

/-- What digitF answers. -/
def dv (c : Char) : Nat := if c.isDigit then digitVal c else 10

theorem evF_eq_ch (c d : Char) : evF (eqF (.prim "id") (.const (chObj d))) (chObj c) = some (tv (c == d)) := by
  simp only [eqF, evF_comp, evF_pair, evF_prim, prim_id, evF_const, Option.bind_some, prim_eq, chObj, Obj.beq,
    beq_singleton]

theorem evF_dvF_cons (k : Nat) (d : Char) (ds : List Char) (c : Char) :
    evF (dvF k (d :: ds)) (chObj c) = if c = d then some (.n k) else evF (dvF (k + 1) ds) (chObj c) := by
  show evF (.cond (eqF (.prim "id") (.const (chObj d))) (.const (.n k)) (dvF (k + 1) ds)) (chObj c) = _
  by_cases h : c = d
  · rw [evF_cond_T _ _ _ _ (by rw [evF_eq_ch]; simp [h, tv])]; simp [h, evF_const]
  · rw [evF_cond_F _ _ _ _ (by rw [evF_eq_ch]; simp [h, tv])]; simp [h]

theorem evF_digitF (c : Char) : evF digitF (chObj c) = some (.n (dv c)) := by
  by_cases h : c.isDigit = true
  · rcases isDigit_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [digitF, evF_dvF_cons, dv, digitVal]
  · have hne : ∀ d ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'], c ≠ d := by
      intro d hd hcd; subst hcd; simp at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hne
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hne
    simp only [digitF, evF_dvF_cons, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ite_false, dv, h]
    rfl

theorem dv_lt_iff (c : Char) : decide (dv c < 10) = c.isDigit := by
  unfold dv
  cases h : c.isDigit
  · simp
  · simp [digitVal_lt h]

/-! ### Reading a numeral -/

/-- The scanner's state: the integer part's value and digit count, the fraction's, whether the point is passed, and
whether what is read so far can still be a numeral. -/
structure Scan where
  i : Nat
  ni : Nat
  f : Nat
  nf : Nat
  frac : Bool
  ok : Bool

/-- The scan before any character: no digits, no point, and still a numeral. -/
def Scan.init : Scan := ⟨0, 0, 0, 0, false, true⟩

/-- One character read: a digit while fewer than eighteen are read, a point after one or more integer digits, and
nothing once the characters cannot be a numeral. -/
def scanStep (s : Scan) (c : Char) : Scan :=
  if !s.ok then s
  else if c.isDigit then
    if s.ni + s.nf < 18 then
      if s.frac then { s with f := s.f * 10 + digitVal c, nf := s.nf + 1 }
      else { s with i := s.i * 10 + digitVal c, ni := s.ni + 1 }
    else { s with ok := false }
  else if c = '.' then
    if s.frac || s.ni == 0 then { s with ok := false } else { s with frac := true }
  else { s with ok := false }

/-- Whether a scan read a whole numeral: integer digits, and fraction digits after a point. -/
def Scan.good (s : Scan) : Bool := s.ok && s.ni != 0 && (!s.frac || s.nf != 0)

/-- At most n characters read, and the characters left. -/
def scanN : Nat → Scan → List Char → Scan × List Char
  | 0, s, cs => (s, cs)
  | _ + 1, s, [] => (s, [])
  | n + 1, s, c :: cs => scanN n (scanStep s c) cs

/-- What the scanner's numbers stay under: each part below ten to its digits, eighteen digits in all. -/
def Scan.Inv (s : Scan) : Prop := s.i < 10 ^ s.ni ∧ s.f < 10 ^ s.nf ∧ s.ni + s.nf ≤ 18

theorem pow_le_18 {k : Nat} (h : k ≤ 18) : 10 ^ k ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) h

theorem scanStep_inv {s : Scan} (hs : s.Inv) (c : Char) : (scanStep s c).Inv := by
  obtain ⟨hi, hf, hn⟩ := hs
  unfold scanStep
  by_cases hok : s.ok = true <;> simp only [hok, Bool.not_true, Bool.not_false, ite_false, ite_true, Bool.false_eq_true]
  · by_cases hd : c.isDigit = true <;> simp only [hd, ite_true, ite_false, Bool.false_eq_true]
    · have hc := digitVal_lt hd
      by_cases hl : s.ni + s.nf < 18 <;> simp only [hl, ite_true, ite_false]
      · cases s.frac <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> refine ⟨?_, ?_, ?_⟩ <;>
          simp only [Nat.pow_succ] <;> omega
      · exact ⟨hi, hf, hn⟩
    · split
      · split <;> exact ⟨hi, hf, hn⟩
      · exact ⟨hi, hf, hn⟩
  · exact ⟨hi, hf, hn⟩

/-- The scanner's state as an object: its six fields and the characters left. -/
def Scan.obj (s : Scan) (cs : List Char) : Obj :=
  .q [.n s.i, .n s.ni, .n s.f, .n s.nf, tv s.frac, tv s.ok, .q (cs.map chObj)]

/-- The characters after the one being read. -/
def restF : Form := .comp (.prim "tl") (.sel 7)
/-- The character being read. -/
def chF : Form := .comp (.sel 1) (.sel 7)
/-- Its digit value, or ten. -/
def dF : Form := .comp digitF chF

/-- The character read, and what is read cannot be a numeral. -/
def failF : Form := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .const F, restF]
/-- The character passed over, by a scan that already cannot be a numeral. -/
def skipF : Form := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, restF]
/-- A digit of the integer part read. -/
def intDigitF : Form :=
  listF [addF (mulF (.sel 1) (nF 10)) dF, addF (.sel 2) (nF 1), .sel 3, .sel 4, .sel 5, .sel 6, restF]
/-- A digit of the fraction read. -/
def fracDigitF : Form :=
  listF [.sel 1, .sel 2, addF (mulF (.sel 3) (nF 10)) dF, addF (.sel 4) (nF 1), .sel 5, .sel 6, restF]
/-- The point read: the fraction begins. -/
def pointF : Form := listF [.sel 1, .sel 2, .sel 3, .sel 4, .const T, .sel 6, restF]

/-- One character read by a live scan. -/
def liveF : Form :=
  .cond (ltF dF (nF 10))
    (.cond (ltF (addF (.sel 2) (.sel 4)) (nF 18)) (.cond (.sel 5) fracDigitF intDigitF) failF)
    (.cond (eqF chF (.const (chObj '.')))
      (.cond (.sel 5) failF (.cond (eqF (.sel 2) (nF 0)) failF pointF))
      failF)

/-- One step of the scan: nothing once the characters are read. -/
def stepF : Form := .cond (.comp (.prim "null") (.sel 7)) (.prim "id") (.cond (.sel 6) liveF skipF)

section
variable (s : Scan) (c : Char) (cs : List Char)

theorem sel_obj1 : evF (.sel 1) (s.obj cs) = some (.n s.i) := rfl
theorem sel_obj2 : evF (.sel 2) (s.obj cs) = some (.n s.ni) := rfl
theorem sel_obj3 : evF (.sel 3) (s.obj cs) = some (.n s.f) := rfl
theorem sel_obj4 : evF (.sel 4) (s.obj cs) = some (.n s.nf) := rfl
theorem sel_obj5 : evF (.sel 5) (s.obj cs) = some (tv s.frac) := rfl
theorem sel_obj6 : evF (.sel 6) (s.obj cs) = some (tv s.ok) := rfl
theorem sel_obj7 : evF (.sel 7) (s.obj cs) = some (.q (cs.map chObj)) := rfl
theorem restF_obj : evF restF (s.obj (c :: cs)) = some (.q (cs.map chObj)) := by
  simp [restF, evF_comp, sel_obj7, evF_prim, prim_tl]
theorem chF_obj : evF chF (s.obj (c :: cs)) = some (chObj c) := by
  simp [chF, evF_comp, sel_obj7, evF_sel]
theorem dF_obj : evF dF (s.obj (c :: cs)) = some (.n (dv c)) := by
  rw [dF, evF_comp, chF_obj, Option.bind_some, evF_digitF]

theorem listF7 (f1 f2 f3 f4 f5 f6 f7 : Form) (x : Obj) (o1 o2 o3 o4 o5 o6 o7 : Obj)
    (h1 : evF f1 x = some o1) (h2 : evF f2 x = some o2) (h3 : evF f3 x = some o3) (h4 : evF f4 x = some o4)
    (h5 : evF f5 x = some o5) (h6 : evF f6 x = some o6) (h7 : evF f7 x = some o7) :
    evF (listF [f1, f2, f3, f4, f5, f6, f7]) x = some (.q [o1, o2, o3, o4, o5, o6, o7]) := by
  simp [evF_listF, List.mapM_cons, h1, h2, h3, h4, h5, h6, h7]

theorem failF_obj : evF failF (s.obj (c :: cs)) = some ({ s with ok := false }.obj cs) :=
  listF7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sel_obj1 s _) (sel_obj2 s _) (sel_obj3 s _) (sel_obj4 s _) (sel_obj5 s _)
    rfl (restF_obj s c cs)

theorem skipF_obj : evF skipF (s.obj (c :: cs)) = some (s.obj cs) :=
  listF7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sel_obj1 s _) (sel_obj2 s _) (sel_obj3 s _) (sel_obj4 s _) (sel_obj5 s _)
    (sel_obj6 s _) (restF_obj s c cs)

theorem pointF_obj : evF pointF (s.obj (c :: cs)) = some ({ s with frac := true }.obj cs) :=
  listF7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sel_obj1 s _) (sel_obj2 s _) (sel_obj3 s _) (sel_obj4 s _) rfl
    (sel_obj6 s _) (restF_obj s c cs)
end

theorem lt63 : (10 : Nat) ^ 18 < 2 ^ 63 := by decide

theorem intDigitF_obj (s : Scan) (c : Char) (cs : List Char) (hs : s.Inv) (hl : s.ni + s.nf < 18)
    (hd : c.isDigit = true) :
    evF intDigitF (s.obj (c :: cs)) = some ({ s with i := s.i * 10 + digitVal c, ni := s.ni + 1 }.obj cs) := by
  obtain ⟨hi, _, _⟩ := hs
  have hc := digitVal_lt hd
  have hp : 10 ^ (s.ni + 1) ≤ 10 ^ 18 := pow_le_18 (by omega)
  have hb : s.i * 10 + digitVal c < 10 ^ (s.ni + 1) := by rw [Nat.pow_succ]; omega
  have hdv : dv c = digitVal c := by simp [dv, hd]
  have h1 : evF (mulF (.sel 1) (nF 10)) (s.obj (c :: cs)) = some (.n (s.i * 10)) :=
    evF_mulF (sel_obj1 s _) rfl (by have := lt63; omega)
  have h2 : evF (addF (mulF (.sel 1) (nF 10)) dF) (s.obj (c :: cs)) = some (.n (s.i * 10 + digitVal c)) := by
    rw [← hdv]; exact evF_addF h1 (dF_obj s c cs) (by have := lt63; rw [hdv]; omega)
  exact listF7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 (evF_addF (sel_obj2 s _) rfl (by have := lt63; omega))
    (sel_obj3 s _) (sel_obj4 s _) (sel_obj5 s _) (sel_obj6 s _) (restF_obj s c cs)

theorem fracDigitF_obj (s : Scan) (c : Char) (cs : List Char) (hs : s.Inv) (hl : s.ni + s.nf < 18)
    (hd : c.isDigit = true) :
    evF fracDigitF (s.obj (c :: cs)) = some ({ s with f := s.f * 10 + digitVal c, nf := s.nf + 1 }.obj cs) := by
  obtain ⟨_, hf, _⟩ := hs
  have hc := digitVal_lt hd
  have hp : 10 ^ (s.nf + 1) ≤ 10 ^ 18 := pow_le_18 (by omega)
  have hb : s.f * 10 + digitVal c < 10 ^ (s.nf + 1) := by rw [Nat.pow_succ]; omega
  have hdv : dv c = digitVal c := by simp [dv, hd]
  have h1 : evF (mulF (.sel 3) (nF 10)) (s.obj (c :: cs)) = some (.n (s.f * 10)) :=
    evF_mulF (sel_obj3 s _) rfl (by have := lt63; omega)
  have h2 : evF (addF (mulF (.sel 3) (nF 10)) dF) (s.obj (c :: cs)) = some (.n (s.f * 10 + digitVal c)) := by
    rw [← hdv]; exact evF_addF h1 (dF_obj s c cs) (by have := lt63; rw [hdv]; omega)
  exact listF7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sel_obj1 s _) (sel_obj2 s _) h2
    (evF_addF (sel_obj4 s _) rfl (by have := lt63; omega)) (sel_obj5 s _) (sel_obj6 s _) (restF_obj s c cs)

/-- A step of the form is a step of the scan. -/
theorem stepF_cons (s : Scan) (c : Char) (cs : List Char) (hs : s.Inv) :
    evF stepF (s.obj (c :: cs)) = some ((scanStep s c).obj cs) := by
  have hn : evF (.comp (.prim "null") (.sel 7)) (s.obj (c :: cs)) = some (tv false) := by
    simp [evF_comp, sel_obj7, evF_prim, prim_null]
  rw [stepF, evF_cond_tv hn]
  simp only [Bool.false_eq_true, ite_false]
  rw [evF_cond_tv (sel_obj6 s _)]
  obtain ⟨i, ni, f, nf, frac, ok⟩ := s
  unfold scanStep
  cases ok
  · simp only [ite_false, Bool.not_false, ite_true, Bool.false_eq_true]; exact skipF_obj _ c cs
  · simp only [ite_true, Bool.not_true, ite_false, Bool.false_eq_true]
    rw [liveF, evF_cond_tv (evF_ltF_n (dF_obj _ c cs) rfl), dv_lt_iff]
    cases hd : c.isDigit
    · simp only [ite_false, Bool.false_eq_true]
      have he : evF (eqF chF (.const (chObj '.'))) (Scan.obj ⟨i, ni, f, nf, frac, true⟩ (c :: cs)) =
          some (tv (c == '.')) := by
        rw [evF_eqF (chF_obj _ c cs) rfl]; simp only [chObj, Obj.beq, beq_singleton]
      rw [evF_cond_tv he]
      by_cases hp : c = '.'
      · subst hp
        simp only [beq_self_eq_true, ite_true]
        rw [evF_cond_tv (sel_obj5 _ _)]
        cases frac
        · have hz : evF (eqF (.sel 2) (nF 0)) (Scan.obj ⟨i, ni, f, nf, false, true⟩ ('.' :: cs)) =
              some (tv (ni == 0)) := by
            rw [evF_eqF (sel_obj2 _ _) rfl]; rfl
          simp only [ite_false, Bool.false_or, Bool.false_eq_true]
          rw [evF_cond_tv hz]
          cases hz0 : ni == 0
          · simp only [ite_false, Bool.false_eq_true]; exact pointF_obj _ '.' cs
          · simp only [ite_true]; exact failF_obj _ '.' cs
        · simp only [ite_true, Bool.true_or]; exact failF_obj _ '.' cs
      · have : (c == '.') = false := by simp [hp]
        simp only [this, hp, ite_false, Bool.false_eq_true]; exact failF_obj _ c cs
    · simp only [ite_true]
      have h18 : ni + nf < 2 ^ 63 := by have := hs.2.2; have := lt63; simp only at *; omega
      rw [evF_cond_tv (evF_ltF_n (evF_addF (sel_obj2 _ _) (sel_obj4 _ _) h18) rfl)]
      by_cases hl : ni + nf < 18
      · simp only [hl, decide_true, ite_true]
        rw [evF_cond_tv (sel_obj5 _ _)]
        cases frac
        · simp only [ite_false, Bool.false_eq_true]; exact intDigitF_obj _ c cs hs hl hd
        · simp only [ite_true]; exact fracDigitF_obj _ c cs hs hl hd
      · simp only [hl, decide_false, ite_false, Bool.false_eq_true]; exact failF_obj _ c cs

theorem stepF_nil (s : Scan) : evF stepF (s.obj []) = some (s.obj []) := by
  have hn : evF (.comp (.prim "null") (.sel 7)) (s.obj []) = some (tv true) := by
    simp [evF_comp, sel_obj7, evF_prim, prim_null]
  rw [stepF, evF_cond_tv hn]
  simp only [ite_true, evF_prim, prim_id]

theorem scanN_nil (s : Scan) : ∀ n, scanN n s [] = (s, [])
  | 0 => rfl
  | _ + 1 => rfl

/-- n steps of the form are n steps of the scan. -/
theorem iter_stepF : ∀ (n : Nat) (s : Scan) (cs : List Char), s.Inv →
    evF (.iter n stepF) (s.obj cs) = some ((scanN n s cs).1.obj (scanN n s cs).2)
  | 0, s, cs, _ => rfl
  | n + 1, s, [], hs => by
    rw [iter_succ', stepF_nil, Option.bind_some, iter_stepF n s [] hs, scanN_nil, scanN_nil]
  | n + 1, s, c :: cs, hs => by
    rw [iter_succ', stepF_cons s c cs hs, Option.bind_some, iter_stepF n _ cs (scanStep_inv hs c)]
    rfl

theorem scanN_all : ∀ (n : Nat) (s : Scan) (cs : List Char), cs.length ≤ n → scanN n s cs = (cs.foldl scanStep s, [])
  | 0, s, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, s, [], _ => rfl
  | n + 1, s, c :: cs, h => by
    simp only [scanN, List.foldl_cons]
    exact scanN_all n _ cs (by simp at h; omega)

theorem scanN_left : ∀ (n : Nat) (s : Scan) (cs : List Char), n < cs.length → (scanN n s cs).2 ≠ []
  | 0, _, _ :: _, _ => by simp [scanN]
  | 0, _, [], h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | n + 1, s, c :: cs, h => by
    simp only [scanN]
    exact scanN_left n _ cs (by simp at h; omega)

/-! ### The scan reads numParts -/

theorem foldl_dead : ∀ (cs : List Char) (s : Scan), s.ok = false → cs.foldl scanStep s = s
  | [], _, _ => rfl
  | c :: cs, s, h => by
    have : scanStep s c = s := by simp [scanStep, h]
    rw [List.foldl_cons, this, foldl_dead cs s h]

/-- Digits read while the scan is live are accumulated, in the integer part before the point, in the fraction
after it. -/
theorem foldl_live : ∀ (ds : List Char) (s : Scan), (∀ c ∈ ds, c.isDigit = true) → s.ok = true →
    s.ni + s.nf + ds.length ≤ 18 →
    ds.foldl scanStep s = if s.frac then
        { s with f := ds.foldl (fun n c => n * 10 + digitVal c) s.f, nf := s.nf + ds.length }
      else { s with i := ds.foldl (fun n c => n * 10 + digitVal c) s.i, ni := s.ni + ds.length }
  | [], s, _, _, _ => by obtain ⟨i, ni, f, nf, frac, ok⟩ := s; cases frac <;> simp
  | c :: ds, s, hd, hok, hl => by
    have hc : c.isDigit = true := hd c (by simp)
    have hl' : s.ni + s.nf < 18 := by simp at hl; omega
    rw [List.foldl_cons]
    obtain ⟨i, ni, f, nf, frac, ok⟩ := s
    simp only at hok hl hl'
    subst hok
    cases frac
    · have hstep : scanStep ⟨i, ni, f, nf, false, true⟩ c = ⟨i * 10 + digitVal c, ni + 1, f, nf, false, true⟩ := by
        simp [scanStep, hc, hl']
      rw [hstep, foldl_live ds _ (fun x hx => hd x (by simp [hx])) rfl (by simp at hl ⊢; omega)]
      simp only [ite_false, Bool.false_eq_true, List.foldl_cons, List.length_cons, Scan.mk.injEq, true_and,
        and_true]
      omega
    · have hstep : scanStep ⟨i, ni, f, nf, true, true⟩ c = ⟨i, ni, f * 10 + digitVal c, nf + 1, true, true⟩ := by
        simp [scanStep, hc, hl']
      rw [hstep, foldl_live ds _ (fun x hx => hd x (by simp [hx])) rfl (by simp at hl ⊢; omega)]
      simp only [ite_true, List.foldl_cons, List.length_cons, Scan.mk.injEq, true_and, and_true]
      omega

/-- Past eighteen digits the scan is dead. -/
theorem foldl_over : ∀ (ds : List Char) (s : Scan), (∀ c ∈ ds, c.isDigit = true) → s.ni + s.nf ≤ 18 →
    18 < s.ni + s.nf + ds.length → (ds.foldl scanStep s).ok = false
  | [], s, _, hn, hl => by simp at hl; omega
  | c :: ds, s, hd, hn, hl => by
    have hc : c.isDigit = true := hd c (by simp)
    rw [List.foldl_cons]
    by_cases hok : s.ok = true
    · by_cases hl' : s.ni + s.nf < 18
      · obtain ⟨i, ni, f, nf, frac, ok⟩ := s
        simp only at hok hl hl'
        subst hok
        cases frac
        · have hstep : scanStep ⟨i, ni, f, nf, false, true⟩ c = ⟨i * 10 + digitVal c, ni + 1, f, nf, false, true⟩ := by
            simp [scanStep, hc, hl']
          rw [hstep]
          exact foldl_over ds _ (fun x hx => hd x (by simp [hx])) (by simp only; omega)
            (by simp only [List.length_cons] at hl ⊢; omega)
        · have hstep : scanStep ⟨i, ni, f, nf, true, true⟩ c = ⟨i, ni, f * 10 + digitVal c, nf + 1, true, true⟩ := by
            simp [scanStep, hc, hl']
          rw [hstep]
          exact foldl_over ds _ (fun x hx => hd x (by simp [hx])) (by simp only; omega)
            (by simp only [List.length_cons] at hl ⊢; omega)
      · have : scanStep s c = { s with ok := false } := by simp [scanStep, hok, hc, hl']
        rw [this, foldl_dead ds _ rfl]
    · have hf : s.ok = false := by simpa using hok
      have : scanStep s c = s := by simp [scanStep, hf]
      rw [this, foldl_dead ds s hf, hf]

/-- After the point, a character that is no digit kills the scan. -/
theorem foldl_frac_bad : ∀ (ds : List Char) (s : Scan), s.frac = true → (∃ c ∈ ds, c.isDigit = false) →
    (ds.foldl scanStep s).ok = false
  | [], _, _, ⟨_, h, _⟩ => by simp at h
  | c :: ds, s, hfr, ⟨x, hx, hxd⟩ => by
    rw [List.foldl_cons]
    by_cases hok : s.ok = true
    · cases hc : c.isDigit
      · have : scanStep s c = { s with ok := false } := by
          by_cases hp : c = '.' <;> simp [scanStep, hok, hc, hfr, hp]
        rw [this, foldl_dead ds _ rfl]
      · have hx' : x ∈ ds := by
          rcases List.mem_cons.mp hx with rfl | h
          · rw [hc] at hxd; cases hxd
          · exact h
        by_cases hl : s.ni + s.nf < 18
        · apply foldl_frac_bad ds _ (by simp [scanStep, hok, hc, hl, hfr]) ⟨x, hx', hxd⟩
        · have : scanStep s c = { s with ok := false } := by simp [scanStep, hok, hc, hl]
          rw [this, foldl_dead ds _ rfl]
    · have hf : s.ok = false := by simpa using hok
      have : scanStep s c = s := by simp [scanStep, hf]
      rw [this, foldl_dead ds s hf, hf]

/-- Read to its end, the scan finds a numeral exactly where numParts does, with numParts' values; and a numeral has
at most nineteen characters after its sign. -/
theorem scan_numParts (str : String) :
    ((signSplit str.toList).2.foldl scanStep Scan.init).good = (numParts str).isSome ∧
      ∀ n i f, numParts str = some (n, i, f) →
        ((signSplit str.toList).2.foldl scanStep Scan.init).i = digitsVal i ∧
        ((signSplit str.toList).2.foldl scanStep Scan.init).f = digitsVal f ∧
        ((signSplit str.toList).2.foldl scanStep Scan.init).nf = f.length ∧
        (signSplit str.toList).2.length ≤ 19 := by
  unfold numParts
  generalize (signSplit str.toList) = sd
  obtain ⟨neg, ds⟩ := sd
  simp only
  have hds : ds = ds.takeWhile Char.isDigit ++ ds.dropWhile Char.isDigit := List.takeWhile_append_dropWhile.symm
  have hi : ∀ c ∈ ds.takeWhile Char.isDigit, c.isDigit = true :=
    List.all_eq_true.mp List.all_takeWhile
  have hr := List.head?_dropWhile_not Char.isDigit ds
  generalize ds.takeWhile Char.isDigit = i at hds hi
  generalize ds.dropWhile Char.isDigit = r at hds hr
  subst hds
  rw [List.foldl_append]
  by_cases hlen : i.length ≤ 18
  · have h1 : i.foldl scanStep Scan.init = ⟨digitsVal i, i.length, 0, 0, false, true⟩ := by
      rw [foldl_live i Scan.init hi rfl (by simp [Scan.init]; omega)]; simp [Scan.init, digitsVal]
    rw [h1]
    cases r with
    | nil =>
      simp only [List.foldl_nil, fracOf, Option.bind_some, List.length_nil, Nat.add_zero, Scan.good]
      have : ¬ 18 < i.length := by omega
      simp only [this, decide_false, Bool.or_false]
      constructor
      · cases i <;> simp
      · intro n i' f h
        cases hie : i.isEmpty
        · simp only [hie, ite_false, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true] at h
          obtain ⟨_, rfl, rfl⟩ := h
          simp [digitsVal]; omega
        · simp [hie] at h
    | cons c d =>
      have hc : c.isDigit = false := by simpa using hr
      by_cases hp : c = '.'
      · subst hp
        cases i with
        | nil =>
          have : scanStep (⟨digitsVal [], 0, 0, 0, false, true⟩ : Scan) '.' = ⟨digitsVal [], 0, 0, 0, false, false⟩ := by
            simp [scanStep]
          simp only [List.foldl_cons, List.length_nil, this]
          rw [foldl_dead d _ rfl]
          simp [Scan.good]
        | cons a i' =>
          have hstep : scanStep (⟨digitsVal (a :: i'), (a :: i').length, 0, 0, false, true⟩ : Scan) '.' =
              ⟨digitsVal (a :: i'), (a :: i').length, 0, 0, true, true⟩ := by
            simp [scanStep]
          simp only [List.foldl_cons, hstep]
          by_cases hdig : ∀ x ∈ d, x.isDigit = true
          · have hall : d.all Char.isDigit = true := by simpa using hdig
            by_cases hb : (a :: i').length + d.length ≤ 18
            · rw [foldl_live d _ hdig rfl (by simpa using hb)]
              simp only [ite_true, Scan.good, fracOf, hall, Bool.and_true, Option.bind]
              cases hd : d.isEmpty
              · have hb' : ¬ 18 < (a :: i').length + d.length := by simp only [List.length_cons] at hb ⊢; omega
                simp only [Bool.not_false, ite_true, List.isEmpty_cons, hb', decide_false, Bool.or_false,
                  ite_false, Option.isSome_some, Bool.false_eq_true]
                refine ⟨?_, ?_⟩
                · simp only [List.length_cons, Bool.true_and, Bool.not_true, Bool.false_or]
                  cases d <;> simp_all
                · intro n i'' f h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl, rfl⟩ := h
                  refine ⟨rfl, by simp [digitsVal], by simp, ?_⟩
                  simp at hb ⊢; omega
              · have : d = [] := List.isEmpty_iff.mp hd
                subst this
                simp
            · have hover := foldl_over d ⟨digitsVal (a :: i'), (a :: i').length, 0, 0, true, true⟩ hdig
                (by simp only [List.length_cons] at hlen ⊢; omega) (by simp only [List.length_cons] at hb ⊢; omega)
              have hne : d.isEmpty = false := by
                cases d with
                | nil => simp only [List.length_cons, List.length_nil] at hb hlen; omega
                | cons _ _ => rfl
              have hb' : 18 < (a :: i').length + d.length := by
                simp only [List.length_cons] at hb hlen ⊢; omega
              simp only [Scan.good, hover, Bool.false_and, fracOf, hne, Bool.not_false, hall, Bool.and_self,
                ite_true, Option.bind_some, List.isEmpty_cons, hb', decide_true, Bool.or_true, Option.isSome_none,
                true_and]
              intro n i'' f h; cases h
          · have hbad : ∃ x ∈ d, x.isDigit = false := by
              apply Classical.byContradiction
              intro hcon
              apply hdig
              intro x hx
              cases h : x.isDigit
              · exact absurd ⟨x, hx, h⟩ hcon
              · rfl
            have hdead := foldl_frac_bad d ⟨digitsVal (a :: i'), (a :: i').length, 0, 0, true, true⟩ rfl hbad
            have hall : d.all Char.isDigit = false := by
              obtain ⟨x, hx, hxd⟩ := hbad
              simp only [List.all_eq_false]
              exact ⟨x, hx, by simp [hxd]⟩
            simp only [Scan.good, hdead, Bool.false_and, fracOf, hall, Bool.and_false, ite_false,
              Option.bind_none, Option.isSome_none, Bool.false_eq_true, true_and]
            intro n i'' f h; cases h
      · have : scanStep (⟨digitsVal i, i.length, 0, 0, false, true⟩ : Scan) c =
            ⟨digitsVal i, i.length, 0, 0, false, false⟩ := by
          simp [scanStep, hc, hp]
        simp only [List.foldl_cons, this]
        rw [foldl_dead d _ rfl]
        have hf : fracOf (c :: d) = none := by
          unfold fracOf; split
          · rename_i h; cases h
          · rename_i h; injection h with h; exact absurd h hp
          · rfl
        simp [Scan.good, hf]
  · have hover := foldl_over i Scan.init hi (by simp [Scan.init]) (by simp [Scan.init]; omega)
    rw [foldl_dead r _ hover]
    simp only [Scan.good, hover, Bool.false_and]
    have hnone : ∀ f, (if i.isEmpty || decide (18 < i.length + f.length) then (none : Option (Bool × List Char × List Char))
        else some (neg, i, f)) = none := by
      intro f
      have : 18 < i.length + f.length := by omega
      simp [this]
    cases fracOf r with
    | none => simp
    | some f => simp only [Option.bind_some, hnone f, Option.isSome_none, true_and]; intro n i' f' h; cases h

/-! ### The parse as a form -/

theorem listF2 (f1 f2 : Form) (x : Obj) (o1 o2 : Obj) (h1 : evF f1 x = some o1) (h2 : evF f2 x = some o2) :
    evF (listF [f1, f2]) x = some (.q [o1, o2]) := by
  simp [evF_listF, List.mapM_cons, h1, h2]

theorem listF3 (f1 f2 f3 : Form) (x : Obj) (o1 o2 o3 : Obj) (h1 : evF f1 x = some o1) (h2 : evF f2 x = some o2)
    (h3 : evF f3 x = some o3) : evF (listF [f1, f2, f3]) x = some (.q [o1, o2, o3]) := by
  simp [evF_listF, List.mapM_cons, h1, h2, h3]

theorem listF4 (f1 f2 f3 f4 : Form) (x : Obj) (o1 o2 o3 o4 : Obj) (h1 : evF f1 x = some o1)
    (h2 : evF f2 x = some o2) (h3 : evF f3 x = some o3) (h4 : evF f4 x = some o4) :
    evF (listF [f1, f2, f3, f4]) x = some (.q [o1, o2, o3, o4]) := by
  simp [evF_listF, List.mapM_cons, h1, h2, h3, h4]

theorem listF5 (f1 f2 f3 f4 f5 : Form) (x : Obj) (o1 o2 o3 o4 o5 : Obj) (h1 : evF f1 x = some o1)
    (h2 : evF f2 x = some o2) (h3 : evF f3 x = some o3) (h4 : evF f4 x = some o4) (h5 : evF f5 x = some o5) :
    evF (listF [f1, f2, f3, f4, f5]) x = some (.q [o1, o2, o3, o4, o5]) := by
  simp [evF_listF, List.mapM_cons, h1, h2, h3, h4, h5]

/-- The sign and the characters after it: [whether a minus leads, the characters after the minus]. -/
def signF : Form :=
  listF [.cond (.prim "null") (.const F) (eqF (.sel 1) (.const (chObj '-'))),
    .cond (.cond (.prim "null") (.const F) (eqF (.sel 1) (.const (chObj '-')))) (.prim "tl") (.prim "id")]

/-- The scan's start over the characters after the sign. -/
def initF : Form := listF [nF 0, nF 0, nF 0, nF 0, .const F, .const T, .sel 2]

/-- Whether a finished scan read a whole numeral, every character of it. -/
def goodF : Form :=
  .cond (.sel 6)
    (.cond (eqF (.sel 2) (nF 0)) (.const F)
      (.cond (.sel 5)
        (.cond (eqF (.sel 4) (nF 0)) (.const F) (.comp (.prim "null") (.sel 7)))
        (.comp (.prim "null") (.sel 7))))
    (.const F)

/-- A value read as a numeral: [whether it is one, its sign, integer part, fraction, and fraction digits]. -/
def parseF : Form :=
  .comp (listF [.comp goodF (.sel 2), .sel 1, .comp (.sel 1) (.sel 2), .comp (.sel 3) (.sel 2), .comp (.sel 4) (.sel 2)])
    (.comp (listF [.sel 1, .comp (.iter 19 stepF) (.comp initF (.pair (.sel 1) (.sel 2)))])
      (.comp signF (.prim "chars")))

/-- What parseF answers. -/
def parsed (str : String) : Obj :=
  let sd := signSplit str.toList
  let r := scanN 19 Scan.init sd.2
  .q [tv (r.1.good && r.2.isEmpty), tv sd.1, .n r.1.i, .n r.1.f, .n r.1.nf]

theorem evF_signF (cs : List Char) :
    evF signF (.q (cs.map chObj)) =
      some (.q [tv (signSplit cs).1, .q ((signSplit cs).2.map chObj)]) := by
  cases cs with
  | nil =>
    have hn : evF (.prim "null") (Obj.q []) = some (tv true) := by
      simp [evF_prim, prim_null, tv]
    have hs : evF (.cond (.prim "null") (.const F) (eqF (.sel 1) (.const (chObj '-')))) (Obj.q []) =
        some (tv false) := by
      rw [evF_cond_tv hn]; rfl
    simp only [List.map_nil, signF]
    rw [listF2 _ _ _ _ (.q []) hs (by rw [evF_cond_tv hs]; simp [evF_prim, prim_id])]
    simp [signSplit]
  | cons c cs =>
    have hn : evF (.prim "null") (Obj.q ((c :: cs).map chObj)) = some (tv false) := by
      simp [evF_prim, prim_null]
    have he : evF (eqF (.sel 1) (.const (chObj '-'))) (Obj.q ((c :: cs).map chObj)) = some (tv (c == '-')) := by
      rw [evF_eqF (u := chObj c) (by simp [evF_sel]) rfl]; simp only [chObj, Obj.beq, beq_singleton]
    have hs : evF (.cond (.prim "null") (.const F) (eqF (.sel 1) (.const (chObj '-'))))
        (Obj.q ((c :: cs).map chObj)) = some (tv (c == '-')) := by
      rw [evF_cond_tv hn]; simpa using he
    have hsp : signSplit (c :: cs) = if c == '-' then (true, cs) else (false, c :: cs) := by
      simp [signSplit]
    rw [signF, hsp]
    cases hm : c == '-'
    · rw [listF2 _ _ _ _ (.q ((c :: cs).map chObj)) (hm ▸ hs)
        (by rw [evF_cond_tv (hm ▸ hs)]; simp [evF_prim, prim_id])]
      simp
    · rw [listF2 _ _ _ _ (.q (cs.map chObj)) (hm ▸ hs)
        (by rw [evF_cond_tv (hm ▸ hs)]; simp [evF_prim, prim_tl])]
      simp

theorem evF_goodF (s : Scan) (cs : List Char) : evF goodF (s.obj cs) = some (tv (s.good && cs.isEmpty)) := by
  obtain ⟨i, ni, f, nf, frac, ok⟩ := s
  have hnull : evF (.comp (.prim "null") (.sel 7)) (Scan.obj ⟨i, ni, f, nf, frac, ok⟩ cs) = some (tv cs.isEmpty) := by
    rw [evF_comp, sel_obj7, Option.bind_some, evF_prim]; cases cs <;> simp [prim_null]
  rw [goodF, evF_cond_tv (sel_obj6 _ _)]
  cases ok
  · simp [Scan.good, evF_const, tv]
  · simp only [ite_true]
    rw [evF_cond_tv (evF_eqF (sel_obj2 _ _) rfl)]
    cases h2 : Obj.beq (.n ni) (.n 0)
    · have : ni ≠ 0 := by simpa [Obj.beq] using h2
      simp only [ite_false, Bool.false_eq_true]
      rw [evF_cond_tv (sel_obj5 _ _)]
      cases frac
      · have e : (ni != 0) = true := bne_iff_ne.mpr this
        simp only [ite_false, Bool.false_eq_true, hnull, Scan.good]; simp [e]
      · simp only [ite_true]
        rw [evF_cond_tv (evF_eqF (sel_obj4 _ _) rfl)]
        cases h4 : Obj.beq (.n nf) (.n 0)
        · have : nf ≠ 0 := by simpa [Obj.beq] using h4
          have e : (ni != 0) = true := bne_iff_ne.mpr (by assumption)
          have e' : (nf != 0) = true := bne_iff_ne.mpr this
          simp only [ite_false, Bool.false_eq_true, hnull, Scan.good]; simp [e, e']
        · have : nf = 0 := by simpa [Obj.beq] using h4
          simp [Scan.good, evF_const, this, tv]
    · have : ni = 0 := by simpa [Obj.beq] using h2
      simp [Scan.good, evF_const, this, tv]

theorem Scan.init_inv : Scan.init.Inv := by simp [Scan.Inv, Scan.init]

theorem evF_parseF (str : String) : evF parseF (.a str) = some (parsed str) := by
  have hc : evF (.prim "chars") (.a str) = some (.q (str.toList.map chObj)) := by
    rw [evF_prim, prim_chars]; rfl
  have hi : evF (.comp initF (.pair (.sel 1) (.sel 2)))
      (.q [tv (signSplit str.toList).1, .q ((signSplit str.toList).2.map chObj)]) =
      some (Scan.init.obj (signSplit str.toList).2) := by
    simp [evF_comp, evF_pair, evF_sel, initF, evF_listF, List.mapM_cons, evF_const, Scan.obj, Scan.init, nF, tv]
  have hscan : evF (.comp (.iter 19 stepF) (.comp initF (.pair (.sel 1) (.sel 2))))
      (.q [tv (signSplit str.toList).1, .q ((signSplit str.toList).2.map chObj)]) =
      some ((scanN 19 Scan.init (signSplit str.toList).2).1.obj (scanN 19 Scan.init (signSplit str.toList).2).2) := by
    rw [evF_comp, hi, Option.bind_some, iter_stepF 19 _ _ Scan.init_inv]
  rw [parseF, evF_comp, evF_comp, evF_comp, hc, Option.bind_some, evF_signF, Option.bind_some,
    listF2 _ _ _ _ _ rfl hscan, Option.bind_some]
  have hg : evF (.comp goodF (.sel 2)) (.q [tv (signSplit str.toList).1,
      (scanN 19 Scan.init (signSplit str.toList).2).1.obj (scanN 19 Scan.init (signSplit str.toList).2).2]) =
      some (tv ((scanN 19 Scan.init (signSplit str.toList).2).1.good &&
        (scanN 19 Scan.init (signSplit str.toList).2).2.isEmpty)) := by
    rw [evF_comp]; exact evF_goodF _ _
  exact listF5 _ _ _ _ _ _ _ _ _ _ _ hg rfl rfl rfl rfl

/-- A parsed value is a numeral exactly where numParts finds one, with numParts' sign and values. -/
theorem parsed_eq (str : String) :
    ∃ n I F a, parsed str = .q [tv (numParts str).isSome, tv n, .n I, .n F, .n a] ∧
      ∀ p, numParts str = some p → n = p.1 ∧ I = digitsVal p.2.1 ∧ F = digitsVal p.2.2 ∧ a = p.2.2.length := by
  obtain ⟨hg, hv⟩ := scan_numParts str
  have hsign : ∀ p, numParts str = some p → (signSplit str.toList).1 = p.1 := by
    intro p h
    unfold numParts at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨f, _, h⟩ := h
    split at h
    · cases h
    · injection h with h; rw [← h]
  by_cases hl : (signSplit str.toList).2.length ≤ 19
  · simp only [parsed]
    rw [scanN_all 19 _ _ hl]
    refine ⟨(signSplit str.toList).1, ((signSplit str.toList).2.foldl scanStep Scan.init).i,
      ((signSplit str.toList).2.foldl scanStep Scan.init).f, ((signSplit str.toList).2.foldl scanStep Scan.init).nf,
      ?_, ?_⟩
    · simp only [List.isEmpty_nil, Bool.and_true, hg]
    · intro p h
      obtain ⟨n, i, f⟩ := p
      obtain ⟨h1, h2, h3, _⟩ := hv n i f h
      exact ⟨hsign _ h, h1, h2, h3⟩
  · have hnone : numParts str = none := by
      cases h : numParts str with
      | none => rfl
      | some p => obtain ⟨n, i, f⟩ := p; exact absurd (hv n i f h).2.2.2 hl
    have hleft := scanN_left 19 Scan.init (signSplit str.toList).2 (by omega)
    simp only [parsed]
    refine ⟨(signSplit str.toList).1, (scanN 19 Scan.init (signSplit str.toList).2).1.i,
      (scanN 19 Scan.init (signSplit str.toList).2).1.f, (scanN 19 Scan.init (signSplit str.toList).2).1.nf,
      ?_, ?_⟩
    · rw [hnone]
      cases h : (scanN 19 Scan.init (signSplit str.toList).2).2 with
      | nil => exact absurd h hleft
      | cons _ _ => simp
    · intro p h; rw [hnone] at h; cases h

/-! ### Two values ordered -/

/-- An ordering as the atom the forms answer. -/
def ordObj : Ordering → Obj
  | .lt => .a "lt"
  | .eq => .a "eq"
  | .gt => .a "gt"

/-- The order of two magnitudes [I1, P1, I2, P2]: integer parts first, then fractions at a common length. -/
def magF : Form :=
  .cond (ltF (.sel 1) (.sel 3)) (.const (ordObj .lt))
    (.cond (ltF (.sel 3) (.sel 1)) (.const (ordObj .gt))
      (.cond (ltF (.sel 2) (.sel 4)) (.const (ordObj .lt))
        (.cond (ltF (.sel 4) (.sel 2)) (.const (ordObj .gt)) (.const (ordObj .eq)))))

theorem evF_magF (I1 P1 I2 P2 : Nat) :
    evF magF (.q [.n I1, .n P1, .n I2, .n P2]) = some (ordObj (ordMag I1 P1 I2 P2)) := by
  have l : ∀ (j k : Nat) (a b : Nat) (ha : a ≠ 0) (hb : b ≠ 0) (xs : List Obj) (hj : xs[a - 1]? = some (.n j))
      (hk : xs[b - 1]? = some (.n k)), evF (ltF (.sel a) (.sel b)) (.q xs) = some (tv (decide (j < k))) := by
    intro j k a b ha hb xs hj hk
    exact evF_ltF_n (by simp [evF, ha, hj]) (by simp [evF, hb, hk])
  have l13 := l I1 I2 1 3 (by decide) (by decide) [.n I1, .n P1, .n I2, .n P2] rfl rfl
  have l31 := l I2 I1 3 1 (by decide) (by decide) [.n I1, .n P1, .n I2, .n P2] rfl rfl
  have l24 := l P1 P2 2 4 (by decide) (by decide) [.n I1, .n P1, .n I2, .n P2] rfl rfl
  have l42 := l P2 P1 4 2 (by decide) (by decide) [.n I1, .n P1, .n I2, .n P2] rfl rfl
  unfold magF ordMag
  rw [evF_cond_tv l13]
  rcases Nat.lt_trichotomy I1 I2 with h | h | h
  · simp [h, Nat.compare_eq_lt.mpr h, evF_const]
  · subst h
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, evF_cond_tv l31,
      Nat.compare_eq_eq.mpr rfl, evF_cond_tv l24]
    rcases Nat.lt_trichotomy P1 P2 with k | k | k
    · simp [k, Nat.compare_eq_lt.mpr k, evF_const]
    · subst k; simp [evF_cond_tv l42, evF_const]
    · simp [Nat.not_lt.mpr (Nat.le_of_lt k), evF_cond_tv l42, k, Nat.compare_eq_gt.mpr k, evF_const]
  · simp [Nat.not_lt.mpr (Nat.le_of_lt h), evF_cond_tv l31, h, Nat.compare_eq_gt.mpr h, evF_const]

/-- One step of padding a fraction [F, a, b] of a digits to b: a zero more while it is shorter. -/
def padStepF : Form :=
  .cond (ltF (.sel 2) (.sel 3)) (listF [mulF (.sel 1) (nF 10), addF (.sel 2) (nF 1), .sel 3]) (.prim "id")

/-- A fraction of a digits padded with zeros to b digits, b at most eighteen. -/
def padF : Form := .comp (.sel 1) (.iter 18 padStepF)

theorem iter_padStepF (b : Nat) (hb : b ≤ 18) : ∀ (k F a : Nat), F < 10 ^ a →
    evF (.iter k padStepF) (.q [.n F, .n a, .n b]) =
      some (.q [.n (F * 10 ^ (min k (b - a))), .n (a + min k (b - a)), .n b])
  | 0, F, a, _ => by simp [evF_iter0]
  | k + 1, F, a, hF => by
    rw [iter_succ']
    have hl : evF (ltF (.sel 2) (.sel 3)) (.q [.n F, .n a, .n b]) = some (tv (decide (a < b))) :=
      evF_ltF_n rfl rfl
    by_cases hab : a < b
    · have hpow : 10 ^ (a + 1) ≤ 10 ^ 18 := pow_le_18 (by omega)
      have hF' : F * 10 < 10 ^ (a + 1) := by rw [Nat.pow_succ]; omega
      have h1 : evF (mulF (.sel 1) (nF 10)) (.q [.n F, .n a, .n b]) = some (.n (F * 10)) :=
        evF_mulF rfl rfl (by have := lt63; omega)
      have h2 : evF (addF (.sel 2) (nF 1)) (.q [.n F, .n a, .n b]) = some (.n (a + 1)) :=
        evF_addF rfl rfl (by have := lt63; omega)
      have h3 : evF (.sel 3) (.q [.n F, .n a, .n b]) = some (.n b) := rfl
      have hstep : evF padStepF (.q [.n F, .n a, .n b]) = some (.q [.n (F * 10), .n (a + 1), .n b]) := by
        rw [padStepF, evF_cond_tv hl]; simp only [hab, decide_true, ite_true]; exact listF3 _ _ _ _ _ _ _ h1 h2 h3
      rw [hstep, Option.bind_some, iter_padStepF b hb k (F * 10) (a + 1) hF']
      have e1 : min (k + 1) (b - a) = min k (b - (a + 1)) + 1 := by omega
      have e2 : F * 10 * 10 ^ min k (b - (a + 1)) = F * 10 ^ (min k (b - (a + 1)) + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ _)]
      rw [e1, e2, show a + 1 + min k (b - (a + 1)) = a + (min k (b - (a + 1)) + 1) by omega]
    · have hstep : evF padStepF (.q [.n F, .n a, .n b]) = some (.q [.n F, .n a, .n b]) := by
        rw [padStepF, evF_cond_tv hl]; simp [hab, evF_prim, prim_id]
      rw [hstep, Option.bind_some, iter_padStepF b hb k F a hF]
      have : b - a = 0 := by omega
      simp [this]

theorem evF_padF (F a b : Nat) (hF : F < 10 ^ a) (hb : b ≤ 18) :
    evF padF (.q [.n F, .n a, .n b]) = some (.n (F * 10 ^ (max a b - a))) := by
  rw [padF, evF_comp, iter_padStepF b hb 18 F a hF]
  have : min 18 (b - a) = max a b - a := by omega
  simp [this, evF_sel]

/-- The order of two values read as text. -/
def textOrdF : Form :=
  .cond (gtF (.sel 1) (.sel 2)) (.const (ordObj .gt))
    (.cond (eqF (.sel 1) (.sel 2)) (.const (ordObj .eq)) (.const (ordObj .lt)))

theorem evF_textOrdF (x y : String) : evF textOrdF (.q [.a x, .a y]) = some (ordObj (compare x y)) := by
  rw [textOrdF, evF_cond_tv (evF_gtF_a rfl rfl)]
  cases h : compare x y
  · have hne : x ≠ y := by intro e; subst e; rw [Std.compare_self] at h; cases h
    simp [evF_cond_tv (evF_eqF (a := .sel 1) (b := .sel 2) (x := .q [.a x, .a y]) (u := .a x) (v := .a y) rfl rfl),
      Obj.beq, hne, evF_const]
  · have : x = y := Std.compare_eq_iff_eq.mp h
    subst this
    simp [evF_cond_tv (evF_eqF (a := .sel 1) (b := .sel 2) (x := .q [.a x, .a x]) (u := .a x) (v := .a x) rfl rfl),
      Obj.beq, evF_const]
  · simp [evF_const]

/-- The fields of the two parsed values, on [[x, y], [parsed x, parsed y]]. -/
def fld (k : Nat) (side : Nat) : Form := .comp (.sel k) (.comp (.sel side) (.sel 2))

/-- Whether a parsed value is below zero: its sign, and not zero. -/
def belowF (side : Nat) : Form :=
  .cond (fld 2 side)
    (.cond (eqF (fld 3 side) (nF 0)) (.cond (eqF (fld 4 side) (nF 0)) (.const F) (.const T)) (.const T))
    (.const F)

/-- A fraction padded to the other's length. -/
def paddedF (side other : Nat) : Form := .comp padF (listF [fld 4 side, fld 5 side, fld 5 other])

/-- The order of two numerals: by sign, then by magnitude, reversed where both are below zero. -/
def numOrdF : Form :=
  .cond (belowF 1)
    (.cond (belowF 2) (.comp magF (listF [fld 3 2, paddedF 2 1, fld 3 1, paddedF 1 2])) (.const (ordObj .lt)))
    (.cond (belowF 2) (.const (ordObj .gt)) (.comp magF (listF [fld 3 1, paddedF 1 2, fld 3 2, paddedF 2 1])))

/-- The order of two values, as Join.compareVal says it. -/
def ordF : Form :=
  .comp (.cond (andF (fld 1 1) (fld 1 2)) numOrdF (.comp textOrdF (.sel 1))) (.pair (.prim "id") (.alpha parseF))

/-- The orderings under which an operator holds. -/
def allowed : Op → List Ordering
  | .lt => [.lt]
  | .le => [.lt, .eq]
  | .gt => [.gt]
  | .ge => [.gt, .eq]
  | .eq => [.eq]
  | .ne => [.lt, .gt]
  | .same | .other => []

/-- A comparison as a form on [x, y]: whether the values stand in the operator's relation. -/
def holdsF : Op → Form
  | .same => eqF (.sel 1) (.sel 2)
  | .other => .comp (.prim "not") (eqF (.sel 1) (.sel 2))
  | op => .comp (.prim "member") (.pair ordF (.const (.q ((allowed op).map ordObj))))

theorem numParts_len {s : String} {n : Bool} {i f : List Char} (h : numParts s = some (n, i, f)) :
    f.length ≤ 18 := by
  unfold numParts at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨f', _, h⟩ := h
  split at h
  · cases h
  · rename_i hc
    injection h with h; injection h with _ h; injection h with _ h; subst h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    omega

theorem evF_belowF (side : Nat) (X : Obj) (n : Bool) (I F : Nat) (hn : evF (fld 2 side) X = some (tv n))
    (hI : evF (fld 3 side) X = some (.n I)) (hF : evF (fld 4 side) X = some (.n F)) :
    evF (belowF side) X = some (tv (n && !(I == 0 && F == 0))) := by
  rw [belowF, evF_cond_tv hn]
  cases n
  · simp [evF_const, tv]
  · simp only [ite_true, Bool.true_and]
    rw [evF_cond_tv (evF_eqF hI rfl)]
    cases hI0 : I == 0
    · have : Obj.beq (.n I) (.n 0) = false := by simpa [Obj.beq] using hI0
      simp [this, evF_const, tv]
    · have : Obj.beq (.n I) (.n 0) = true := by simpa [Obj.beq] using hI0
      simp only [this, ite_true, Bool.true_and]
      rw [evF_cond_tv (evF_eqF hF rfl)]
      cases hF0 : F == 0
      · have : Obj.beq (.n F) (.n 0) = false := by simpa [Obj.beq] using hF0
        simp [this, evF_const, tv]
      · have : Obj.beq (.n F) (.n 0) = true := by simpa [Obj.beq] using hF0
        simp [this, evF_const, tv]

/-- The order form answers Join.compareVal: numerals by value, anything else as text. -/
theorem evF_ordF (x y : String) : evF ordF (.q [.a x, .a y]) = some (ordObj (compareVal x y)) := by
  obtain ⟨n1, I1, F1, a1, hpx, hvx⟩ := parsed_eq x
  obtain ⟨n2, I2, F2, a2, hpy, hvy⟩ := parsed_eq y
  have hX : evF (.pair (.prim "id") (.alpha parseF)) (.q [.a x, .a y]) =
      some (.q [.q [.a x, .a y], .q [parsed x, parsed y]]) := by
    simp [evF_pair, evF_prim, prim_id, evF_alpha, List.mapM_cons, evF_parseF]
  rw [ordF, evF_comp, hX, Option.bind_some, hpx, hpy]
  generalize hXd : Obj.q [.q [.a x, .a y], .q [.q [tv (numParts x).isSome, tv n1, .n I1, .n F1, .n a1],
    .q [tv (numParts y).isSome, tv n2, .n I2, .n F2, .n a2]]] = X
  have hok : evF (andF (fld 1 1) (fld 1 2)) X = some (tv ((numParts x).isSome && (numParts y).isSome)) := by
    subst hXd; exact evF_andF rfl rfl
  have htext : evF (.comp textOrdF (.sel 1)) X = some (ordObj (compare x y)) := by
    subst hXd; rw [evF_comp]; exact evF_textOrdF x y
  rw [evF_cond_tv hok, compareVal_parts]
  cases hx : numParts x with
  | none => simpa using htext
  | some px =>
    cases hy : numParts y with
    | none => simpa using htext
    | some py =>
      obtain ⟨m1, i1, f1⟩ := px
      obtain ⟨m2, i2, f2⟩ := py
      obtain ⟨e1, e2, e3, e4⟩ := hvx _ hx
      obtain ⟨g1, g2, g3, g4⟩ := hvy _ hy
      simp only at e1 e2 e3 e4 g1 g2 g3 g4
      have hF1 : F1 < 10 ^ a1 := by rw [e3, e4]; exact digitsVal_lt f1 (numParts_frac hx)
      have hF2 : F2 < 10 ^ a2 := by rw [g3, g4]; exact digitsVal_lt f2 (numParts_frac hy)
      have hl1 : a1 ≤ 18 := by rw [e4]; exact numParts_len hx
      have hl2 : a2 ≤ 18 := by rw [g4]; exact numParts_len hy
      simp only [Option.isSome_some, Bool.and_self, ite_true]
      rw [← e1, ← e2, ← e3, ← e4, ← g1, ← g2, ← g3, ← g4]
      have hb1 := evF_belowF 1 X n1 I1 F1 (by subst hXd; rfl) (by subst hXd; rfl) (by subst hXd; rfl)
      have hb2 := evF_belowF 2 X n2 I2 F2 (by subst hXd; rfl) (by subst hXd; rfl) (by subst hXd; rfl)
      have hp1 : evF (paddedF 1 2) X = some (.n (F1 * 10 ^ (max a1 a2 - a1))) := by
        subst hXd
        rw [paddedF, evF_comp, listF3 _ _ _ _ _ _ _ rfl rfl rfl, Option.bind_some]
        exact evF_padF _ _ _ hF1 hl2
      have hp2 : evF (paddedF 2 1) X = some (.n (F2 * 10 ^ (max a1 a2 - a2))) := by
        subst hXd
        rw [paddedF, evF_comp, listF3 _ _ _ _ _ _ _ rfl rfl rfl, Option.bind_some, Nat.max_comm]
        exact evF_padF _ _ _ hF2 hl1
      have hm12 : evF (.comp magF (listF [fld 3 1, paddedF 1 2, fld 3 2, paddedF 2 1])) X =
          some (ordObj (ordMag I1 (F1 * 10 ^ (max a1 a2 - a1)) I2 (F2 * 10 ^ (max a1 a2 - a2)))) := by
        rw [evF_comp, listF4 _ _ _ _ _ _ _ _ _ (by subst hXd; rfl) hp1 (by subst hXd; rfl) hp2, Option.bind_some,
          evF_magF]
      have hm21 : evF (.comp magF (listF [fld 3 2, paddedF 2 1, fld 3 1, paddedF 1 2])) X =
          some (ordObj (ordMag I2 (F2 * 10 ^ (max a1 a2 - a2)) I1 (F1 * 10 ^ (max a1 a2 - a1)))) := by
        rw [evF_comp, listF4 _ _ _ _ _ _ _ _ _ (by subst hXd; rfl) hp2 (by subst hXd; rfl) hp1, Option.bind_some,
          evF_magF]
      rw [numOrdF, evF_cond_tv hb1]
      unfold ordNum
      cases hc1 : (n1 && !(I1 == 0 && F1 == 0)) <;>
        cases hc2 : (n2 && !(I2 == 0 && F2 == 0)) <;>
        simp only [hc2, ite_true, ite_false, Bool.false_eq_true, evF_cond_tv hb2, hm12, hm21, evF_const]

/-- The comparison form answers Join.holds: what a rule's comparison says of two values. -/
theorem evF_holdsF (op : Op) (x y : String) :
    evF (holdsF op) (.q [.a x, .a y]) = some (tv (Join.holds op x y)) := by
  have one := evF_eqF (a := .sel 1) (b := .sel 2) (x := .q [.a x, .a y]) (u := .a x) (v := .a y) rfl rfl
  cases op
  case same => rw [holdsF, one]; unfold Join.holds; simp [Obj.beq]
  case other =>
    rw [holdsF, evF_comp, one]
    show evF (.prim "not") (tv (x == y)) = some (tv (!(x == y)))
    cases x == y <;> rfl
  all_goals
    simp only [holdsF, evF_comp, evF_pair, evF_ordF, evF_const, Option.bind_some, evF_prim]
    unfold Join.holds
    cases compareVal x y <;> simp [prim, allowed, ordObj, Obj.beq]

end Core.Compare
