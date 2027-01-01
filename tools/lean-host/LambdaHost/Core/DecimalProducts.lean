import LambdaHost.Core.Decimals
/- MULTIPLICATION. The product of two numbers of fourteen digits has up to twenty-eight, more than the mu holds, so dec:mul
takes it in two halves: what it is in units of 10^14, and the rest. Its first fourteen digits are kept. -/
namespace Core.Decimals
open Mu Algebra

structure MulDefs (defs : Defs) : Prop extends DecDefs defs where
  parts : defs["dec:mul_parts"]? = some L.«dec:mul_parts»
  halves : defs["dec:mul_halves"]? = some L.«dec:mul_halves»
  limbs : defs["dec:mul_limbs"]? = some L.«dec:mul_limbs»
  top : defs["dec:mul_top"]? = some L.«dec:mul_top»
  top2 : defs["dec:mul_top2"]? = some L.«dec:mul_top2»
  sign : defs["dec:mul_sign"]? = some L.«dec:mul_sign»
  mul : defs["dec:mul"]? = some L.«dec:mul»

/-- The product of two decimals, to fourteen digits. -/
def product (a b : Int × Nat) : Int × Nat :=
  let r := round14 ((kept a).1 * (kept b).1) ((kept a).2 + (kept b).2)
  trim r.1 r.2

/-- The digits of a number over 10^14 are those it has past fourteen. -/
theorem digits_over (p : Nat) (h : 10 ^ 14 ≤ p) : digits ((p / 10 ^ 14 : Nat) : Int) = digits (p : Int) - 14 := by
  have a := digits_le (p : Int) (k := digits (p : Int)) (digits_pos _)
  have b := digits_le ((p / 10 ^ 14 : Nat) : Int) (k := digits ((p / 10 ^ 14 : Nat) : Int)) (digits_pos _)
  simp only [Int.natAbs_natCast, Nat.le_refl, true_iff] at a b
  have h1 : 14 < digits (p : Int) := by
    rcases Nat.lt_or_ge 14 (digits (p : Int)) with h1 | h1
    · exact h1
    · have := (digits_le (p : Int) (k := 14) (by omega)).mp h1
      simp only [Int.natAbs_natCast] at this; omega
  apply Nat.le_antisymm
  · refine (digits_le _ (by omega)).mpr ?_
    rw [Int.natAbs_natCast, Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add, show digits (p : Int) - 14 + 14 = digits (p : Int) by omega]
    exact a
  · rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add] at b
    have := (digits_le (p : Int) (k := digits ((p / 10 ^ 14 : Nat) : Int) + 14) (by omega)).mpr (by rw [Int.natAbs_natCast]; exact b)
    omega

/-- A product in two halves of each factor: h units of 10^14 and l over. -/
theorem split_mul (a b : Nat) (L : Nat) :
    let mid := a / L * (b % L) + a % L * (b / L)
    let low := mid % L * L + a % L * (b % L)
    a * b = (a / L * (b / L) + mid / L + low / (L * L)) * (L * L) + low % (L * L) := by
  intro mid low
  have ea := Nat.div_add_mod a L
  have eb := Nat.div_add_mod b L
  have em := Nat.div_add_mod mid L
  have el := Nat.div_add_mod low (L * L)
  generalize low / (L * L) = x at *
  generalize low % (L * L) = y at *
  have hm : mid = a / L * (b % L) + a % L * (b / L) := rfl
  have hl : low = mid % L * L + a % L * (b % L) := rfl
  generalize mid / L = u at *
  generalize mid % L = v at *
  generalize a / L = a1 at *
  generalize a % L = a0 at *
  generalize b / L = b1 at *
  generalize b % L = b0 at *
  subst ea eb
  have h1 : (L * a1 + a0) * (L * b1 + b0) = a1 * b1 * (L * L) + (a1 * b0 + a0 * b1) * L + a0 * b0 := by
    simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
  rw [h1, ← hm, ← em, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h2 : L * u * L = u * (L * L) := by ac_rfl
  rw [h2]
  have h3 : x * (L * L) = L * L * x := Nat.mul_comm _ _
  omega

section
variable {defs : Defs} {reg : Reg} (hd : MulDefs defs)
include hd

theorem Den_div_n (a b : Nat) (hb : 0 < b) (ha : a < 2 ^ 63) :
    Den defs reg (.s "/") (.q #[.n a, .n b]) = some (.n (a / b : Nat)) := by
  have e : (a : Int).tdiv b = ((a / b : Nat) : Int) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  have h0 : (0 : Int) ≤ ((a / b : Nat) : Int) := Int.natCast_nonneg _
  have h1 : a / b ≤ a := Nat.div_le_self a b
  have := Den_over hd.toDecDefs (reg := reg) a b (by omega) (by rw [e]; simp only [MIN]; omega) (by rw [e]; simp only [MAX]; omega)
  rwa [e] at this

theorem Den_times_n (a b : Nat) (h : a * b < 2 ^ 63) : Den defs reg (.s "*") (.q #[.n a, .n b]) = some (.n (a * b : Nat)) := by
  have := Den_times hd.toDecDefs (reg := reg) a b (by rw [← Int.natCast_mul]; simp only [MIN]; omega) (by rw [← Int.natCast_mul]; simp only [MAX]; omega)
  rwa [← Int.natCast_mul] at this

theorem Den_plus_nn (a b : Nat) (h : a + b < 2 ^ 63) : Den defs reg (.s "+") (.q #[.n a, .n b]) = some (.n (a + b : Nat)) := by
  have := Den_plus hd.toDedupDefs (reg := reg) a b (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rwa [← Int.natCast_add] at this

/-- The factors without their signs, the scale of the product, and whether it is under 0. -/
theorem Den_parts (a b : Int × Nat) (ha : a.1.natAbs ≤ 10 ^ 14) (hb : b.1.natAbs ≤ 10 ^ 14) (hs : a.2 < 2 ^ 62) (ht : b.2 < 2 ^ 62) :
    Den defs reg (.s "dec:mul_parts") (.q #[obj a, obj b]) =
      some (.q #[.n a.1.natAbs, .n b.1.natAbs, .n (a.2 + b.2 : Nat), Mu.tv (!(decide (a.1 < 0) == decide (b.1 < 0)))]) := by
  obtain ⟨m, s⟩ := a
  obtain ⟨n, t⟩ := b
  simp only at *
  have hD := hd.toDecDefs
  have a2 := run2 hD (reg := reg) (one (obj (m, s)) [obj (n, t)]) (two (.s "decimal") (.n m) [.n (s : Int)])
  have a3 := run2 hD (reg := reg) (one (obj (m, s)) [obj (n, t)]) (third (.s "decimal") (.n m) (.n (s : Int)) [])
  have b2 := run2 hD (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (two (.s "decimal") (.n n) [.n (t : Int)])
  have b3 := run2 hD (reg := reg) (two (obj (m, s)) (obj (n, t)) []) (third (.s "decimal") (.n n) (.n (t : Int)) [])
  rw [Den_def defs reg hd.parts]
  have hne : veq (Mu.tv (decide (m < 0))) (Mu.tv (decide (n < 0))) = (decide (m < 0) == decide (n < 0)) := by
    cases decide (m < 0) <;> cases decide (n < 0) <;> decide
  have hq := Den_eq_v hD.toDedupDefs (reg := reg) (Mu.tv (decide (m < 0))) (Mu.tv (decide (n < 0)))
  rw [hne] at hq
  exact four hD (run2 hD a2 (Den_abs hD m (by simp only [MIN]; omega))) (run2 hD b2 (Den_abs hD n (by simp only [MIN]; omega)))
    (run2 hD (both hD a3 b3) (Den_plus_nn hd s t (by omega)))
    (run3 hD (both hD (lt0 hD m a2) (lt0 hD n b2)) hq (Den_not_v hD.toDedupDefs _))

theorem Den_halves (a b : Nat) (ha : a ≤ 10 ^ 14) (hb : b ≤ 10 ^ 14) (x y : V) :
    Den defs reg (.s "dec:mul_halves") (.q #[.n a, .n b, x, y]) =
      some (.q #[.n (a / 10 ^ 7 : Nat), .n (a % 10 ^ 7 : Nat), .n (b / 10 ^ 7 : Nat), .n (b % 10 ^ 7 : Nat), x, y]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.halves]
  have ma := Den_mod hD (reg := reg) a (10 ^ 7) (by decide) (by simp only [MAX]; omega)
  have mb := Den_mod hD (reg := reg) b (10 ^ 7) (by decide) (by simp only [MAX]; omega)
  have h4 := nth (defs := defs) (reg := reg) [.n (a : Int), .n (b : Int), x, y] 3 (by simp)
  exact six hD (run2 hD (both hD (one _ [_, _, _]) (const hD _ _)) (Den_div_n hd a (10 ^ 7) (by decide) (by omega)))
    (run2 hD (both hD (one _ [_, _, _]) (const hD _ _)) ma)
    (run2 hD (both hD (two _ _ [_, _]) (const hD _ _)) (Den_div_n hd b (10 ^ 7) (by decide) (by omega)))
    (run2 hD (both hD (two _ _ [_, _]) (const hD _ _)) mb) (third _ _ _ [_]) h4

theorem Den_limbs (a1 a0 b1 b0 mid low : Nat) (x y : V) (h1 : a1 ≤ 10 ^ 7) (h2 : a0 < 10 ^ 7) (h3 : b1 ≤ 10 ^ 7) (h4 : b0 < 10 ^ 7)
    (em : a1 * b0 + a0 * b1 = mid) (el : mid % 10 ^ 7 * 10 ^ 7 + a0 * b0 = low) :
    Den defs reg (.s "dec:mul_limbs") (.q #[.n a1, .n a0, .n b1, .n b0, x, y]) =
      some (.q #[.n (a1 * b1 + mid / 10 ^ 7 + low / 10 ^ 14 : Nat), .n (low % 10 ^ 14 : Nat), x, y]) := by
  have hD := hd.toDecDefs
  have m11 : a1 * b1 ≤ 10 ^ 7 * 10 ^ 7 := Nat.mul_le_mul h1 h3
  have m10 : a1 * b0 ≤ 10 ^ 7 * 10 ^ 7 := Nat.mul_le_mul h1 (Nat.le_of_lt h4)
  have m01 : a0 * b1 ≤ 10 ^ 7 * 10 ^ 7 := Nat.mul_le_mul (Nat.le_of_lt h2) h3
  have m00 : a0 * b0 ≤ 10 ^ 7 * 10 ^ 7 := Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_of_lt h4)
  have hmid : mid ≤ 2 * 10 ^ 14 := by omega
  have hmm : mid % 10 ^ 7 < 10 ^ 7 := Nat.mod_lt _ (by decide)
  have hlow : low ≤ 2 * 10 ^ 14 := by omega
  have p00 := Den_times_n hd (reg := reg) a0 b0 (by omega)
  have p11 := Den_times_n hd (reg := reg) a1 b1 (by omega)
  have p10 := Den_plus_nn hd (reg := reg) (a1 * b0) (a0 * b1) (by omega)
  rw [em] at p10
  generalize a0 * b0 = l0 at *
  generalize a1 * b1 = hh at *
  have s4 := nth (defs := defs) (reg := reg) [.n (a1 : Int), .n (a0 : Int), .n (b1 : Int), .n (b0 : Int), x, y] 3 (by simp)
  have s5 := nth (defs := defs) (reg := reg) [.n (a1 : Int), .n (a0 : Int), .n (b1 : Int), .n (b0 : Int), x, y] 4 (by simp)
  have s6 := nth (defs := defs) (reg := reg) [.n (a1 : Int), .n (a0 : Int), .n (b1 : Int), .n (b0 : Int), x, y] 5 (by simp)
  have first := five hD (run2 hD (both hD (one (reg := reg) (.n (a1 : Int)) [.n (a0 : Int), .n (b1 : Int), .n (b0 : Int), x, y]) (third _ _ _ [_, _, _])) p11)
    (run2 hD (both hD (run2 hD (both hD (one _ [_, _, _, _, _]) s4) (Den_times_n hd a1 b0 (by omega)))
      (run2 hD (both hD (two _ _ [_, _, _, _]) (third _ _ _ [_, _, _])) (Den_times_n hd a0 b1 (by omega)))) p10)
    (run2 hD (both hD (two _ _ [_, _, _, _]) s4) p00) s5 s6
  have pl := Den_plus_nn hd (reg := reg) (mid % 10 ^ 7 * 10 ^ 7) l0 (by omega)
  rw [el] at pl
  have t4 := nth (defs := defs) (reg := reg) [.n (hh : Nat), .n (mid : Nat), .n (l0 : Nat), x, y] 3 (by simp)
  have t5 := nth (defs := defs) (reg := reg) [.n (hh : Nat), .n (mid : Nat), .n (l0 : Nat), x, y] 4 (by simp)
  have second := five hD (one (reg := reg) (.n (hh : Nat)) [.n (mid : Nat), .n (l0 : Nat), x, y]) (two _ _ [_, _, _])
    (run2 hD (both hD (run2 hD (both hD (run2 hD (both hD (two _ _ [_, _, _]) (const hD _ _)) (Den_mod hD mid (10 ^ 7) (by decide) (by simp only [MAX]; omega)))
      (const hD _ _)) (Den_times_n hd _ (10 ^ 7) (by omega))) (third _ _ _ [_, _])) pl) t4 t5
  have q1 : mid / 10 ^ 7 ≤ 2 * 10 ^ 7 := by omega
  have q2 : low / 10 ^ 14 ≤ 2 := by omega
  have u4 := nth (defs := defs) (reg := reg) [.n (hh : Nat), .n (mid : Nat), .n (low : Nat), x, y] 3 (by simp)
  have u5 := nth (defs := defs) (reg := reg) [.n (hh : Nat), .n (mid : Nat), .n (low : Nat), x, y] 4 (by simp)
  have last := four hD (run2 hD (both hD (run2 hD (both hD (one (reg := reg) (.n (hh : Nat)) [.n (mid : Nat), .n (low : Nat), x, y])
      (run2 hD (both hD (two _ _ [_, _, _]) (const hD _ _)) (Den_div_n hd mid (10 ^ 7) (by decide) (by omega)))) (Den_plus_nn hd _ _ (by omega)))
      (run2 hD (both hD (third _ _ _ [_, _]) (const hD _ _)) (Den_div_n hd low (10 ^ 14) (by decide) (by omega)))) (Den_plus_nn hd _ _ (by omega)))
    (run2 hD (both hD (third _ _ _ [_, _]) (const hD _ _)) (Den_mod hD low (10 ^ 14) (by decide) (by simp only [MAX]; omega))) u4 u5
  rw [Den_def defs reg hd.limbs]
  exact run3 hD first second last

/-- The first fourteen digits of h units of 10^14 and l over, a half rounded up, and the scale that they leave. -/
theorem Den_top (h l s d : Nat) (y : V) (hh : h < 10 ^ 14) (hl : l < 10 ^ 14) (hs : s < 2 ^ 62 + 2 ^ 62)
    (ed : d = if h = 0 then 0 else digits (h : Int)) :
    Den defs reg (.s "dec:mul_top") (.q #[.n h, .n l, .n s, y]) =
      some (.q #[.n (halved ((h * 10 ^ 14 + l : Nat) : Int) d), .n ((s : Int) - d), y]) := by
  have hD := hd.toDecDefs
  have s4 := nth (defs := defs) (reg := reg) [.n (h : Int), .n (l : Int), .n (s : Int), y] 3 (by simp)
  rw [Den_def defs reg hd.top]
  have hz := run2 hD (both hD (one (reg := reg) (.n (h : Int)) [.n (l : Int), .n (s : Int), y]) (const hD (.n 0) _)) (Den_eq_v hD.toDedupDefs _ _)
  refine when hD _ hz (fun c => ?_) fun c => ?_
  · rw [veq_iff] at c
    injection c with c
    have h0 : h = 0 := by omega
    have hd0 : d = 0 := by rw [ed, ite_eq_left h0]
    rw [h0] at s4
    rw [hd0, halved_zero, h0, Nat.zero_mul, Nat.zero_add, show (s : Int) - ((0 : Nat) : Int) = s by omega]
    exact three hD (two _ _ [_, _]) (third _ _ _ [_]) s4
  · have h0 : h ≠ 0 := fun e => by rw [e, show veq (.n ((0 : Nat) : Int)) (.n 0) = true from (veq_iff _ _).mpr rfl] at c; exact absurd c (by decide)
    have hd1 : d = digits (h : Int) := by rw [ed, ite_eq_right h0]
    have d14 : d ≤ 14 := by rw [hd1]; exact (digits_le _ (by omega)).mpr (by rw [Int.natAbs_natCast]; exact hh)
    have d1 : 0 < d := by rw [hd1]; exact digits_pos _
    have hdg := run2 hD (one (reg := reg) (.n (h : Int)) [.n (l : Int), .n (s : Int), y]) (Den_digits hD h (by simp only [MIN]; omega))
    rw [← hd1] at hdg
    have inner := six hD (one (reg := reg) (.n (h : Int)) [.n (l : Int), .n (s : Int), y]) (two _ _ [_, _]) (third _ _ _ [_]) s4
      (run3 hD (one _ [_, _, _]) (by have := Den_digits hD (reg := reg) h (by simp only [MIN]; omega); rw [← hd1] at this; exact this) (Den_ten_pow hD d (by omega))) hdg
    refine run2 hD inner ?_
    rw [Den_def defs reg hd.top2]
    generalize hp : 10 ^ d = p at *
    generalize hr : 10 ^ (14 - d) = r at *
    have hrp : r * p = 10 ^ 14 := by rw [← hr, ← hp, ← Nat.pow_add, show 14 - d + d = 14 by omega]
    have p0 : 0 < p := by rw [← hp]; exact Nat.pow_pos (by omega)
    have p14 : p ≤ 10 ^ 14 := by rw [← hp]; exact Nat.pow_le_pow_right (by omega) d14
    have hlt : h < p := by
      have := (digits_le (h : Int) (k := d) d1).mp (by omega)
      rwa [Int.natAbs_natCast, hp] at this
    have hhr : h * r ≤ 10 ^ 14 := by rw [← hrp, Nat.mul_comm r p]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
    have hm : l % p < p := Nat.mod_lt _ p0
    have hq : l / p ≤ l := Nat.div_le_self _ _
    have x4 := nth (defs := defs) (reg := reg) [.n (h : Int), .n (l : Int), .n (s : Int), y, .n (p : Nat), .n (d : Nat)] 3 (by simp)
    have x5 := nth (defs := defs) (reg := reg) [.n (h : Int), .n (l : Int), .n (s : Int), y, .n (p : Nat), .n (d : Nat)] 4 (by simp)
    have x6 := nth (defs := defs) (reg := reg) [.n (h : Int), .n (l : Int), .n (s : Int), y, .n (p : Nat), .n (d : Nat)] 5 (by simp)
    have hsub := Den_minus hD.toDedupDefs (reg := reg) 14 d (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show (14 : Int) - d = ((14 - d : Nat) : Int) by omega] at hsub
    have hten := Den_ten_pow hD (reg := reg) (14 - d) (by omega)
    rw [hr] at hten
    have hup : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("ge"), S(A("CONS"), S(A("COMP"), A("*"), S(A("CONS"), K(N(2)), S(A("COMP"), A("dec:mod"), S(A("CONS"), N(2), N(5))))), N(5))), K(N(1)), K(N(0))))
        (.q #[.n (h : Int), .n (l : Int), .n (s : Int), y, .n (p : Nat), .n (d : Nat)]) = some (.n ((if p ≤ 2 * (l % p) then 1 else 0 : Nat) : Int)) := by
      refine when hD _ (run2 hD (both hD (run2 hD (both hD (const hD _ _) (run2 hD (both hD (two _ _ [_, _, _, _]) x5) (Den_mod hD l p p0 (by simp only [MAX]; omega))))
        (Den_times_n hd 2 _ (by omega))) x5) (Den_ge_n hD.toDedupDefs _ _)) (fun b => ?_) fun b => ?_
      · have b := of_decide_eq_true b
        rw [ite_eq_left (by omega)]; exact const hD _ _
      · have b := of_decide_eq_false b
        rw [ite_eq_right (by omega)]; exact const hD _ _
    generalize hu : (if p ≤ 2 * (l % p) then 1 else 0 : Nat) = u at hup
    have u1 : u ≤ 1 := by rw [← hu]; split <;> omega
    have hval : halved ((h * 10 ^ 14 + l : Nat) : Int) d = ((h * r + l / p + u : Nat) : Int) := by
      simp only [halved, Int.natAbs_natCast, hp]
      rw [ite_eq_right (by omega), ← hrp, ← Nat.mul_assoc, Nat.add_comm (h * r * p) l, Nat.add_mul_div_right _ _ p0, Nat.add_mul_mod_self_right, hu]
      omega
    rw [hval]
    have hsc := Den_minus hD.toDedupDefs (reg := reg) s d (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    generalize hg : h * r = g at *
    have tg := Den_times_n hd (reg := reg) h r (by omega)
    rw [hg] at tg
    have f1 := run2 hD (both hD (one (reg := reg) (.n (h : Int)) [.n (l : Int), .n (s : Int), y, .n (p : Nat), .n (d : Nat)])
      (run2 hD (run2 hD (both hD (const hD (.n 14) _) x6) hsub) hten)) tg
    have f2 := run2 hD (both hD (two (reg := reg) (.n (h : Int)) (.n (l : Int)) [.n (s : Int), y, .n (p : Nat), .n (d : Nat)]) x5) (Den_div_n hd l p p0 (by omega))
    have b0 : g + l / p ≤ 10 ^ 14 + 10 ^ 14 := Nat.add_le_add hhr (Nat.le_trans hq (Nat.le_of_lt hl))
    have b1 : g + l / p < 2 ^ 63 := Nat.lt_of_le_of_lt b0 (by decide)
    have b2 : g + l / p + u < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.add_le_add b0 u1) (by decide)
    have f12 := run2 hD (both hD f1 f2) (Den_plus_nn hd (reg := reg) g (l / p) b1)
    have f3 := run2 hD (both hD f12 hup) (Den_plus_nn hd (reg := reg) (g + l / p) u b2)
    exact three hD f3 (run2 hD (both hD (third _ _ _ [_, _, _]) x6) hsc) x4

omit hd in
theorem halved_neg (p k : Nat) : halved (-(p : Int)) k = -halved (p : Int) k := by
  simp only [halved, Int.natAbs_neg, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    have : ¬ (10 : Nat) ^ k ≤ 0 := Nat.not_le_of_gt (Nat.pow_pos (by omega))
    simp [this]
  · generalize (p / 10 ^ k + if 10 ^ k ≤ 2 * (p % 10 ^ k) then 1 else 0) = q
    rw [ite_eq_left (show -(p : Int) < 0 by omega), ite_eq_right (show ¬ (p : Int) < 0 by omega)]

omit hd in
/-- The first fourteen digits of a product, and its scale, are its rounding. -/
theorem round14_split (p : Nat) (s d : Nat) (n : Bool) (ed : d = if p / 10 ^ 14 = 0 then 0 else digits ((p / 10 ^ 14 : Nat) : Int)) :
    let m : Int := if n then -(p : Int) else p
    round14 m s = if d ≤ s then (if n then -halved (p : Int) d else halved (p : Int) d, s - d)
      else ((if n then -halved (p : Int) d else halved (p : Int) d) * 10 ^ (d - s), 0) := by
  intro m
  have hm : digits m = digits (p : Int) := by show digits (if n then -(p : Int) else p) = _; cases n <;> simp [digits]
  have hh : ∀ k, halved m k = if n then -halved (p : Int) k else halved (p : Int) k := by
    intro k; show halved (if n then -(p : Int) else p) k = _
    cases n
    · rfl
    · exact halved_neg p k
  have hk : digits m - 14 = d := by
    rw [hm, ed]
    by_cases h : 10 ^ 14 ≤ p
    · have hq : p / 10 ^ 14 ≠ 0 := fun e => by rcases Nat.div_eq_zero_iff.mp e with e | e <;> omega
      rw [ite_eq_right hq, digits_over p h]
    · rw [ite_eq_left (Nat.div_eq_of_lt (by omega))]
      have := (digits_le (p : Int) (k := 14) (by omega)).mpr (by rw [Int.natAbs_natCast]; omega)
      omega
  simp only [round14, hk, hh]

omit hd in
theorem mul_signed (m n : Int) : m * n = if !(decide (m < 0) == decide (n < 0)) then -((m.natAbs * n.natAbs : Nat) : Int)
    else ((m.natAbs * n.natAbs : Nat) : Int) := by
  rw [Int.natCast_mul]
  by_cases h : m < 0 <;> by_cases k : n < 0 <;> simp only [h, k, decide_true, decide_false, beq_self_eq_true, Bool.not_true,
    Bool.not_false, ite_true, ite_false, Bool.false_eq_true, show (true == false) = false from rfl, show (false == true) = false from rfl]
  · rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul_neg]
  · rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.natAbs_of_nonneg (by omega), Int.neg_mul, Int.neg_neg]
  · rw [Int.natAbs_of_nonneg (by omega), Int.ofNat_natAbs_of_nonpos (by omega), Int.mul_neg, Int.neg_neg]
  · rw [Int.natAbs_of_nonneg (by omega), Int.natAbs_of_nonneg (by omega)]

omit hd in
/-- 10^14 itself is only left where no digit stands after the point. -/
theorem kept_top (d : Int × Nat) (h : (kept d).1.natAbs = 10 ^ 14) : (kept d).2 = 0 := by
  simp only [kept] at *
  split at h
  · rename_i c
    rw [Int.natAbs_tdiv, c.1] at h
    exact absurd h (by decide)
  · rename_i c
    rw [ite_eq_right c]
    exact Nat.eq_zero_of_not_pos fun z => c ⟨h, z⟩

theorem Den_sign (v : Int) (j : Int) (n : Bool) (hv : v.natAbs ≤ 10 ^ 14) (h0 : 0 ≤ v) (hj : -4 ≤ j) :
    Den defs reg (.s "dec:mul_sign") (.q #[.n v, .n j, Mu.tv n]) =
      some (if 0 ≤ j then .q #[.n (if n then -v else v), .n j] else .q #[.n ((if n then -v else v) * 10 ^ (-j).toNat), .n 0]) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.sign]
  have hs : Den defs reg (lam% S(A("COND"), N(3), S(A("COMP"), A("-"), S(A("CONS"), K(N(0)), N(1))), N(1))) (.q #[.n v, .n j, Mu.tv n]) =
      some (.n (if n then -v else v)) := by
    have hn := Den_minus hD.toDedupDefs (reg := reg) 0 v (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [Int.zero_sub] at hn
    refine when hD n (third _ _ _ []) (fun c => ?_) fun c => ?_
    · rw [c]; exact run2 hD (both hD (const hD _ _) (one _ [_, _])) hn
    · rw [c]; exact one _ [_, _]
  have hw : (if n then -v else v : Int).natAbs ≤ 10 ^ 14 := by cases n <;> simp <;> omega
  refine run2 hD (both hD hs (two _ _ [_])) ?_
  generalize (if n then -v else v : Int) = w at *
  by_cases h : 0 ≤ j
  · rw [ite_eq_left h, show j = ((j.toNat : Nat) : Int) by omega]
    exact Den_r14b hD _ _
  · rw [ite_eq_right h]
    have := Den_r14b_up hD (reg := reg) w (-j).toNat (by omega) (by omega) hw
    rwa [show -(((-j).toNat : Nat) : Int) = j by omega] at this

/-- dec:mul is the product of its decimals, to fourteen digits, where it has no more than eighteen before the point. -/
theorem Den_mul (a b : Int × Nat) (ha : Fits a) (hb : Fits b)
    (hs : a.2 + b.2 < 2 ^ 62) (h : ((kept a).1 * (kept b).1).natAbs < 10 ^ ((kept a).2 + (kept b).2 + 18)) :
    Den defs reg (.s "dec:mul") (.q #[obj a, obj b]) = some (obj (product a b)) := by
  have hD := hd.toDecDefs
  obtain ⟨ka, sa⟩ := kept_le ha
  obtain ⟨kb, sb⟩ := kept_le hb
  have ta := kept_top a
  have tb := kept_top b
  have start := both hD (run2 hD (one (reg := reg) (obj a) [obj b]) (Den_of14 hD a ha)) (run2 hD (two (obj a) (obj b) []) (Den_of14 hD b hb))
  rw [Den_def defs reg hd.mul]
  simp only [product]
  generalize kept a = x at *
  generalize kept b = y at *
  have parts := Den_parts hd (reg := reg) x y ka kb (by omega) (by omega)
  have hS : x.2 + y.2 < 2 ^ 62 := by omega
  rw [Int.natAbs_mul] at h
  rw [mul_signed]
  generalize (!(decide (x.1 < 0) == decide (y.1 < 0))) = n at *
  generalize hA : x.1.natAbs = A at *
  generalize hB : y.1.natAbs = B at *
  have halves := Den_halves hd (reg := reg) A B ka kb (.n (x.2 + y.2 : Nat)) (Mu.tv n)
  have limbs := Den_limbs hd (reg := reg) (A / 10 ^ 7) (A % 10 ^ 7) (B / 10 ^ 7) (B % 10 ^ 7) _ _ (.n (x.2 + y.2 : Nat)) (Mu.tv n)
    (by omega) (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide)) rfl rfl
  have hsplit := split_mul A B (10 ^ 7)
  simp only [show (10 : Nat) ^ 7 * 10 ^ 7 = 10 ^ 14 from rfl] at hsplit
  have hl14 := Nat.mod_lt ((A / 10 ^ 7 * (B % 10 ^ 7) + A % 10 ^ 7 * (B / 10 ^ 7)) % 10 ^ 7 * 10 ^ 7 + A % 10 ^ 7 * (B % 10 ^ 7)) (show 0 < 10 ^ 14 by decide)
  generalize A / 10 ^ 7 * (B / 10 ^ 7) + (A / 10 ^ 7 * (B % 10 ^ 7) + A % 10 ^ 7 * (B / 10 ^ 7)) / 10 ^ 7 +
    ((A / 10 ^ 7 * (B % 10 ^ 7) + A % 10 ^ 7 * (B / 10 ^ 7)) % 10 ^ 7 * 10 ^ 7 + A % 10 ^ 7 * (B % 10 ^ 7)) / 10 ^ 14 = hh at limbs hsplit
  generalize ((A / 10 ^ 7 * (B % 10 ^ 7) + A % 10 ^ 7 * (B / 10 ^ 7)) % 10 ^ 7 * 10 ^ 7 + A % 10 ^ 7 * (B % 10 ^ 7)) % 10 ^ 14 = ll at limbs hsplit hl14
  generalize hP : A * B = P at *
  have hq : P / 10 ^ 14 = hh := by omega
  have h28 : P < 10 ^ 28 := by
    rw [← hP]
    by_cases a1 : A = 10 ^ 14
    · by_cases b1 : B = 10 ^ 14
      · rw [ta a1, tb b1, ← hP] at h; exact Nat.lt_of_lt_of_le h (by decide)
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul ka (show B ≤ 10 ^ 14 - 1 by omega)) (by decide)
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show A ≤ 10 ^ 14 - 1 by omega) kb) (by decide)
  generalize hS2 : x.2 + y.2 = S at *
  have hdP : 10 ^ 14 ≤ P → digits (hh : Int) = digits (P : Int) - 14 := fun z => by rw [← hq]; exact digits_over P z
  have hPS : digits (P : Int) ≤ S + 18 := (digits_le _ (by omega)).mpr (by rw [Int.natAbs_natCast]; exact h)
  obtain ⟨d, ed⟩ : ∃ d, d = if hh = 0 then 0 else digits (hh : Int) := ⟨_, rfl⟩
  have top := Den_top hd (reg := reg) hh ll S d (Mu.tv n) (by omega) hl14 (by omega) ed
  rw [← hsplit] at top
  have rs := round14_split P S d n (by rw [hq]; exact ed)
  have dS : d ≤ S + 4 ∧ P < 10 ^ (d + 14) := by
    by_cases z : hh = 0
    · rw [ite_eq_left z] at ed
      rw [ed]; exact ⟨by omega, by omega⟩
    · rw [ite_eq_right z, hdP (by omega)] at ed
      have g14 : 14 < digits (P : Int) := by
        rcases Nat.lt_or_ge 14 (digits (P : Int)) with c | c
        · exact c
        · have := (digits_le (P : Int) (k := 14) (by omega)).mp c
          rw [Int.natAbs_natCast] at this; omega
      refine ⟨by omega, ?_⟩
      have := (digits_le (P : Int) (k := d + 14) (by omega)).mp (by omega)
      rwa [Int.natAbs_natCast] at this
  have v14 : (halved (P : Int) d).natAbs ≤ 10 ^ 14 := halved_le (by rw [Int.natAbs_natCast]; exact dS.2)
  have v0 : 0 ≤ halved (P : Int) d := by simp only [halved]; rw [ite_eq_right (by omega)]; exact Int.natCast_nonneg _
  have sgn := Den_sign hd (reg := reg) (halved (P : Int) d) ((S : Int) - d) n v14 v0 (by omega)
  rw [rs]
  have hw : (if n then -halved (P : Int) d else halved (P : Int) d : Int).natAbs ≤ 10 ^ 14 := by cases n <;> simp <;> omega
  generalize (if n then -halved (P : Int) d else halved (P : Int) d : Int) = w at *
  clear hsplit hdP h28 h ed rs
  by_cases c : d ≤ S
  · have e : (S : Int) - d = ((S - d : Nat) : Int) := by omega
    rw [ite_eq_left (by omega), e] at sgn
    rw [e] at top
    rw [ite_eq_left c]
    exact run7 hD start parts halves limbs top sgn (Den_mk hD w (S - d) (by omega) (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  · rw [ite_eq_right (by omega), show (-((S : Int) - d)).toNat = d - S by omega] at sgn
    rw [ite_eq_right c]
    have hj : (w * 10 ^ (d - S)).natAbs ≤ 10 ^ 18 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.le_trans (Nat.mul_le_mul hw (Nat.pow_le_pow_right (n := 10) (by omega) (show d - S ≤ 4 by omega))) (by decide)
    generalize w * 10 ^ (d - S) = z at *
    exact run7 hD start parts halves limbs top sgn (Den_mk hD z 0 (by omega) (by simp only [MIN]; omega) (by simp only [MAX]; omega))

end

/-- A product of no more than fourteen digits is exact. -/
theorem product_exact (a b : Int × Nat) (ha : a.1.natAbs < 10 ^ 14) (hb : b.1.natAbs < 10 ^ 14) (h : (a.1 * b.1).natAbs < 10 ^ 14) :
    product a b = trim (a.1 * b.1) (a.2 + b.2) := by
  have hk : digits (a.1 * b.1) - 14 = 0 := by have := (digits_le (a.1 * b.1) (k := 14) (by omega)).mpr h; omega
  simp [product, kept_self ha, kept_self hb, round14, hk, halved_zero]

end Core.Decimals
