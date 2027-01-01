import LambdaHost.Core.DecimalQuotients
import LambdaHost.Core.SquareRoot
/- THE SQUARE ROOT OF A DECIMAL. The value m / 10^s keeps f digits after the point (rootDigits), and its root is the whole
root of m * 10^(2f - s) in units of 10^-f, to the nearest. -/
DEFS_OF("../../../../lambda/base", "dec:sqrt", "dec:sqrt_of", "dec:sqrt_start", "dec:sqrt_f", "dec:sqrt_f0", "dec:sqrt_pairs");
namespace Core.Decimals
open Mu Algebra
open Theta (pairsN stateV RootDefs Den_root_loop root_near)

structure SqrtDefs (defs : Defs) : Prop extends FloorDefs defs, RootDefs defs where
  sqrt : defs["dec:sqrt"]? = some L.«dec:sqrt»
  sqrt_of : defs["dec:sqrt_of"]? = some L.«dec:sqrt_of»
  sqrt_start : defs["dec:sqrt_start"]? = some L.«dec:sqrt_start»
  sqrt_f : defs["dec:sqrt_f"]? = some L.«dec:sqrt_f»
  sqrt_f0 : defs["dec:sqrt_f0"]? = some L.«dec:sqrt_f0»
  sqrt_pairs : defs["dec:sqrt_pairs"]? = some L.«dec:sqrt_pairs»
  sqrt_fin : defs["dec:sqrt_fin"]? = some L.«dec:sqrt_fin»

/-- Fourteen digits less those of the root's whole part, w being the value's. -/
def rootDigits0 (w : Nat) : Nat := if w = 0 then 14 else 14 - (digits (w : Int) + 1) / 2

/-- The digits after the point that the root of m / 10^s keeps: at least half of those the value has. -/
def rootDigits (m s : Nat) : Nat := if 2 * rootDigits0 (m / 10 ^ s) < s then (s + 1) / 2 else rootDigits0 (m / 10 ^ s)

theorem rootDigits_half (m s : Nat) : s ≤ 2 * rootDigits m s := by unfold rootDigits; split <;> omega

theorem rootDigits_lt (m s : Nat) (hs : s < 2 ^ 62) : rootDigits m s < 2 ^ 62 := by
  have h : rootDigits0 (m / 10 ^ s) ≤ 14 := by unfold rootDigits0; split <;> omega
  unfold rootDigits; split <;> omega

theorem rootDigits_over (m s : Nat) : 2 * rootDigits m s - s ≤ 28 := by
  have h : rootDigits0 (m / 10 ^ s) ≤ 14 := by unfold rootDigits0; split <;> omega
  unfold rootDigits; split <;> omega

theorem under_root (m s : Nat) (hm : m ≤ 10 ^ 14) : m * 10 ^ (2 * rootDigits m s - s) < 10 ^ 29 := by
  have p : ∀ k : Nat, 0 < 10 ^ k := fun k => Nat.pow_pos (by omega)
  unfold rootDigits
  split
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hm (Nat.pow_le_pow_right (n := 10) (by omega) (show 2 * ((s + 1) / 2) - s ≤ 1 by omega))) (by decide)
  · rename_i h
    unfold rootDigits0 at h ⊢
    split at h
    · rename_i z
      rw [ite_eq_left z]
      have hlt : m < 10 ^ s := by rcases Nat.div_eq_zero_iff.mp z with c | c; · have := p s; omega
                                  · exact c
      refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (p _)) ?_
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    · rename_i z
      rw [ite_eq_right z]
      have hk := (digits_le ((m / 10 ^ s : Nat) : Int) (digits_pos _)).mp (Nat.le_refl _)
      rw [Int.natAbs_natCast, Nat.div_lt_iff_lt_mul (p _), ← Nat.pow_add] at hk
      have k15 : digits ((m / 10 ^ s : Nat) : Int) ≤ 15 := (digits_le _ (by omega)).mpr (by
        rw [Int.natAbs_natCast]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      generalize digits ((m / 10 ^ s : Nat) : Int) = k at *
      refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk (p _)) ?_
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

theorem pairsN_append (N : Nat) (l r : List Nat) : pairsN N (l ++ r) = pairsN (pairsN N l) r := List.foldl_append ..

theorem pairsN_zeros (k : Nat) : ∀ N, pairsN N (List.replicate k 0) = N * 10 ^ (2 * k) := by
  induction k with
  | zero => intro N; simp [pairsN]
  | succ k ih =>
    intro N
    rw [List.replicate_succ, show pairsN N (0 :: List.replicate k 0) = pairsN (N * 100 + 0) (List.replicate k 0) from rfl, ih,
      show 2 * (k + 1) = 2 + 2 * k by omega, Nat.pow_add]
    simp [Nat.mul_assoc]

section
variable {defs : Defs} {reg : Reg} (hd : SqrtDefs defs)
include hd

def splitF : V := lam% S(A("WHILE"), S(A("COMP"), A("gt"), S(A("CONS"), N(1), K(N(0)))), S(A("CONS"), S(A("COMP"), A("/"), S(A("CONS"), N(1), K(N(100)))),
  S(A("COMP"), A("apndl"), S(A("CONS"), S(A("COMP"), A("dec:mod"), S(A("CONS"), N(1), K(N(100)))), N(2)))))

/-- A number taken apart two digits at a time, the first pair not 0. -/
theorem Den_split (m : Nat) (hm : m < 2 ^ 63) : ∀ acc : List V, ∃ l : List Nat,
    Den defs reg splitF (.q #[.n m, .q acc.toArray]) = some (.q #[.n 0, .q (l.map (fun q : Nat => V.n q) ++ acc).toArray]) ∧
    (∀ q ∈ l, q < 100) ∧ pairsN 0 l = m ∧ (l = [] ∨ 10 ^ (2 * (l.length - 1)) ≤ m) := by
  have hD := hd.toDecDefs
  have test : ∀ (m : Nat) (a : V), Den defs reg (lam% S(A("COMP"), A("gt"), S(A("CONS"), N(1), K(N(0))))) (.q #[.n m, a]) = some (Mu.tv (decide (0 < (m : Int)))) :=
    fun m a => run2 hD (both hD (one _ [_]) (const hD _ _)) (Den_gt_i hD _ _)
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro acc
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      exact ⟨[], W_stop hD.while_ (b := Mu.tv false) (test 0 _) rfl, by simp, rfl, .inl rfl⟩
    · obtain ⟨l, h1, h2, h3, h4⟩ := ih (m / 100) (by omega) (by omega) (.n (m % 100 : Nat) :: acc)
      have dv := Den_over hD (reg := reg) m 100 (by omega)
      rw [show (m : Int).tdiv 100 = ((m / 100 : Nat) : Int) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl] at dv
      have g := both hD (run2 hD (both hD (one (reg := reg) (.n (m : Int)) [.q acc.toArray]) (const hD (.n 100) _)) (dv (by simp only [MIN]; omega) (by simp only [MAX]; omega)))
        (run2 hD (both hD (run2 hD (both hD (one _ [_]) (const hD (.n 100) _)) (Den_mod hD m 100 (by omega) (by simp only [MAX]; omega))) (two _ _ []))
          (Den_apndl_v hD.toDedupDefs _ acc))
      refine ⟨l ++ [m % 100], ?_, ?_, ?_, ?_⟩
      · rw [show (l ++ [m % 100]).map (fun q : Nat => V.n q) ++ acc = l.map (fun q : Nat => V.n q) ++ (.n (m % 100 : Nat) :: acc) by simp]
        exact (W_step hD.while_ (b := Mu.tv true) (by rw [test, decide_eq_true (by omega)]) rfl g).trans h1
      · intro q hq
        rcases List.mem_append.mp hq with c | c
        · exact h2 q c
        · rw [List.mem_singleton.mp c]; exact Nat.mod_lt _ (by omega)
      · rw [pairsN_append, h3]; show m / 100 * 100 + m % 100 = m; omega
      · refine .inr ?_
        rcases h4 with c | c
        · subst c; simp; omega
        · rcases l with _ | ⟨a, l⟩
          · simp; omega
          · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, Nat.zero_add] at c ⊢
            rw [show 2 * (l.length + 1) = 2 * l.length + 2 by omega, Nat.pow_add]
            omega

/-- dec:sqrt_pairs writes m times ten to the e in pairs of digits. -/
theorem Den_pairs (m e : Nat) (hm : m < 10 ^ 17) (he : e < 2 ^ 62) : ∃ qs : List Nat,
    Den defs reg (.s "dec:sqrt_pairs") (.q #[.n m, .n e]) = some (.q (qs.map fun q : Nat => V.n q).toArray) ∧
    (∀ q ∈ qs, q < 100) ∧ pairsN 0 qs = m * 10 ^ e ∧ (m = 0 ∨ qs.length = 0 ∨ 10 ^ (2 * (qs.length - 1)) ≤ m * 10 ^ e) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.sqrt_pairs]
  have r := run2 hD (both hD (two (reg := reg) (.n (m : Int)) (.n (e : Int)) []) (const hD (.n 2) _)) (Den_mod hD e 2 (by omega) (by simp only [MAX]; omega))
  have dv := Den_over hD (reg := reg) e 2 (by omega)
  rw [show (e : Int).tdiv 2 = ((e / 2 : Nat) : Int) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl] at dv
  have hk := run2 hD (both hD (two (reg := reg) (.n (m : Int)) (.n (e : Int)) []) (const hD (.n 2) _)) (dv (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  have zeros : Den defs reg (lam% S(A("ALPHA"), K(N(0)))) (.q (nums 1 (e / 2)).toArray) = some (.q ((List.replicate (e / 2) 0).map fun q : Nat => V.n q).toArray) := by
    have hl : ∀ l : List V, l.mapM (Den defs reg (lam% K(N(0)))) = some (l.map fun _ => V.n 0) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.mapM_cons, ih, const hD (.n 0) a]
    have hc : ∀ (l : List V), (l.map fun _ => V.n 0) = List.replicate l.length (V.n 0) := fun l => List.map_const' ..
    rw [eA hD.base]
    simp only [hl, Option.map_some, hc, List.map_replicate]
    rw [show (nums 1 (e / 2)).length = e / 2 by simp [nums]]; rfl
  have hz := run3 hD hk (Den_iota hD.toDedupDefs (reg := reg) (e / 2) (by omega)) zeros
  have first : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("dec:mod"), S(A("CONS"), N(2), K(N(2)))), K(N(0)))), N(1), S(A("COMP"), A("*"), S(A("CONS"), N(1), K(N(10))))))
      (.q #[.n m, .n e]) = some (.n (m * 10 ^ (e % 2) : Nat)) := by
    refine when hD _ (run2 hD (both hD r (const hD (.n 0) _)) (Den_eq_v hD.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · rw [veq_iff] at c; injection c with c
      rw [show e % 2 = 0 by omega, Nat.pow_zero, Nat.mul_one]; exact one _ [_]
    · have h1 : e % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one e with z | z
        · rw [z, show veq (.n ((0 : Nat) : Int)) (.n 0) = true from (veq_iff _ _).mpr rfl] at c; exact absurd c (by decide)
        · exact z
      have hm := Den_times hD (reg := reg) m 10 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [h1, Nat.pow_one, Int.natCast_mul]
      exact run2 hD (both hD (one _ [_]) (const hD _ _)) hm
  have hb : m * 10 ^ (e % 2) < 2 ^ 63 := by rcases Nat.mod_two_eq_zero_or_one e with z | z <;> rw [z] <;> omega
  obtain ⟨l, h1, h2, h3, h4⟩ := Den_split hd (reg := reg) _ hb ((List.replicate (e / 2) 0).map fun q : Nat => V.n q)
  refine ⟨l ++ List.replicate (e / 2) 0, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append]
    exact run3 hD (both hD first hz) h1 (two _ _ [])
  · intro q hq
    rcases List.mem_append.mp hq with c | c
    · exact h2 q c
    · rw [(List.mem_replicate.mp c).2]; omega
  · rw [pairsN_append, h3, pairsN_zeros, Nat.mul_assoc, ← Nat.pow_add, show e % 2 + 2 * (e / 2) = e by omega]
  · rcases h4 with c | c
    · subst c
      have hp : 0 < 10 ^ (e % 2) := Nat.pow_pos (by omega)
      rcases Nat.mul_eq_zero.mp (show m * 10 ^ (e % 2) = 0 from h3.symm) with z | z
      · exact .inl z
      · omega
    · rcases l with _ | ⟨a, l⟩
      · have hp : 0 < 10 ^ (e % 2) := Nat.pow_pos (by omega)
        rcases Nat.mul_eq_zero.mp (show m * 10 ^ (e % 2) = 0 from h3.symm) with z | z
        · exact .inl z
        · omega
      · refine .inr (.inr ?_)
        simp only [List.length_append, List.length_cons, List.length_replicate, Nat.add_sub_cancel] at c ⊢
        rw [show 2 * (l.length + 1 + e / 2 - 1) = 2 * l.length + 2 * (e / 2) by omega, Nat.pow_add,
          show m * 10 ^ e = m * 10 ^ (e % 2) * 10 ^ (2 * (e / 2)) by rw [Nat.mul_assoc, ← Nat.pow_add, show e % 2 + 2 * (e / 2) = e by omega]]
        exact Nat.mul_le_mul_right _ c

theorem Den_rootDigits (m s : Nat) (hm : m ≤ 10 ^ 14) (hs : s < 2 ^ 62) :
    Den defs reg (.s "dec:sqrt_f") (.q #[.n m, .n s]) = some (.n (rootDigits m s)) := by
  have hD := hd.toDecDefs
  rw [Den_def defs reg hd.sqrt_f]
  have hw : m / 10 ^ s ≤ m := Nat.div_le_self _ _
  have fl := Den_floor hd.toFloorDefs (reg := reg) m s (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  rw [← Int.natCast_ediv] at fl
  have f0 : Den defs reg (.s "dec:sqrt_f0") (.n (m / 10 ^ s : Nat)) = some (.n (rootDigits0 (m / 10 ^ s))) := by
    rw [Den_def defs reg hd.sqrt_f0]
    have k15 : digits ((m / 10 ^ s : Nat) : Int) ≤ 15 := (digits_le _ (by omega)).mpr (by rw [Int.natAbs_natCast]; omega)
    generalize m / 10 ^ s = w at *
    refine when hD _ (run2 hD (both hD (eId hD.base _) (const hD (.n 0) _)) (Den_eq_v hD.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
    · rw [veq_iff] at c; injection c with c
      rw [rootDigits0, ite_eq_left (by omega)]; exact const hD _ _
    · have h0 : w ≠ 0 := fun e => by rw [e, show veq (.n ((0 : Nat) : Int)) (.n 0) = true from (veq_iff _ _).mpr rfl] at c; exact absurd c (by decide)
      rw [rootDigits0, ite_eq_right h0]
      have hdg := Den_digits hD (reg := reg) (w : Int) (by simp only [MIN]; omega)
      generalize digits (w : Int) = k at *
      have p1 := Den_plus hD.toDedupDefs (reg := reg) k 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      have d1 := Den_over hD (reg := reg) ((k : Int) + 1) 2 (by omega)
      rw [show ((k : Int) + 1).tdiv 2 = (((k + 1) / 2 : Nat) : Int) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl] at d1
      have m1 := Den_minus hD.toDedupDefs (reg := reg) 14 ((k + 1) / 2 : Nat) (by simp only [MIN]; omega) (by simp only [MAX]; omega)
      rw [show (14 : Int) - ((k + 1) / 2 : Nat) = ((14 - (k + 1) / 2 : Nat) : Int) by omega] at m1
      exact run2 hD (both hD (const hD _ _) (run2 hD (both hD (run2 hD (both hD hdg (const hD _ _)) p1) (const hD _ _)) (d1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)))) m1
  have b14 : rootDigits0 (m / 10 ^ s) ≤ 14 := by unfold rootDigits0; split <;> omega
  have hin := both hD (run2 hD (run2 hD (both hD (one (reg := reg) (.n (m : Int)) [.n (s : Int)]) (two _ _ [])) fl) f0) (two (.n (m : Int)) (.n (s : Int)) [])
  refine run2 hD hin ?_
  unfold rootDigits
  generalize rootDigits0 (m / 10 ^ s) = f at *
  have t2 := Den_times hD (reg := reg) 2 f (by simp only [MIN]; omega) (by simp only [MAX]; omega)
  refine when hD (decide (2 * (f : Int) < s)) (run2 hD (both hD (run2 hD (both hD (const hD _ _) (one _ [_])) t2) (two _ _ [])) (Den_lt_n hD.toDedupDefs _ _)) (fun c => ?_) fun c => ?_
  · have c := of_decide_eq_true c
    rw [ite_eq_left (by omega)]
    have p1 := Den_plus hD.toDedupDefs (reg := reg) s 1 (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have d1 := Den_over hD (reg := reg) ((s : Int) + 1) 2 (by omega)
    rw [show ((s : Int) + 1).tdiv 2 = (((s + 1) / 2 : Nat) : Int) by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl] at d1
    exact run2 hD (both hD (run2 hD (both hD (two _ _ []) (const hD _ _)) p1) (const hD _ _)) (d1 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  · have c := of_decide_eq_false c
    rw [ite_eq_right (by omega)]; exact one _ [_]

/-- **The root of a decimal.** dec:sqrt answers, for a value m / 10^s above 0, v units of 10^-f with f = rootDigits m s, where
v is the whole number nearest to the root of N = m * 10^(2f - s): 2 v - 1 <= 2 root N < 2 v + 1. -/
theorem Den_sqrt (d : Int × Nat) (x : List V) (hf : Fits d) (h0 : 0 < (kept d).1) :
    let m := (kept d).1.natAbs
    let f := rootDigits m (kept d).2
    let N := m * 10 ^ (2 * f - (kept d).2)
    ∃ v : Nat, Den defs reg (.s "dec:sqrt") (.q (obj d :: x).toArray) = some (obj (trim v f)) ∧
      4 * N < (2 * v + 1) * (2 * v + 1) ∧ (0 < v → (2 * v - 1) * (2 * v - 1) ≤ 4 * N) := by
  intro m f N
  have hD := hd.toDecDefs
  obtain ⟨hk, hs'⟩ := kept_le hf
  have hs : (kept d).2 < 2 ^ 62 := Nat.lt_of_le_of_lt hs' hf.2.2
  have hm : (kept d).1 = (m : Int) := by omega
  have half := rootDigits_half m (kept d).2
  have under : N < 10 ^ 29 := under_root m (kept d).2 hk
  have hof := Den_of14 hD (reg := reg) d hf
  have hN : N = m * 10 ^ (2 * f - (kept d).2) := rfl
  have hk' : m ≤ 10 ^ 14 := hk
  have over : 2 * f - (kept d).2 ≤ 28 := rootDigits_over m (kept d).2
  have hfdef : f = rootDigits m (kept d).2 := rfl
  have hm0 : 0 < m := by omega
  clear_value N f
  rw [show obj (kept d) = obj ((m : Int), (kept d).2) by rw [← hm]] at hof
  clear_value m
  generalize (kept d).2 = s at *
  have f62 : f < 2 ^ 62 := hfdef ▸ rootDigits_lt m s hs
  obtain ⟨qs, p1, p2, p3, p4⟩ := Den_pairs hd (reg := reg) m (2 * f - s) (by omega) (by omega)
  have len : qs.length ≤ 15 := by
    rcases p4 with c | c | c
    · omega
    · omega
    · rw [← hN] at c
      have := Nat.lt_of_le_of_lt c under
      have := (Nat.pow_lt_pow_iff_right (show 1 < 10 by omega)).mp this
      omega
  have start : Den defs reg (.s "dec:sqrt_start") (obj ((m : Int), s)) = some (stateV 0 0 qs (.n f)) := by
    rw [Den_def defs reg hd.sqrt_start]
    have r := Den_rootDigits hd (reg := reg) m s hk' hs
    rw [← hfdef] at r
    have i1 := both hD (two (reg := reg) (.s "decimal") (.n (m : Int)) [.n (s : Int)]) (third (.s "decimal") (.n (m : Int)) (.n (s : Int)) [])
    have i2 := three hD (two (reg := reg) (.s "decimal") (.n (m : Int)) [.n (s : Int)]) (third (.s "decimal") (.n (m : Int)) (.n (s : Int)) []) (run2 hD i1 r)
    refine run2 hD i2 ?_
    have t2 := Den_times hD (reg := reg) 2 f (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    have m1 := Den_minus hD.toDedupDefs (reg := reg) (2 * (f : Int)) s (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [show 2 * (f : Int) - s = ((2 * f - s : Nat) : Int) by omega] at m1
    exact four hD (const hD _ _) (const hD _ _) (run2 hD (both hD (one _ [_, _]) (run2 hD (both hD (run2 hD (both hD (const hD _ _) (third _ _ _ [])) t2) (two _ _ [_])) m1)) p1) (third _ _ _ [])
  obtain ⟨p, r, l1, l2, l3, l4⟩ := Den_root_loop hd.toRootDefs (reg := reg) (.n f) qs 0 0 0 p2 rfl (Nat.le_refl _)
    (by rw [Nat.zero_add, Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) (by omega))
  rw [p3, ← hN] at l2
  obtain ⟨n1, n2⟩ := root_near l2 l3
  refine ⟨p + if p < r then 1 else 0, ?_, n1, n2⟩
  have fin : Den defs reg (.s "dec:sqrt_fin") (stateV p r [] (.n f)) = some (obj (trim ((p + if p < r then 1 else 0 : Nat) : Int) f)) := by
    rw [Den_def defs reg hd.sqrt_fin]
    have h4 := nth (defs := defs) (reg := reg) [.n (p : Int), .n (r : Int), .q #[], .n (f : Int)] 3 (by simp)
    have up : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("gt"), S(A("CONS"), N(2), N(1))), K(N(1)), K(N(0)))) (stateV p r [] (.n f)) =
        some (.n ((if p < r then 1 else 0 : Nat) : Int)) := by
      refine when hD (decide ((p : Int) < r)) (run2 hD (both hD (two _ _ [_, _]) (one _ [_, _, _])) (Den_gt_i hD _ _)) (fun c => ?_) fun c => ?_
      · have c := of_decide_eq_true c
        rw [ite_eq_left (by omega)]; exact const hD _ _
      · have c := of_decide_eq_false c
        rw [ite_eq_right (by omega)]; exact const hD _ _
    have b1 : (if p < r then 1 else 0 : Nat) ≤ 1 := by split <;> omega
    generalize (if p < r then 1 else 0 : Nat) = u at *
    have hp := Den_plus hD.toDedupDefs (reg := reg) p u (by simp only [MIN]; omega) (by simp only [MAX]; omega)
    rw [← Int.natCast_add] at hp
    exact run2 hD (both hD (run2 hD (both hD (one _ [_, _, _]) up) hp) h4) (Den_mk hD _ f f62 (by simp only [MIN]; omega) (by simp only [MAX]; omega))
  rw [Den_def defs reg hd.sqrt]
  refine run3 hD (one _ x) hof ?_
  rw [Den_def defs reg hd.sqrt_of]
  have h2 := two (defs := defs) (reg := reg) (.s "decimal") (.n (m : Int)) [.n (s : Int)]
  refine when hD false ?_ (fun c => absurd c (by decide)) fun _ => when hD false ?_ (fun c => absurd c (by decide)) fun _ => run3 hD start l1 fin
  · have := lt0 hD (reg := reg) (m : Int) h2
    rwa [decide_eq_false (by omega)] at this
  · have := run2 hD (both hD h2 (const hD (.n 0) _)) (Den_eq_v hD.toDedupDefs _ _)
    rwa [show veq (.n (m : Int)) (.n 0) = false by
      cases h : veq (.n (m : Int)) (.n 0) with
      | false => rfl
      | true => rw [veq_iff] at h; injection h with h; omega] at this

end
end Core.Decimals
