import LambdaHost.Core.Bridge
import LambdaHost.Core.DedupSort
/-
THE DEFINITIONS THETA:DEDUP CALLS, UNDER THE MU. lambda/base's theta:dedup folds a list of at most 1024 members through
INSERT (theta:dedup_fold) and sorts a longer one (theta:dedup_sorted, over rmap:msort and rmap:runs). Core.Tables
reads those definitions from lambda/base (DEFS_OF), with lambda/base's lt (not ∘ ge, Den_lt_n), and proves the loops
they are built of: theta:iota, theta:last, the chunked builder theta:push and theta:pushed, theta:drop, rmap:merge
(Den_merge), rmap:mpass (Den_mpass) and rmap:msort (Den_msort), each against its list function in DedupSort.
LambdaHost.Core.DedupRuns proves the rest and theta:dedup itself.

Every loop counts with the mu's numbers, which Mu.num holds to [MIN, MAX], MAX = 2^63 - 1: a + past MAX throws. So
each theorem here bounds the length it counts to (Small n: n < 2^63 - 1), and the bound is no artifact of the proof:
theta:iota of any n of at least 2^63 needs a number past MAX, and answers nothing (Den_iota_over, in DedupRuns).
-/

namespace Core
open Mu Algebra

/-- The definitions theta:dedup reads, besides the core's: lambda/base's as written, and the mu's own primitives
unshadowed. -/
structure DedupDefs (defs : Defs) : Prop extends BaseDefs defs where
  atom : defs["atom"]? = none
  implode : defs["implode"]? = none
  le : defs["le"]? = none
  ge : defs["ge"]? = none
  lt : defs["lt"]? = some L.lt
  minus : defs["-"]? = none
  trans : defs["trans"]? = none
  tlr : defs["tlr"]? = none
  div : defs["/"]? = none
  iota : defs["theta:iota"]? = some L.«theta:iota»
  last : defs["theta:last"]? = some L.«theta:last»
  push : defs["theta:push"]? = some L.«theta:push»
  push_close : defs["theta:push_close"]? = some L.«theta:push_close»
  pushed : defs["theta:pushed"]? = some L.«theta:pushed»
  drop : defs["theta:drop"]? = some L.«theta:drop»
  merge : defs["rmap:merge"]? = some L.«rmap:merge»
  mg_more : defs["rmap:mg_more"]? = some L.«rmap:mg_more»
  mg_step : defs["rmap:mg_step"]? = some L.«rmap:mg_step»
  mg_end : defs["rmap:mg_end"]? = some L.«rmap:mg_end»
  msort : defs["rmap:msort"]? = some L.«rmap:msort»
  mpass : defs["rmap:mpass"]? = some L.«rmap:mpass»
  mp_more : defs["rmap:mp_more"]? = some L.«rmap:mp_more»
  mp_step : defs["rmap:mp_step"]? = some L.«rmap:mp_step»
  mp_end : defs["rmap:mp_end"]? = some L.«rmap:mp_end»
  runs : defs["rmap:runs"]? = some L.«rmap:runs»
  rv_flags : defs["rmap:rv_flags"]? = some L.«rmap:rv_flags»
  rv_starts : defs["rmap:rv_starts"]? = some L.«rmap:rv_starts»
  rv_cut : defs["rmap:rv_cut"]? = some L.«rmap:rv_cut»
  rv_run : defs["rmap:rv_run"]? = some L.«rmap:rv_run»
  vtext : defs["rmap:vtext"]? = some L.«rmap:vtext»
  isnum : defs["system:isnum"]? = some L.«system:isnum»
  dedup : defs["theta:dedup"]? = some L.«theta:dedup»
  dedup_fold : defs["theta:dedup_fold"]? = some L.«theta:dedup_fold»
  dedup_sorted : defs["theta:dedup_sorted"]? = some L.«theta:dedup_sorted»

section ev
variable {defs : Defs} {reg : Reg} (hb : Base defs)
include hb

theorem eC (fs : List V) (x : V) : Den defs reg (.q (.s "COMP" :: fs).toArray) x = compL (Den defs reg) fs x :=
  Den_comp defs reg hb.comp fs x
theorem eK (c x : V) : Den defs reg (.q #[.s "CONST", c]) x = some c := Den_const reg hb c x
theorem eS (fs : List V) (x : V) : Den defs reg (.q (.s "CONS" :: fs).toArray) x =
    (fs.mapM fun f => Den defs reg f x).map fun l => V.q l.toArray := Den_cons reg hb fs x
theorem eIf (p f g x : V) : Den defs reg (.q #[.s "COND", p, f, g]) x =
    (Den defs reg p x).bind fun b => if isT b then Den defs reg f x else Den defs reg g x := Den_cond' hb p f g x
theorem eA (f : V) (xs : Array V) : Den defs reg (.q #[.s "ALPHA", f]) (.q xs) =
    (xs.toList.mapM (Den defs reg f)).map fun l => V.q l.toArray := Den_alpha defs reg hb.alpha f xs
theorem eId (x : V) : Den defs reg (.s "id") x = some x := Den_id reg hb x
end ev

theorem eW {defs : Defs} {reg : Reg} (hw : defs["WHILE"]? = none) (p g x : V) :
    Den defs reg (.q #[.s "WHILE", p, g]) x = (Den defs reg p x).bind fun b =>
      if isT b then (Den defs reg g x).bind (Den defs reg (.q #[.s "WHILE", p, g])) else some x :=
  Den_while defs reg hw p g x

theorem eN {defs : Defs} {reg : Reg} (i : Int) (x : V) :
    Den defs reg (.n i) x = (select (m := Except String) i x).toOption := Den_sel defs reg i x

theorem eP {defs : Defs} {reg : Reg} {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") (x : V) :
    Den defs reg (.s name) x = (primOr reg name x).toOption := Den_prim defs reg h ha x

/-- The numbers a, a+1, ..., a+k-1. -/
def nums (a k : Nat) : List V := (List.range k).map fun i => V.n ((a + i : Nat) : Int)

theorem int_cmp_le (a b : Int) : (compare a b != .gt) = decide (a ≤ b) := by
  have h1 := @Int.compare_ne_gt a b
  cases h : compare a b <;> simp_all

theorem int_cmp_ge (a b : Int) : (compare a b != .lt) = decide (b ≤ a) := by
  have h1 := @Int.compare_eq_lt a b
  cases h : compare a b <;> simp_all <;> omega

theorem lt_body : L.lt = .q #[.s "COMP", .s "not", .s "ge"] := rfl

section prims
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem Den_le_n (a b : Int) : Den defs reg (.s "le") (.q #[.n a, .n b]) = some (Mu.tv (decide (a ≤ b))) := by
  rw [eP hd.le (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, int_cmp_le]

theorem Den_ge_n (a b : Int) : Den defs reg (.s "ge") (.q #[.n a, .n b]) = some (Mu.tv (decide (b ≤ a))) := by
  rw [eP hd.ge (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.cmpAtoms, int_cmp_ge]

theorem Den_plus (a b : Int) (h₁ : MIN ≤ a + b) (h₂ : a + b ≤ MAX) :
    Den defs reg (.s "+") (.q #[.n a, .n b]) = some (.n (a + b)) := by
  rw [eP hd.plus (by decide)]
  have : ¬ (a + b < MIN ∨ a + b > MAX) := by omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, this]

theorem Den_minus (a b : Int) (h₁ : MIN ≤ a - b) (h₂ : a - b ≤ MAX) :
    Den defs reg (.s "-") (.q #[.n a, .n b]) = some (.n (a - b)) := by
  rw [eP hd.minus (by decide)]
  have : ¬ (a - b < MIN ∨ a - b > MAX) := by omega
  simp [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, this]

theorem Den_apndr' (a : List V) (t : V) :
    Den defs reg (.s "apndr") (.q #[.q a.toArray, t]) = some (.q (a ++ [t]).toArray) := by
  rw [eP hd.apndr (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq]

theorem Den_null_v (l : List V) : Den defs reg (.s "null") (.q l.toArray) = some (Mu.tv l.isEmpty) := by
  rw [eP hd.null (by decide)]
  cases l <;> simp [primOr, Mu.prim]

theorem Den_not_v (b : Bool) : Den defs reg (.s "not") (Mu.tv b) = some (Mu.tv !b) := by
  rw [eP hd.not (by decide)]
  cases b <;> rfl

/-- lambda/base's lt, not ∘ ge, on numbers. -/
theorem Den_lt_n (a b : Int) : Den defs reg (.s "lt") (.q #[.n a, .n b]) = some (Mu.tv (decide (a < b))) := by
  rw [Den_def defs reg hd.lt, lt_body]
  have : (!decide (b ≤ a)) = decide (a < b) := by
    by_cases h : a < b
    · simp [h, Int.not_le.mpr h]
    · simp [h, Int.not_lt.mp h]
  simp [eC hd.base, compL, Den_ge_n hd, Den_not_v hd, this]

theorem Den_tl_v (x : V) (l : List V) : Den defs reg (.s "tl") (.q (x :: l).toArray) = some (.q l.toArray) := by
  rw [eP hd.base.tl (by decide)]
  simp [primOr, Mu.prim, Mu.seq, List.extract_toArray, List.take_of_length_le]

theorem Den_length_v (l : List V) : Den defs reg (.s "length") (.q l.toArray) = some (.n l.length) := by
  rw [eP hd.length (by decide)]
  simp [primOr, Mu.prim, Mu.seq]

theorem Den_and_v (a b : Bool) : Den defs reg (.s "and") (.q #[Mu.tv a, Mu.tv b]) = some (Mu.tv (a && b)) := by
  rw [eP hd.and (by decide)]
  cases a <;> cases b <;> rfl

theorem Den_eq_v (a b : V) : Den defs reg (.s "eq") (.q #[a, b]) = some (Mu.tv (veq a b)) := by
  rw [eP hd.eq (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq]

theorem Den_distr_v (l : List V) (z : V) :
    Den defs reg (.s "distr") (.q #[.q l.toArray, z]) = some (.q (l.map fun y => V.q #[y, z]).toArray) := by
  rw [eP hd.base.distr (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq]

theorem Den_apply_v (g x : V) : Den defs reg (.s "apply") (.q #[g, x]) = Den defs reg g x :=
  Den_apply defs reg hd.base.apply g x

theorem Den_apndl_v (x : V) (l : List V) :
    Den defs reg (.s "apndl") (.q #[x, .q l.toArray]) = some (.q (x :: l).toArray) := by
  rw [eP hd.apndl (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq]

theorem Den_cat_v (a b : List V) : Den defs reg (.s "cat") (.q #[.q a.toArray, .q b.toArray]) = some (.q (a ++ b).toArray) :=
  Den_cat hd.toBaseDefs a b

end prims

theorem eN1 {defs : Defs} {reg : Reg} (a : V) (l : List V) : Den defs reg (.n 1) (.q (a :: l).toArray) = some a := by
  rw [eN]; have := select_list (a :: l) 0 (by simp); simpa using this
theorem eN2 {defs : Defs} {reg : Reg} (a b : V) (l : List V) :
    Den defs reg (.n 2) (.q (a :: b :: l).toArray) = some b := by
  rw [eN]; have := select_list (a :: b :: l) 1 (by simp); simpa using this
theorem eN3 {defs : Defs} {reg : Reg} (a b c : V) (l : List V) :
    Den defs reg (.n 3) (.q (a :: b :: c :: l).toArray) = some c := by
  rw [eN]; have := select_list (a :: b :: c :: l) 2 (by simp); simpa using this
theorem eN4 {defs : Defs} {reg : Reg} (a b c d : V) (l : List V) :
    Den defs reg (.n 4) (.q (a :: b :: c :: d :: l).toArray) = some d := by
  rw [eN]; have := select_list (a :: b :: c :: d :: l) 3 (by simp); simpa using this
theorem eN5 {defs : Defs} {reg : Reg} (a b c d e : V) (l : List V) :
    Den defs reg (.n 5) (.q (a :: b :: c :: d :: e :: l).toArray) = some e := by
  rw [eN]; have := select_list (a :: b :: c :: d :: e :: l) 4 (by simp); simpa using this

theorem eNi {defs : Defs} {reg : Reg} (l : List V) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    Den defs reg (.n (i : Int)) (.q l.toArray) = some (l[i - 1]'(by omega)) := by
  have := select_list l (i - 1) (by omega)
  rw [eN, show (i : Int) = ((i - 1 : Nat) : Int) + 1 by omega]
  exact this

theorem sel_v (l : List V) (i : Nat) (hi : i < l.length) :
    (select (m := Except String) ((i + 1 : Nat) : Int) (.q l.toArray)).toOption = some l[i] := by
  have := select_list l i hi
  simpa using this

theorem W_step {defs : Defs} {reg : Reg} (hw : defs["WHILE"]? = none) {p g x y b : V}
    (hp : Den defs reg p x = some b) (hb : isT b = true) (hg : Den defs reg g x = some y) :
    Den defs reg (.q #[.s "WHILE", p, g]) x = Den defs reg (.q #[.s "WHILE", p, g]) y := by
  rw [eW hw, hp]; simp [hb, hg]

theorem W_stop {defs : Defs} {reg : Reg} (hw : defs["WHILE"]? = none) {p g x b : V}
    (hp : Den defs reg p x = some b) (hb : isT b = false) :
    Den defs reg (.q #[.s "WHILE", p, g]) x = some x := by
  rw [eW hw, hp]; simp [hb]

theorem nums_cons (a m : Nat) : nums a (m + 1) = V.n (a : Int) :: nums (a + 1) m := by
  rw [nums, List.range_succ_eq_map, List.map_cons, List.map_map, nums]
  simp only [Function.comp_def, List.cons.injEq]
  refine ⟨by simp, ?_⟩
  congr 1; funext i; congr 1; omega

/-! ## theta:iota -/

def iotaC : V := lam% S(A("COMP"), A("le"), S(A("CONS"), A("id"), K(N(0))))
def iotaE : V := lam% S(A("COND"), S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("length"), N(2)), N(1))), N(2),
             S(A("COMP"), A("apndr"), S(A("CONS"), N(2), N(1))))
def iotaD : V := lam% S(A("CONS"), N(1),
             S(A("COMP"), A("cat"),
                S(A("CONS"), N(2), S(A("COMP"), S(A("ALPHA"), A("+")), A("distl"), S(A("CONS"), S(A("COMP"), A("length"), N(2)), N(2))))))
def iotaH : V := lam% S(A("CONS"), A("id"), S(A("COMP"), A("theta:iota"), A("/"), S(A("CONS"), A("id"), K(N(2)))))

theorem iota_body : L.«theta:iota» =
    .q #[.s "COND", iotaC, lam% K(PHI()), .q #[.s "COMP", iotaE, iotaD, iotaH]] := rfl

theorem nums_length (a k : Nat) : (nums a k).length = k := by simp [nums]

theorem nums_append (a m n : Nat) : nums a m ++ nums (a + m) n = nums a (m + n) := by
  simp only [nums, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

section iota
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem Den_distl_v (z : V) (l : List V) :
    Den defs reg (.s "distl") (.q #[z, .q l.toArray]) = some (.q (l.map fun y => V.q #[z, y]).toArray) := by
  rw [eP hd.distl (by decide)]
  simp [primOr, Mu.prim, Mu.pair, Mu.seq]

/-- Half of n, where the mu holds it. -/
theorem Den_half (n : Nat) (h : ((n / 2 : Nat) : Int) ≤ MAX) :
    Den defs reg (.s "/") (.q #[.n n, .n 2]) = some (.n ((n / 2 : Nat) : Int)) := by
  rw [eP hd.div (by decide)]
  have e : Int.tdiv (n : Int) 2 = (n : Int) / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have : ¬ ((n : Int) / 2 < MIN ∨ MAX < (n : Int) / 2) := by simp only [MIN]; omega
  simp only [primOr, Mu.prim, Mu.pair, Mu.seq, Mu.int, Mu.num, e]
  simp
  rw [if_neg this]
  rfl

/-- The numbers up to h with those again, h added to each: the numbers up to 2h. -/
theorem iota_twice (h : Nat) (hh : h + h < 2 ^ 63) (n : V) :
    Den defs reg iotaD (.q #[n, .q (nums 1 h).toArray]) = some (.q #[n, .q (nums 1 (h + h)).toArray]) := by
  have hplus : ((nums 1 h).map fun y => V.q #[.n (h : Int), y]).mapM (Den defs reg (.s "+")) = some (nums (1 + h) h) := by
    rw [nums, List.map_map, mapM_map, nums, mapM_some _ (fun i : Nat => V.n ((1 + h + i : Nat) : Int))]
    intro i hi
    simp at hi
    simp only [Function.comp_apply]
    rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
    congr 2; omega
  have hcat := Den_cat_v hd (reg := reg) (nums 1 h) (nums (1 + h) h)
  rw [nums_append] at hcat
  simp [iotaD, eC hd.base, eS hd.base, eA hd.base, compL, eN, select, Den_length_v hd, nums_length, Den_distl_v hd,
    hplus, hcat]

/-- theta:iota: n to <1, ..., n>, for every n the mu can hold. -/
theorem Den_iota' (k : Nat) (hk : k < 2 ^ 63) :
    Den defs reg (.s "theta:iota") (.n k) = some (.q (nums 1 k).toArray) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [Den_def defs reg hd.iota, iota_body, eIf hd.base]
    have hc : Den defs reg iotaC (.n k) = some (Mu.tv (decide ((k : Int) ≤ 0))) := by
      simp [iotaC, eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL, Den_le_n hd]
    rw [hc]
    by_cases h0 : k = 0
    · subst h0
      simp [isT_tv, eK hd.base, nums]
    · have hle : ¬ (k : Int) ≤ 0 := by omega
      simp only [hle, decide_false, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
      have hdiv := Den_half hd (reg := reg) k (by simp only [MAX]; omega)
      have hH : Den defs reg iotaH (.n k) = some (.q #[.n k, .q (nums 1 (k / 2)).toArray]) := by
        have hi := ih (k / 2) (by omega) (by omega)
        simp only [iotaH, eS hd.base, eId hd.base, eC hd.base, eK hd.base, compL, List.mapM_cons, List.mapM_nil,
          Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_some, hdiv, hi]
      have hD := iota_twice hd (reg := reg) (k / 2) (by omega) (.n k)
      have hE : Den defs reg iotaE (.q #[.n k, .q (nums 1 (k / 2 + k / 2)).toArray]) = some (.q (nums 1 k).toArray) := by
        have hq : Den defs reg (lam% S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("length"), N(2)), N(1))))
            (.q #[.n k, .q (nums 1 (k / 2 + k / 2)).toArray]) = some (Mu.tv (decide (k / 2 + k / 2 = k))) := by
          have hv : veq (.n (((k / 2 + k / 2 : Nat)) : Int)) (.n k) = decide (k / 2 + k / 2 = k) := by
            simp only [veq]
            by_cases h : k / 2 + k / 2 = k
            · simp [h]
            · simp only [h, decide_false]; simp; omega
          simp [eC hd.base, eS hd.base, compL, eN, select, Den_length_v hd, nums_length, Den_eq_v hd]
          simpa using congrArg Mu.tv hv
        rw [iotaE, eIf hd.base, hq, Option.bind_some, isT_tv]
        by_cases h : k / 2 + k / 2 = k
        · simp [h, eN, select]
        · have hk' : k / 2 + k / 2 + 1 = k := by omega
          have happ := Den_apndr' hd (reg := reg) (nums 1 (k / 2 + k / 2)) (.n k)
          have hlast : nums 1 (k / 2 + k / 2) ++ [V.n k] = nums 1 k := by
            have := nums_append 1 (k / 2 + k / 2) 1
            rw [hk'] at this
            rw [← this]
            simp [nums]; omega
          rw [hlast] at happ
          simp [h, eC hd.base, eS hd.base, compL, eN, select, happ]
      simp [eC hd.base, compL, hH, hD, hE]

/-- theta:iota: n to <1, ..., n>, for n short of the mu's largest number. -/
theorem Den_iota (k : Nat) (hk : k < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:iota") (.n k) = some (.q (nums 1 k).toArray) := Den_iota' hd k (by omega)

end iota

/-! ## theta:last -/

def lastP : V := lam% S(A("COMP"), A("not"), A("null"), N(2))
def lastG : V := lam% S(A("CONS"), S(A("COMP"), N(1), N(2)), S(A("COMP"), A("tl"), N(2)))

theorem last_body : L.«theta:last» =
    .q #[.s "COMP", .n 1, .q #[.s "WHILE", lastP, lastG], lam% S(A("CONS"), K(A("?")), A("id"))] := rfl

section last
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem last_loop : ∀ (l : List V) (cur : V),
    Den defs reg (.q #[.s "WHILE", lastP, lastG]) (.q #[cur, .q l.toArray]) =
      some (.q #[l.getLast?.getD cur, .q #[]])
  | [], cur => by
    rw [W_stop hd.while_ (b := Mu.tv false)]
    · rfl
    · simp [lastP, eC hd.base, compL, eN, select, Den_null_v hd, Den_not_v hd]
    · rfl
  | x :: l, cur => by
    rw [W_step hd.while_ (b := Mu.tv true) (y := .q #[x, .q l.toArray])]
    · rw [last_loop l x]
      cases l with
      | nil => rfl
      | cons y r => simp [List.getLast?_eq_some_getLast (l := y :: r) (by simp)]
    · simp [lastP, eC hd.base, compL, eN, select, Den_null_v hd, Den_not_v hd]
    · rfl
    · have : ¬ ((l.length : Int) + 1 < 1) := by omega
      simp [lastG, eC hd.base, eS hd.base, compL, eN, select, Den_tl_v hd, this]

/-- theta:last: a sequence's last member. -/
theorem Den_last (x : V) (l : List V) :
    Den defs reg (.s "theta:last") (.q (x :: l).toArray) = some ((x :: l).getLast (by simp)) := by
  rw [Den_def defs reg hd.last, last_body]
  simp [eC hd.base, eS hd.base, eK hd.base, eId hd.base, compL]
  rw [last_loop hd]
  simp [eN, select, List.getLast?_eq_some_getLast]

end last

/-! ## theta:push and theta:pushed: a sequence built a member at a time -/

/-- A builder holding l: its chunks and its open chunk, which flattened are l. -/
def Built (st : V) (l : List V) : Prop :=
  ∃ (cs : List (List V)) (o : List V), st = .q #[.q (cs.map fun c => V.q c.toArray).toArray, .q o.toArray] ∧
    cs.flatten ++ o = l

theorem built_empty : Built (.q #[.q #[], .q #[]]) [] := ⟨[], [], rfl, rfl⟩

theorem push_body : L.«theta:push» =
    lam% S(A("COMP"), A("theta:push_close"), S(A("CONS"), S(A("COMP"), N(1), N(1)), S(A("COMP"), A("apndr"),
      S(A("CONS"), S(A("COMP"), N(2), N(1)), N(2))))) := rfl
theorem push_close_body : L.«theta:push_close» =
    lam% S(A("COND"), S(A("COMP"), A("lt"), S(A("CONS"), S(A("COMP"), A("length"), N(1)), S(A("COMP"), A("length"),
      N(2)))), S(A("CONS"), A("apndr"), K(PHI())), A("id")) := rfl
theorem pushed_body : L.«theta:pushed» = lam% S(A("COMP"), A("theta:flatten"), A("apndr")) := rfl

section push
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem Den_push {st : V} {l : List V} (h : Built st l) (x : V) :
    ∃ st', Den defs reg (.s "theta:push") (.q #[st, x]) = some st' ∧ Built st' (l ++ [x]) := by
  obtain ⟨cs, o, rfl, hl⟩ := h
  have e1 : Den defs reg (.s "theta:push") (.q #[.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q o.toArray], x]) =
      Den defs reg (.s "theta:push_close") (.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray]) := by
    rw [Den_def defs reg hd.push, push_body]
    simp [eC hd.base, eS hd.base, compL, eN, select, Den_apndr' hd]
  rw [e1, Den_def defs reg hd.push_close, push_close_body]
  by_cases hlt : (cs.length : Int) < o.length + 1
  · refine ⟨.q #[.q ((cs ++ [o ++ [x]]).map fun c => V.q c.toArray).toArray, .q #[]], ?_,
      cs ++ [o ++ [x]], [], by simp, by simp [← hl]⟩
    have : Den defs reg (.s "apndr") (.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray]) =
        some (.q ((cs.map fun c => V.q c.toArray) ++ [V.q (o ++ [x]).toArray]).toArray) := Den_apndr' hd _ _
    simp [eIf hd.base, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_length_v hd, Den_lt_n hd, hlt,
      this, isT_tv]
  · refine ⟨.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray], ?_,
      cs, o ++ [x], rfl, by simp [← hl]⟩
    simp [eIf hd.base, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_length_v hd, Den_lt_n hd, hlt,
      eId hd.base, isT_tv]

theorem Den_pushed {st : V} {l : List V} (h : Built st l) :
    Den defs reg (.s "theta:pushed") st = some (.q l.toArray) := by
  obtain ⟨cs, o, rfl, hl⟩ := h
  rw [Den_def defs reg hd.pushed, pushed_body]
  simp [eC hd.base, compL]
  rw [Den_apndr' hd]
  have := Den_flatten (reg := reg) (defs := defs) hd.toBaseDefs (cs ++ [o])
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil] at this
  simp [this, hl]

end push

theorem drop_eq_range (l : List V) (k : Nat) :
    l.drop k = (List.range (l.length - k)).map fun i => l[k + i]! := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    simp at h1
    rw [getElem!_pos l (k + i) (by omega)]

/-! ## theta:drop -/

def dropC : V := lam% S(A("COMP"), A("le"), S(A("CONS"), N(2), K(N(2))))
def dropP : V := lam% S(A("COMP"), A("and"), S(A("CONS"), S(A("COMP"), A("not"), A("null"), N(1)),
  S(A("COMP"), A("not"), S(A("COMP"), A("eq"), S(A("CONS"), N(2), K(N(0)))))))
def dropG : V := lam% S(A("CONS"), S(A("COMP"), A("tl"), N(1)), S(A("COMP"), A("-"), S(A("CONS"), N(2), K(N(1)))))
def dropF : V := lam% S(A("COMP"), S(A("ALPHA"), A("apply")), A("distr"), S(A("CONS"), S(A("COMP"), S(A("ALPHA"), A("+")),
  A("distr"), S(A("CONS"), S(A("COMP"), A("theta:iota"), S(A("COMP"), A("-"), S(A("CONS"), S(A("COMP"), A("length"),
  N(1)), N(2)))), N(2))), N(1)))

theorem drop_body : L.«theta:drop» =
    .q #[.s "COND", dropC, .q #[.s "COMP", .n 1, .q #[.s "WHILE", dropP, dropG], .s "id"], dropF] := rfl

section drop
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem drop_loop : ∀ (j : Nat) (l : List V), j < 2 ^ 62 →
    ∃ r, Den defs reg (.q #[.s "WHILE", dropP, dropG]) (.q #[.q l.toArray, .n j]) = some (.q #[.q (l.drop j).toArray, r])
  | 0, l, _ => by
    refine ⟨_, W_stop hd.while_ (b := Mu.tv false) ?_ rfl⟩
    simp [dropP, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_null_v hd, Den_not_v hd, Den_eq_v hd,
      veq, Den_and_v hd]
  | j + 1, [], _ => by
    refine ⟨_, W_stop hd.while_ (b := Mu.tv false) ?_ rfl⟩
    simp [dropP, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_null_v hd, Den_not_v hd, Den_eq_v hd,
      veq, Den_and_v hd]
  | j + 1, x :: l, hj => by
    obtain ⟨r, hr⟩ := drop_loop j l (by omega)
    refine ⟨r, ?_⟩
    have hm : Den defs reg (.s "-") (.q #[.n ((j + 1 : Nat) : Int), .n 1]) = some (.n (j : Int)) := by
      rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
      simp
    rw [W_step hd.while_ (b := Mu.tv true) (y := .q #[.q l.toArray, .n j]), hr]
    · simp
    · have : ((j : Int) + 1 == 0) = false := by simp; omega
      simp [dropP, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_null_v hd, Den_not_v hd,
        Den_eq_v hd, veq, Den_and_v hd, this]
    · rfl
    · simp at hm
      simp [dropG, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_tl_v hd, hm]

/-- theta:drop: a sequence without its first k members, for k no longer than it. -/
theorem Den_drop (l : List V) (k : Nat) (hk : k ≤ l.length) (hl : l.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:drop") (.q #[.q l.toArray, .n k]) = some (.q (l.drop k).toArray) := by
  rw [Den_def defs reg hd.drop, drop_body, eIf hd.base]
  have hc : Den defs reg dropC (.q #[.q l.toArray, .n k]) = some (Mu.tv (decide ((k : Int) ≤ 2))) := by
    simp [dropC, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, Den_le_n hd]
  rw [hc]
  by_cases h2 : (k : Int) ≤ 2
  · obtain ⟨r, hr⟩ := drop_loop hd (reg := reg) k l (by omega)
    simp [h2, isT_tv, eC hd.base, compL, eId hd.base, hr, eN, select]
  · simp only [h2, decide_false, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
    have hsub : Den defs reg (.s "-") (.q #[.n (l.length : Int), .n (k : Int)]) = some (.n ((l.length - k : Nat) : Int)) := by
      rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp; omega
    have hio := Den_iota hd (reg := reg) (l.length - k) (by omega)
    have hplus : ((nums 1 (l.length - k)).map fun y => V.q #[y, .n (k : Int)]).mapM (Den defs reg (.s "+")) =
        some (nums (k + 1) (l.length - k)) := by
      rw [nums, List.map_map, mapM_map, nums, mapM_some _ (fun i : Nat => V.n ((k + 1 + i : Nat) : Int))]
      intro i hi
      simp at hi
      simp only [Function.comp_apply]
      rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
      congr 2; omega
    have happ : ((nums (k + 1) (l.length - k)).map fun y => V.q #[y, .q l.toArray]).mapM (Den defs reg (.s "apply")) =
        some (l.drop k) := by
      rw [nums, List.map_map, mapM_map, drop_eq_range, mapM_some _ (fun i : Nat => l[k + i]!)]
      intro i hi
      simp at hi
      simp only [Function.comp_apply]
      rw [Den_apply_v hd, eN, show ((k + 1 + i : Nat) : Int) = ((k + i + 1 : Nat) : Int) by omega,
        sel_v l (k + i) (by omega), getElem!_pos l (k + i) (by omega)]
    simp [dropF, eC hd.base, eS hd.base, eA hd.base, compL, eN, select, Den_length_v hd, hsub, hio,
      Den_distr_v hd, hplus, happ]

end drop

/-! ## rmap:merge -/

def mgMore : V := lam% S(A("COMP"), A("and"), S(A("CONS"), S(A("COMP"), A("le"), S(A("CONS"), N(4), S(A("COMP"), A("length"),
  N(2)))), S(A("COMP"), A("le"), S(A("CONS"), N(5), S(A("COMP"), A("length"), N(3))))))
def mgStep : V := lam% S(A("COND"), S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(4), N(2))),
  S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(5), N(3))))),
  S(A("CONS"), S(A("COMP"), A("theta:push"), S(A("CONS"), N(1), S(A("COMP"), A("apply"), S(A("CONS"), N(4), N(2))))), N(2),
    N(3), S(A("COMP"), A("+"), S(A("CONS"), N(4), K(N(1)))), N(5)),
  S(A("CONS"), S(A("COMP"), A("theta:push"), S(A("CONS"), N(1), S(A("COMP"), A("apply"), S(A("CONS"), N(5), N(3))))), N(2),
    N(3), N(4), S(A("COMP"), A("+"), S(A("CONS"), N(5), K(N(1))))))
def mgEnd : V := lam% S(A("COMP"), A("cat"), S(A("CONS"),
  S(A("COMP"), A("cat"), S(A("CONS"), S(A("COMP"), A("theta:pushed"), N(1)), S(A("COMP"), A("theta:drop"), S(A("CONS"), N(2),
    S(A("COMP"), A("-"), S(A("CONS"), N(4), K(N(1)))))))),
  S(A("COMP"), A("theta:drop"), S(A("CONS"), N(3), S(A("COMP"), A("-"), S(A("CONS"), N(5), K(N(1))))))))

theorem merge_body : L.«rmap:merge» = lam% S(A("COMP"), A("rmap:mg_end"), S(A("WHILE"), A("rmap:mg_more"),
    A("rmap:mg_step")), S(A("CONS"), K(S(PHI(), PHI())), N(1), N(2), K(N(1)), K(N(1)))) := rfl
theorem mg_more_body : L.«rmap:mg_more» = mgMore := rfl
theorem mg_step_body : L.«rmap:mg_step» = mgStep := rfl
theorem mg_end_body : L.«rmap:mg_end» = mgEnd := rfl

/-- The mu's largest number, as a bound on a list's length. -/
abbrev Small (n : Nat) : Prop := n < 2 ^ 63 - 1

section merge
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (fst : V → V) (le : V → V → Bool)
include hd

/-- The merge's state: what is built, the two sequences, and the positions reached in each. -/
abbrev mgState (st : V) (A B : List V) (i j : Nat) : V := .q #[st, .q A.toArray, .q B.toArray, .n i, .n j]

theorem mg_end_eq (st : V) (P A B : List V) (i j : Nat) (hst : Built st P) (hi : 1 ≤ i) (hi' : i ≤ A.length + 1)
    (hj : 1 ≤ j) (hj' : j ≤ B.length + 1) (hA : Small A.length) (hB : Small B.length) :
    Den defs reg (.s "rmap:mg_end") (mgState st A B i j) =
      some (.q (P ++ A.drop (i - 1) ++ B.drop (j - 1)).toArray) := by
  have h1 : Den defs reg (.s "-") (.q #[.n (i : Int), .n 1]) = some (.n ((i - 1 : Nat) : Int)) := by
    rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp; omega
  have h2 : Den defs reg (.s "-") (.q #[.n (j : Int), .n 1]) = some (.n ((j - 1 : Nat) : Int)) := by
    rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp; omega
  rw [Den_def defs reg hd.mg_end, mg_end_body]
  simp [mgEnd, eC hd.base, eS hd.base, eK hd.base, compL, eN, select, h1, h2,
    Den_pushed hd hst, Den_drop hd A (i - 1) (by omega) hA, Den_drop hd B (j - 1) (by omega) hB, Den_cat_v hd]

theorem mg_loop {A B : List V} (hfst : ∀ x ∈ A, ∀ y ∈ B, (select (m := Except String) 1 x).toOption = some (fst x) ∧
      (select (m := Except String) 1 y).toOption = some (fst y) ∧
      Den defs reg (.s "le") (.q #[fst x, fst y]) = some (Mu.tv (le x y)))
    (hA : Small A.length) (hB : Small B.length) :
    ∀ (n : Nat) (st : V) (P : List V) (i j : Nat), (A.length + 1 - i) + (B.length + 1 - j) = n →
      1 ≤ i → i ≤ A.length + 1 → 1 ≤ j → j ≤ B.length + 1 → Built st P →
      (Den defs reg (.q #[.s "WHILE", .s "rmap:mg_more", .s "rmap:mg_step"]) (mgState st A B i j)).bind
          (Den defs reg (.s "rmap:mg_end")) =
        some (.q (P ++ DS.merge le (A.drop (i - 1)) (B.drop (j - 1))).toArray) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro st P i j hn hi hi' hj hj' hst
  have hmore : Den defs reg (.s "rmap:mg_more") (mgState st A B i j) =
      some (Mu.tv (decide ((i : Int) ≤ A.length) && decide ((j : Int) ≤ B.length))) := by
    rw [Den_def defs reg hd.mg_more, mg_more_body]
    simp [mgMore, eC hd.base, eS hd.base, compL, eN, select, Den_length_v hd, Den_le_n hd, Den_and_v hd]
  by_cases hc : i ≤ A.length ∧ j ≤ B.length
  · -- a step: the next of each compared, the smaller pushed
    obtain ⟨hia, hjb⟩ := hc
    have hx : A[i - 1]'(by omega) ∈ A := List.getElem_mem _
    have hy : B[j - 1]'(by omega) ∈ B := List.getElem_mem _
    obtain ⟨hsx, hsy, hle⟩ := hfst _ hx _ hy
    have hAi : A.drop (i - 1) = A[i - 1]'(by omega) :: A.drop i := by
      rw [List.drop_eq_getElem_cons (by omega), show i - 1 + 1 = i by omega]
    have hBj : B.drop (j - 1) = B[j - 1]'(by omega) :: B.drop j := by
      rw [List.drop_eq_getElem_cons (by omega), show j - 1 + 1 = j by omega]
    have hselA := eNi (defs := defs) (reg := reg) A i hi hia
    have hselB := eNi (defs := defs) (reg := reg) B j hj hjb
    rw [← eN (defs := defs) (reg := reg)] at hsx hsy
    have hcond : Den defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(4), N(2))),
        S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(5), N(3)))))) (mgState st A B i j) =
        some (Mu.tv (le (A[i - 1]'(by omega)) (B[j - 1]'(by omega)))) := by
      simp [eC hd.base, eS hd.base, compL, eN2, eN3, eN4, eN5, Den_apply_v hd, hselA, hselB, hsx, hsy, hle]
    have hmore' : Den defs reg (.s "rmap:mg_more") (mgState st A B i j) = some (Mu.tv true) := by
      rw [hmore]; congr; simp; omega
    by_cases hl : le (A[i - 1]'(by omega)) (B[j - 1]'(by omega))
    · obtain ⟨st', hst', hb⟩ := Den_push hd (reg := reg) hst (A[i - 1]'(by omega))
      have hplus : Den defs reg (.s "+") (.q #[.n (i : Int), .n 1]) = some (.n ((i + 1 : Nat) : Int)) := by
        rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
      have hs : Den defs reg (.s "rmap:mg_step") (mgState st A B i j) = some (mgState st' A B (i + 1) j) := by
        rw [Den_def defs reg hd.mg_step, mg_step_body, mgStep, eIf hd.base, hcond]
        simp [isT_tv, hl, eS hd.base, eC hd.base, eK hd.base, compL, eN1, eN2, eN3, eN4, eN5, Den_apply_v hd, hselA,
          hst', hplus]
      rw [W_step hd.while_ hmore' rfl hs, ih _ (by omega) st' _ (i + 1) j rfl (by omega) (by omega) hj hj' hb, hAi, hBj]
      simp [DS.merge, hl]
    · obtain ⟨st', hst', hb⟩ := Den_push hd (reg := reg) hst (B[j - 1]'(by omega))
      have hplus : Den defs reg (.s "+") (.q #[.n (j : Int), .n 1]) = some (.n ((j + 1 : Nat) : Int)) := by
        rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
      have hs : Den defs reg (.s "rmap:mg_step") (mgState st A B i j) = some (mgState st' A B i (j + 1)) := by
        rw [Den_def defs reg hd.mg_step, mg_step_body, mgStep, eIf hd.base, hcond]
        simp [isT_tv, hl, eS hd.base, eC hd.base, eK hd.base, compL, eN1, eN2, eN3, eN4, eN5, Den_apply_v hd, hselB,
          hst', hplus]
      rw [W_step hd.while_ hmore' rfl hs, ih _ (by omega) st' _ i (j + 1) rfl hi hi' (by omega) (by omega) hb, hAi, hBj]
      simp [DS.merge, hl]
  · -- the end: one of them is used up
    rw [W_stop hd.while_ (b := Mu.tv false) (by rw [hmore]; congr; simp; omega) rfl, Option.bind_some,
      mg_end_eq hd st P A B i j hst hi hi' hj hj' (by omega) (by omega)]
    by_cases h : i ≤ A.length
    · have h' : ¬ j ≤ B.length := fun h' => hc ⟨h, h'⟩
      rw [List.drop_eq_nil_of_le (as := B) (by omega), DS.merge_nil_right]; simp
    · rw [List.drop_eq_nil_of_le (as := A) (by omega)]; simp [DS.merge]

/-- rmap:merge: two sequences merged by their firsts, the left one's first where they are le. -/
theorem Den_merge (A B : List V)
    (hfst : ∀ x ∈ A, ∀ y ∈ B, (select (m := Except String) 1 x).toOption = some (fst x) ∧
      (select (m := Except String) 1 y).toOption = some (fst y) ∧
      Den defs reg (.s "le") (.q #[fst x, fst y]) = some (Mu.tv (le x y)))
    (hA : Small A.length) (hB : Small B.length) :
    Den defs reg (.s "rmap:merge") (.q #[.q A.toArray, .q B.toArray]) = some (.q (DS.merge le A B).toArray) := by
  rw [Den_def defs reg hd.merge, merge_body]
  simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some]
  have hinit : Den defs reg (lam% S(A("CONS"), K(S(PHI(), PHI())), N(1), N(2), K(N(1)), K(N(1))))
      (.q #[.q A.toArray, .q B.toArray]) = some (mgState (.q #[.q #[], .q #[]]) A B 1 1) := by
    simp [eS hd.base, eK hd.base, eN, select]
  rw [hinit, Option.bind_some]
  have := mg_loop hd fst le hfst hA hB _ (.q #[.q #[], .q #[]]) [] 1 1 rfl (by omega) (by omega) (by omega) (by omega)
    built_empty
  simpa using this

end merge

/-! ## rmap:mpass and rmap:msort -/

/-- Runs as the sequence of their sequences. -/
abbrev encR (runs : List (List V)) : V := .q (runs.map fun r => V.q r.toArray).toArray

/-- Every two members of U answer their firsts, and le answers on those firsts as le does. -/
def Cmp {defs : Defs} {reg : Reg} (fst : V → V) (le : V → V → Bool) (U : List V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, (select (m := Except String) 1 x).toOption = some (fst x) ∧
    (select (m := Except String) 1 y).toOption = some (fst y) ∧
    Den defs reg (.s "le") (.q #[fst x, fst y]) = some (Mu.tv (le x y))

def mpMore : V := lam% S(A("COMP"), A("lt"), S(A("CONS"), N(3), S(A("COMP"), A("length"), N(2))))
def mpStep : V := lam% S(A("CONS"),
       S(A("COMP"), A("theta:push"), S(A("CONS"), N(1), S(A("COMP"), A("rmap:merge"), S(A("CONS"), S(A("COMP"), A("apply"),
         S(A("CONS"), N(3), N(2))), S(A("COMP"), A("apply"), S(A("CONS"), S(A("COMP"), A("+"), S(A("CONS"), N(3), K(N(1)))),
         N(2))))))),
       N(2),
       S(A("COMP"), A("+"), S(A("CONS"), N(3), K(N(2)))))
def mpEnd : V := lam% S(A("COMP"), A("cat"), S(A("CONS"), S(A("COMP"), A("theta:pushed"), N(1)), S(A("COMP"), A("theta:drop"),
  S(A("CONS"), N(2), S(A("COMP"), A("-"), S(A("CONS"), N(3), K(N(1))))))))

theorem mpass_body : L.«rmap:mpass» = lam% S(A("COMP"), A("rmap:mp_end"), S(A("WHILE"), A("rmap:mp_more"),
    A("rmap:mp_step")), S(A("CONS"), K(S(PHI(), PHI())), A("id"), K(N(1)))) := rfl
theorem mp_more_body : L.«rmap:mp_more» = mpMore := rfl
theorem mp_step_body : L.«rmap:mp_step» = mpStep := rfl
theorem mp_end_body : L.«rmap:mp_end» = mpEnd := rfl
theorem msort_body : L.«rmap:msort» = lam% S(A("COND"), A("null"), A("id"),
    S(A("COMP"), N(1), S(A("WHILE"), S(A("COMP"), A("lt"), S(A("CONS"), K(N(1)), A("length"))), A("rmap:mpass")),
      S(A("ALPHA"), S(A("CONS"), A("id"))))) := rfl

theorem mpassL_drop_end {β : Type} (le : β → β → Bool) (runs : List (List β)) (k : Nat) (h : runs.length ≤ k + 1) :
    DS.mpassL le (runs.drop k) = runs.drop k := by
  match hr : runs.drop k with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ =>
    have := congrArg List.length hr
    simp at this; omega

theorem length_le_flatten {β : Type} : ∀ (segs : List (List β)), (∀ s ∈ segs, s ≠ []) →
    segs.length ≤ segs.flatten.length
  | [], _ => by simp
  | s :: segs, h => by
    have ih := length_le_flatten segs (fun t ht => h t (by simp [ht]))
    have hs : s ≠ [] := h s (by simp)
    have hpos : 0 < s.length := List.length_pos_iff.mpr hs
    rw [List.flatten_cons, List.length_append, List.length_cons]; omega

theorem pairUp_ne {β : Type} : ∀ (segs : List (List β)), (∀ s ∈ segs, s ≠ []) → ∀ s ∈ DS.pairUp segs, s ≠ []
  | a :: b :: r, h => by
    intro s hs
    simp only [DS.pairUp, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp [h a (by simp)]
    · exact pairUp_ne r (fun t ht => h t (by simp [ht])) s hs
  | [], h => h
  | [_], h => h

theorem flatten_singletons {β : Type} : ∀ l : List β, (l.map fun y => [y]).flatten = l
  | [] => rfl
  | x :: l => by simp [flatten_singletons l]

section mpass
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (fst : V → V) (le : V → V → Bool)
include hd

theorem mp_loop {U : List V} (hc : Cmp (defs := defs) (reg := reg) fst le U) {runs : List (List V)}
    (hsub : ∀ r ∈ runs, ∀ x ∈ r, x ∈ U) (hlen : ∀ r ∈ runs, Small r.length) (hR : Small runs.length) :
    ∀ (n : Nat) (st : V) (P : List V) (i : Nat), runs.length + 1 - i = n → 1 ≤ i → i ≤ runs.length + 1 →
      (i - 1) % 2 = 0 → Built st P →
      (Den defs reg (.q #[.s "WHILE", .s "rmap:mp_more", .s "rmap:mp_step"]) (.q #[st, encR runs, .n i])).bind
          (Den defs reg (.s "rmap:mp_end")) =
        some (.q (P ++ (DS.mpassL le (runs.drop (i - 1))).map fun r => V.q r.toArray).toArray) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro st P i hn hi hi' hev hst
  have hmore : Den defs reg (.s "rmap:mp_more") (.q #[st, encR runs, .n i]) =
      some (Mu.tv (decide ((i : Int) < runs.length))) := by
    rw [Den_def defs reg hd.mp_more, mp_more_body]
    have := Den_length_v (reg := reg) hd (runs.map fun r => V.q r.toArray)
    simp at this
    simp [mpMore, eC hd.base, eS hd.base, compL, eN2, eN3, this, Den_lt_n hd]
  by_cases hc' : i < runs.length
  · have hr1 : runs.drop (i - 1) = runs[i - 1]'(by omega) :: runs[i]'(by omega) :: runs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      simp only [show i - 1 + 1 = i by omega]
    have hA := hsub _ (List.getElem_mem (by omega : i - 1 < runs.length))
    have hB := hsub _ (List.getElem_mem (by omega : i < runs.length))
    have hm := Den_merge hd (reg := reg) fst le (runs[i - 1]'(by omega)) (runs[i]'(by omega))
      (fun x hx y hy => hc x (hA x hx) y (hB y hy)) (hlen _ (List.getElem_mem _)) (hlen _ (List.getElem_mem _))
    obtain ⟨st', hst', hb⟩ := Den_push hd (reg := reg) hst
      (.q (DS.merge le (runs[i - 1]'(by omega)) (runs[i]'(by omega))).toArray)
    have hsel1 : Den defs reg (.n (i : Int)) (encR runs) = some (.q (runs[i - 1]'(by omega)).toArray) := by
      have := eNi (defs := defs) (reg := reg) (runs.map fun r => V.q r.toArray) i hi (by simp; omega)
      simpa using this
    have hsel2 : Den defs reg (.n ((i + 1 : Nat) : Int)) (encR runs) = some (.q (runs[i]'(by omega)).toArray) := by
      have := eNi (defs := defs) (reg := reg) (runs.map fun r => V.q r.toArray) (i + 1) (by omega) (by simp; omega)
      simpa using this
    have hp1 : Den defs reg (.s "+") (.q #[.n (i : Int), .n 1]) = some (.n ((i + 1 : Nat) : Int)) := by
      rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
    have hp2 : Den defs reg (.s "+") (.q #[.n (i : Int), .n 2]) = some (.n ((i + 2 : Nat) : Int)) := by
      rw [Den_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp <;> omega
    have hs : Den defs reg (.s "rmap:mp_step") (.q #[st, encR runs, .n i]) =
        some (.q #[st', encR runs, .n ((i + 2 : Nat) : Int)]) := by
      rw [Den_def defs reg hd.mp_step, mp_step_body]
      push_cast at hp1 hp2 hsel2
      simp [mpStep, eC hd.base, eS hd.base, eK hd.base, compL, eN1, eN2, eN3, Den_apply_v hd, hsel1, hsel2, hp1, hp2,
        hm, hst'] <;> omega
    have hmore' : Den defs reg (.s "rmap:mp_more") (.q #[st, encR runs, .n i]) = some (Mu.tv true) := by
      have : (i : Int) < runs.length := by omega
      rw [hmore]; simp [this]
    rw [W_step hd.while_ hmore' rfl hs, ih _ (by omega) st' _ (i + 2) rfl (by omega) (by omega) (by omega) hb, hr1]
    simp [DS.mpassL, show i + 2 - 1 = i + 1 by omega]
  · have hmore' : Den defs reg (.s "rmap:mp_more") (.q #[st, encR runs, .n i]) = some (Mu.tv false) := by
      have : ¬ (i : Int) < runs.length := by omega
      rw [hmore]; simp [this]
    rw [W_stop hd.while_ hmore' rfl, Option.bind_some, Den_def defs reg hd.mp_end, mp_end_body,
      mpassL_drop_end le runs (i - 1) (by omega)]
    have h1 : Den defs reg (.s "-") (.q #[.n (i : Int), .n 1]) = some (.n ((i - 1 : Nat) : Int)) := by
      rw [Den_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp; omega
    have hdr := Den_drop hd (reg := reg) (runs.map fun r => V.q r.toArray) (i - 1) (by simp; omega) (by simp; omega)
    simp [mpEnd, eC hd.base, eS hd.base, eK hd.base, compL, eN1, eN2, eN3, h1, Den_pushed hd hst, hdr, Den_cat_v hd,
      List.map_drop]

/-- rmap:mpass: adjacent runs merged pairwise, a last one of its own kept. -/
theorem Den_mpass {U : List V} (hc : Cmp (defs := defs) (reg := reg) fst le U) (runs : List (List V))
    (hsub : ∀ r ∈ runs, ∀ x ∈ r, x ∈ U) (hlen : ∀ r ∈ runs, Small r.length) (hR : Small runs.length) :
    Den defs reg (.s "rmap:mpass") (encR runs) = some (encR (DS.mpassL le runs)) := by
  rw [Den_def defs reg hd.mpass, mpass_body]
  simp only [eC hd.base, compL, Option.bind_eq_bind, Option.bind_some]
  have hinit : Den defs reg (lam% S(A("CONS"), K(S(PHI(), PHI())), A("id"), K(N(1)))) (encR runs) =
      some (.q #[.q #[.q #[], .q #[]], encR runs, .n 1]) := by
    simp [eS hd.base, eK hd.base, eId hd.base]
  rw [hinit, Option.bind_some]
  have := mp_loop hd fst le hc hsub hlen hR _ (.q #[.q #[], .q #[]]) [] 1 rfl (by omega) (by omega) rfl built_empty
  simpa using this

theorem msort_loop {l : List V} (hc : Cmp (defs := defs) (reg := reg) fst le l) (hl : Small l.length)
    (htot : ∀ a b, le a b = false → le b a = true)
    (htr : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (n : Nat) (segs : List (List V)), segs.length = n → 1 ≤ n → segs.flatten = l → (∀ s ∈ segs, s ≠ []) →
      Den defs reg (.q #[.s "WHILE", lam% S(A("COMP"), A("lt"), S(A("CONS"), K(N(1)), A("length"))), .s "rmap:mpass"])
        (encR (segs.map (DS.isort le))) = some (encR [DS.isort le l]) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro segs hn h1 hf hne
  have hseg : ∀ s ∈ segs, s.length ≤ l.length := fun s hs => by
    rw [← hf]; exact (List.sublist_flatten_of_mem hs).length_le
  have hmem : ∀ s ∈ segs, ∀ x ∈ s, x ∈ l := fun s hs x hx => by rw [← hf]; exact List.mem_flatten.mpr ⟨s, hs, hx⟩
  have hlenl : segs.length ≤ l.length := by rw [← hf]; exact length_le_flatten segs hne
  have hp : Den defs reg (lam% S(A("COMP"), A("lt"), S(A("CONS"), K(N(1)), A("length"))))
      (encR (segs.map (DS.isort le))) = some (Mu.tv (decide ((1 : Int) < n))) := by
    have := Den_length_v (reg := reg) hd ((segs.map (DS.isort le)).map fun r => V.q r.toArray)
    simp only [List.length_map] at this
    simp [eC hd.base, eS hd.base, eK hd.base, compL, this, Den_lt_n hd, hn]
  by_cases hn1 : 1 < n
  · have hm := Den_mpass hd (reg := reg) fst le hc (segs.map (DS.isort le))
      (fun r hr x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        exact hmem s hs x ((DS.isort_perm s).subset hx))
      (fun r hr => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        have := hseg s hs; rw [(DS.isort_perm s).length_eq]; omega)
      (by simp; omega)
    rw [DS.mpass_isort htot htr] at hm
    rw [W_step hd.while_ hp (by simp [isT_tv]; omega) hm]
    exact ih _ (by rw [← hn, DS.pairUp_length]; omega) (DS.pairUp segs) rfl
      (by rw [DS.pairUp_length]; omega) (by rw [DS.pairUp_flatten, hf]) (pairUp_ne segs hne)
  · rw [W_stop hd.while_ hp (by simp [isT_tv]; omega)]
    have : n = 1 := by omega
    subst this
    match segs, hn with
    | [s], _ => simp at hf; subst hf; rfl

/-- rmap:msort: a sequence stably sorted by its members' firsts, as the insertion sort sorts it. -/
theorem Den_msort (l : List V) (hc : Cmp (defs := defs) (reg := reg) fst le l) (hl : Small l.length)
    (htot : ∀ a b, le a b = false → le b a = true)
    (htr : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    Den defs reg (.s "rmap:msort") (.q l.toArray) = some (.q (DS.isort le l).toArray) := by
  rw [Den_def defs reg hd.msort, msort_body, eIf hd.base, Den_null_v hd]
  cases l with
  | nil => simp [isT_tv, eId hd.base, DS.isort]
  | cons x r =>
    simp only [List.isEmpty_cons, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false, eC hd.base, compL,
      Option.bind_eq_bind]
    have ha : Den defs reg (lam% S(A("ALPHA"), S(A("CONS"), A("id")))) (.q (x :: r).toArray) =
        some (encR (((x :: r).map fun y => [y]).map (DS.isort le))) := by
      rw [eA hd.base]
      have hm : r.mapM (Den defs reg (lam% S(A("CONS"), A("id")))) = some (r.map fun y => V.q #[y]) :=
        mapM_some _ _ r (fun y _ => by simp [eS hd.base, eId hd.base])
      simp [eS hd.base, eId hd.base, hm, Function.comp_def, DS.isort, DS.ins]
    rw [ha, Option.bind_some, msort_loop hd fst le hc hl htot htr _ _ rfl (by simp) (by simp [flatten_singletons])
      (by simp), Option.bind_some]
    simp only [encR, List.map_cons, List.map_nil, eN1]

end mpass

end Core
