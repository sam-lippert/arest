import LambdaHost.Core.StepsOf
import LambdaHost.Core.DedupRuns
/-
WHAT LAMBDA/BASE'S SORT TAKES IN STEPS OF THE MU. Core.Dedup proves what rmap:msort and the definitions it calls answer;
here the same runs are followed with their counts (Core.StepsOf: DenK). Every step is one application, whatever the
size of its operands, so these are counts of the mu's work and not of what a host's arrays cost.

  theta:iota of k                     at most 23 + k + 106L, L the binary digits of k     (k_iota)
  theta:push                          at most 62                                         (k_push)
  theta:pushed of l                   at most 24 + |l|                                   (k_pushed)
  theta:drop of k from l              at most 172 + 110(|l| - k)                          (k_drop)
  rmap:merge of a and b               at most 513 + 195(|a| + |b|)                       (k_merge)
  rmap:mpass over r runs of n         at most 276 + 195n + 341r                          (k_mpass)
  rmap:msort of n members             at most 195·n·L + 690n + 636L + 26, L = log2 n + 1  (k_msort)

A merge moves one member for each round of its loop, a pass merges the runs two by two, so each member once, and halves
the runs' count, rounded up: from n runs of one member at most log2 n + 1 passes leave one (passes_le). So the sort is
n·log n, as its answer's proof has it stable.
-/
namespace Core
open Mu Algebra

/-! ## The primitives, one step each -/

section prims
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem k_le_n (a b : Int) : DenK defs reg (.s "le") (.q #[.n a, .n b]) = some (Mu.tv (decide (a ≤ b)), 1) := by
  rw [kP hd.le (by decide), Den_le_n hd]; rfl
theorem k_plus (a b : Int) (h₁ : MIN ≤ a + b) (h₂ : a + b ≤ MAX) :
    DenK defs reg (.s "+") (.q #[.n a, .n b]) = some (.n (a + b), 1) := by
  rw [kP hd.plus (by decide), Den_plus hd a b h₁ h₂]; rfl
theorem k_minus (a b : Int) (h₁ : MIN ≤ a - b) (h₂ : a - b ≤ MAX) :
    DenK defs reg (.s "-") (.q #[.n a, .n b]) = some (.n (a - b), 1) := by
  rw [kP hd.minus (by decide), Den_minus hd a b h₁ h₂]; rfl
theorem k_apndr (a : List V) (t : V) :
    DenK defs reg (.s "apndr") (.q #[.q a.toArray, t]) = some (.q (a ++ [t]).toArray, 1) := by
  rw [kP hd.apndr (by decide), Den_apndr' hd]; rfl
theorem k_null (l : List V) : DenK defs reg (.s "null") (.q l.toArray) = some (Mu.tv l.isEmpty, 1) := by
  rw [kP hd.null (by decide), Den_null_v hd]; rfl
theorem k_not (b : Bool) : DenK defs reg (.s "not") (Mu.tv b) = some (Mu.tv !b, 1) := by
  rw [kP hd.not (by decide), Den_not_v hd]; rfl
theorem k_tl (x : V) (l : List V) : DenK defs reg (.s "tl") (.q (x :: l).toArray) = some (.q l.toArray, 1) := by
  rw [kP hd.base.tl (by decide), Den_tl_v hd]; rfl
theorem k_length (l : List V) : DenK defs reg (.s "length") (.q l.toArray) = some (.n l.length, 1) := by
  rw [kP hd.length (by decide), Den_length_v hd]; rfl
theorem k_and (a b : Bool) : DenK defs reg (.s "and") (.q #[Mu.tv a, Mu.tv b]) = some (Mu.tv (a && b), 1) := by
  rw [kP hd.and (by decide), Den_and_v hd]; rfl
theorem k_eq (a b : V) : DenK defs reg (.s "eq") (.q #[a, b]) = some (Mu.tv (veq a b), 1) := by
  rw [kP hd.eq (by decide), Den_eq_v hd]; rfl
theorem k_distr (l : List V) (z : V) :
    DenK defs reg (.s "distr") (.q #[.q l.toArray, z]) = some (.q (l.map fun y => V.q #[y, z]).toArray, 1) := by
  rw [kP hd.base.distr (by decide), Den_distr_v hd]; rfl
theorem k_apndl (x : V) (l : List V) :
    DenK defs reg (.s "apndl") (.q #[x, .q l.toArray]) = some (.q (x :: l).toArray, 1) := by
  rw [kP hd.apndl (by decide), Den_apndl_v hd]; rfl
theorem k_cat (a b : List V) :
    DenK defs reg (.s "cat") (.q #[.q a.toArray, .q b.toArray]) = some (.q (a ++ b).toArray, 1) := by
  rw [kP hd.cat (by decide), Den_cat_v hd]; rfl
theorem k_apply (g x : V) :
    DenK defs reg (.s "apply") (.q #[g, x]) = (DenK defs reg g x).map fun p => (p.1, 1 + p.2) := kAp hd.base.apply g x

/-- The member at a place from 1, as apply reads it: 2. -/
theorem k_place (l : List V) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    DenK defs reg (.s "apply") (.q #[.n (i : Int), .q l.toArray]) = some (l[i - 1]'(by omega), 2) := by
  rw [k_apply hd, kSel (eNi l i h1 h2)]; rfl

/-- lambda/base's lt, not ∘ ge, on numbers: its definition, COMP and two primitives. -/
theorem k_lt_n (a b : Int) : DenK defs reg (.s "lt") (.q #[.n a, .n b]) = some (Mu.tv (decide (a < b)), 4) := by
  have hge : DenK defs reg (.s "ge") (.q #[.n a, .n b]) = some (Mu.tv (decide (b ≤ a)), 1) := by
    rw [kP hd.ge (by decide), Den_ge_n hd]; rfl
  have : (!decide (b ≤ a)) = decide (a < b) := by
    by_cases h : a < b
    · simp [h, Int.not_le.mpr h]
    · simp [h, Int.not_lt.mp h]
  rw [kD hd.lt, lt_body]
  simp [kC hd.base, Steps.compR, hge, k_not hd, this]

theorem k_flatten (ls : List (List V)) :
    DenK defs reg (.s "theta:flatten") (.q (ls.map fun l => V.q l.toArray).toArray) =
      some (.q ls.flatten.toArray, 20 + ls.length) := DenK_iff.mpr (steps_flatten hd.toBaseDefs ls)

end prims

/-! ## theta:iota -/

/-- The binary digits of a number, none for 0: the halvings that leave none of it. -/
def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem bits_half (n : Nat) (h : 0 < n) : bits n = bits (n / 2) + 1 := by
  unfold bits
  rw [ite_eq_right (by omega), Nat.log2_def n]
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2, ite_eq_right (by omega)]
  · rw [ite_eq_right h2, ite_eq_left (by omega)]

theorem bits_le (n : Nat) : bits n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; decide
    · rw [bits_half n (by omega)]
      have := ih (n / 2) (by omega)
      omega

section iota
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem k_distl (z : V) (l : List V) :
    DenK defs reg (.s "distl") (.q #[z, .q l.toArray]) = some (.q (l.map fun y => V.q #[z, y]).toArray, 1) := by
  rw [kP hd.distl (by decide), Den_distl_v hd]; rfl

theorem k_half (n : Nat) (h : ((n / 2 : Nat) : Int) ≤ MAX) :
    DenK defs reg (.s "/") (.q #[.n n, .n 2]) = some (.n ((n / 2 : Nat) : Int), 1) := by
  rw [kP hd.div (by decide), Den_half hd n h]; rfl

theorem k_iotaC (k : Nat) : DenK defs reg iotaC (.n k) = some (Mu.tv (decide ((k : Int) ≤ 0)), 16) := by
  simp only [iotaC, kC hd.base, kS hd.base, kK hd.base, kId hd.base, Steps.compR, seqK, k_le_n hd, Option.bind_some,
    Option.map_some, List.length_cons, List.length_nil]

theorem k_iotaD (h : Nat) (hh : h + h < 2 ^ 63) (n : V) :
    DenK defs reg iotaD (.q #[n, .q (nums 1 h).toArray]) = some (.q #[n, .q (nums 1 (h + h)).toArray], 35 + h) := by
  refine value_of (w := .q #[n, .q (nums 1 h ++ nums (1 + h) h).toArray]) ?_ (iota_twice hd h hh n)
  have hplus : seqK (DenK defs reg (.s "+")) ((nums 1 h).map fun y => V.q #[.n (h : Int), y]) =
      some (nums (1 + h) h, 1 * h) := by
    rw [nums, List.map_map, nums, seqK_map]
    have := seqK_const (fun i : Nat => DenK defs reg (.s "+") (.q #[.n (h : Int), .n ((1 + i : Nat) : Int)]))
      (fun i => V.n ((1 + h + i : Nat) : Int)) 1 (List.range h) (by
        intro i hi
        simp only [List.mem_range] at hi
        rw [k_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
        congr 3; omega)
    rw [List.length_range] at this
    exact this
  simp only [iotaD, kC hd.base, kS hd.base, kA hd.base, Steps.compR, seqK, kN1, kN2, k_length hd, nums_length,
    k_distl hd, hplus, k_cat hd, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
  refine congrArg some (Prod.ext rfl ?_)
  simp only
  omega

theorem k_iotaE (k : Nat) (hk : k < 2 ^ 63) :
    Within defs reg iotaE (.q #[.n k, .q (nums 1 (k / 2 + k / 2)).toArray]) (.q (nums 1 k).toArray) 27 := by
  have hq : DenK defs reg (lam% S(A("COMP"), A("eq"), S(A("CONS"), S(A("COMP"), A("length"), N(2)), N(1))))
      (.q #[.n k, .q (nums 1 (k / 2 + k / 2)).toArray]) = some (Mu.tv (decide (k / 2 + k / 2 = k)), 14) := by
    have hv : veq (.n (((k / 2 + k / 2 : Nat)) : Int)) (.n k) = decide (k / 2 + k / 2 = k) := by
      simp only [veq]
      by_cases h : k / 2 + k / 2 = k
      · simp [h]
      · simp only [h, decide_false]; simp; omega
    simp only [kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2, k_length hd, nums_length, k_eq hd, hv,
      Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
  by_cases h : k / 2 + k / 2 = k
  · refine ⟨1 + 14 + 1, ?_, by omega⟩
    rw [iotaE, kIf hd.base, hq, Option.bind_some, isT_tv]
    simp only [h, decide_true, ite_true, kN2, Option.map_some]
  · refine ⟨1 + 14 + 12, ?_, by omega⟩
    have hk' : k / 2 + k / 2 + 1 = k := by omega
    have hlast : nums 1 (k / 2 + k / 2) ++ [V.n k] = nums 1 k := by
      have := nums_append 1 (k / 2 + k / 2) 1
      rw [hk'] at this
      rw [← this]
      simp [nums]; omega
    rw [iotaE, kIf hd.base, hq, Option.bind_some, isT_tv]
    simp only [h, decide_false, Bool.false_eq_true, ite_false, kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2,
      k_apndr hd, hlast, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]

/-- theta:iota of k: at most 23 and k, and 106 for each halving of k. -/
theorem k_iota (k : Nat) (hk : k < 2 ^ 63) :
    Within defs reg (.s "theta:iota") (.n k) (.q (nums 1 k).toArray) (23 + k + 106 * bits k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h0 : k = 0
    · subst h0
      refine ⟨23, ?_, by omega⟩
      rw [kD hd.iota, iota_body, kIf hd.base, k_iotaC hd]
      simp only [Option.bind_some, isT_tv, kK hd.base]
      rfl
    · have hle : ¬ (k : Int) ≤ 0 := by omega
      obtain ⟨c, hc, hcle⟩ := ih (k / 2) (by omega) (by omega)
      obtain ⟨e, he, hele⟩ := k_iotaE hd (reg := reg) k hk
      have hH : DenK defs reg iotaH (.n k) = some (.q #[.n k, .q (nums 1 (k / 2)).toArray], 25 + c) := by
        simp only [iotaH, kS hd.base, kId hd.base, kC hd.base, kK hd.base, Steps.compR, seqK,
          k_half hd (reg := reg) k (by simp only [MAX]; omega), hc, Option.bind_some, Option.map_some, List.length_cons,
          List.length_nil]
        congr 2
        omega
      have hD := k_iotaD hd (reg := reg) (k / 2) (by omega) (.n k)
      refine ⟨1 + (1 + 16 + (1 + (0 + (25 + c) + (35 + k / 2) + e))), ?_, ?_⟩
      · rw [kD hd.iota, iota_body, kIf hd.base, k_iotaC hd]
        simp only [hle, decide_false, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false, kC hd.base, Steps.compR,
          hH, hD, he, Option.map_some]
      · rw [bits_half k (by omega)]
        omega

/-- theta:iota of k, by k alone. -/
theorem k_iota_lin (k : Nat) (hk : k < 2 ^ 63) :
    Within defs reg (.s "theta:iota") (.n k) (.q (nums 1 k).toArray) (23 + 107 * k) :=
  (k_iota hd k hk).mono (by have := bits_le k; omega)

end iota

/-! ## theta:push and theta:pushed -/

/-- A builder holding l in chunks of one member, of two, of three and so on, and an open one of at most as many members as
there are chunks. -/
def BuiltN (st : V) (l : List V) : Prop :=
  ∃ (cs : List (List V)) (o : List V), st = .q #[.q (cs.map fun c => V.q c.toArray).toArray, .q o.toArray] ∧
    cs.flatten ++ o = l ∧ cs.map List.length = List.range' 1 cs.length ∧ o.length ≤ cs.length

theorem builtN_empty : BuiltN (.q #[.q #[], .q #[]]) [] := ⟨[], [], rfl, rfl, rfl, Nat.le_refl _⟩

theorem chunk_ne {cs : List (List V)} (h : cs.map List.length = List.range' 1 cs.length) : ∀ c ∈ cs, c ≠ [] := by
  rintro c hc rfl
  have := List.mem_range'_1.mp (h ▸ List.mem_map_of_mem (f := List.length) hc)
  simp at this

theorem sum_range' : ∀ n : Nat, 2 * (List.range' 1 n).sum = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_1_concat, List.sum_append, List.sum_singleton, Nat.mul_add, sum_range' n,
      show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by rw [Nat.mul_comm (n + 1), Nat.add_mul, Nat.add_mul]; omega]
    omega

/-- WHAT A PUSH COPIES. A step of the mu counts one whatever the size of its operands, and a host's apndr copies the
sequence it adds to. theta:push adds to the open chunk, and when it closes it, to the chunks: where the builder holds n
members the two have at most √(8n) between them. -/
theorem built_copies {st : V} {l : List V} (h : BuiltN st l) :
    ∃ (cs : List (List V)) (o : List V), st = .q #[.q (cs.map fun c => V.q c.toArray).toArray, .q o.toArray] ∧
      (cs.length + o.length) * (cs.length + o.length) ≤ 8 * l.length := by
  obtain ⟨cs, o, rfl, hl, hn, ho⟩ := h
  refine ⟨cs, o, rfl, ?_⟩
  have e : 2 * cs.flatten.length = cs.length * (cs.length + 1) := by rw [List.length_flatten, hn, sum_range']
  have le : cs.length * cs.length ≤ 2 * l.length := by rw [← hl, List.length_append]; rw [Nat.mul_add] at e; omega
  have two : (cs.length + o.length) * (cs.length + o.length) ≤ (2 * cs.length) * (2 * cs.length) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [show (2 * cs.length) * (2 * cs.length) = 4 * (cs.length * cs.length) by
    rw [Nat.mul_mul_mul_comm]] at two
  omega

section push
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

/-- theta:push: at most 62. -/
theorem k_push {st : V} {l : List V} (h : BuiltN st l) (x : V) :
    ∃ st', Within defs reg (.s "theta:push") (.q #[st, x]) st' 62 ∧ BuiltN st' (l ++ [x]) := by
  obtain ⟨cs, o, rfl, hl, hn, ho⟩ := h
  have hi : DenK defs reg (lam% S(A("CONS"), S(A("COMP"), N(1), N(1)), S(A("COMP"), A("apndr"),
      S(A("CONS"), S(A("COMP"), N(2), N(1)), N(2)))))
      (.q #[.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q o.toArray], x]) =
      some (.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray], 25) := by
    simp [kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2, k_apndr hd]
  have ht : DenK defs reg (lam% S(A("COMP"), A("lt"), S(A("CONS"), S(A("COMP"), A("length"), N(1)),
      S(A("COMP"), A("length"), N(2))))) (.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray]) =
      some (Mu.tv (decide ((cs.length : Int) < o.length + 1)), 19) := by
    have h1 := k_length hd (reg := reg) (cs.map fun c => V.q c.toArray)
    have h2 := k_length hd (reg := reg) (o ++ [x])
    simp only [List.length_map] at h1
    simp only [List.length_append, List.length_singleton] at h2
    push_cast at h2
    simp only [kC hd.base, kS hd.base, Steps.compR, seqK, kN1, kN2, h1, h2, k_lt_n hd, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
  have e1 : ∀ v j, DenK defs reg (.s "theta:push_close")
        (.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray]) = some (v, j) → j ≤ 35 →
      Within defs reg (.s "theta:push") (.q #[.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q o.toArray], x])
        v 62 := by
    intro v j hv hj
    refine ⟨1 + (1 + (0 + 25 + j)), ?_, by omega⟩
    rw [kD hd.push, push_body, kC hd.base]
    simp only [Steps.compR, Option.bind_some, hi, hv, Option.map_some]
  by_cases hlt : (cs.length : Int) < o.length + 1
  · refine ⟨.q #[.q ((cs ++ [o ++ [x]]).map fun c => V.q c.toArray).toArray, .q #[]], ?_,
      cs ++ [o ++ [x]], [], by simp, by simp [← hl], ?_, Nat.zero_le _⟩
    · refine e1 _ 35 ?_ (Nat.le_refl _)
      have ha := k_apndr hd (reg := reg) (cs.map fun c => V.q c.toArray) (V.q (o ++ [x]).toArray)
      rw [kD hd.push_close, push_close_body, kIf hd.base, ht]
      simp only [Option.bind_some, isT_tv, hlt, decide_true, ite_true]
      simp only [kS hd.base, kK hd.base, seqK, ha, Option.bind_some, Option.map_some, List.map_append, List.map_cons,
        List.map_nil, List.length_cons, List.length_nil]
    · rw [List.map_append, hn, List.length_append, List.length_singleton, List.range'_1_concat, List.map_cons, List.map_nil,
        List.length_append, List.length_singleton, show o.length + 1 = 1 + cs.length by omega]
  · refine ⟨.q #[.q (cs.map fun c => V.q c.toArray).toArray, .q (o ++ [x]).toArray], ?_,
      cs, o ++ [x], rfl, by simp [← hl], hn, by rw [List.length_append, List.length_singleton]; omega⟩
    refine e1 _ 22 ?_ (by omega)
    rw [kD hd.push_close, push_close_body, kIf hd.base, ht]
    simp only [Option.bind_some, isT_tv, hlt, decide_false, Bool.false_eq_true, ite_false, kId hd.base, Option.map_some]

/-- theta:pushed of a builder that holds l: at most 24 + |l|. -/
theorem k_pushed {st : V} {l : List V} (h : BuiltN st l) :
    Within defs reg (.s "theta:pushed") st (.q l.toArray) (24 + l.length) := by
  obtain ⟨cs, o, rfl, hl, hn, _⟩ := h
  have hne := chunk_ne hn
  have hf := k_flatten hd (reg := reg) (cs ++ [o])
  have ha := k_apndr hd (reg := reg) (cs.map fun c => V.q c.toArray) (V.q o.toArray)
  have he : (cs ++ [o]).flatten = l := by simp [hl]
  rw [he, List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton] at hf
  have hlen : cs.length ≤ l.length := by
    have := length_le_flatten cs hne
    rw [← hl, List.length_append]; omega
  refine ⟨1 + (1 + (0 + 1 + (20 + (cs.length + 1)))), ?_, by omega⟩
  rw [kD hd.pushed, pushed_body, kC hd.base]
  simp only [Steps.compR, Option.bind_some, ha, hf, Option.map_some]

end push

/-! ## theta:drop -/

section drop
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem k_dropP (l : List V) (j : Int) : DenK defs reg dropP (.q #[.q l.toArray, .n j]) =
    some (Mu.tv (!l.isEmpty && !(j == 0)), 32) := by
  simp [dropP, kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN1, kN2, k_null hd, k_not hd, k_eq hd, veq,
    k_and hd]

theorem k_drop_loop : ∀ (j : Nat) (l : List V), j < 2 ^ 62 →
    ∃ r, Within defs reg (.q #[.s "WHILE", dropP, dropG]) (.q #[.q l.toArray, .n j]) (.q #[.q (l.drop j).toArray, r])
      (33 + 59 * j)
  | 0, l, _ => by
    refine ⟨_, 33, kW_stop hd.while_ (k_dropP hd l 0) ?_, by omega⟩
    simp [isT_tv]
  | j + 1, [], _ => by
    refine ⟨_, 33, kW_stop hd.while_ (k_dropP hd [] _) ?_, by omega⟩
    simp [isT_tv]
  | j + 1, x :: l, hj => by
    obtain ⟨r, k, hk, hle⟩ := k_drop_loop j l (by omega)
    have hm : DenK defs reg (.s "-") (.q #[.n ((j + 1 : Nat) : Int), .n 1]) = some (.n (j : Int), 1) := by
      rw [k_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
      simp
    have hg : DenK defs reg dropG (.q #[.q (x :: l).toArray, .n ((j + 1 : Nat) : Int)]) =
        some (.q #[.q l.toArray, .n (j : Int)], 27) := by
      simp only [dropG, kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN1, kN2, k_tl hd, hm, Option.bind_some,
        Option.map_some, List.length_cons, List.length_nil]
    have hT : isT (Mu.tv (!(x :: l).isEmpty && !(((j + 1 : Nat) : Int) == 0))) = true := by
      rw [isT_tv]; simp; omega
    exact ⟨r, 32 + 27 + k, kW_step hd.while_ (k_dropP hd _ _) hT hg hk, by omega⟩

/-- theta:drop of k from l: at most 172 + 110 for each member it keeps. -/
theorem k_drop (l : List V) (k : Nat) (hk : k ≤ l.length) (hl : l.length < 2 ^ 63 - 1) :
    Within defs reg (.s "theta:drop") (.q #[.q l.toArray, .n k]) (.q (l.drop k).toArray)
      (172 + 110 * (l.length - k)) := by
  have hc : DenK defs reg dropC (.q #[.q l.toArray, .n k]) = some (Mu.tv (decide ((k : Int) ≤ 2)), 16) := by
    simp [dropC, kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, kN2, k_le_n hd]
  by_cases h2 : (k : Int) ≤ 2
  · obtain ⟨r, j, hr, hj⟩ := k_drop_loop hd (reg := reg) k l (by omega)
    refine ⟨1 + (1 + 16 + (1 + (0 + 1 + j + 1))), ?_, by omega⟩
    rw [kD hd.drop, drop_body, kIf hd.base, hc]
    simp only [Option.bind_some, isT_tv, h2, decide_true, ite_true, kC hd.base, Steps.compR, kId hd.base, hr, kN1,
      Option.map_some]
  · have hsub : DenK defs reg (.s "-") (.q #[.n (l.length : Int), .n (k : Int)]) =
        some (.n ((l.length - k : Nat) : Int), 1) := by
      rw [k_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; congr 3; omega
    obtain ⟨c, hio, hcle⟩ := k_iota_lin hd (reg := reg) (l.length - k) (by omega)
    have hplus : seqK (DenK defs reg (.s "+")) ((nums 1 (l.length - k)).map fun y => V.q #[y, .n (k : Int)]) =
        some (nums (k + 1) (l.length - k), 1 * (l.length - k)) := by
      rw [nums, List.map_map, nums]
      have := seqK_const (fun i : Nat => DenK defs reg (.s "+") (.q #[.n ((1 + i : Nat) : Int), .n (k : Int)]))
        (fun i => V.n ((k + 1 + i : Nat) : Int)) 1 (List.range (l.length - k)) (by
          intro i hi
          simp only [List.mem_range] at hi
          rw [k_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]
          congr 3; omega)
      rw [List.length_range] at this
      rw [← this, seqK_map]
      rfl
    have happ : seqK (DenK defs reg (.s "apply")) ((nums (k + 1) (l.length - k)).map fun y => V.q #[y, .q l.toArray]) =
        some (l.drop k, 2 * (l.length - k)) := by
      rw [nums, List.map_map, drop_eq_range]
      have := seqK_const (fun i : Nat => DenK defs reg (.s "apply") (.q #[.n ((k + 1 + i : Nat) : Int), .q l.toArray]))
        (fun i => l[k + i]!) 2 (List.range (l.length - k)) (by
          intro i hi
          simp only [List.mem_range] at hi
          rw [k_place hd l (k + 1 + i) (by omega) (by omega), getElem!_pos l (k + i) (by omega)]
          congr 3; omega)
      rw [List.length_range] at this
      rw [← this, seqK_map]
      rfl
    have hF : DenK defs reg dropF (.q #[.q l.toArray, .n k]) =
        some (.q (l.drop k).toArray, 39 + c + 3 * (l.length - k)) := by
      simp only [dropF, kC hd.base, kS hd.base, kA hd.base, Steps.compR, seqK, kN1, kN2, k_length hd, hsub, hio,
        k_distr hd, hplus, happ, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
      congr 2
      omega
    refine ⟨1 + (1 + 16 + (39 + c + 3 * (l.length - k))), ?_, by omega⟩
    rw [kD hd.drop, drop_body, kIf hd.base, hc]
    simp only [Option.bind_some, isT_tv, h2, decide_false, Bool.false_eq_true, ite_false, hF, Option.map_some]

end drop

/-! ## rmap:merge -/

section merge
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (fst : V → V) (le : V → V → Bool)
include hd

/-- drop∘[f, -∘[g, 1]] from a list at a place counted from 1. -/
theorem k_dropFrom {f g x : V} {l : List V} {i : Nat} (hf : DenK defs reg f x = some (.q l.toArray, 1))
    (hg : DenK defs reg g x = some (.n (i : Int), 1)) (hi : 1 ≤ i) (hi' : i ≤ l.length + 1) (hl : Small l.length) :
    Within defs reg (.q #[.s "COMP", .s "theta:drop", .q #[.s "CONS", f, .q #[.s "COMP", .s "-",
      .q #[.s "CONS", g, lam% K(N(1))]]]]) x (.q (l.drop (i - 1)).toArray) (198 + 110 * (l.length + 1 - i)) := by
  have h1 : DenK defs reg (.s "-") (.q #[.n (i : Int), .n 1]) = some (.n ((i - 1 : Nat) : Int), 1) := by
    rw [k_minus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; congr 3; omega
  obtain ⟨d, hdr, hle⟩ := k_drop hd (reg := reg) l (i - 1) (by omega) hl
  refine ⟨1 + (0 + 25 + d), ?_, by omega⟩
  simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, hf, hg, h1, hdr, Option.bind_some, Option.map_some,
    List.length_cons, List.length_nil]

theorem k_mg_end (st : V) (P A B : List V) (i j : Nat) (hst : BuiltN st P) (hi : 1 ≤ i) (hi' : i ≤ A.length + 1)
    (hj : 1 ≤ j) (hj' : j ≤ B.length + 1) (hA : Small A.length) (hB : Small B.length) :
    Within defs reg (.s "rmap:mg_end") (mgState st A B i j) (.q (P ++ A.drop (i - 1) ++ B.drop (j - 1)).toArray)
      (443 + P.length + 110 * ((A.length + 1 - i) + (B.length + 1 - j))) := by
  obtain ⟨p, hp, hple⟩ := k_pushed hd (reg := reg) hst
  obtain ⟨a, ha, hale⟩ := k_dropFrom hd (reg := reg) (f := .n 2) (g := .n 4) (x := mgState st A B i j)
    (kN2 _ _ _) (kN4 _ _ _ _ _) hi hi' hA
  obtain ⟨b, hb, hble⟩ := k_dropFrom hd (reg := reg) (f := .n 3) (g := .n 5) (x := mgState st A B i j)
    (kN3 _ _ _ _) (kN5 _ _ _ _ _ _) hj hj' hB
  have h1 : DenK defs reg (.q #[.s "COMP", .s "theta:pushed", .n 1]) (mgState st A B i j) =
      some (.q P.toArray, 1 + (0 + 1 + p)) := by
    simp only [kC hd.base, Steps.compR, kN1, hp, Option.bind_some, Option.map_some]
  have hin : DenK defs reg (.q #[.s "COMP", .s "cat", .q #[.s "CONS", .q #[.s "COMP", .s "theta:pushed", .n 1],
      .q #[.s "COMP", .s "theta:drop", .q #[.s "CONS", .n 2,
        .q #[.s "COMP", .s "-", .q #[.s "CONS", .n 4, lam% K(N(1))]]]]]])
      (mgState st A B i j) =
        some (.q (P ++ A.drop (i - 1)).toArray, 1 + (0 + (6 + 2 + (1 + (0 + 1 + p) + (a + 0))) + 1)) := by
    rw [kC hd.base]
    simp only [Steps.compR, kS hd.base, seqK, h1, ha, k_cat hd, Option.bind_some, Option.map_some, List.length_cons,
      List.length_nil]
  refine ⟨1 + (1 + (0 + (6 + 2 + (1 + (0 + (6 + 2 + (1 + (0 + 1 + p) + (a + 0))) + 1) + (b + 0))) + 1)), ?_, by omega⟩
  rw [kD hd.mg_end, mg_end_body]
  show Option.map _ (DenK defs reg (.q #[.s "COMP", .s "cat", .q #[.s "CONS", _, _]]) _) = _
  rw [kC hd.base]
  simp only [Steps.compR, kS hd.base, seqK, hin, hb, k_cat hd, Option.bind_some, Option.map_some, List.length_cons,
    List.length_nil]

theorem k_mg_more (st : V) (A B : List V) (i j : Nat) : DenK defs reg (.s "rmap:mg_more") (mgState st A B i j) =
    some (Mu.tv (decide ((i : Int) ≤ A.length) && decide ((j : Int) ≤ B.length)), 39) := by
  rw [kD hd.mg_more, mg_more_body]
  simp only [mgMore, kC hd.base, kS hd.base, Steps.compR, seqK, kN2, kN3, kN4, kN5, k_length hd, k_le_n hd, k_and hd,
    Option.bind_some, Option.map_some, List.length_cons, List.length_nil]

/-- The place after i, as the loops count it: +∘[f, 1]. -/
theorem k_next {f x : V} {i : Nat} (hf : DenK defs reg f x = some (.n (i : Int), 1)) (hi : i + 1 < 2 ^ 63) :
    DenK defs reg (.q #[.s "COMP", .s "+", .q #[.s "CONS", f, lam% K(N(1))]]) x =
      some (.n ((i + 1 : Nat) : Int), 16) := by
  have hplus : DenK defs reg (.s "+") (.q #[.n (i : Int), .n 1]) = some (.n ((i + 1 : Nat) : Int), 1) := by
    rw [k_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
  simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, hf, hplus, Option.bind_some, Option.map_some,
    List.length_cons, List.length_nil]

/-- The member at the place f answers in the list g answers: apply∘[f, g]. -/
theorem k_at {f g x : V} {l : List V} {i : Nat} (hf : DenK defs reg f x = some (.n (i : Int), 1))
    (hg : DenK defs reg g x = some (.q l.toArray, 1)) (h1 : 1 ≤ i) (h2 : i ≤ l.length) :
    DenK defs reg (.q #[.s "COMP", .s "apply", .q #[.s "CONS", f, g]]) x = some (l[i - 1]'(by omega), 13) := by
  simp only [kC hd.base, kS hd.base, Steps.compR, seqK, hf, hg, k_place hd l i h1 h2, Option.bind_some, Option.map_some,
    List.length_cons, List.length_nil]

/-- Its first: 1∘apply∘[f, g]. -/
theorem k_at1 {f g x y : V} {l : List V} {i : Nat} (hf : DenK defs reg f x = some (.n (i : Int), 1))
    (hg : DenK defs reg g x = some (.q l.toArray, 1)) (h1 : 1 ≤ i) (h2 : i ≤ l.length)
    (hy : DenK defs reg (.n 1) (l[i - 1]'(by omega)) = some (y, 1)) :
    DenK defs reg (.q #[.s "COMP", .n 1, .s "apply", .q #[.s "CONS", f, g]]) x = some (y, 14) := by
  simp only [kC hd.base, kS hd.base, Steps.compR, seqK, hf, hg, k_place hd l i h1 h2, hy, Option.bind_some,
    Option.map_some, List.length_cons, List.length_nil]

/-- A member pushed on the builder: theta:push∘[1, f]. -/
theorem k_pushOf {f st y : V} {P rest : List V} {c : Nat} (hst : BuiltN st P)
    (hf : DenK defs reg f (.q (st :: rest).toArray) = some (y, c)) :
    ∃ st', Within defs reg (.q #[.s "COMP", .s "theta:push", .q #[.s "CONS", .n 1, f]]) (.q (st :: rest).toArray) st'
      (72 + c) ∧ BuiltN st' (P ++ [y]) := by
  obtain ⟨st', ⟨p, hp, hle⟩, hb⟩ := k_push hd (reg := reg) hst y
  refine ⟨st', ⟨1 + (0 + (6 + 2 + (1 + (c + 0))) + p), ?_, by omega⟩, hb⟩
  simp only [kC hd.base, kS hd.base, Steps.compR, seqK, kN1, hf, hp, Option.bind_some, Option.map_some,
    List.length_cons, List.length_nil]

/-- A round of the merge: at most 155. -/
theorem k_mg_step {st : V} {P A B : List V} {i j : Nat} {fa fb : V} {b : Bool} (hst : BuiltN st P) (hi : 1 ≤ i)
    (hia : i ≤ A.length) (hj : 1 ≤ j) (hjb : j ≤ B.length) (hA : Small A.length) (hB : Small B.length)
    (hfa : Den defs reg (.n 1) (A[i - 1]'(by omega)) = some fa)
    (hfb : Den defs reg (.n 1) (B[j - 1]'(by omega)) = some fb)
    (hle : Den defs reg (.s "le") (.q #[fa, fb]) = some (Mu.tv b)) :
    ∃ st', BuiltN st' (P ++ [if b then A[i - 1]'(by omega) else B[j - 1]'(by omega)]) ∧
      Within defs reg (.s "rmap:mg_step") (mgState st A B i j)
        (if b then mgState st' A B (i + 1) j else mgState st' A B i (j + 1)) 155 := by
  have s1 : DenK defs reg (.n 1) (mgState st A B i j) = some (st, 1) := kN1 _ _
  have s2 : DenK defs reg (.n 2) (mgState st A B i j) = some (.q A.toArray, 1) := kN2 _ _ _
  have s3 : DenK defs reg (.n 3) (mgState st A B i j) = some (.q B.toArray, 1) := kN3 _ _ _ _
  have s4 : DenK defs reg (.n 4) (mgState st A B i j) = some (.n (i : Int), 1) := kN4 _ _ _ _ _
  have s5 : DenK defs reg (.n 5) (mgState st A B i j) = some (.n (j : Int), 1) := kN5 _ _ _ _ _ _
  have hle' : DenK defs reg (.s "le") (.q #[fa, fb]) = some (Mu.tv b, 1) := by
    rw [kP hd.le (by decide), hle]; rfl
  have ht : DenK defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), S(A("COMP"), N(1), A("apply"),
      S(A("CONS"), N(4), N(2))),
      S(A("COMP"), N(1), A("apply"), S(A("CONS"), N(5), N(3)))))) (mgState st A B i j) = some (Mu.tv b, 38) := by
    rw [kC hd.base]
    simp only [Steps.compR, kS hd.base, seqK, k_at1 hd s4 s2 hi hia (kSel hfa), k_at1 hd s5 s3 hj hjb (kSel hfb), hle',
      Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
  cases b with
  | true =>
    obtain ⟨st', ⟨p, hp, hple⟩, hb⟩ := k_pushOf hd hst (k_at hd s4 s2 hi hia)
    have hn := k_next hd s4 (by omega)
    refine ⟨st', by simpa using hb, 1 + (1 + 38 + (6 + 5 + (p + (1 + (1 + (16 + (1 + 0))))))), ?_, by omega⟩
    rw [kD hd.mg_step, mg_step_body, mgStep, kIf hd.base, ht]
    simp only [Option.bind_some, isT_tv, ite_true, kS hd.base, seqK, hp, s2, s3, hn, s5, Option.map_some,
      List.length_cons, List.length_nil]
  | false =>
    obtain ⟨st', ⟨p, hp, hple⟩, hb⟩ := k_pushOf hd hst (k_at hd s5 s3 hj hjb)
    have hn := k_next hd s5 (by omega)
    refine ⟨st', by simpa using hb, 1 + (1 + 38 + (6 + 5 + (p + (1 + (1 + (1 + (16 + 0))))))), ?_, by omega⟩
    rw [kD hd.mg_step, mg_step_body, mgStep, kIf hd.base, ht]
    simp only [Option.bind_some, isT_tv, Bool.false_eq_true, ite_false, kS hd.base, seqK, hp, s2, s3, s4, hn,
      Option.map_some, List.length_cons, List.length_nil]

/-- A loop and what ends it, together: g after WHILE, at most K steps for the two. -/
def Ends (defs : Defs) (reg : Reg) (w e x z : V) (K : Nat) : Prop :=
  ∃ y k j, DenK defs reg w x = some (y, k) ∧ DenK defs reg e y = some (z, j) ∧ k + j ≤ K

theorem k_mg_loop {A B : List V} (hfst : ∀ x ∈ A, ∀ y ∈ B, (select (m := Except String) 1 x).toOption = some (fst x) ∧
      (select (m := Except String) 1 y).toOption = some (fst y) ∧
      Den defs reg (.s "le") (.q #[fst x, fst y]) = some (Mu.tv (le x y)))
    (hA : Small A.length) (hB : Small B.length) :
    ∀ (n : Nat) (st : V) (P : List V) (i j : Nat), (A.length + 1 - i) + (B.length + 1 - j) = n →
      1 ≤ i → i ≤ A.length + 1 → 1 ≤ j → j ≤ B.length + 1 → BuiltN st P →
      Ends defs reg (.q #[.s "WHILE", .s "rmap:mg_more", .s "rmap:mg_step"]) (.s "rmap:mg_end") (mgState st A B i j)
        (.q (P ++ DS.merge le (A.drop (i - 1)) (B.drop (j - 1))).toArray) (483 + P.length + 195 * n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro st P i j hn hi hi' hj hj' hst
  have hmore := k_mg_more hd (reg := reg) st A B i j
  by_cases hc : i ≤ A.length ∧ j ≤ B.length
  · obtain ⟨hia, hjb⟩ := hc
    obtain ⟨hsx, hsy, hle⟩ := hfst _ (List.getElem_mem (show i - 1 < A.length by omega)) _
      (List.getElem_mem (show j - 1 < B.length by omega))
    rw [← eN (defs := defs) (reg := reg)] at hsx hsy
    have hAi : A.drop (i - 1) = A[i - 1]'(by omega) :: A.drop i := by
      rw [List.drop_eq_getElem_cons (by omega), show i - 1 + 1 = i by omega]
    have hBj : B.drop (j - 1) = B[j - 1]'(by omega) :: B.drop j := by
      rw [List.drop_eq_getElem_cons (by omega), show j - 1 + 1 = j by omega]
    have hT : isT (Mu.tv (decide ((i : Int) ≤ A.length) && decide ((j : Int) ≤ B.length))) = true := by
      rw [isT_tv]; simp; omega
    obtain ⟨st', hb, c, hs, hcle⟩ := k_mg_step hd hst hi hia hj hjb hA hB hsx hsy hle
    cases hl : le (A[i - 1]'(by omega)) (B[j - 1]'(by omega)) with
    | true =>
      simp only [hl, ite_true] at hb hs
      obtain ⟨y, k, e, h1, h2, h3⟩ := ih (n - 1) (by omega) st' _ (i + 1) j (by omega) (by omega) (by omega) hj hj' hb
      refine ⟨y, 39 + c + k, e, kW_step hd.while_ hmore hT hs h1, ?_, ?_⟩
      · rw [h2, hAi, hBj]; simp [DS.merge, hl]
      · simp only [List.length_append, List.length_singleton] at h3; omega
    | false =>
      simp only [hl, Bool.false_eq_true, ite_false] at hb hs
      obtain ⟨y, k, e, h1, h2, h3⟩ := ih (n - 1) (by omega) st' _ i (j + 1) (by omega) hi hi' (by omega) (by omega) hb
      refine ⟨y, 39 + c + k, e, kW_step hd.while_ hmore hT hs h1, ?_, ?_⟩
      · rw [h2, hAi, hBj]; simp [DS.merge, hl]
      · simp only [List.length_append, List.length_singleton] at h3; omega
  · have hF : isT (Mu.tv (decide ((i : Int) ≤ A.length) && decide ((j : Int) ≤ B.length))) = false := by
      rw [isT_tv]; simp; omega
    obtain ⟨e, he, hele⟩ := k_mg_end hd (reg := reg) st P A B i j hst hi hi' hj hj' hA hB
    refine ⟨_, 1 + 39, e, kW_stop hd.while_ hmore hF, ?_,
      by omega⟩
    rw [he]
    by_cases h : i ≤ A.length
    · have h' : ¬ j ≤ B.length := fun h' => hc ⟨h, h'⟩
      rw [List.drop_eq_nil_of_le (as := B) (by omega), DS.merge_nil_right]; simp
    · rw [List.drop_eq_nil_of_le (as := A) (by omega)]; simp [DS.merge]

/-- rmap:merge: at most 513 + 195 for each member of the two. -/
theorem k_merge (A B : List V)
    (hfst : ∀ x ∈ A, ∀ y ∈ B, (select (m := Except String) 1 x).toOption = some (fst x) ∧
      (select (m := Except String) 1 y).toOption = some (fst y) ∧
      Den defs reg (.s "le") (.q #[fst x, fst y]) = some (Mu.tv (le x y)))
    (hA : Small A.length) (hB : Small B.length) :
    Within defs reg (.s "rmap:merge") (.q #[.q A.toArray, .q B.toArray]) (.q (DS.merge le A B).toArray)
      (513 + 195 * (A.length + B.length)) := by
  have hinit : DenK defs reg (lam% S(A("CONS"), K(S(PHI(), PHI())), N(1), N(2), K(N(1)), K(N(1))))
      (.q #[.q A.toArray, .q B.toArray]) = some (mgState (.q #[.q #[], .q #[]]) A B (1 : Nat) (1 : Nat), 28) := by
    simp only [kS hd.base, kK hd.base, seqK, kN1, kN2, Option.bind_some, Option.map_some, List.length_cons,
      List.length_nil]
    rfl
  obtain ⟨y, k, e, h1, h2, h3⟩ := k_mg_loop hd fst le hfst hA hB _ (.q #[.q #[], .q #[]]) [] 1 1 rfl (by omega)
    (by omega) (by omega) (by omega) builtN_empty
  simp only [List.nil_append, Nat.sub_self, List.drop_zero] at h2
  refine ⟨1 + (1 + (0 + 28 + k + e)), ?_, ?_⟩
  · rw [kD hd.merge, merge_body, kC hd.base]
    simp only [Steps.compR, Option.bind_some, hinit, h1, h2, Option.map_some]
  · simp only [List.length_nil] at h3; omega

end merge

/-! ## rmap:mpass -/

section mpass
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (fst : V → V) (le : V → V → Bool)
include hd

theorem k_mp_more (st : V) (runs : List (List V)) (i : Nat) :
    DenK defs reg (.s "rmap:mp_more") (.q #[st, encR runs, .n i]) =
      some (Mu.tv (decide ((i : Int) < runs.length)), 18) := by
  have h := k_length hd (reg := reg) (runs.map fun r => V.q r.toArray)
  rw [List.length_map] at h
  rw [kD hd.mp_more, mp_more_body]
  simp only [mpMore, kC hd.base, kS hd.base, Steps.compR, seqK, kN2, kN3, h, k_lt_n hd, Option.bind_some,
    Option.map_some, List.length_cons, List.length_nil]

/-- A round of a pass: two runs merged and pushed, at most 149 beside the merge. -/
theorem k_mp_step {st : V} {P : List V} {runs : List (List V)} {i M : Nat} {m : V} (hst : BuiltN st P) (hi : 1 ≤ i)
    (hir : i < runs.length) (hR : Small runs.length)
    (hm : Within defs reg (.s "rmap:merge") (.q #[.q (runs[i - 1]'(by omega)).toArray, .q (runs[i]'hir).toArray]) m M) :
    ∃ st', BuiltN st' (P ++ [m]) ∧
      Within defs reg (.s "rmap:mp_step") (.q #[st, encR runs, .n i]) (.q #[st', encR runs, .n ((i + 2 : Nat) : Int)])
        (149 + M) := by
  have s2 : DenK defs reg (.n 2) (.q #[st, encR runs, .n i]) = some (encR runs, 1) := kN2 _ _ _
  have s3 : DenK defs reg (.n 3) (.q #[st, encR runs, .n i]) = some (.n (i : Int), 1) := kN3 _ _ _ _
  obtain ⟨c, hc, hcle⟩ := hm
  have h1 := k_at hd s3 s2 hi (by simp; omega)
  simp only [List.getElem_map] at h1
  have h2 : DenK defs reg (.q #[.s "COMP", .s "apply", .q #[.s "CONS",
      .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 3, lam% K(N(1))]], .n 2]]) (.q #[st, encR runs, .n i]) =
      some (.q (runs[i]'hir).toArray, 28) := by
    have hpl := k_place hd (reg := reg) (runs.map fun r => V.q r.toArray) (i + 1) (by omega) (by simp; omega)
    simp only [List.getElem_map, Nat.add_sub_cancel] at hpl
    rw [kC hd.base]
    simp only [kS hd.base, Steps.compR, seqK, k_next hd s3 (by omega), s2, hpl, Option.bind_some, Option.map_some,
      List.length_cons, List.length_nil]
  have hmg : DenK defs reg (.q #[.s "COMP", .s "rmap:merge", .q #[.s "CONS",
      .q #[.s "COMP", .s "apply", .q #[.s "CONS", .n 3, .n 2]], .q #[.s "COMP", .s "apply", .q #[.s "CONS",
      .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 3, lam% K(N(1))]], .n 2]]]]) (.q #[st, encR runs, .n i]) =
      some (m, 1 + (0 + (6 + 2 + (13 + (28 + 0))) + c)) := by
    rw [kC hd.base]
    simp only [Steps.compR, kS hd.base, seqK, h1, h2, hc, Option.bind_some, Option.map_some, List.length_cons,
      List.length_nil]
  obtain ⟨st', ⟨p, hp, hple⟩, hb⟩ := k_pushOf hd hst hmg
  have hp2 : DenK defs reg (.s "+") (.q #[.n (i : Int), .n 2]) = some (.n ((i + 2 : Nat) : Int), 1) := by
    rw [k_plus hd _ _ (by simp only [MIN]; omega) (by simp only [MAX]; omega)]; simp
  have hn2 : DenK defs reg (lam% S(A("COMP"), A("+"), S(A("CONS"), N(3), K(N(2))))) (.q #[st, encR runs, .n i]) =
      some (.n ((i + 2 : Nat) : Int), 16) := by
    simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, s3, hp2, Option.bind_some, Option.map_some,
      List.length_cons, List.length_nil]
  refine ⟨st', hb, 1 + (6 + 3 + (p + (1 + (16 + 0)))), ?_, by omega⟩
  rw [kD hd.mp_step, mp_step_body, mpStep, kS hd.base]
  simp only [seqK, hp, s2, hn2, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]

theorem k_mp_loop {U : List V} (hc : Cmp (defs := defs) (reg := reg) fst le U) {runs : List (List V)}
    (hsub : ∀ r ∈ runs, ∀ x ∈ r, x ∈ U) (hlen : ∀ r ∈ runs, Small r.length) (hR : Small runs.length) :
    ∀ (n : Nat) (st : V) (P : List V) (i : Nat), runs.length + 1 - i = n → 1 ≤ i → i ≤ runs.length + 1 →
      BuiltN st P →
      Ends defs reg (.q #[.s "WHILE", .s "rmap:mp_more", .s "rmap:mp_step"]) (.s "rmap:mp_end")
        (.q #[st, encR runs, .n i])
        (.q (P ++ (DS.mpassL le (runs.drop (i - 1))).map fun r => V.q r.toArray).toArray)
        (254 + P.length + 195 * (runs.drop (i - 1)).flatten.length + 341 * n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro st P i hn hi hi' hst
  have hmore := k_mp_more hd (reg := reg) st runs i
  by_cases hc' : i < runs.length
  · have hr1 : runs.drop (i - 1) = runs[i - 1]'(by omega) :: runs[i]'(by omega) :: runs.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      simp only [show i - 1 + 1 = i by omega]
    have hA := hsub _ (List.getElem_mem (by omega : i - 1 < runs.length))
    have hB := hsub _ (List.getElem_mem (by omega : i < runs.length))
    have hm := k_merge hd (reg := reg) fst le (runs[i - 1]'(by omega)) (runs[i]'(by omega))
      (fun x hx y hy => hc x (hA x hx) y (hB y hy)) (hlen _ (List.getElem_mem _)) (hlen _ (List.getElem_mem _))
    obtain ⟨st', hb, c, hs, hcle⟩ := k_mp_step hd hst hi hc' hR hm
    obtain ⟨y, k, e, h1, h2, h3⟩ := ih (n - 2) (by omega) st' _ (i + 2) (by omega) (by omega) (by omega) hb
    have hT : isT (Mu.tv (decide ((i : Int) < runs.length))) = true := by rw [isT_tv]; simp; omega
    simp only [show i + 2 - 1 = i + 1 by omega] at h2 h3
    refine ⟨y, 18 + c + k, e, kW_step hd.while_ hmore hT hs h1, ?_, ?_⟩
    · rw [h2, hr1]; simp [DS.mpassL]
    · rw [hr1]
      simp only [List.flatten_cons, List.length_append, List.length_singleton] at h3 ⊢
      omega
  · have hF : isT (Mu.tv (decide ((i : Int) < runs.length))) = false := by rw [isT_tv]; simp; omega
    obtain ⟨p, hp, hple⟩ := k_pushed hd (reg := reg) hst
    obtain ⟨d, hdr, hdle⟩ := k_dropFrom hd (reg := reg) (f := .n 2) (g := .n 3) (x := .q #[st, encR runs, .n i])
      (l := runs.map fun r => V.q r.toArray) (i := i) (kN2 _ _ _) (kN3 _ _ _ _) hi (by simp; omega) (by simp; omega)
    rw [List.length_map] at hdle
    refine ⟨_, 1 + 18, 1 + (1 + (0 + (6 + 2 + (1 + (0 + 1 + p) + (d + 0))) + 1)), kW_stop hd.while_ hmore hF, ?_,
      by omega⟩
    rw [kD hd.mp_end, mp_end_body, mpEnd, mpassL_drop_end le runs (i - 1) (by omega), kC hd.base]
    have h1 : DenK defs reg (.q #[.s "COMP", .s "theta:pushed", .n 1]) (.q #[st, encR runs, .n i]) =
        some (.q P.toArray, 1 + (0 + 1 + p)) := by
      simp only [kC hd.base, Steps.compR, kN1, hp, Option.bind_some, Option.map_some]
    simp only [Steps.compR, kS hd.base, seqK, h1, hdr, k_cat hd, Option.bind_some, Option.map_some, List.length_cons,
      List.length_nil, List.map_drop]

/-- rmap:mpass over runs: at most 276, 195 for each member and 341 for each run. -/
theorem k_mpass {U : List V} (hc : Cmp (defs := defs) (reg := reg) fst le U) (runs : List (List V))
    (hsub : ∀ r ∈ runs, ∀ x ∈ r, x ∈ U) (hlen : ∀ r ∈ runs, Small r.length) (hR : Small runs.length) :
    Within defs reg (.s "rmap:mpass") (encR runs) (encR (DS.mpassL le runs))
      (276 + 195 * runs.flatten.length + 341 * runs.length) := by
  have hinit : DenK defs reg (lam% S(A("CONS"), K(S(PHI(), PHI())), A("id"), K(N(1)))) (encR runs) =
      some (.q #[.q #[.q #[], .q #[]], encR runs, .n (1 : Nat)], 20) := by
    simp only [kS hd.base, kK hd.base, kId hd.base, seqK, Option.bind_some, Option.map_some, List.length_cons,
      List.length_nil]
    rfl
  obtain ⟨y, k, e, h1, h2, h3⟩ := k_mp_loop hd fst le hc hsub hlen hR _ (.q #[.q #[], .q #[]]) [] 1 rfl (by omega)
    (by omega) builtN_empty
  simp only [List.nil_append, Nat.sub_self, List.drop_zero] at h2 h3
  refine ⟨1 + (1 + (0 + 20 + k + e)), ?_, ?_⟩
  · rw [kD hd.mpass, mpass_body, kC hd.base]
    simp only [Steps.compR, Option.bind_some, hinit, h1, h2, Option.map_some]
  · simp only [List.length_nil] at h3; omega

end mpass

/-! ## rmap:msort -/

/-- The passes that leave one run of n: none for one, and one more than those of its half, rounded up. -/
def passes (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem passes_half (n : Nat) (h : 1 < n) : passes n = passes ((n + 1) / 2) + 1 := by
  unfold passes
  rw [ite_eq_right (by omega)]
  by_cases h2 : (n + 1) / 2 ≤ 1
  · rw [ite_eq_left h2]
    have : n - 1 = 1 := by omega
    rw [this]; rfl
  · rw [ite_eq_right h2, show (n + 1) / 2 - 1 = (n - 1) / 2 by omega, Nat.log2_def (n - 1), ite_eq_left (by omega)]

/-- At most log2 n + 1 passes. -/
theorem passes_le (n : Nat) : passes n ≤ n.log2 + 1 := by
  unfold passes
  split
  · omega
  · rename_i h
    have h1 := Nat.log2_self_le (n := n - 1) (by omega)
    have h2 := Nat.lt_log2_self (n := n)
    have : 2 ^ (n - 1).log2 < 2 ^ (n.log2 + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
    omega

section msort
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs) (fst : V → V) (le : V → V → Bool)
include hd

theorem k_msort_loop {l : List V} (hc : Cmp (defs := defs) (reg := reg) fst le l) (hl : Small l.length)
    (htot : ∀ a b, le a b = false → le b a = true)
    (htr : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (n : Nat) (segs : List (List V)), segs.length = n → 1 ≤ n → segs.flatten = l → (∀ s ∈ segs, s ≠ []) →
      Within defs reg
        (.q #[.s "WHILE", lam% S(A("COMP"), A("lt"), S(A("CONS"), K(N(1)), A("length"))), .s "rmap:mpass"])
        (encR (segs.map (DS.isort le))) (encR [DS.isort le l]) (20 + passes n * (636 + 195 * l.length) + 682 * n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro segs hn h1 hf hne
  have hseg : ∀ s ∈ segs, s.length ≤ l.length := fun s hs => by
    rw [← hf]; exact (List.sublist_flatten_of_mem hs).length_le
  have hmem : ∀ s ∈ segs, ∀ x ∈ s, x ∈ l := fun s hs x hx => by rw [← hf]; exact List.mem_flatten.mpr ⟨s, hs, hx⟩
  have hlenl : segs.length ≤ l.length := by rw [← hf]; exact length_le_flatten segs hne
  have hflat : (segs.map (DS.isort le)).flatten.length = l.length := by
    rw [← hf, List.length_flatten, List.length_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun s _ => (DS.isort_perm s).length_eq
  have hp : DenK defs reg (lam% S(A("COMP"), A("lt"), S(A("CONS"), K(N(1)), A("length"))))
      (encR (segs.map (DS.isort le))) = some (Mu.tv (decide ((1 : Int) < n)), 19) := by
    have := k_length (reg := reg) hd ((segs.map (DS.isort le)).map fun r => V.q r.toArray)
    simp only [List.length_map, hn] at this
    simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, this, k_lt_n hd, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
  by_cases hn1 : 1 < n
  · obtain ⟨c, hm, hcle⟩ := k_mpass hd (reg := reg) fst le hc (segs.map (DS.isort le))
      (fun r hr x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        exact hmem s hs x ((DS.isort_perm s).subset hx))
      (fun r hr => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
        have := hseg s hs; rw [(DS.isort_perm s).length_eq]; omega)
      (by simp; omega)
    rw [DS.mpass_isort htot htr] at hm
    rw [hflat, List.length_map, hn] at hcle
    obtain ⟨k, hk, hkle⟩ := ih ((n + 1) / 2) (by omega) (DS.pairUp segs) (by rw [DS.pairUp_length, hn])
      (by omega) (by rw [DS.pairUp_flatten, hf]) (pairUp_ne segs hne)
    refine ⟨19 + c + k, kW_step hd.while_ hp (by rw [isT_tv]; simp; omega) hm hk, ?_⟩
    rw [passes_half n hn1, Nat.succ_mul]
    omega
  · have : n = 1 := by omega
    subst this
    refine ⟨1 + 19, ?_, by omega⟩
    rw [kW_stop hd.while_ hp (by rw [isT_tv]; simp)]
    match segs, hn with
    | [s], _ => simp at hf; subst hf; rfl

/-- rmap:msort of n members: at most 195·n·L + 690n + 636L + 26 steps, L = log2 n + 1, wherever its members' firsts
compare in one step. -/
theorem k_msort (l : List V) (hc : Cmp (defs := defs) (reg := reg) fst le l) (hl : Small l.length)
    (htot : ∀ a b, le a b = false → le b a = true)
    (htr : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    Within defs reg (.s "rmap:msort") (.q l.toArray) (.q (DS.isort le l).toArray)
      (26 + 690 * l.length + (l.length.log2 + 1) * (636 + 195 * l.length)) := by
  cases l with
  | nil =>
    refine ⟨4, ?_, by omega⟩
    rw [kD hd.msort, msort_body, kIf hd.base, k_null hd]
    simp only [List.isEmpty_nil, isT_tv, Option.bind_some, ite_true, kId hd.base, Option.map_some]
    rfl
  | cons x r =>
    have ha : DenK defs reg (lam% S(A("ALPHA"), S(A("CONS"), A("id")))) (.q (x :: r).toArray) =
        some (encR (((x :: r).map fun y => [y]).map (DS.isort le)), 1 + 8 * (x :: r).length) := by
      rw [kA hd.base, List.toList_toArray, seqK_const _ (fun y => V.q #[y]) 8 (x :: r) (fun y _ => by
        simp only [kS hd.base, kId hd.base, seqK, Option.bind_some, Option.map_some, List.length_cons,
          List.length_nil])]
      simp only [Option.map_some, encR, List.map_map, Function.comp_def, DS.isort, DS.ins]
    obtain ⟨k, hk, hkle⟩ := k_msort_loop hd fst le hc hl htot htr _ ((x :: r).map fun y => [y]) rfl (by simp)
      (by simp [flatten_singletons]) (by simp)
    rw [List.length_map] at hkle
    have hple := Nat.mul_le_mul_right (636 + 195 * (x :: r).length) (passes_le (x :: r).length)
    refine ⟨1 + (1 + 1 + (1 + (0 + (1 + 8 * (x :: r).length) + k + 1))), ?_, by omega⟩
    rw [kD hd.msort, msort_body, kIf hd.base, k_null hd]
    simp only [List.isEmpty_cons, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false]
    rw [kC hd.base]
    simp only [Steps.compR, Option.bind_some, ha, hk, Option.map_some]
    simp only [encR, List.map_cons, List.map_nil, kN1, Option.bind_some, Option.map_some]

end msort

end Core
