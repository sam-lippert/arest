import LambdaHost.Core.UCInc
import LambdaHost.Core.Create
import LambdaHost.AlgebraLambda
/-
THE CORE'S FORMS UNDER LAMBDA'S OWN MU. The core states its theorems over evF, a small evaluator of its own; this
module proves that the mu the hosts run (Mu.ev, whose limit Algebra.Den is the meaning) answers what evF answers, for
every form the core compiles, when the definition table holds lambda/base's definitions as written. So every theorem
the core proves over evF is a theorem about lambda.

The core's objects are values (Obj.toV: an atom a text, a number a number, a sequence an array), and its forms are the
lambda objects Form.toV builds, whose text Core.Emit writes: COMP, CONS, CONST, COND and ALPHA, a filter
as flatten ∘ α(p → [id]; φ̄), an iteration n times as a WHILE that counts to n, so that its body is written once
(n compositions where n passes the mu's largest number, which the count cannot reach). Its primitives are the mu's own
(tl, eq, not, and, distl, distr, apndl, id, null, length, gt, +, *, chars) or lambda/base's definitions: concat is
theta:flatten and member theta:member, read from lambda/base by DEFS_OF (with the definitions they call), so a change to
them that changes their meaning fails this build. dedup is theta:dedup, which is not read here: a form that applies it
is bridged under DedupSpec, the hypothesis that theta:dedup answers as the core's dedup does on every list of fewer than
2^63 - 1 members. LambdaHost.Core.DedupRuns proves it of every table meeting DedupDefs (dedupSpec), and proves that
without a bound it is false (not_dedup_unbounded): on any list of 2^63 members or more a number of theta:iota passes the
mu's largest, and theta:dedup answers nothing.

bridge: evF f x = some v gives Den f.toV x.toV = some v.toV, for a form that applies no dedup (Form.usesDedup,
bridge_pure) and, under DedupSpec, for any form whose run applies dedup only to lists of fewer than 2^63 - 1 members
(Fits). The mandatory constraints, rule derivation and one write's check apply none (compileMC_noDedup,
compileJR_noDedup, incUC_noDedup), so their theorems hold under the mu outright (incUC_mu). A uniqueness constraint's
verdict applies dedup to its fact type's facts and to their keys, neither longer than that fact type's facts
(verdict_fits, ucv_fits), an external uniqueness's verdict to its join's rows and their keys (xucVF_fits), and
validation is the verdicts with the mandatory checks and the membership tests' joins, which apply none
(compileMC_noDedup, compileJR_noDedup), so it applies dedup only to lists shorter than 2^63 - 1 wherever each fact type
a uniqueness constraint spans holds fewer facts than that and each external uniqueness's join fewer rows (VerdictsFit,
valid_fits). So create by closing holds under DedupSpec where VerdictsFit holds of the closed population (Core.Close:
commit_fits, createW_mu); so does the verdict over a relation of fewer than 2^63 - 1 facts, each holding every key role
(compileUCr_mu). DedupRuns's dedupTable meets DedupSpec, and KeyedRuns's createW_lambda and compileUCr_lambda are
createW_mu and compileUCr_mu over it.
-/

namespace Core
open Mu Algebra

theorem toVL_eq : ∀ xs : List Obj, Obj.toVL xs = xs.map Obj.toV
  | [] => rfl
  | x :: xs => by rw [Obj.toVL, toVL_eq xs]; rfl

@[simp] theorem toV_a (s : String) : (Obj.a s).toV = .s s := rfl
@[simp] theorem toV_n (k : Nat) : (Obj.n k).toV = .n k := rfl
@[simp] theorem toV_q (xs : List Obj) : (Obj.q xs).toV = .q (xs.map Obj.toV).toArray := by
  rw [Obj.toV, toVL_eq]
@[simp] theorem toV_T : T.toV = Mu.T := rfl
@[simp] theorem toV_F : F.toV = Mu.F := rfl
@[simp] theorem toV_tv (b : Bool) : (tv b).toV = Mu.tv b := by cases b <;> rfl

mutual
theorem veq_toV : ∀ x y : Obj, veq x.toV y.toV = Obj.beq x y
  | .a s, .a t => by simp [veq, Obj.beq]
  | .n j, .n k => by
    simp only [Obj.toV, veq, Obj.beq]
    cases h : (j == k) <;> simp_all <;> omega
  | .q xs, .q ys => by rw [Obj.toV, Obj.toV, veq, Obj.beq]; exact veqL_toVL xs ys
  | .a _, .n _ | .a _, .q _ | .n _, .a _ | .n _, .q _ | .q _, .a _ | .q _, .n _ => by
    simp [Obj.toV, veq, Obj.beq]
theorem veqL_toVL : ∀ xs ys : List Obj, veqL (Obj.toVL xs) (Obj.toVL ys) = Obj.beq.beqList xs ys
  | [], [] => rfl
  | x :: xs, y :: ys => by
    rw [Obj.toVL, Obj.toVL, veqL, Obj.beq.beqList, veq_toV x y, veqL_toVL xs ys]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
end

/-- A primitive's name in lambda. -/
def primName : String → String
  | "concat" => "theta:flatten"
  | "member" => "theta:member"
  | "dedup" => "theta:dedup"
  | p => p

/-- A primitive as the mu's value: its lambda name, or for value:text_add the composition it names (givenV). -/
def primV : String → V
  | "value:text_add" => givenV "value:text_add"
  | p => .s (primName p)

theorem primV_of {p : String} (h : p ≠ "value:text_add") : primV p = .s (primName p) := by
  unfold primV; split
  · contradiction
  · rfl

/-- A form as the lambda object it is to the mu. -/
def Form.toV : Form → V
  | .prim p => primV p
  | .sel k => .n k
  | .const c => .q #[.s "CONST", c.toV]
  | .comp f g => .q #[.s "COMP", f.toV, g.toV]
  | .pair f g => .q #[.s "CONS", f.toV, g.toV]
  | .alpha f => .q #[.s "ALPHA", f.toV]
  | .filter p => .q #[.s "COMP", .s "theta:flatten",
      .q #[.s "ALPHA", .q #[.s "COND", p.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]]]
  | .cond p f g => .q #[.s "COND", p.toV, f.toV, g.toV]
  | .iter n f => if n < 2 ^ 63 then iterLoop n f.toV else iterV n f.toV
  | .insert f => .q #[.s "INSERT", f.toV]
where
  /-- n compositions of a form, the n-th outermost. -/
  iterV : Nat → V → V
    | 0, _ => .s "id"
    | n + 1, fv => .q #[.s "COMP", iterV n fv, fv]
  /-- On [i, x]: whether i is below n. -/
  iterTest (n : Nat) : V := .q #[.s "COMP", .s "gt", .q #[.s "CONS", .q #[.s "CONST", .n n], .n 1]]
  /-- On [i, x]: [i + 1, the form applied to x]. -/
  iterStep (fv : V) : V :=
    .q #[.s "CONS", .q #[.s "COMP", .s "+", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 1]]], .q #[.s "COMP", fv, .n 2]]
  /-- A form applied n times: [0, x] stepped while the count is below n, then its value. -/
  iterLoop (n : Nat) (fv : V) : V :=
    .q #[.s "COMP", .n 2,
      .q #[.s "COMP", .q #[.s "WHILE", iterTest n, iterStep fv], .q #[.s "CONS", .q #[.s "CONST", .n 0], .s "id"]]]

/-- A definition table that holds lambda/base's definitions the core's primitives name, and leaves the mu's own
primitives and forms to the mu. -/
structure BaseDefs (defs : Defs) : Prop where
  base : Base defs
  insert : defs["INSERT"]? = none
  eq : defs["eq"]? = none
  not : defs["not"]? = none
  and : defs["and"]? = none
  distl : defs["distl"]? = none
  apndl : defs["apndl"]? = none
  apndr : defs["apndr"]? = none
  null : defs["null"]? = none
  length : defs["length"]? = none
  cat : defs["cat"]? = none
  gt : defs["gt"]? = none
  plus : defs["+"]? = none
  times : defs["*"]? = none
  chars : defs["chars"]? = none
  while_ : defs["WHILE"]? = none
  append_phi : defs["theta:append_phi"]? = some L.«theta:append_phi»
  keep_eq : defs["theta:keep_eq"]? = some L.«theta:keep_eq»
  filter_eq : defs["theta:filter_eq"]? = some L.«theta:filter_eq»
  member : defs["theta:member"]? = some L.«theta:member»
  flatten : defs["theta:flatten"]? = some L.«theta:flatten»
  /-- each definition the core leaves to the mu answers what its run over coreTable answers -/
  given : ∀ p, givenNames.contains p = true → ∀ x w,
    den coreTable (fun _ => none) givenFuel (givenV p) x = some w → Den defs (fun _ => none) (givenV p) x = some w

/-- A table that holds the core's definitions (BaseDefs) and answers the keyed lookup the core's primitives name,
theta:keyed, theta:at_key and theta:has_key, as their loops run (Core.FP: keyedP, atKeyP, hasKeyP). Core.KeyedRuns
proves it of lambda/base's definitions as written (dedupTable_core). -/
structure CoreDefs (defs : Defs) : Prop extends BaseDefs defs where
  keyedD : ∀ x v, keyedP x = some v → Den defs (fun _ => none) (.s "theta:keyed") x.toV = some v.toV
  atKeyD : ∀ x v, atKeyP x = some v → Den defs (fun _ => none) (.s "theta:at_key") x.toV = some v.toV
  hasKeyD : ∀ x v, hasKeyP x = some v → Den defs (fun _ => none) (.s "theta:has_key") x.toV = some v.toV

/-- theta:dedup answers the core's dedup, a member once where it last stands, on every list of fewer
than 2^63 - 1 members, the lists whose length plus one, a sort's last count, the mu can hold. Unbounded it
is false for every table meeting DedupDefs (not_dedup_unbounded, in DedupRuns). -/
def DedupSpec (defs : Defs) (reg : Reg) : Prop :=
  ∀ xs : List Obj, xs.length < 2 ^ 63 - 1 →
    Den defs reg (.s "theta:dedup") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV

/-- A form's run on an input applies dedup only to sequences of fewer than 2^63 - 1 members: at each dedup the form
applies, along the path evF takes. -/
def Fits : Form → Obj → Prop
  | .prim p, x => p = "dedup" → ∀ xs, x = .q xs → xs.length < 2 ^ 63 - 1
  | .sel _, _ => True
  | .const _, _ => True
  | .comp f g, x => Fits g x ∧ ∀ u, evF g x = some u → Fits f u
  | .pair f g, x => Fits f x ∧ Fits g x
  | .alpha f, x => ∀ xs, x = .q xs → ∀ y ∈ xs, Fits f y
  | .filter p, x => ∀ xs, x = .q xs → ∀ y ∈ xs, Fits p y
  | .cond p f g, x => Fits p x ∧ (evF p x = some T → Fits f x) ∧ (evF p x = some F → Fits g x)
  | .iter n f, x => ∀ k < n, ∀ u, evF (.iter k f) x = some u → Fits f u
  | .insert f, _ => ∀ y, Fits f y

/-- Whether a form applies dedup anywhere. -/
def Form.usesDedup : Form → Bool
  | .prim p => p == "dedup"
  | .sel _ => false
  | .const _ => false
  | .comp f g => f.usesDedup || g.usesDedup
  | .pair f g => f.usesDedup || g.usesDedup
  | .alpha f => f.usesDedup
  | .filter p => p.usesDedup
  | .cond p f g => p.usesDedup || f.usesDedup || g.usesDedup
  | .iter _ f => f.usesDedup
  | .insert f => f.usesDedup

section prims
variable {defs : Defs} {reg : Reg}

/-- A primitive of the mu's own, where no definition shadows it. -/
theorem Den_native {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") {x r : V}
    (hp : Mu.prim name x = some (.ok r)) : Den defs reg (.s name) x = some r := by
  rw [Den_prim defs reg h ha, primOr, hp]; rfl

variable (hd : BaseDefs defs)
include hd

theorem Den_tl (y : Obj) (ys : List Obj) : Den defs reg (.s "tl") (Obj.q (y :: ys)).toV = some (Obj.q ys).toV := by
  refine Den_native hd.base.tl (by decide) ?_
  simp [Mu.prim, seq, List.extract_toArray, List.take_of_length_le]; rfl

theorem Den_eq (x y : Obj) : Den defs reg (.s "eq") (Obj.q [x, y]).toV = some (tv (Obj.beq x y)).toV := by
  refine Den_native hd.eq (by decide) ?_
  simp [Mu.prim, pair, seq, veq_toV]; rfl

theorem Den_not (b : Bool) : Den defs reg (.s "not") (tv b).toV = some (tv !b).toV := by
  refine Den_native hd.not (by decide) ?_
  cases b <;> rfl

theorem Den_and (b c : Bool) : Den defs reg (.s "and") (Obj.q [tv b, tv c]).toV = some (tv (b && c)).toV := by
  refine Den_native hd.and (by decide) ?_
  cases b <;> cases c <;> rfl

theorem Den_distl (y : Obj) (zs : List Obj) :
    Den defs reg (.s "distl") (Obj.q [y, .q zs]).toV = some (Obj.q (zs.map fun z => .q [y, z])).toV := by
  refine Den_native hd.distl (by decide) ?_
  simp [Mu.prim, pair, seq, Function.comp_def]; rfl

theorem Den_distr (ys : List Obj) (z : Obj) :
    Den defs reg (.s "distr") (Obj.q [.q ys, z]).toV = some (Obj.q (ys.map fun y => .q [y, z])).toV := by
  refine Den_native hd.base.distr (by decide) ?_
  simp [Mu.prim, pair, seq, Function.comp_def]; rfl

theorem Den_apndl (x : Obj) (ys : List Obj) :
    Den defs reg (.s "apndl") (Obj.q [x, .q ys]).toV = some (Obj.q (x :: ys)).toV := by
  refine Den_native hd.apndl (by decide) ?_
  simp [Mu.prim, pair, seq]; rfl

theorem Den_null (xs : List Obj) : Den defs reg (.s "null") (Obj.q xs).toV = some (tv xs.isEmpty).toV := by
  refine Den_native hd.null (by decide) ?_
  cases xs <;> simp [Mu.prim] <;> rfl

theorem Den_length (xs : List Obj) : Den defs reg (.s "length") (Obj.q xs).toV = some (Obj.n xs.length).toV := by
  refine Den_native hd.length (by decide) ?_
  simp [Mu.prim, seq]; rfl

theorem Den_gt_a (x y : String) :
    Den defs reg (.s "gt") (Obj.q [.a x, .a y]).toV = some (tv (compare x y == .gt)).toV := by
  refine Den_native hd.gt (by decide) ?_
  simp [Mu.prim, pair, seq, cmpAtoms]
  cases compare x y <;> rfl

theorem Den_gt_n (j k : Nat) :
    Den defs reg (.s "gt") (Obj.q [.n j, .n k]).toV = some (tv (decide (k < j))).toV := by
  refine Den_native hd.gt (by decide) ?_
  simp only [Obj.toV, Obj.toVL, List.toArray]
  simp [Mu.prim, pair, seq, cmpAtoms, Compare.compare_cast]
  rcases Nat.lt_trichotomy j k with h | h | h
  · simp [Nat.compare_eq_lt.mpr h, Nat.not_lt.mpr (Nat.le_of_lt h)]; rfl
  · subst h; simp; rfl
  · simp [Nat.compare_eq_gt.mpr h, h]; rfl

theorem Den_plus_n (j k : Nat) (h : j + k < 2 ^ 63) :
    Den defs reg (.s "+") (Obj.q [.n j, .n k]).toV = some (Obj.n (j + k)).toV := by
  refine Den_native hd.plus (by decide) ?_
  simp [Mu.prim, pair, seq, int, num, MIN, MAX]
  have h' : j + k < 9223372036854775808 := h
  split
  · rename_i hc
    rcases hc with hc | hc
    · have := of_decide_eq_true hc; omega
    · omega
  · rfl

theorem Den_times_n (j k : Nat) (h : j * k < 2 ^ 63) :
    Den defs reg (.s "*") (Obj.q [.n j, .n k]).toV = some (Obj.n (j * k)).toV := by
  refine Den_native hd.times (by decide) ?_
  simp [Mu.prim, pair, seq, int, num, MIN, MAX]
  have h0 : j * k < 9223372036854775808 := h
  have h1 : ((j * k : Nat) : Int) < 9223372036854775808 := Int.ofNat_lt.mpr h0
  have h2 : (0 : Int) ≤ ((j * k : Nat) : Int) := Int.natCast_nonneg _
  rw [Int.natCast_mul] at h1 h2
  split
  · rename_i hc
    rcases hc with hc | hc
    · have := of_decide_eq_true hc; omega
    · omega
  · rfl

theorem Den_chars_obj (t : String) :
    Den defs reg (.s "chars") (Obj.a t).toV = some (Obj.q (t.toList.map fun c => .a (String.singleton c))).toV := by
  refine Den_native hd.chars (by decide) ?_
  simp [Mu.prim, Obj.toV, toVL_eq]; rfl

theorem Den_id' (x : Obj) : Den defs reg (.s "id") x.toV = some x.toV := by
  refine Den_native hd.base.id (by decide) ?_
  rfl

/-- theta:append_phi as lambda/base defines it: apndr ∘ [id, φ̄], a list with the empty sequence after its members. -/
theorem Den_append_phi (xs : List V) :
    Den defs reg (.s "theta:append_phi") (.q xs.toArray) = some (V.q (xs ++ [V.q #[]]).toArray) := by
  rw [Den_def defs reg hd.append_phi]
  have e1 : L.«theta:append_phi» = lam% S(A("COMP"), A("apndr"), S(A("CONS"), A("id"), S(A("CONST"), PHI()))) := rfl
  have e2 : (lam% S(A("CONS"), A("id"), S(A("CONST"), PHI()))) = form "CONS" [.s "id", form "CONST" [.q #[]]] := rfl
  rw [e1, Den_comp2 hd.base, e2, Den_cons reg hd.base]
  simp only [List.mapM_cons, List.mapM_nil, Den_id reg hd.base, Den_const reg hd.base]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
  refine Den_native hd.apndr (by decide) ?_
  simp [Mu.prim, pair, seq]; rfl

theorem Den_cat (a b : List V) : Den defs reg (.s "cat") (.q #[.q a.toArray, .q b.toArray]) = some (.q (a ++ b).toArray) := by
  refine Den_native hd.cat (by decide) ?_
  simp [Mu.prim, pair, seq]; rfl

/-- INSERT cat over sequences with the empty sequence last is their concatenation. -/
theorem insL_cat : ∀ ls : List (List V),
    insL (Den defs reg) (.s "cat") ((ls.map fun l => V.q l.toArray) ++ [.q #[]]) = some (.q ls.flatten.toArray)
  | [] => rfl
  | l :: ls => by
    have ih := insL_cat ls
    cases ls with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, insL, Option.bind_some]
      rw [show (#[] : Array V) = ([] : List V).toArray from rfl, Den_cat hd]
      simp
    | cons m ms =>
      simp only [List.map_cons, List.cons_append] at ih ⊢
      rw [insL, ih, Option.bind_some, Den_cat hd]
      simp

/-- theta:flatten as lambda/base defines it: INSERT cat ∘ theta:append_phi, the concatenation of a list of
sequences. -/
theorem Den_flatten (ls : List (List V)) :
    Den defs reg (.s "theta:flatten") (.q (ls.map fun l => V.q l.toArray).toArray) = some (.q ls.flatten.toArray) := by
  rw [Den_def defs reg hd.flatten]
  have e1 : L.«theta:flatten» = lam% S(A("COMP"), S(A("INSERT"), A("cat")), A("theta:append_phi")) := rfl
  rw [e1, Den_comp2 hd.base, Den_append_phi hd, Option.bind_some]
  exact (Den_insert defs reg hd.insert (.s "cat") _).trans (insL_cat hd ls)

/-- theta:keep_eq as lambda/base defines it, on ⟨⟨x, y⟩, acc⟩: the pair before acc where x equals y, else acc. -/
theorem Den_keep_eq (x y : Obj) (acc : List Obj) :
    Den defs reg (.s "theta:keep_eq") (.q #[(Obj.q [x, y]).toV, (Obj.q acc).toV]) =
      some (Obj.q (if Obj.beq x y then Obj.q [x, y] :: acc else acc)).toV := by
  show Den defs reg (.s "theta:keep_eq") (Obj.q [Obj.q [x, y], Obj.q acc]).toV = _
  rw [Den_def defs reg hd.keep_eq]
  have e1 : L.«theta:keep_eq» = lam% S(A("COND"), S(A("COMP"), A("eq"), N(1)), A("apndl"), N(2)) := rfl
  rw [e1, Den_cond' hd.base, Den_comp2 hd.base, Den_sel]
  have h1 : (select (m := Except String) 1 (Obj.q [Obj.q [x, y], Obj.q acc]).toV).toOption = some (Obj.q [x, y]).toV := by
    simp [select]
  rw [h1, Option.bind_some, Den_eq hd, Option.bind_some]
  cases hb : Obj.beq x y
  · have h2 : (select (m := Except String) 2 (Obj.q [Obj.q [x, y], Obj.q acc]).toV).toOption = some (Obj.q acc).toV := by
      simp [select]
    simp only [toV_tv, Mu.tv, isT, Bool.false_eq_true, ite_false]
    rw [Den_sel, h2]; rfl
  · simp only [toV_tv, Mu.tv, isT, ite_true]
    exact Den_apndl hd _ _

/-- INSERT theta:keep_eq over x paired with each of ys, the empty sequence last: the pairs whose members are equal. -/
theorem insL_keep_eq (x : Obj) : ∀ ys : List Obj,
    insL (Den defs reg) (.s "theta:keep_eq") ((ys.map fun y => (Obj.q [x, y]).toV) ++ [.q #[]]) =
      some (Obj.q ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y])).toV
  | [] => rfl
  | y :: ys => by
    have ih := insL_keep_eq x ys
    have hcons : ((y :: ys).map fun y => (Obj.q [x, y]).toV) ++ [V.q #[]] =
        (Obj.q [x, y]).toV :: ((ys.map fun y => (Obj.q [x, y]).toV) ++ [V.q #[]]) := rfl
    obtain ⟨z, zs, hz⟩ : ∃ z zs, (ys.map fun y => (Obj.q [x, y]).toV) ++ [V.q #[]] = z :: zs := by
      cases ys <;> exact ⟨_, _, rfl⟩
    rw [hcons, hz, insL, ← hz, ih, Option.bind_some, Den_keep_eq hd]
    cases hb : Obj.beq x y <;> simp [hb]

omit hd in
theorem filter_isEmpty {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).isEmpty = !l.any p
  | [] => rfl
  | a :: l => by
    simp only [List.filter_cons, List.any_cons]
    cases p a <;> simp [filter_isEmpty p l]

/-- theta:member as lambda/base defines it: not ∘ null ∘ theta:filter_eq ∘ distl, whether x is among ys. -/
theorem Den_member (x : Obj) (ys : List Obj) :
    Den defs reg (.s "theta:member") (Obj.q [x, .q ys]).toV = some (tv (ys.any (Obj.beq x))).toV := by
  rw [Den_def defs reg hd.member]
  have e1 : L.«theta:member» = form "COMP" [.s "not", .s "null", .s "theta:filter_eq", .s "distl"] := rfl
  rw [e1, Den_comp_cons hd.base.comp, Den_comp_cons hd.base.comp, Den_comp_cons hd.base.comp,
    Den_comp_single hd.base.comp, Den_distl hd, Option.bind_some, Den_def defs reg hd.filter_eq]
  have e2 : L.«theta:filter_eq» = lam% S(A("COMP"), S(A("INSERT"), A("theta:keep_eq")), A("theta:append_phi")) := rfl
  rw [e2, Den_comp2 hd.base]
  simp only [toV_q, List.map_map]
  rw [Den_append_phi hd, Option.bind_some, Den_insert defs reg hd.insert]
  rw [show (Obj.toV ∘ fun z => Obj.q [x, z]) = fun z => (Obj.q [x, z]).toV from rfl, insL_keep_eq hd x ys,
    Option.bind_some, Den_null hd, Option.bind_some, Den_not hd, List.isEmpty_map, filter_isEmpty]
  simp

omit hd in
theorem mapM_seq (xs : List Obj) (ls : List (List Obj)) (h : xs.mapM Obj.seq? = some ls) : xs = ls.map Obj.q := by
  induction xs generalizing ls with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases x with
    | q ys =>
      cases hm : xs.mapM Obj.seq? with
      | none => simp [Obj.seq?, hm] at h
      | some ms =>
        simp [Obj.seq?, hm] at h
        subst h
        rw [ih ms hm]; rfl
    | _ => simp [Obj.seq?] at h

/-- theta:flatten answers the core's concat. -/
theorem Den_concat (ls : List (List Obj)) :
    Den defs reg (.s "theta:flatten") (Obj.q (ls.map Obj.q)).toV = some (Obj.q ls.flatten).toV := by
  have := Den_flatten (reg := reg) hd (ls.map (·.map Obj.toV))
  simp only [List.map_map, Function.comp_def] at this
  simp only [toV_q, List.map_map, Function.comp_def, toV_q, List.map_flatten]
  exact this

/-- A definition the core leaves to the mu answers under the mu what the core's run of it answers. -/
theorem den_given (p : String) (hg : givenNames.contains p = true) (x v : Obj) (h : givenPrim p x = some v) :
    Den defs reg (givenV p) x.toV = some v.toV := by
  simp only [givenPrim] at h
  cases hw : den coreTable (fun _ => none) givenFuel (givenV p) x.toV with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw, Option.bind_some] at h
    rw [Obj.toV_ofV? h]
    exact Den_reg defs reg (hd.given p hg _ w hw)

omit hd in
theorem mapM_length {α β : Type} (g : α → Option β) : ∀ (xs : List α) (bs : List β), xs.mapM g = some bs →
    xs.length = bs.length
  | [], bs, h => by simp at h; subst h; rfl
  | x :: xs, bs, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | none => rw [hx] at h; cases h
    | some b =>
      cases hxs : xs.mapM g with
      | none => rw [hx, hxs] at h; cases h
      | some cs =>
        rw [hx, hxs] at h
        simp at h; subst h
        simp [mapM_length g xs cs hxs]

omit hd in
theorem isT_toV (b : Obj) : isT b.toV = holds (some b) := by
  match b with
  | .a "T" => rfl
  | .a s =>
    by_cases hs : s = "T"
    · subst hs; rfl
    · simp [Obj.toV, isT, holds, hs]
  | .n _ => rfl
  | .q _ => rfl

omit hd in
theorem select_toV (k : Nat) (xs : List Obj) (v : Obj) (hk : k ≠ 0) (h : xs[k - 1]? = some v) :
    (select (m := Except String) (k : Int) (Obj.q xs).toV).toOption = some v.toV := by
  have hl : k - 1 < xs.length := (List.getElem?_eq_some_iff.mp h).1
  have hv : xs[k - 1] = v := (List.getElem?_eq_some_iff.mp h).2
  have h1 : ¬ ((k : Int) < 1 || (k : Int) > (xs.map Obj.toV).toArray.size) = true := by
    simp; omega
  have h2 : ((k : Int) - 1).toNat = k - 1 := by omega
  simp only [toV_q, select, pure_bind]
  simp only [h1, Bool.false_eq_true, ite_false]
  simp [h2, hl, hv, Except.toOption]
  rfl

omit hd in
/-- Each member of a filter, under COND p [id] φ̄: itself alone where p answers T, nothing otherwise. -/
theorem flatten_filter (xs bs : List Obj) (hl : xs.length = bs.length) :
    (((xs.zip bs).filter fun yb => holds (some yb.2)).map (·.1)).map Obj.toV =
      ((xs.zip bs).map fun yb => if holds (some yb.2) then [yb.1.toV] else []).flatten := by
  induction xs generalizing bs with
  | nil => rfl
  | cons y ys ih =>
    cases bs with
    | nil => cases hl
    | cons b bs =>
      simp only [List.zip_cons_cons, List.filter_cons, List.map_cons, List.flatten_cons]
      have := ih bs (by simpa using hl)
      cases holds (some b) <;> simp [this]

/-! ### Iteration as a counted WHILE -/

theorem Den_K (c x : V) : Den defs reg (.q #[.s "CONST", c]) x = some c := by
  rw [show V.q #[V.s "CONST", c] = form "CONST" [c] from rfl]; exact Den_const reg hd.base c x

theorem Den_cons2 (f g x : V) : Den defs reg (.q #[.s "CONS", f, g]) x =
    (Den defs reg f x).bind fun a => (Den defs reg g x).map fun b => .q #[a, b] := by
  rw [show V.q #[V.s "CONS", f, g] = form "CONS" [f, g] from rfl, Den_cons reg hd.base]
  simp only [List.mapM_cons, List.mapM_nil]
  cases Den defs reg f x <;> cases Den defs reg g x <;> rfl

omit hd in
theorem Den_sel1 (a b : V) : Den defs reg (.n 1) (.q #[a, b]) = some a := by
  rw [Den_sel]; rfl
omit hd in
theorem Den_sel2 (a b : V) : Den defs reg (.n 2) (.q #[a, b]) = some b := by
  rw [Den_sel]; rfl

theorem Den_iterTest (n i : Nat) (xv : V) :
    Den defs reg (Form.toV.iterTest n) (.q #[.n i, xv]) = some (tv (decide (i < n))).toV := by
  unfold Form.toV.iterTest
  rw [Den_comp2 hd.base, Den_cons2 hd, Den_K hd, Den_sel1]
  simp only [Option.bind_some, Option.map_some]
  have := Den_gt_n hd (reg := reg) n i
  simpa [toV_q] using this

theorem Den_iterStep (fv : V) (i : Nat) (hi : i + 1 < 2 ^ 63) (x u : Obj) (hf : Den defs reg fv x.toV = some u.toV) :
    Den defs reg (Form.toV.iterStep fv) (Obj.q [.n i, x]).toV = some (Obj.q [.n (i + 1), u]).toV := by
  unfold Form.toV.iterStep
  have hp := Den_plus_n hd (reg := reg) i 1 hi
  simp only [toV_q, List.map_cons, List.map_nil] at hp ⊢
  rw [Den_cons2 hd, Den_comp2 hd.base, Den_cons2 hd, Den_sel1, Den_K hd, Den_comp2 hd.base, Den_sel2]
  simp only [Option.bind_some, Option.map_some]
  rw [show V.q #[(Obj.n i).toV, V.n 1] = V.q #[(Obj.n i).toV, (Obj.n 1).toV] from rfl, hp, hf]
  rfl

/-- The counted loop runs the form as many times as the count is below n. -/
theorem Den_iterLoop (fv : V) (f : Form) (n : Nat) (hn : n < 2 ^ 63)
    (hf : ∀ x u, Fits f x → evF f x = some u → Den defs reg fv x.toV = some u.toV) :
    ∀ (m i : Nat) (x v : Obj), i + m = n → (∀ k < m, ∀ u, evF (.iter k f) x = some u → Fits f u) →
      evF (.iter m f) x = some v →
      Den defs reg (.q #[.s "WHILE", Form.toV.iterTest n, Form.toV.iterStep fv]) (Obj.q [.n i, x]).toV =
        some (Obj.q [.n n, v]).toV
  | 0, i, x, v, hi, _, h => by
    rw [evF_iter0] at h; injection h with h; subst h
    have : i = n := by omega
    subst this
    rw [show V.q #[V.s "WHILE", Form.toV.iterTest i, Form.toV.iterStep fv] =
      form "WHILE" [Form.toV.iterTest i, Form.toV.iterStep fv] from rfl, Den_while defs reg hd.while_]
    simp only [toV_q, List.map_cons, List.map_nil]
    rw [show (Obj.n i).toV = V.n i from rfl, Den_iterTest hd, Option.bind_some, isT_toV, holds_tv]
    simp
  | m + 1, i, x, v, hi, hfit, h => by
    rw [iter_succ'] at h
    cases hfx : evF f x with
    | none => rw [hfx] at h; cases h
    | some u =>
      rw [hfx, Option.bind_some] at h
      have hx : Fits f x := hfit 0 (Nat.succ_pos m) x (evF_iter0 f x)
      have hfu : ∀ k < m, ∀ w, evF (.iter k f) u = some w → Fits f w := fun k hk w hw =>
        hfit (k + 1) (Nat.succ_lt_succ hk) w (by rw [iter_succ', hfx, Option.bind_some]; exact hw)
      have hstep := Den_iterStep hd fv i (by omega) x u (hf x u hx hfx)
      have hrest := Den_iterLoop fv f n hn hf m (i + 1) u v (by omega) hfu h
      rw [show V.q #[V.s "WHILE", Form.toV.iterTest n, Form.toV.iterStep fv] =
        form "WHILE" [Form.toV.iterTest n, Form.toV.iterStep fv] from rfl, Den_while defs reg hd.while_]
      have ht := Den_iterTest hd (reg := reg) n i x.toV
      simp only [toV_q, List.map_cons, List.map_nil] at hstep hrest ⊢
      rw [show (Obj.n i).toV = V.n i from rfl, ht, Option.bind_some, isT_toV, holds_tv]
      simp only [show decide (i < n) = true from decide_eq_true (by omega), ↓reduceIte]
      rw [show (Obj.n i).toV = V.n i from rfl] at hstep
      rw [hstep, Option.bind_some]
      exact hrest

omit hd in
/-- Insert under the mu folds from the right as the core's insert does, wherever each application of its form does. -/
theorem insO_den (g : Obj → Option Obj) (fv : V) (hg : ∀ y w, g y = some w → Den defs reg fv y.toV = some w.toV) :
    ∀ (xs : List Obj) (v : Obj), insO g xs = some v → insL (Den defs reg) fv (xs.map Obj.toV) = some v.toV
  | [], v, h => by simp [insO] at h
  | [x], v, h => by simp only [insO, Option.some.injEq] at h; subst h; rfl
  | x :: y :: l, v, h => by
    simp only [insO] at h
    cases hy : insO g (y :: l) with
    | none => rw [hy] at h; cases h
    | some acc =>
      rw [hy, Option.bind_some] at h
      have ih := insO_den g fv hg (y :: l) acc hy
      simp only [List.map_cons] at ih ⊢
      rw [insL, ih, Option.bind_some]
      have := hg _ _ h
      simpa [Obj.toV, Obj.toVL] using this

end prims

section bridge
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- Each primitive the core names answers under the mu, through lambda/base where it is lambda's, as the core's
primitive does. -/
theorem bridge_prim (p : String) (hdd : p = "dedup" → DedupSpec defs reg) (x v : Obj) (hfit : Fits (.prim p) x)
    (h : prim p x = some v) :
    Den defs reg (primV p) x.toV = some v.toV := by
  by_cases hq : p = "value:text_add"
  · subst hq
    have hp : prim "value:text_add" x = givenPrim "value:text_add" x := by
      cases x <;> simp [prim, givenNames]
    exact den_given hd.toBaseDefs "value:text_add" (by decide) x v (hp ▸ h)
  rw [primV_of hq]
  unfold prim at h
  split at h
  · injection h with h; subst h; exact Den_tl hd.toBaseDefs _ _
  · injection h with h; subst h; exact Den_eq hd.toBaseDefs _ _
  · injection h with h; subst h; exact Den_not hd.toBaseDefs true
  · injection h with h; subst h; exact Den_not hd.toBaseDefs false
  · injection h with h; subst h; exact Den_and hd.toBaseDefs true true
  · injection h with h; subst h; exact Den_and hd.toBaseDefs true false
  · injection h with h; subst h; exact Den_and hd.toBaseDefs false true
  · injection h with h; subst h; exact Den_and hd.toBaseDefs false false
  · injection h with h; subst h; exact Den_distl hd.toBaseDefs _ _
  · injection h with h; subst h; exact Den_distr hd.toBaseDefs _ _
  · rename_i xs
    cases hm : xs.mapM Obj.seq? with
    | none => rw [hm] at h; cases h
    | some ls =>
      rw [hm, Option.map_some] at h
      injection h with h; subst h
      rw [mapM_seq xs ls hm]
      exact Den_concat hd.toBaseDefs ls
  · injection h with h; subst h; exact Den_member hd.toBaseDefs _ _
  · injection h with h; subst h; exact Den_apndl hd.toBaseDefs _ _
  · injection h with h; subst h; exact Den_id' hd.toBaseDefs _
  · injection h with h; subst h; exact Den_null hd.toBaseDefs []
  · injection h with h; subst h; exact Den_null hd.toBaseDefs (_ :: _)
  · injection h with h; subst h; exact hdd rfl _ (hfit rfl _ rfl)
  · injection h with h; subst h; exact Den_length hd.toBaseDefs _
  · injection h with h; subst h; exact Den_gt_a hd.toBaseDefs _ _
  · injection h with h; subst h; exact Den_gt_n hd.toBaseDefs _ _
  · split at h
    · injection h with h; subst h; exact Den_plus_n hd.toBaseDefs _ _ (by assumption)
    · cases h
  · split at h
    · injection h with h; subst h; exact Den_times_n hd.toBaseDefs _ _ (by assumption)
    · cases h
  · injection h with h; subst h; exact Den_chars_obj hd.toBaseDefs _
  · exact Den_reg defs reg (hd.keyedD x v h)
  · exact Den_reg defs reg (hd.atKeyD x v h)
  · exact Den_reg defs reg (hd.hasKeyD x v h)
  · split at h
    · rename_i hg
      have hp : primName p = p := by
        unfold primName
        split <;> first | rfl | simp [givenNames] at hg
      have hv : givenV p = .s p := by
        unfold givenV; split
        · exact absurd rfl hq
        · rfl
      rw [hp, ← hv]
      exact den_given hd.toBaseDefs p hg x v h
    · cases h

/-- The mu answers every form the core compiles as evF does: the core's theorems are theorems about lambda. A form
that applies dedup needs DedupSpec and a run that applies it only to lists of fewer than 2^63 - 1 members (Fits); bridge_pure is the
case of a form that applies none. -/
theorem bridge : ∀ (f : Form), (f.usesDedup → DedupSpec defs reg) → ∀ (x v : Obj), Fits f x → evF f x = some v →
    Den defs reg f.toV x.toV = some v.toV := by
  intro f
  induction f with
  | prim p =>
    intro hdd x v hfit h; simp only [Form.toV]
    exact bridge_prim hd p (fun e => hdd (by simp [Form.usesDedup, e])) x v hfit h
  | sel k =>
    intro _ x v _ h
    cases x with
    | q xs =>
      by_cases hk : k = 0
      · subst hk; rw [evF_sel0] at h; cases h
      · simp only [evF, hk, ite_false] at h
        simp only [Form.toV]
        rw [Den_sel]
        exact select_toV k xs v hk h
    | a _ => cases h
    | n _ => cases h
  | const c =>
    intro _ x v _ h
    injection h with h; subst h
    simp only [Form.toV]
    exact Den_const reg hd.base _ _
  | comp f g ihf ihg =>
    intro hdd x v hfit h
    have hf' : f.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    have hg' : g.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    rw [evF_comp] at h
    cases hg : evF g x with
    | none => rw [hg] at h; cases h
    | some u =>
      rw [hg, Option.bind_some] at h
      simp only [Form.toV]
      rw [Den_comp2 hd.base, ihg hg' x u hfit.1 hg, Option.bind_some, ihf hf' u v (hfit.2 u hg) h]
  | pair f g ihf ihg =>
    intro hdd x v hfit h
    have hf' : f.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    have hg' : g.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    rw [evF_pair] at h
    cases hf : evF f x with
    | none => rw [hf] at h; cases h
    | some u =>
      cases hg : evF g x with
      | none => rw [hf, hg] at h; cases h
      | some w =>
        rw [hf, hg] at h
        injection h with h; subst h
        simp only [Form.toV]
        rw [show V.q #[V.s "CONS", f.toV, g.toV] = form "CONS" [f.toV, g.toV] from rfl, Den_cons reg hd.base]
        simp [ihf hf' x u hfit.1 hf, ihg hg' x w hfit.2 hg]
  | alpha f ih =>
    intro hdd x v hfit h
    have hf' : f.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    cases x with
    | q xs =>
      rw [evF_alpha] at h
      cases hm : xs.mapM (evF f) with
      | none => rw [hm] at h; cases h
      | some vs =>
        rw [hm, Option.map_some] at h
        injection h with h; subst h
        simp only [Form.toV, toV_q]
        rw [show V.q #[V.s "ALPHA", f.toV] = form "ALPHA" [f.toV] from rfl, Den_alpha defs reg hd.base.alpha]
        have hl : ∀ (ys bs : List Obj), (∀ y ∈ ys, Fits f y) → ys.mapM (evF f) = some bs →
            (ys.map Obj.toV).mapM (Den defs reg f.toV) = some (bs.map Obj.toV) := by
          intro ys
          induction ys with
          | nil => intro bs _ hb; simp at hb; subst hb; rfl
          | cons y ys ihl =>
            intro bs hfy hb
            rw [List.mapM_cons] at hb
            cases hy : evF f y with
            | none => rw [hy] at hb; cases hb
            | some b =>
              cases hys : ys.mapM (evF f) with
              | none => rw [hy, hys] at hb; cases hb
              | some cs =>
                rw [hy, hys] at hb
                simp at hb; subst hb
                simp [List.mapM_cons, ih hf' y b (hfy y (by simp)) hy,
                  ihl cs (fun z hz => hfy z (by simp [hz])) hys]
        simp [hl xs vs (hfit xs rfl) hm]
    | a _ => cases h
    | n _ => cases h
  | filter p ih =>
    intro hdd x v hfit h
    have hp' : p.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    cases x with
    | q xs =>
      rw [evF_filter_def] at h
      cases hm : xs.mapM (evF p) with
      | none => rw [hm] at h; cases h
      | some bs =>
        rw [hm, Option.map_some] at h
        injection h with h; subst h
        have hl : xs.length = bs.length := mapM_length (evF p) xs bs hm
        let body : V := .q #[.s "COND", p.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]
        have hbody : ∀ y b, Fits p y → evF p y = some b →
            Den defs reg body y.toV = some (.q (if holds (some b) then [y.toV] else []).toArray) := by
          intro y b hy hb
          rw [Den_cond' hd.base, ih hp' y b hy hb, Option.bind_some, isT_toV]
          cases holds (some b)
          · exact Den_const reg hd.base _ _
          · rw [show V.q #[V.s "CONS", V.s "id"] = form "CONS" [.s "id"] from rfl, Den_cons reg hd.base]
            simp [Den_id reg hd.base]
        have hmap : ∀ (ys : List Obj) (cs : List Obj), (∀ y ∈ ys, Fits p y) → ys.mapM (evF p) = some cs →
            (ys.map Obj.toV).mapM (Den defs reg body) =
              some ((ys.zip cs).map fun yb => V.q (if holds (some yb.2) then [yb.1.toV] else []).toArray) := by
          intro ys
          induction ys with
          | nil => intro cs _ hc; simp at hc; subst hc; rfl
          | cons y ys ihy =>
            intro cs hfy hc
            rw [List.mapM_cons] at hc
            cases hy : evF p y with
            | none => rw [hy] at hc; cases hc
            | some b =>
              cases hys : ys.mapM (evF p) with
              | none => rw [hy, hys] at hc; cases hc
              | some ds =>
                rw [hy, hys] at hc
                simp at hc; subst hc
                simp [List.mapM_cons, hbody y b (hfy y (by simp)) hy,
                  ihy ds (fun z hz => hfy z (by simp [hz])) hys]
        simp only [Form.toV, toV_q]
        rw [Den_comp2 hd.base, show V.q #[V.s "ALPHA", body] = form "ALPHA" [body] from rfl,
          Den_alpha defs reg hd.base.alpha, List.toList_toArray, hmap xs bs (hfit xs rfl) hm, Option.map_some,
          Option.bind_some]
        have hf := Den_flatten (reg := reg) hd.toBaseDefs
          ((xs.zip bs).map fun yb => if holds (some yb.2) then [yb.1.toV] else [])
        simp only [List.map_map, Function.comp_def] at hf
        rw [hf, flatten_filter xs bs hl]
    | a _ => cases h
    | n _ => cases h
  | cond p f g ihp ihf ihg =>
    intro hdd x v hfit h
    have hp' : p.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    have hf' : f.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    have hg' : g.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    simp only [Form.toV]
    rw [Den_cond' hd.base]
    cases hp : evF p x with
    | none => simp [evF, hp] at h
    | some t =>
      rw [ihp hp' x t hfit.1 hp, Option.bind_some, isT_toV]
      by_cases hT : t = T
      · subst hT
        rw [evF_cond_T _ _ _ _ hp] at h
        exact ihf hf' x v (hfit.2.1 hp) h
      · by_cases hF : t = F
        · subst hF
          rw [evF_cond_F _ _ _ _ hp] at h
          exact ihg hg' x v (hfit.2.2 hp) h
        · exfalso
          rcases t with s | k | l
          · have h1 : s ≠ "T" := fun e => hT (by rw [e]; rfl)
            have h2 : s ≠ "F" := fun e => hF (by rw [e]; rfl)
            simp [evF, hp, h1, h2] at h
          · simp [evF, hp] at h
          · simp [evF, hp] at h
  | iter n f ih =>
    intro hdd
    have hf' : f.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    clear hdd
    by_cases hn : n < 2 ^ 63
    · intro x v hfit h
      simp only [Form.toV, hn, ite_true, Form.toV.iterLoop]
      rw [Den_comp2 hd.base, Den_comp2 hd.base, Den_cons2 hd.toBaseDefs, Den_K hd.toBaseDefs, Den_id reg hd.base]
      simp only [Option.bind_some, Option.map_some]
      have hw := Den_iterLoop hd.toBaseDefs f.toV f n hn (fun y u hy hu => ih hf' y u hy hu) n 0 x v (by omega) hfit h
      rw [show V.q #[V.n 0, x.toV] = (Obj.q [.n 0, x]).toV from rfl, hw, Option.bind_some,
        show (Obj.q [.n n, v]).toV = V.q #[(Obj.n n).toV, v.toV] from rfl, Den_sel2]
    simp only [Form.toV, hn, ite_false]
    clear hn
    induction n with
    | zero =>
      intro x v _ h
      rw [evF_iter0] at h; injection h with h; subst h
      simp only [Form.toV.iterV]
      exact Den_id reg hd.base _
    | succ n ihn =>
      intro x v hfit h
      rw [iter_succ'] at h
      cases hf : evF f x with
      | none => rw [hf] at h; cases h
      | some u =>
        rw [hf, Option.bind_some] at h
        have hfx : Fits f x := hfit 0 (Nat.succ_pos n) x (evF_iter0 f x)
        have hfu : Fits (.iter n f) u := fun k hk w hw =>
          hfit (k + 1) (Nat.succ_lt_succ hk) w (by rw [iter_succ', hf, Option.bind_some]; exact hw)
        have ihn' := ihn u v hfu h
        rw [Form.toV.iterV, Den_comp2 hd.base, ih hf' x u hfx hf, Option.bind_some]
        exact ihn'
  | insert f ih =>
    intro hdd x v hfit h
    have hf' : f.usesDedup → DedupSpec defs reg := fun u => hdd (by simp [Form.usesDedup, u])
    cases x with
    | q xs =>
      simp only [Form.toV, toV_q]
      rw [show V.q #[V.s "INSERT", f.toV] = form "INSERT" [f.toV] from rfl, Den_insert defs reg hd.insert]
      exact insO_den (evF f) f.toV (fun y w hy => ih hf' y w (hfit y) hy) xs v (by simpa only [evF] using h)
    | a _ => cases h
    | n _ => cases h

omit hd in
/-- A form that applies no dedup fits every input. -/
theorem fits_pure : ∀ (f : Form), f.usesDedup = false → ∀ x, Fits f x := by
  intro f
  induction f with
  | prim p =>
    intro hu x e
    subst e
    simp [Form.usesDedup] at hu
  | sel _ => intro _ _; trivial
  | const _ => intro _ _; trivial
  | comp f g ihf ihg =>
    intro hu x
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    exact ⟨ihg hu.2 x, fun u _ => ihf hu.1 u⟩
  | pair f g ihf ihg =>
    intro hu x
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    exact ⟨ihf hu.1 x, ihg hu.2 x⟩
  | alpha f ih =>
    intro hu x xs _ y _
    exact ih (by simpa [Form.usesDedup] using hu) y
  | filter p ih =>
    intro hu x xs _ y _
    exact ih (by simpa [Form.usesDedup] using hu) y
  | cond p f g ihp ihf ihg =>
    intro hu x
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    exact ⟨ihp hu.1.1 x, fun _ => ihf hu.1.2 x, fun _ => ihg hu.2 x⟩
  | iter n f ih =>
    intro hu x k _ u _
    exact ih (by simpa [Form.usesDedup] using hu) u
  | insert f ih =>
    intro hu _ y
    exact ih (by simpa [Form.usesDedup] using hu) y

/-- bridge for a form that applies no dedup: no hypothesis on theta:dedup or on the run. -/
theorem bridge_pure (f : Form) (hu : f.usesDedup = false) (x v : Obj) (h : evF f x = some v) :
    Den defs reg f.toV x.toV = some v.toV :=
  bridge hd f (fun u => by rw [hu] at u; cases u) x v (fits_pure f hu x) h

end bridge

/-! ## The core's compiled forms under the mu -/

theorem catF_noDedup : ∀ fs : List Form, (∀ f ∈ fs, f.usesDedup = false) → (catF fs).usesDedup = false
  | [], _ => rfl
  | f :: fs, h => by
    simp [catF, Form.usesDedup, h f (by simp), catF_noDedup fs (fun g hg => h g (by simp [hg]))]

theorem testF_noDedup : ∀ ks : List Nat, (testF ks).usesDedup = false
  | [] => rfl
  | k :: ks => by simp [testF, and2, agreeAt, Form.usesDedup, testF_noDedup ks]

theorem keyF_noDedup : ∀ ks : List Nat, (keyF ks).usesDedup = false
  | [] => rfl
  | k :: ks => by simp [keyF, Form.usesDedup, keyF_noDedup ks]

theorem keyForm_noDedup (ks : List Nat) : (keyForm ks).usesDedup = false := by
  unfold keyForm; split
  · rfl
  · exact keyF_noDedup _

theorem rowsF_noDedup (ft : String) : (rowsF ft).usesDedup = false := rfl

theorem colF_noDedup (ft : String) (k : Nat) : (colF ft k).usesDedup = false := rfl

theorem compileMC_noDedup (plays : List (String × Nat)) (ft : String) (k : Nat) :
    (compileMC plays ft k).usesDedup = false := by
  have : (catF (plays.map fun (f, p) => colF f p)).usesDedup = false :=
    catF_noDedup _ (by intro f hf; obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hf; rfl)
  simp [compileMC, Form.usesDedup, this, colF_noDedup]

namespace JoinForm

theorem listF_noDedup : ∀ fs : List Form, (∀ f ∈ fs, f.usesDedup = false) → (listF fs).usesDedup = false
  | [], _ => rfl
  | f :: fs, h => by
    simp [listF, Form.usesDedup, h f (by simp), listF_noDedup fs (fun g hg => h g (by simp [hg]))]

theorem srcF_noDedup (s : Src) : (srcF s).usesDedup = false := by cases s <;> rfl

theorem projF_noDedup (S : List Src) : (projF S).usesDedup = false :=
  listF_noDedup _ (by intro f hf; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact srcF_noDedup s)

theorem chkF_noDedup (j : Nat) (c : Chk) : (chkF j c).usesDedup = false := by
  cases c with
  | val c => rfl
  | src s => simp [chkF, eqF, Form.usesDedup, srcF_noDedup, fieldF]
  | fresh => rfl

theorem chksF_noDedup : ∀ (j : Nat) (cs : List Chk), (chksF j cs).usesDedup = false
  | _, [] => rfl
  | j, c :: cs => by simp [chksF, and2, Form.usesDedup, chkF_noDedup, chksF_noDedup (j + 1) cs]

theorem jtestF_noDedup (n : Nat) (cs : List Chk) : (JoinForm.testF n cs).usesDedup = false := by
  simp [JoinForm.testF, eqF, Form.usesDedup, chksF_noDedup]

theorem selsF_noDedup (L : List (Nat × Nat)) (sel : Nat × Nat → Nat) :
    (listF (L.map fun p => Form.sel (sel p + 1))).usesDedup = false :=
  listF_noDedup _ (by intro f hf; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf; rfl)

/-- The semi-join before a said leg adds no dedup to the facts it filters. -/
theorem keyedF_usesDedup (cs : List Chk) (facts : Form) : (keyedF cs facts).usesDedup = facts.usesDedup := by
  unfold keyedF
  split <;> simp [Form.usesDedup, rowKeyF, factKeyF, selsF_noDedup _ (fun p => p.2), selsF_noDedup _ (fun p => p.1)]

/-- Keeping the rows whose key is, or is not, some fact's applies no dedup, by key or by membership. -/
theorem keepF_noDedup (said : Bool) (cs : List Chk) : (keepF said cs).usesDedup = false := by
  have hm : (keepMemberF said cs).usesDedup = false := by
    cases said <;> simp [keepMemberF, keepTest, rowKeyF, factKeyF, Form.usesDedup,
      selsF_noDedup _ (fun p => p.2), selsF_noDedup _ (fun p => p.1)]
  have hk : (keepKeyedF said cs).usesDedup = false := by
    cases said <;> simp [keepKeyedF, keepTest, factIndexF, rowKeyF, factKeyF, Form.usesDedup,
      selsF_noDedup _ (fun p => p.2), selsF_noDedup _ (fun p => p.1)]
  unfold keepF
  split <;> simp [Form.usesDedup, hm, hk, byKeyF, Compare.andF, Compare.gtF]

/-- A said leg's pairs apply no dedup, by key or by membership. -/
theorem legPairsF_noDedup (cs : List Chk) : (legPairsF cs).usesDedup = false := by
  unfold legPairsF
  split <;> simp [Form.usesDedup, pairs2F, byKeyF, Compare.andF, Compare.gtF, pairsKeyedF, factIndexF,
    keyedF_usesDedup, rowKeyF,
    factKeyF, selsF_noDedup _ (fun p => p.2), selsF_noDedup _ (fun p => p.1)]

theorem legNegF_noDedup (ft : String) (n : Nat) (cs : List Chk) : (legNegF ft n cs).usesDedup = false := by
  simp [legNegF, legOnF, factOkF, Form.usesDedup, keepF_noDedup, jtestF_noDedup, rowsF_noDedup]

theorem legSemiF_noDedup (ft : String) (n : Nat) (cs : List Chk) : (legSemiF ft n cs).usesDedup = false := by
  simp [legSemiF, legOnF, factOkF, Form.usesDedup, keepF_noDedup, jtestF_noDedup, rowsF_noDedup]

theorem legForm_noDedup (B : List Nat) (l : Join.Leg) : (legForm B l).usesDedup = false := by
  unfold legForm
  split
  · simp [legNegF_noDedup, Form.usesDedup]
  · split <;> simp [legSemiF_noDedup, legPosF, legPairsF_noDedup, legOnF, factOkF, Form.usesDedup, jtestF_noDedup,
      projF_noDedup, rowsF_noDedup]

theorem legsF_noDedup : ∀ (B : List Nat) (legs : List Join.Leg), (legsF B legs).usesDedup = false
  | _, [] => rfl
  | B, l :: ls => by simp [legsF, Form.usesDedup, legForm_noDedup, legsF_noDedup (nextB B l) ls]

theorem outF_noDedup (B : List Nat) : ∀ (out : List Join.Arg) (fs : List Form), out.mapM (outF B) = some fs →
    ∀ f ∈ fs, f.usesDedup = false
  | [], fs, h => by simp at h; subst h; simp
  | a :: out, fs, h => by
    simp only [List.mapM_cons] at h
    cases ha : outF B a with
    | none => rw [ha] at h; simp at h
    | some g =>
      cases hm : out.mapM (outF B) with
      | none => rw [ha, hm] at h; simp at h
      | some gs =>
        rw [ha, hm] at h
        simp at h
        subst h
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · cases a with
          | val c => simp [outF] at ha; subst ha; rfl
          | var i =>
            simp only [outF] at ha
            obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp ha
            rfl
        · exact outF_noDedup B out gs hm f hf

theorem holdsF_noDedup (op : Join.Op) : (Compare.holdsF op).usesDedup = false := by cases op <;> decide

/-- An argument's form reads a value or a column: no dedup. -/
theorem outF_noDedup1 (B : List Nat) (a : Join.Arg) (f : Form) (h : outF B a = some f) : f.usesDedup = false :=
  outF_noDedup B [a] [f] (by simp [h]) f (by simp)

/-- What a shape says is read of a text: no dedup. -/
theorem shape_noDedup : ∀ s : DataTypes.Shape, s.form.usesDedup = false
  | .digits n => by unfold DataTypes.Shape.form; split <;> rfl
  | .among _ => rfl
  | .signed _ s => by simp [DataTypes.Shape.form, Form.usesDedup, shape_noDedup s, DataTypes.isOne, DataTypes.oneOf]
  | .cut _ a b => by
    simp [DataTypes.Shape.form, Form.usesDedup, shape_noDedup a, shape_noDedup b, DataTypes.isOne, DataTypes.oneOf,
      DataTypes.cutF, DataTypes.cutStep, DataTypes.uncutF, listF]
  | .maybe _ a b => by
    simp [DataTypes.Shape.form, Form.usesDedup, shape_noDedup a, shape_noDedup b, DataTypes.isOne, DataTypes.oneOf,
      DataTypes.cutF, DataTypes.cutStep, DataTypes.uncutF, listF]
  | .either a b => by simp [DataTypes.Shape.form, Form.usesDedup, shape_noDedup a, shape_noDedup b]

/-- A data type's form reads a value: no dedup. -/
theorem type_noDedup (t : String) : (DataTypes.typeF t).usesDedup = false := by
  unfold DataTypes.typeF
  split
  · simp [Form.usesDedup, shape_noDedup]
  · rfl

theorem cmpF_noDedup (B : List Nat) (c : Join.Comp) : (cmpF B c).usesDedup = false := by
  unfold cmpF
  split
  · rename_i fa fb ha hb
    unfold askF
    split <;> simp [Form.usesDedup, holdsF_noDedup, type_noDedup, outF_noDedup1 B _ _ ha, outF_noDedup1 B _ _ hb]
  · rfl

theorem cmpsF_noDedup (B : List Nat) : ∀ cs : List Join.Comp, (cmpsF B cs).usesDedup = false
  | [] => rfl
  | c :: cs => by simp [cmpsF, Compare.andF, Form.usesDedup, cmpF_noDedup, cmpsF_noDedup B cs]

theorem passF_noDedup (B : List Nat) (cs : List Join.Comp) : (passF B cs).usesDedup = false := by
  unfold passF; split <;> simp [Form.usesDedup, cmpsF_noDedup]

theorem compileJR_noDedup (r : Join.JRule) : (compileJR r).usesDedup = false := by
  unfold compileJR
  split
  · rename_i fs hfs
    simp [Form.usesDedup, listF_noDedup fs (outF_noDedup _ _ _ hfs), legsF_noDedup, passF_noDedup]
  · rfl

end JoinForm

theorem stepF_noDedup (R : List Join.JRule) : (stepF R).usesDedup = false := by
  have : (catF (R.map JoinForm.compileJR)).usesDedup = false :=
    catF_noDedup _ (by intro f hf; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact JoinForm.compileJR_noDedup r)
  simp [stepF, Form.usesDedup, this]

theorem incUC_noDedup (ks : List Nat) : (incUC ks).usesDedup = false := by
  simp [incUC, incG, Form.usesDedup, keyForm_noDedup]

theorem dedupL_length_le : ∀ xs : List Obj, (dedupL xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    have := dedupL_length_le xs
    simp only [dedupL]
    split <;> simp <;> omega

/-- The verdict's run applies dedup to its input and to the keys of what that leaves, neither longer than the input. -/
theorem verdict_fits (kf : Form) (hk : kf.usesDedup = false) (xs : List Obj) (hx : xs.length < 2 ^ 63 - 1) :
    Fits (verdictF kf) (.q xs) := by
  refine ⟨fun _ ys e => by injection e with e; subst e; exact hx, fun u hu => ?_⟩
  rw [evF_prim, prim_dedup] at hu
  injection hu with hu
  subst hu
  refine ⟨⟨⟨⟨fits_pure (.alpha kf) (by simpa [Form.usesDedup] using hk) _, fun w hw _ ys e => ?_⟩,
    fun _ _ e => absurd e (by decide)⟩, fun e => absurd e (by decide)⟩, fun _ _ e => absurd e (by decide)⟩
  subst e
  rw [evF_alpha] at hw
  obtain ⟨zs, hzs, hw⟩ := Option.map_eq_some_iff.mp hw
  injection hw with hw
  subst hw
  have := mapM_length (evF kf) _ _ hzs
  have := dedupL_length_le xs
  omega

/-- A conjunction applies dedup only where its conjuncts do. -/
theorem fits_andAll (x : Obj) : ∀ fs : List Form, (∀ f ∈ fs, Fits f x) → Fits (andAllF fs) x
  | [], _ => trivial
  | f :: fs, h => ⟨⟨h f (by simp), fits_andAll x fs fun g hg => h g (by simp [hg])⟩, fun _ _ e => absurd e (by decide)⟩

/-- A fact type holds no more facts than the population does. -/
theorem ofType_length_le (P : List Fact) (ft : String) : (ofType P ft).length ≤ P.length := by
  simp only [ofType, List.length_map]
  exact List.length_filter_le _ _

/-- A uniqueness constraint's verdict over a population applies dedup to its fact type's facts and to their keys,
neither more than the fact type has. -/
theorem ucv_fits (P : List Fact) (ft : String) (ks : List Nat) (hR : (ofType P ft).length < 2 ^ 63 - 1) :
    Fits (compileUCv ft ks) (popObj P) := by
  have hv := verdict_fits (keyF ks) (keyF_noDedup ks) ((ofType P ft).map row) (by simpa using hR)
  refine ⟨⟨fits_pure _ (rowsF_noDedup ft) _, fun u hu => ?_⟩, fun u hu => ?_⟩
  · rw [rows_correct] at hu
    cases hu
    exact hv.1
  · rw [evF_comp, rows_correct, Option.bind_some] at hu
    exact hv.2 u hu

/-- The rows that hold every spanned position apply no dedup. -/
theorem holdF_noDedup : ∀ ks : List Nat, (holdF ks).usesDedup = false
  | [] => rfl
  | _ :: _ => rfl

theorem holdRowsF_noDedup (ft : String) (ks : List Nat) : (holdRowsF ft ks).usesDedup = false := by
  rw [holdRowsF, Form.usesDedup, holdF_noDedup, rowsF_noDedup]
  rfl

theorem ucViolF_noDedup (ft : String) (ks : List Nat) : (ucViolF ft ks).usesDedup = false := by
  simp [ucViolF, pairsF, Form.usesDedup, testF_noDedup, holdRowsF_noDedup]

/-- An external uniqueness's violations apply no dedup: its join applies none, and neither do the pairs it asks of
the join's rows. -/
theorem xucViolF_noDedup (x : Join.JRule) : (xucViolF x).usesDedup = false := by
  simp [xucViolF, Form.usesDedup, ucViolF_noDedup, JoinForm.compileJR_noDedup x]

theorem exceptF_noDedup : exceptF.usesDedup = false := by simp [exceptF, Form.usesDedup]

theorem subViolF_noDedup (s : Join.JRule × Join.JRule) : (subViolF s).usesDedup = false := by
  simp [subViolF, Form.usesDedup, exceptF_noDedup, JoinForm.compileJR_noDedup s.1, JoinForm.compileJR_noDedup s.2]

/-- A uniqueness constraint's verdict at any arity applies dedup where compileUCv does over the facts of its type that
hold every position it spans, and those are no more than the fact type has. -/
theorem ucVF_fits (P : List Fact) (ft : String) (ks : List Nat) (hR : (ofType P ft).length < 2 ^ 63 - 1) :
    Fits (ucVF ft ks) (popObj P) := by
  have hl : (ofType (keep ft ks P) ft).length < 2 ^ 63 - 1 := by
    rw [ofType_keep]
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hR
  have h := ucv_fits (keep ft ks P) ft ks hl
  have he : evF (holdRowsF ft ks) (popObj P) = evF (rowsF ft) (popObj (keep ft ks P)) := by
    rw [holdRows_correct, rows_correct]
  refine ⟨⟨fits_pure _ (holdRowsF_noDedup ft ks) _, fun u hu => h.1.2 u (he ▸ hu)⟩, fun u hu => h.2 u ?_⟩
  rw [evF_comp] at hu ⊢
  rw [← he]
  exact hu

/-- An external uniqueness's verdict applies dedup where a uniqueness constraint's verdict does over its join's rows, so
only to lists shorter than 2^63 - 1 where its join answers fewer rows than that. -/
theorem xucVF_fits (P : List Fact) (x : Join.JRule) (h : (Join.derive P x).length < 2 ^ 63 - 1) :
    Fits (xucVF x) (popObj P) := by
  refine ⟨fits_pure _ (JoinForm.compileJR_noDedup x) _, fun u hu => ?_⟩
  rw [JoinForm.compileJR_correct] at hu
  cases hu
  exact ucVF_fits _ x.head (xucKs x) (Nat.lt_of_le_of_lt (ofType_length_le _ _) h)

/-- Each fact type a uniqueness constraint of S spans holds fewer than 2^63 - 1 facts of P, and each external
uniqueness's join answers fewer rows than that over P: what validation's dedups need (valid_fits). -/
def VerdictsFit (S : CSchema) (P : List Fact) : Prop :=
  (∀ u ∈ S.ucs, (ofType P u.1).length < 2 ^ 63 - 1) ∧ ∀ x ∈ S.xucs, (Join.derive P x).length < 2 ^ 63 - 1

/-- VerdictsFit, decided. -/
def verdictsFitB (S : CSchema) (P : List Fact) : Bool :=
  (S.ucs.all fun u => decide ((ofType P u.1).length < 2 ^ 63 - 1)) &&
    S.xucs.all fun x => decide ((Join.derive P x).length < 2 ^ 63 - 1)

/-- verdictsFitB decides VerdictsFit, so admission can ask it (Core.admitB). -/
theorem verdictsFitB_iff (S : CSchema) (P : List Fact) : verdictsFitB S P = true ↔ VerdictsFit S P := by
  simp [verdictsFitB, VerdictsFit]

/-- A population of fewer than 2^63 - 1 facts, over which each external uniqueness's join answers fewer rows than that,
fits every verdict. -/
theorem verdictsFit_of_length (S : CSchema) (P : List Fact) (hR : P.length < 2 ^ 63 - 1)
    (hx : ∀ x ∈ S.xucs, (Join.derive P x).length < 2 ^ 63 - 1) : VerdictsFit S P :=
  ⟨fun u _ => Nat.lt_of_le_of_lt (ofType_length_le P u.1) hR, hx⟩

/-- A form over a test's literal facts applies dedup where the form does: the literal facts are a constant. -/
theorem overLits_noDedup (S : CSchema) (q : Join.JRule) {f : Form} (h : f.usesDedup = false) :
    (overLits S q f).usesDedup = false := by
  unfold overLits
  split
  · exact h
  · simp [Form.usesDedup, h, dropLitsF]

/-- Validation applies dedup only to the facts of each fact type a uniqueness constraint spans and to their keys, so
only to lists shorter than 2^63 - 1 where each such fact type holds fewer facts than that. -/
theorem valid_fits (S : CSchema) (P : List Fact) (hR : VerdictsFit S P) : Fits (validF S) (popObj P) := by
  apply fits_andAll
  intro f hf
  rcases List.mem_append.mp hf with hmx | hs
  rotate_left
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
    exact fits_pure _ (by simp [subVF, Form.usesDedup, subViolF_noDedup]) _
  rcases List.mem_append.mp hmx with humt | hx
  · rcases List.mem_append.mp humt with hum | ht
    · rcases List.mem_append.mp hum with hu | hm
      · obtain ⟨u, hmem, rfl⟩ := List.mem_map.mp hu
        exact ucVF_fits P u.1 u.2 (hR.1 u hmem)
      · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hm
        exact fits_pure _ (by simp [Form.usesDedup, compileMC_noDedup]) _
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
      exact fits_pure _ (by simp [Form.usesDedup, overLits_noDedup S q (JoinForm.compileJR_noDedup q)]) _
  · obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hx
    exact xucVF_fits P x (hR.2 x hmem)

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- One write's check under the mu: T exactly when the relation with the fact added satisfies the constraint. -/
theorem incUC_mu (ks : List Nat) (x : List String) (R : List (List String)) (h : InjOn (key ks) R)
    (hx : ∀ k ∈ ks, k < x.length) :
    ∃ b, Den defs reg (incUC ks).toV (incObj ks x R).toV = some (tv b).toV ∧ (b = true ↔ InjOn (key ks) (x :: R)) := by
  obtain ⟨b, hb, hi⟩ := incUC_correct ks x R h hx
  exact ⟨b, bridge_pure hd _ (incUC_noDedup ks) _ _ hb, hi⟩

/-- The verdict over a fact type's relation under the mu, wherever theta:dedup answers as the core's dedup does (as
it does over dedupTable, DedupRuns's dedupSpec), for a relation of fewer than 2^63 - 1 facts: theta:dedup is applied
to the relation and to its keys, neither longer than it (verdict_fits). -/
theorem compileUCr_mu (hdd : DedupSpec defs reg) (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) (hR : (ofType P ft).length < 2 ^ 63 - 1) :
    Den defs reg (compileUCr ks).toV (relObj (ofType P ft)).toV = some (tv (ucSpec P ft ks).isEmpty).toV :=
  bridge hd _ (fun _ => hdd) _ _ (verdict_fits _ (keyForm_noDedup ks) _ (by simpa using hR))
    (compileUCr_correct P ft ks h)

end mu

end Core
