import LambdaHost.Core.Extends
import LambdaHost.Core.KeyedRuns
/-
WHAT THE KEYED LOOKUPS, KEEPING A LIST ONCE AND THE DEFINITIONS THE CORE LEAVES TO THE MU TAKE, AS LAMBDA/BASE WRITES
THEM. The bounds on the core's forms (Core.PrimCost, Core.BuildCost, and what is built on them) ask for a bound pk on
the steps of these definitions (KeyedSteps). This file gives one, pkBase, and proves it of every table that extends
lambda/base's definitions (Core.Extends), under any registered functions (keyedSteps_base):

  theta:at_key      14, the key's text (vtK) and the function's own steps: at most 13 more and 7 for each halving that
                    leaves one of the rows' keys (lookup_steps), whatever number of rows it finds
  theta:has_key     4 more than theta:at_key
  theta:keyed       the firsts' texts, one sort, one cut into runs and 213 a row (keyedK)
  theta:dedup       of at most 1024 members, 38 beside 27 a member and 6 for each pair of them; of more, their texts,
                    two sorts and one cut into runs (dedupK)
  a definition the core leaves to the mu, the steps of the mu's run of it over coreTable, counted (givenK): a table that
                    extends coreTable takes the same steps, so the count is exact, and it is no formula in the operand.
-/
namespace Core
open Mu Algebra

/-! ## theta:dedup -/

/-- The most steps theta:dedup_sorted takes at a list. -/
def dedupSortedK (xs : List Obj) : Nat :=
  25 + iotaK xs.length + 28 * xs.length + (xs.map vtK).sum + 2 * sortK xs.length + runsK xs.length

/-- The most steps theta:dedup takes at a list. -/
def dedupK (xs : List Obj) : Nat :=
  if xs.length ≤ 1024 then 38 + 27 * xs.length + 3 * (xs.length * xs.length) else 18 + dedupSortedK xs

theorem runsL_lasts {β : Type} (same : β → β → Bool) (d : β) : ∀ S : List β,
    (DS.runsL same S).map (fun r => r.getLast?.getD d) = DS.lastsL same S
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    have ih := runsL_lasts same d (y :: l)
    have hne := runsL_ne same (y :: l)
    rw [DS.runsL, DS.lastsL]
    split
    · cases hR : DS.runsL same (y :: l) with
      | nil =>
        obtain ⟨_, _, h⟩ := Keyed.runsL_cons same y l
        rw [hR] at h; cases h
      | cons r rs =>
        rw [hR] at ih hne
        obtain ⟨z, r', rfl⟩ := List.exists_cons_of_ne_nil (hne r (by simp)).1
        simp only [DS.consR, List.map_cons, List.getLast?_cons_cons] at ih ⊢
        exact ih
    · rw [List.map_cons, ih]
      rfl

theorem sortK_mono {a b : Nat} (h : a ≤ b) : sortK a ≤ sortK b := by
  have hl : a.log2 ≤ b.log2 := by
    by_cases h0 : a = 0
    · subst h0; simp
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le h0) h)
  have := Nat.mul_le_mul (Nat.add_le_add_right hl 1) (show 636 + 195 * a ≤ 636 + 195 * b by omega)
  unfold sortK
  omega

section dedup
variable {defs : Defs} {reg : Reg} (hd : DedupDefs defs)
include hd

theorem k_member (x : Obj) (ys : List Obj) : DenK defs reg (.s "theta:member") (Obj.q [x, .q ys]).toV =
    some ((tv (ys.any (Obj.beq x))).toV, 25 + 6 * ys.length) :=
  DenK_iff.mpr (steps_member hd.toBaseDefs x ys)

/-- The fold of theta:dedup_fold: at most 27 a member and 6 for each pair of them. -/
theorem stepsF_dedup : ∀ xs : List Obj, ∃ K, StepsF defs reg (lam% S(A("COND"), A("theta:member"), N(2), A("apndl")))
    (xs.map Obj.toV) (.q #[]) (Obj.q (dedupL xs)).toV K ∧ K ≤ 27 * xs.length + 3 * (xs.length * xs.length)
  | [] => ⟨0, StepsF.nil, Nat.zero_le _⟩
  | x :: xs => by
    obtain ⟨K, ih, hK⟩ := stepsF_dedup xs
    have hl := dedupL_length_le xs
    have hs : DenK defs reg (lam% S(A("COND"), A("theta:member"), N(2), A("apndl")))
        (Obj.q [x, .q (dedupL xs)]).toV = some ((Obj.q (dedupL (x :: xs))).toV, 27 + 6 * (dedupL xs).length) := by
      rw [kIf hd.base, k_member hd, Option.bind_some, any_beq_dedupL]
      cases hb : xs.any (Obj.beq x)
      · simp only [toV_tv, isT_tv, Bool.false_eq_true, ite_false]
        have := Den_apndl (reg := reg) hd.toBaseDefs x (dedupL xs)
        rw [kP hd.apndl (by decide), this]
        simp only [Option.map_some, dedupL, hb, Bool.false_eq_true, ite_false]
        congr 2
        omega
      · simp only [toV_tv, isT_tv, ite_true]
        have h2 : DenK defs reg (.n 2) (Obj.q [x, .q (dedupL xs)]).toV = some ((Obj.q (dedupL xs)).toV, 1) := kN2 _ _ _
        rw [h2]
        simp only [Option.map_some, dedupL, hb, ite_true]
        congr 2
        omega
    refine ⟨_, StepsF.cons ih (DenK_iff.mp hs), ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem k_dedup_fold (xs : List Obj) :
    Within defs reg (.s "theta:dedup_fold") (Obj.q xs).toV (Obj.q (dedupL xs)).toV
      (20 + 27 * xs.length + 3 * (xs.length * xs.length)) := by
  obtain ⟨K, hF, hK⟩ := stepsF_dedup hd (reg := reg) xs
  have h1 : DenK defs reg (.s "theta:append_phi") (.q (xs.map Obj.toV).toArray) = _ :=
    DenK_iff.mpr (steps_append_phi hd.toBaseDefs (xs.map Obj.toV))
  have h2 : DenK defs reg (lam% S(A("INSERT"), S(A("COND"), A("theta:member"), N(2), A("apndl"))))
      (V.q ((xs.map Obj.toV) ++ [V.q #[]]).toArray) = _ := DenK_iff.mpr (steps_insert_mk hd.insert hF)
  refine ⟨1 + (1 + (0 + 17 + (1 + K))), ?_, by omega⟩
  rw [kD hd.dedup_fold, dedup_fold_body, toV_q]
  simp only [kC hd.base, Steps.compR, h1, h2, Option.bind_some, Option.map_some]

theorem k_trip : ∀ (s : Nat) (xs : List Obj),
    seqK (DenK defs reg (lam% S(A("CONS"), S(A("COMP"), A("rmap:vtext"), N(1)), N(2), N(1))))
      (((xs.map Obj.toV).zip (nums s xs.length)).map fun p => V.q #[p.1, p.2]) =
      some ((DS.trip s xs).map enc3, 13 * xs.length + (xs.map vtK).sum)
  | _, [] => rfl
  | s, x :: xs => by
    rw [List.length_cons, nums_cons, List.map_cons, List.zip_cons_cons, List.map_cons]
    simp only [seqK, k_trip (s + 1) xs, kS hd.base, kC hd.base, Steps.compR, kN1, kN2, k_vtext hd, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil, DS.trip, List.map_cons, enc3, List.sum_cons]
    congr 2
    omega

/-- theta:dedup_sorted: at most dedupSortedK steps. -/
theorem k_dedup_sorted (xs : List Obj) (hn : Small xs.length) :
    Within defs reg (.s "theta:dedup_sorted") (Obj.q xs).toV (Obj.q (dedupL xs)).toV (dedupSortedK xs) := by
  have hT := k_trip hd (reg := reg) 1 xs
  have hTlen : (DS.trip 1 xs).length = xs.length := by
    have : ∀ s (ys : List Obj), (DS.trip s ys).length = ys.length := by
      intro s ys; induction ys generalizing s <;> simp [DS.trip, *]
    exact this 1 xs
  have hz : (xs.map Obj.toV).length = (nums 1 xs.length).length := by simp [nums]
  have hc1 : Cmp (defs := defs) (reg := reg) (fun v => V.s (keyS v)) leV ((DS.trip 1 xs).map enc3) := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [enc3, keyS, select], by simp [enc3, keyS, select], ?_⟩
    rw [Den_le_s hd]; rfl
  obtain ⟨c1, hs1, hc1le⟩ := k_msort hd (reg := reg) (fun v => V.s (keyS v)) leV ((DS.trip 1 xs).map enc3) hc1
    (by simp [hTlen]; exact hn)
    (fun a b h => DS.leS_tot (keyS a, 0, .n 0) (keyS b, 0, .n 0) h)
    (fun a b c h₁ h₂ => DS.leS_trans (keyS a, 0, .n 0) (keyS b, 0, .n 0) (keyS c, 0, .n 0) h₁ h₂)
  rw [DS.isort_map (le := DS.leS) enc3 (fun a b => rfl)] at hs1
  rw [List.length_map, hTlen] at hc1le
  have hS1 : (DS.isort DS.leS (DS.trip 1 xs)).length = xs.length := by
    rw [(DS.isort_perm _).length_eq, hTlen]
  have hsort := DS.dedup_sort xs
  generalize DS.isort DS.leS (DS.trip 1 xs) = S1 at hs1 hS1 hsort
  obtain ⟨cr, hr, hrle⟩ := k_runs hd (reg := reg) (fun v => V.s (keyS v)) (S1.map enc3) (by simp [hS1]; exact hn) (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    simp [enc3, keyS, select])
  rw [runsL_map DS.sameS _ enc3 (fun a b => by simp [sameK, enc3, keyS, veq, DS.sameS]), encR, List.map_map] at hr
  rw [List.length_map, hS1] at hrle
  have hne := runsL_ne DS.sameS S1
  have hrl := runsL_length DS.sameS S1
  let d0 : String × Nat × Obj := ("", 0, .n 0)
  have hla := runsL_lasts DS.sameS d0 S1
  have hL2 : (DS.lastsL DS.sameS S1).length = (DS.runsL DS.sameS S1).length := by rw [← hla]; simp
  have hlasts : seqK (DenK defs reg (lam% S(A("CONS"), S(A("COMP"), N(2), A("1r")), S(A("COMP"), N(3), A("1r")))))
      ((DS.runsL DS.sameS S1).map ((fun r : List V => V.q r.toArray) ∘ fun r => r.map enc3)) =
      some ((DS.lastsL DS.sameS S1).map enc2, 14 * (DS.runsL DS.sameS S1).length) := by
    rw [seqK_map, ← hla, List.map_map]
    refine seqK_const _ _ 14 _ fun r hr => ?_
    obtain ⟨z, l, rfl⟩ := List.exists_cons_of_ne_nil (hne r hr).1
    have h1 := k_1r hd (reg := reg) (enc3 z) (l.map enc3)
    have h1' : ((enc3 z :: l.map enc3).getLast (by simp)) = enc3 ((z :: l).getLast (by simp)) := by
      have := List.getLast_map (f := enc3) (l := z :: l) (by simp)
      simpa using this
    rw [h1'] at h1
    have h2 : ∀ t, DenK defs reg (.n 2) (enc3 t) = some (.n (t.2.1 : Int), 1) := fun t => kN2 _ _ _
    have h3 : ∀ t, DenK defs reg (.n 3) (enc3 t) = some (t.2.2.toV, 1) := fun t => kN3 _ _ _ _
    simp only [Function.comp_apply, List.map_cons, kS hd.base, kC hd.base, Steps.compR, seqK, h1, h2, h3,
      Option.bind_some, Option.map_some, List.length_cons, List.length_nil,
      List.getLast?_eq_some_getLast (List.cons_ne_nil z l), Option.getD_some, enc2]
  have hc2 : Cmp (defs := defs) (reg := reg) (fun v => V.n (keyN v)) leNV ((DS.lastsL DS.sameS S1).map enc2) := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    refine ⟨by simp [enc2, keyN, select], by simp [enc2, keyN, select], ?_⟩
    rw [Den_le_n hd]; rfl
  obtain ⟨c2, hs2, hc2le⟩ := k_msort hd (reg := reg) (fun v => V.n (keyN v)) leNV
    ((DS.lastsL DS.sameS S1).map enc2) hc2 (by simp only [List.length_map, hL2]; unfold Small at hn ⊢; omega)
    (fun a b h => by simp [leNV] at h ⊢; omega)
    (fun a b c h₁ h₂ => by simp [leNV] at h₁ h₂ ⊢; omega)
  rw [DS.isort_map enc2 (fun a b => by simp [leNV, keyN, enc2, DS.leP] :
    ∀ a b, leNV (enc2 a) (enc2 b) = DS.leP (·.2.1) a b)] at hs2
  rw [List.length_map, hL2] at hc2le
  have hc2le' : c2 ≤ sortK xs.length := Nat.le_trans hc2le (sortK_mono (by omega))
  have h2 : seqK (DenK defs reg (.n 2)) ((DS.isort (DS.leP (·.2.1)) (DS.lastsL DS.sameS S1)).map enc2) =
      some ((dedupL xs).map Obj.toV, 1 * (DS.isort (DS.leP (·.2.1)) (DS.lastsL DS.sameS S1)).length) := by
    rw [seqK_map, ← hsort, List.map_map]
    exact seqK_const _ _ 1 _ fun t _ => kN2 _ _ _
  rw [(DS.isort_perm _).length_eq, hL2] at h2
  obtain ⟨c, hio, hcle⟩ := k_iota hd (reg := reg) xs.length (by unfold Small at hn; omega)
  have hlen := k_length hd (reg := reg) (xs.map Obj.toV)
  rw [List.length_map] at hlen
  have ht := k_trans2 hd (reg := reg) _ _ hz
  refine ⟨1 + (1 + (0 + (1 + (0 + (6 + 2 + (1 + ((1 + (0 + 1 + c)) + 0))) + 1)) +
    (1 + (13 * xs.length + (xs.map vtK).sum)) + c1 + cr + (1 + 14 * (DS.runsL DS.sameS S1).length) + c2 +
    (1 + 1 * (DS.runsL DS.sameS S1).length))), ?_, ?_⟩
  · rw [kD hd.dedup_sorted, dedup_sorted_body, toV_q]
    simp only [kC hd.base, kS hd.base, kId hd.base, Steps.compR, seqK, hlen, hio, ht, kA hd.base, hT, hs1, hr, hlasts,
      hs2, h2, Option.bind_some, Option.map_some, List.length_cons, List.length_nil]
    rw [toV_q (dedupL xs)]
  · unfold dedupSortedK iotaK
    unfold sortK at hc2le' ⊢
    omega

/-- theta:dedup: at most dedupK steps, on every list of fewer than 2^63 - 1 members. -/
theorem k_dedup (xs : List Obj) (hn : xs.length < 2 ^ 63 - 1) :
    Within defs reg (.s "theta:dedup") (Obj.q xs).toV (Obj.q (dedupL xs)).toV (dedupK xs) := by
  have hlen := k_length hd (reg := reg) (xs.map Obj.toV)
  rw [List.length_map] at hlen
  have hc : DenK defs reg (lam% S(A("COMP"), A("le"), S(A("CONS"), A("length"), K(N(1024))))) (Obj.q xs).toV =
      some (Mu.tv (decide ((xs.length : Int) ≤ 1024)), 16) := by
    rw [toV_q]
    simp only [kC hd.base, kS hd.base, kK hd.base, Steps.compR, seqK, hlen, k_le_n hd, Option.bind_some,
      Option.map_some, List.length_cons, List.length_nil]
  by_cases h : xs.length ≤ 1024
  · obtain ⟨c, hf, hcle⟩ := k_dedup_fold hd (reg := reg) xs
    have h' : (xs.length : Int) ≤ 1024 := by omega
    refine ⟨1 + (1 + 16 + c), ?_, by rw [dedupK, ite_eq_left h]; omega⟩
    rw [kD hd.dedup, dedup_body, kIf hd.base, hc]
    simp only [h', decide_true, isT_tv, Option.bind_some, ite_true, hf, Option.map_some]
  · obtain ⟨c, hf, hcle⟩ := k_dedup_sorted hd (reg := reg) xs hn
    have h' : ¬ (xs.length : Int) ≤ 1024 := by omega
    refine ⟨1 + (1 + 16 + c), ?_, by rw [dedupK, ite_eq_right h]; omega⟩
    rw [kD hd.dedup, dedup_body, kIf hd.base, hc]
    simp only [h', decide_false, isT_tv, Option.bind_some, Bool.false_eq_true, ite_false, hf, Option.map_some]

end dedup

/-! ## A table that extends lambda/base's definitions -/

/-- What is proved of lambda/base's definitions holds of a table that extends coreTable. -/
abbrev OnBase (defs : Defs) : Prop := Extends (fun _ => none) coreTable defs

set_option maxRecDepth 4000 in
/-- coreTable holds the definitions of the keyed lookups. -/
theorem keyedDefs_core : KeyedDefs coreTable := by
  refine ⟨dedupTable_defs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

/-- Such a table holds what theta:dedup and the keyed lookups call as lambda/base writes it, and names none of the mu's
primitives they call. -/
theorem OnBase.keyedDefs {defs : Defs} (h : OnBase defs) : KeyedDefs defs :=
  have k := keyedDefs_core
  have hb : Base defs :=
    { comp := ext_none h k.base.comp (.inr (.inl (by decide))),
      cond := ext_none h k.base.cond (.inr (.inl (by decide))),
      alpha := ext_none h k.base.alpha (.inr (.inl (by decide))), apply := ext_none h k.base.apply (.inl rfl),
      id := ext_none h k.base.id (.inr (.inr rfl)), tl := ext_none h k.base.tl (.inr (.inr rfl)),
      distr := ext_none h k.base.distr (.inr (.inr rfl)), cons := ext_some h k.base.cons,
      const := ext_some h k.base.const }
  have hB : BaseDefs defs :=
    { base := hb, insert := ext_none h k.insert (.inr (.inl (by decide))), eq := ext_none h k.eq (.inr (.inr rfl)),
      not := ext_none h k.not (.inr (.inr rfl)), and := ext_none h k.and (.inr (.inr rfl)),
      distl := ext_none h k.distl (.inr (.inr rfl)), apndl := ext_none h k.apndl (.inr (.inr rfl)),
      apndr := ext_none h k.apndr (.inr (.inr rfl)), null := ext_none h k.null (.inr (.inr rfl)),
      length := ext_none h k.length (.inr (.inr rfl)), cat := ext_none h k.cat (.inr (.inr rfl)),
      gt := ext_none h k.gt (.inr (.inr rfl)), plus := ext_none h k.plus (.inr (.inr rfl)),
      times := ext_none h k.times (.inr (.inr rfl)), chars := ext_none h k.chars (.inr (.inr rfl)),
      while_ := ext_none h k.while_ (.inr (.inl (by decide))), append_phi := ext_some h k.append_phi,
      keep_eq := ext_some h k.keep_eq, filter_eq := ext_some h k.filter_eq, member := ext_some h k.member,
      flatten := ext_some h k.flatten,
      given := fun p _ x w hw => Den_ext h (den_le_Den coreTable _ givenFuel (givenV p) x w hw) }
  have hD : DedupDefs defs :=
    { toBaseDefs := hB, atom := ext_none h k.atom (.inr (.inr rfl)),
      implode := ext_none h k.implode (.inr (.inr rfl)), le := ext_none h k.le (.inr (.inr rfl)),
      ge := ext_none h k.ge (.inr (.inr rfl)), lt := ext_some h k.lt, minus := ext_none h k.minus (.inr (.inr rfl)),
      trans := ext_none h k.trans (.inr (.inr rfl)), tlr := ext_none h k.tlr (.inr (.inr rfl)),
      div := ext_none h k.div (.inr (.inr rfl)), iota := ext_some h k.iota, r1 := ext_none h k.r1 (.inr (.inr rfl)),
      push := ext_some h k.push, push_close := ext_some h k.push_close, pushed := ext_some h k.pushed,
      drop := ext_some h k.drop, merge := ext_some h k.merge, mg_more := ext_some h k.mg_more,
      mg_step := ext_some h k.mg_step, mg_end := ext_some h k.mg_end, msort := ext_some h k.msort,
      mpass := ext_some h k.mpass, mp_more := ext_some h k.mp_more, mp_step := ext_some h k.mp_step,
      mp_end := ext_some h k.mp_end, runs := ext_some h k.runs, rv_flags := ext_some h k.rv_flags,
      rv_starts := ext_some h k.rv_starts, rv_cut := ext_some h k.rv_cut, rv_run := ext_some h k.rv_run,
      vtext := ext_some h k.vtext, isnum := ext_some h k.isnum, dedup := ext_some h k.dedup,
      dedup_fold := ext_some h k.dedup_fold, dedup_sorted := ext_some h k.dedup_sorted }
  { toDedupDefs := hD, past := ext_some h k.past, leaf := ext_some h k.leaf, tree := ext_some h k.tree,
    node := ext_some h k.node, keyed := ext_some h k.keyed, at_key := ext_some h k.at_key,
    has_key := ext_some h k.has_key }

theorem OnBase.baseDefs {defs : Defs} (h : OnBase defs) : BaseDefs defs := h.keyedDefs.toDedupDefs.toBaseDefs

theorem OnBase.dedupDefs {defs : Defs} (h : OnBase defs) : DedupDefs defs := h.keyedDefs.toDedupDefs

/-- Such a table answers the core's primitives (CoreDefs). -/
theorem OnBase.coreDefs {defs : Defs} (h : OnBase defs) : CoreDefs defs :=
  ⟨h.baseDefs, fun x v hv => Den_ext h (dedupTable_core.keyedD x v hv),
    fun x v hv => Den_ext h (dedupTable_core.atKeyD x v hv), fun x v hv => Den_ext h (dedupTable_core.hasKeyD x v hv)⟩

/-- coreTable extends itself. -/
theorem onBase_core : OnBase coreTable := fun _ => .inl rfl

/-! ## The bound -/

/-- The steps the mu takes for a definition the core leaves to it: counted, over coreTable, at the operand. -/
def givenK (p : String) (x : Obj) : Nat :=
  ((Steps.runO coreTable (fun _ => none) givenFuel (givenV p) x.toV).map Prod.snd).getD 0

/-- The steps of theta:keyed at its operand. -/
def keyedAtK : Obj → Nat
  | .q [_, .q rows] => keyedK rows
  | _ => 0

/-- The steps of a lookup at its operand: n, the key's text and the function's own. -/
def lookupAtK (n : Nat) : Obj → Nat
  | .q [k, ix] => n + vtK k + lookK (DS.vt k) ix
  | _ => 0

/-- The steps of theta:dedup at its operand. -/
def dedupAtK : Obj → Nat
  | .q xs => dedupK xs
  | _ => 0

/-- What lambda/base's definitions take at most, in steps of the mu, for each name KeyedSteps asks a bound of. -/
def pkBase (p : String) (x : Obj) : Nat :=
  if p = "theta:keyed" then keyedAtK x else if p = "theta:at_key" then lookupAtK 14 x
  else if p = "theta:has_key" then lookupAtK 18 x else if p = "dedup" then dedupAtK x else givenK p x

theorem given_steps {defs : Defs} (h : OnBase defs) (reg : Reg) (p : String) (x v : Obj)
    (hv : givenPrim p x = some v) : Steps.Steps defs reg (givenV p) x.toV v.toV (givenK p x) := by
  simp only [givenPrim] at hv
  cases hw : den coreTable (fun _ => none) givenFuel (givenV p) x.toV with
  | none => rw [hw] at hv; cases hv
  | some w =>
    rw [hw, Option.bind_some] at hv
    rw [Obj.toV_ofV? hv]
    obtain ⟨k, hk⟩ := (Steps.den_iff_count coreTable _).mp hw
    have hr : Steps.runO coreTable (fun _ => none) givenFuel (givenV p) x.toV = some (w, k) := by
      simp only [Steps.runO, Steps.run]; rw [hk]; rfl
    have : givenK p x = k := by rw [givenK, hr]; rfl
    rw [this]
    exact steps_ext h reg ⟨givenFuel, hr⟩

/-- A definition the core leaves to the mu, as a primitive of the core: the mu's run of it, under its own name. -/
theorem prim_given {p : String} (hg : givenNames.contains p = true) {x v : Obj} (h : prim p x = some v) :
    givenPrim p x = some v ∧ primV p = givenV p := by
  by_cases hq : p = "value:text_add"
  · subst hq
    have hp : prim "value:text_add" x = givenPrim "value:text_add" x := by
      cases x <;> simp [prim, givenNames]
    exact ⟨hp ▸ h, rfl⟩
  rw [primV_of hq]
  have hp : primName p = p := by
    unfold primName
    split <;> first | rfl | simp [givenNames] at hg
  have hv : givenV p = .s p := by
    unfold givenV; split
    · exact absurd rfl hq
    · rfl
  refine ⟨?_, by rw [hp, hv]⟩
  unfold prim at h
  split at h <;> first
    | exact absurd rfl hq
    | exact absurd hg (by decide)
    | (rw [ite_eq_left hg] at h; exact h)

/-- KeyedSteps holds of lambda/base as written: over every table that extends its definitions and under any registered
functions, the keyed lookups, theta:dedup and the definitions the core leaves to the mu take at most pkBase steps. -/
theorem keyedSteps_base {defs : Defs} (h : OnBase defs) (reg : Reg) : KeyedSteps defs reg pkBase := by
  have hk := h.keyedDefs
  refine ⟨fun p hp x v hv => ?_, fun xs hn => ?_⟩
  · by_cases h1 : p = "theta:keyed"
    · subst h1
      obtain ⟨rows, rfl, c, hc, hle⟩ := k_keyedP hk (reg := reg) x v (by rwa [Core.prim] at hv)
      exact ⟨c, DenK_iff.mp hc, by rw [pkBase, ite_eq_left rfl]; exact hle⟩
    by_cases h2 : p = "theta:at_key"
    · subst h2
      obtain ⟨k, ix, rfl, hc⟩ := k_atKeyP hk (reg := reg) x v (by rwa [Core.prim] at hv)
      exact ⟨_, DenK_iff.mp hc, by rw [pkBase, ite_eq_right (by decide), ite_eq_left rfl]; exact Nat.le_refl _⟩
    by_cases h3 : p = "theta:has_key"
    · subst h3
      obtain ⟨k, ix, rfl, hc⟩ := k_hasKeyP hk (reg := reg) x v (by rwa [Core.prim] at hv)
      exact ⟨_, DenK_iff.mp hc,
        by rw [pkBase, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; exact Nat.le_refl _⟩
    have hg : givenNames.contains p = true := by
      cases hc : givenNames.contains p with
      | true => rfl
      | false =>
        rw [hc, Bool.or_false] at hp
        simp [keyedNames, h1, h2, h3] at hp
    have h4 : p ≠ "dedup" := by rintro rfl; exact absurd hg (by decide)
    have hv' : givenPrim p x = some v ∧ primV p = givenV p := prim_given hg hv
    refine ⟨_, hv'.2 ▸ given_steps h reg p x v hv'.1, ?_⟩
    rw [pkBase, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    exact Nat.le_refl _
  · obtain ⟨c, hc, hle⟩ := k_dedup hk.toDedupDefs (reg := reg) xs (by omega)
    exact ⟨c, DenK_iff.mp hc, by
      rw [pkBase, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact hle⟩

/-- A lookup by key in what theta:keyed answers of n rows takes at most 27 steps, the key's text's and 7 for each
halving that leaves one of n, whatever number of rows it finds; at 343 rows and a text for a key, at most 170. -/
theorem lookup_steps {defs : Defs} (h : OnBase defs) (reg : Reg) (rows : List Obj) (ix : Obj)
    (hix : keyedP (.q [.n 1, .q rows]) = some ix) (k v : Obj) (hv : atKeyP (.q [k, ix]) = some v) :
    Within defs reg (.s "theta:at_key") (Obj.q [k, ix]).toV v.toV (27 + vtK k + 7 * passes rows.length) := by
  obtain ⟨k', ix', he, hc⟩ := k_atKeyP h.keyedDefs (reg := reg) _ v hv
  cases he
  refine ⟨_, hc, ?_⟩
  unfold keyedP at hix
  split at hix
  · rename_i rows' he
    cases he
    split at hix
    · cases hm : rows.mapM keyEnt with
      | none => rw [hm] at hix; cases hix
      | some es =>
        rw [hm, Option.map_some] at hix
        injection hix with hix
        subst hix
        have h1 := lookK_tree (DS.vt k) (groupsL (DS.isort leE es))
        have h2 : (groupsL (DS.isort leE es)).length ≤ rows.length := by
          have := runsL_length sameE (DS.isort leE es)
          rw [(DS.isort_perm _).length_eq, keyEnt_length rows es hm] at this
          simpa [groupsL] using this
        have h3 := passes_mono h2
        omega
    · cases hix
  · cases hix

example : passes 343 = 9 ∧ ∀ s, 27 + vtK (.a s) + 7 * passes 343 = 170 := ⟨by decide, fun _ => rfl⟩

end Core
