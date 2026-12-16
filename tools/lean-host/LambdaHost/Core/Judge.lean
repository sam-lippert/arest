import LambdaHost.Core.Local
import LambdaHost.Core.Represent
import LambdaHost.Core.UCInc
/-
A WRITE IS JUDGED BY THE VIOLATIONS IT ADDS. The local create (Core.Local) answers T where the constraints its input's
guard picks hold over the local closure, which is create over the whole store where the store validates
(createL_store). A served store need not validate, and one that holds a violation of a constraint would, under that
verdict, refuse every write the constraint's guard picks, the repair of one violation among several included. So a
store answers a write by what it adds: each guarded constraint's violations over the local closure that the loaded
facts do not hold (newLSpec), the write committed where there are none and refused, naming them, where there are.

A violation is a constraint's witness in a population (violLSpec): of a uniqueness, a pair of its fact type's facts
that agree on every role it spans; of a mandatory, a player that misses its role; of a membership test, a binding its
join answers; of an external uniqueness, a pair of its join's rows that agree on every value. The constraints hold
exactly where they have none (validOn_iff_noViol). The form answering a constraint's added violations reads the loaded
facts only where the closure has a violation (newViolF), and the judged commit decides the local create's verdict first
(commitNF), so a write that breaks nothing costs what the local create costs.

The judged create commits wherever the local create commits (newLSpec_of_validOn). Where the loaded facts validate the
guarded constraints, as they do where the store validates and is closed under rules that each say a leg and derive no
fact type a rule denies (judged_store), its added violations are all of the closure's (newLSpec_valid), so it answers
the local create's verdict and closure, its refusal naming each guarded constraint's violations (createN_valid).
JudgedWrite states it under the mu, as a conjunct of the root's run by AST.
-/
namespace Core
open Finiteness Mu Algebra

/-! ### A constraint's violations -/

/-- Each constraint's violations over a population, in the order CSchema.readLists lists the constraints: of a
uniqueness, the pairs of its fact type's facts that agree on every role it spans; of a mandatory, the players that miss
its role; of a membership test, the bindings its join answers beside the literal facts it reads; of an external
uniqueness, the pairs of its join's rows that agree on every value. A constraint the guard g does not pick has none. -/
def violLSpec (S : CSchema) (g : List String → Bool) (P : List Fact) : List (List Obj) :=
  (S.ucs.map fun u => if g [u.1] then (ucSpec P u.1 u.2).map pairObj else []) ++
    (S.mcs.map fun m => if g (mcReads m) then (mcSpec P m.1 m.2.1 m.2.2).map .a else []) ++
      (S.tests.map fun q => if g (joinReads q) then (Join.derive (withLits S.lits P) q).map Fact.obj else []) ++
        S.xucs.map fun x => if g (joinReads x) then (ucSpec (Join.derive P x) x.head (xucKs x)).map pairObj else []

theorem guard_nil_iff {α : Type} (b : Bool) (xs : List α) (φ : α → Obj) :
    (!b || xs.isEmpty) = true ↔ (if b = true then xs.map φ else []) = [] := by
  cases b <;> cases xs <;> simp

theorem all_guard_nil {β α : Type} (L : List β) (b : β → Bool) (xs : β → List α) (φ : α → Obj) :
    (L.all fun c => !b c || (xs c).isEmpty) = true ↔
      ∀ l ∈ L.map (fun c => if b c = true then (xs c).map φ else []), l = [] := by
  simp only [List.all_eq_true, List.mem_map]
  constructor
  · rintro h l ⟨c, hc, rfl⟩
    exact (guard_nil_iff (b c) (xs c) φ).mp (h c hc)
  · intro h c hc
    exact (guard_nil_iff (b c) (xs c) φ).mpr (h _ ⟨c, hc, rfl⟩)

/-- The constraints g picks hold over a population exactly where each has no violation there. -/
theorem validOn_iff_noViol (S : CSchema) (g : List String → Bool) (P : List Fact) :
    validOn S g P = true ↔ ∀ l ∈ violLSpec S g P, l = [] := by
  have hu := all_guard_nil S.ucs (fun u => g [u.1]) (fun u => ucSpec P u.1 u.2) pairObj
  have hm := all_guard_nil S.mcs (fun m => g (mcReads m)) (fun m => mcSpec P m.1 m.2.1 m.2.2) Obj.a
  have ht := all_guard_nil S.tests (fun q => g (joinReads q)) (fun q => Join.derive (withLits S.lits P) q) Fact.obj
  have hx := all_guard_nil S.xucs (fun x => g (joinReads x))
    (fun x => ucSpec (Join.derive P x) x.head (xucKs x)) pairObj
  simp only [validOn, Bool.and_eq_true, hu, hm, ht, hx, violLSpec, List.forall_mem_append, and_assoc]

/-! ### The violations a write adds -/

/-- The members of a list that another does not hold. -/
def except (xs ys : List Obj) : List Obj := xs.filter fun x => !ys.any (Obj.beq x)

theorem except_nil (xs : List Obj) : except xs [] = xs := by simp [except]

/-- The members of the first list that the second does not hold, over ⟨xs, ys⟩. -/
def exceptF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "member"))) (.prim "distr"))

theorem exceptF_correct (xs ys : List Obj) : evF exceptF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  have hp : ∀ x : Obj, evF (.comp (.prim "not") (.prim "member")) (.q [x, .q ys]) =
      some (tv !(ys.any (Obj.beq x))) := by
    intro x
    simp only [evF_comp, evF_prim, prim_member, Option.bind_some, prim_not]
  rw [exceptF, evF_comp, evF_comp, evF_prim, prim_distr, Option.bind_some,
    evF_filter _ _ (by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [hp]
      rfl), Option.bind_some, evF_alpha]
  rw [List.filter_map, List.mapM_map]
  rw [mapM_some (evF (.sel 1) ∘ fun x => Obj.q [x, .q ys]) id]
  · simp only [List.map_id, except, Option.map_some]
    congr 2
    apply List.filter_congr
    intro x _
    simp only [Function.comp, hp, holds_tv]
  · intro x _
    simp [evF_sel]

/-- What a violation form answers over the first population that it does not over the second, over ⟨C, P'⟩: the
second is read only where the first answers a violation. -/
def newViolF (v : Form) : Form :=
  .comp (.cond (.comp (.prim "null") (.sel 1)) (.const (.q [])) (.comp exceptF (.pair (.sel 1) (.comp v (.sel 2)))))
    (.pair (.comp v (.sel 1)) (.sel 2))

theorem newViolF_correct (v : Form) (C P' : Obj) (xs ys : List Obj) (hC : evF v C = some (.q xs))
    (hP : evF v P' = some (.q ys)) : evF (newViolF v) (.q [C, P']) = some (.q (except xs ys)) := by
  have hpair : evF (.pair (.comp v (.sel 1)) (.sel 2)) (.q [C, P']) = some (.q [.q xs, P']) := by
    simp [evF_pair, evF_comp, evF_sel, hC]
  rw [newViolF, evF_comp, hpair, Option.bind_some]
  cases xs with
  | nil =>
    rw [evF_cond_T _ _ _ _ (by simp [evF_comp, evF_sel, evF_prim, prim_null, tv])]
    rfl
  | cons x xs =>
    rw [evF_cond_F _ _ _ _ (by simp [evF_comp, evF_sel, evF_prim, prim_null, tv])]
    simp [evF_comp, evF_pair, evF_sel, hP, exceptF_correct]

/-- A constraint's added violations over ⟨closure, loaded facts, input⟩, where the input meets its touch set, and none
where it does not. -/
def guardedNewF (ts : List String) (v : Form) : Form :=
  .cond (.comp (anyOfF ts) (.sel 3)) (.comp (newViolF v) (.pair (.sel 1) (.sel 2))) (.const (.q []))

theorem guardedNewF_correct (ts : List String) (v : Form) (C P' I : List Fact) (xs ys : List Obj)
    (hC : evF v (popObj C) = some (.q xs)) (hP : evF v (popObj P') = some (.q ys)) :
    evF (guardedNewF ts v) (.q [popObj C, popObj P', popObj I]) =
      some (.q (if I.any (fun x => ts.contains x.1) then except xs ys else [])) := by
  have hg : evF (.comp (anyOfF ts) (.sel 3)) (.q [popObj C, popObj P', popObj I]) =
      some (tv (I.any fun x => ts.contains x.1)) := by
    rw [evF_comp, evF_sel]
    exact anyOfF_correct ts I
  cases h : I.any fun x => ts.contains x.1
  · rw [h] at hg
    rw [guardedNewF, evF_cond_F _ _ _ _ hg, evF_const]
    rfl
  · rw [h] at hg
    rw [guardedNewF, evF_cond_T _ _ _ _ hg, evF_comp, evF_pair]
    simp only [evF_sel]
    simpa using newViolF_correct v (popObj C) (popObj P') xs ys hC hP

/-- A guarded constraint's violations over the closure C that are not violations over the loaded facts P', or none
where the guard does not pick it. -/
def newOf (b : Bool) (xs ys : List Obj) : List Obj := if b then except xs ys else []

/-- Each constraint's violations over the closure C that are not violations over the loaded facts P', in the order
violLSpec lists them, and none of a constraint the guard g does not pick. -/
def newLSpec (S : CSchema) (g : List String → Bool) (C P' : List Fact) : List (List Obj) :=
  (S.ucs.map fun u => newOf (g [u.1]) ((ucSpec C u.1 u.2).map pairObj) ((ucSpec P' u.1 u.2).map pairObj)) ++
    (S.mcs.map fun m =>
      newOf (g (mcReads m)) ((mcSpec C m.1 m.2.1 m.2.2).map .a) ((mcSpec P' m.1 m.2.1 m.2.2).map .a)) ++
      (S.tests.map fun q => newOf (g (joinReads q)) ((Join.derive (withLits S.lits C) q).map Fact.obj)
        ((Join.derive (withLits S.lits P') q).map Fact.obj)) ++
        S.xucs.map fun x => newOf (g (joinReads x)) ((ucSpec (Join.derive C x) x.head (xucKs x)).map pairObj)
          ((ucSpec (Join.derive P' x) x.head (xucKs x)).map pairObj)

/-- The added violations as one form over ⟨closure, loaded facts, input⟩, each constraint's guarded as validLF guards
its verdict. The table is computed once. -/
def newLF (S : CSchema) : Form :=
  let tbl := chTable S
  listF ((S.ucs.map fun u => guardedNewF (touchIn tbl [u.1]) (ucViolF u.1 u.2)) ++
    (S.mcs.map fun m => guardedNewF (touchIn tbl (mcReads m)) (compileMC m.1 m.2.1 m.2.2)) ++
      (S.tests.map fun q => guardedNewF (touchIn tbl (joinReads q)) (overLits S q (JoinForm.compileJR q))) ++
        S.xucs.map fun x => guardedNewF (touchIn tbl (joinReads x)) (xucViolF x))

theorem newLF_correct (S : CSchema) (hS : WF S) (C P' I : List Fact) (hC : BinOn S.binFTs C)
    (hP : BinOn S.binFTs P') :
    evF (newLF S) (.q [popObj C, popObj P', popObj I]) = some (.q ((newLSpec S (guardOf S I) C P').map .q)) := by
  have hmc : ∀ (Q : List Fact), BinOn S.binFTs Q → ∀ m ∈ S.mcs,
      evF (compileMC m.1 m.2.1 m.2.2) (popObj Q) = some (.q ((mcSpec Q m.1 m.2.1 m.2.2).map .a)) := by
    intro Q hQ m hm
    have hw := hS.1 m hm
    exact compileMC_correct Q m.1 m.2.1 m.2.2 (fun fp hfp => binOn_arity hQ (mc_role_binFTs hm hfp) _ (hw.1 fp hfp))
      (binOn_arity hQ (mc_binFTs hm) _ hw.2)
  have htest : ∀ (Q : List Fact) (q : Join.JRule), evF (overLits S q (JoinForm.compileJR q)) (popObj Q) =
      some (.q ((Join.derive (withLits S.lits Q) q).map Fact.obj)) := by
    intro Q q
    rw [overLits_correct, JoinForm.compileJR_correct (withLits (litsFor S q) Q) q, derive_litsFor]
  have ha := listF_correct (.q [popObj C, popObj P', popObj I])
    ((S.ucs.map fun u => (guardedNewF (touchSet S [u.1]) (ucViolF u.1 u.2),
        Obj.q (newOf (guardOf S I [u.1]) ((ucSpec C u.1 u.2).map pairObj) ((ucSpec P' u.1 u.2).map pairObj)))) ++
      (S.mcs.map fun m => (guardedNewF (touchSet S (mcReads m)) (compileMC m.1 m.2.1 m.2.2),
        Obj.q (newOf (guardOf S I (mcReads m)) ((mcSpec C m.1 m.2.1 m.2.2).map .a)
          ((mcSpec P' m.1 m.2.1 m.2.2).map .a)))) ++
        (S.tests.map fun q => (guardedNewF (touchSet S (joinReads q)) (overLits S q (JoinForm.compileJR q)),
          Obj.q (newOf (guardOf S I (joinReads q)) ((Join.derive (withLits S.lits C) q).map Fact.obj)
            ((Join.derive (withLits S.lits P') q).map Fact.obj)))) ++
          (S.xucs.map fun x => (guardedNewF (touchSet S (joinReads x)) (xucViolF x),
            Obj.q (newOf (guardOf S I (joinReads x)) ((ucSpec (Join.derive C x) x.head (xucKs x)).map pairObj)
              ((ucSpec (Join.derive P' x) x.head (xucKs x)).map pairObj)))))
    (by
      intro fv hfv
      rcases List.mem_append.mp hfv with humt | hx
      · rcases List.mem_append.mp humt with hum | ht
        · rcases List.mem_append.mp hum with hu | hm
          · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
            exact guardedNewF_correct _ _ C P' I _ _ (ucViolF_correct C u.1 u.2) (ucViolF_correct P' u.1 u.2)
          · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
            exact guardedNewF_correct _ _ C P' I _ _ (hmc C hC m hm') (hmc P' hP m hm')
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
          exact guardedNewF_correct _ _ C P' I _ _ (htest C q) (htest P' q)
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
        exact guardedNewF_correct _ _ C P' I _ _ (xucViolF_correct C x) (xucViolF_correct P' x))
  simp only [List.map_append, List.map_map, Function.comp_def] at ha
  simp only [newLF]
  rw [show touchIn (chTable S) = touchSet S from rfl, ha]
  simp [newLSpec, guardOf, Function.comp_def]

/-! ### Added violations and the local create's verdict -/

theorem newOf_nil {b : Bool} {xs : List Obj} (ys : List Obj) (h : (if b = true then xs else []) = []) :
    newOf b xs ys = [] := by
  cases b
  · rfl
  · simp only [ite_true] at h
    simp [newOf, h, except]

theorem newOf_valid (b : Bool) (xs : List Obj) {ys : List Obj} (h : (if b = true then ys else []) = []) :
    newOf b xs ys = if b = true then xs else [] := by
  cases b
  · rfl
  · simp only [ite_true] at h
    simp [newOf, h, except_nil]

/-- Where the guarded constraints hold over the closure, they add no violation. -/
theorem newLSpec_of_validOn {S : CSchema} {g : List String → Bool} {C : List Fact} (P' : List Fact)
    (h : validOn S g C = true) : (newLSpec S g C P').all (·.isEmpty) = true := by
  have hv := (validOn_iff_noViol S g C).mp h
  simp only [violLSpec, List.forall_mem_append, List.forall_mem_map] at hv
  obtain ⟨⟨⟨hu, hm⟩, ht⟩, hx⟩ := hv
  simp only [newLSpec, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp_def,
    List.isEmpty_iff]
  refine ⟨⟨⟨fun u hu' => ?_, fun m hm' => ?_⟩, fun q hq' => ?_⟩, fun x hx' => ?_⟩
  · exact newOf_nil _ (by simpa using hu u hu')
  · exact newOf_nil _ (by simpa using hm m hm')
  · exact newOf_nil _ (by simpa using ht q hq')
  · exact newOf_nil _ (by simpa using hx x hx')

/-- Where the loaded facts validate the guarded constraints, the violations a write adds are all of the closure's. -/
theorem newLSpec_valid {S : CSchema} {g : List String → Bool} {P' : List Fact} (C : List Fact)
    (h : validOn S g P' = true) : newLSpec S g C P' = violLSpec S g C := by
  have hv := (validOn_iff_noViol S g P').mp h
  simp only [violLSpec, List.forall_mem_append, List.forall_mem_map] at hv
  obtain ⟨⟨⟨hu, hm⟩, ht⟩, hx⟩ := hv
  simp only [newLSpec, violLSpec]
  congr 1
  · congr 1
    · congr 1
      · exact List.map_congr_left fun u hu' => newOf_valid _ _ (by simpa using hu u hu')
      · exact List.map_congr_left fun m hm' => newOf_valid _ _ (by simpa using hm m hm')
    · exact List.map_congr_left fun q hq' => newOf_valid _ _ (by simpa using ht q hq')
  · exact List.map_congr_left fun x hx' => newOf_valid _ _ (by simpa using hx x hx')

/-! ### The judged commit -/

/-- Whether every list a list holds is empty. -/
def allNullF : Form := .comp (.prim "null") (.prim "concat")

theorem allNullF_correct (L : List (List Obj)) : evF allNullF (.q (L.map .q)) = some (tv (L.all (·.isEmpty))) := by
  rw [allNullF, evF_comp, evF_prim, prim_concat, Option.bind_some, evF_prim, prim_null]
  congr 2
  induction L with
  | nil => rfl
  | cons l L ih => cases l <;> simp [List.flatten_cons, ih]

/-- The judged commit over ⟨local closure, loaded facts, input⟩: the closure and T where the guarded constraints hold
over it (validLF), or where each of their violations over it is one over the loaded facts too, else the loaded facts,
F and each guarded constraint's added violations. -/
def commitNF (S : CSchema) : Form :=
  .cond (.comp (validLF S) (.pair (.sel 1) (.sel 3))) (.pair (.sel 1) (.const T))
    (.comp (.cond (.comp allNullF (.sel 1)) (.pair (.comp (.sel 1) (.sel 2)) (.const T))
        (listF [.comp (.sel 2) (.sel 2), .const F, .sel 1]))
      (.pair (newLF S) (.prim "id")))

/-- What it answers: the closure and T where the guarded constraints add no violation, else the loaded facts, F and the
violations each adds. -/
def commitNSpec (S : CSchema) (C P' I : List Fact) : Obj :=
  if (newLSpec S (guardOf S I) C P').all (·.isEmpty) then .q [popObj C, T]
  else .q [popObj P', F, .q ((newLSpec S (guardOf S I) C P').map .q)]

theorem commitN_correct (S : CSchema) (hS : WF S) (C P' I : List Fact) (hC : BinOn S.binFTs C)
    (hP : BinOn S.binFTs P') :
    evF (commitNF S) (.q [popObj C, popObj P', popObj I]) = some (commitNSpec S C P' I) := by
  have hv : evF (.comp (validLF S) (.pair (.sel 1) (.sel 3))) (.q [popObj C, popObj P', popObj I]) =
      some (tv (validOn S (guardOf S I) C)) := by
    rw [evF_comp, evF_pair]
    simp only [evF_sel]
    exact validLF_correct S hS C I hC
  have hn := newLF_correct S hS C P' I hC hP
  have hx : evF (.pair (newLF S) (.prim "id")) (.q [popObj C, popObj P', popObj I]) =
      some (.q [.q ((newLSpec S (guardOf S I) C P').map .q), .q [popObj C, popObj P', popObj I]]) := by
    rw [evF_pair, hn, evF_prim, prim_id]
    rfl
  rw [commitNF]
  cases hb : validOn S (guardOf S I) C
  · rw [hb] at hv
    rw [evF_cond_F _ _ _ _ hv, evF_comp, hx, Option.bind_some]
    have ha := allNullF_correct (newLSpec S (guardOf S I) C P')
    cases hall : (newLSpec S (guardOf S I) C P').all (·.isEmpty)
    · rw [hall] at ha
      rw [evF_cond_F _ _ _ _ (by rw [evF_comp, evF_sel]; exact ha), evF_listF]
      simp [commitNSpec, hall, evF_comp, evF_sel, evF_const]
    · rw [hall] at ha
      rw [evF_cond_T _ _ _ _ (by rw [evF_comp, evF_sel]; exact ha)]
      simp [commitNSpec, hall, evF_pair, evF_comp, evF_sel, evF_const]
  · rw [hb] at hv
    rw [evF_cond_T _ _ _ _ hv]
    simp [commitNSpec, newLSpec_of_validOn P' hb, evF_pair, evF_sel, evF_const]

theorem guardedNewF_noDedup (ts : List String) (v : Form) (h : v.usesDedup = false) :
    (guardedNewF ts v).usesDedup = false := by
  simp [guardedNewF, newViolF, exceptF, anyOfF, Form.usesDedup, h]

/-- The added violations are answered applying no dedup. -/
theorem newLF_noDedup (S : CSchema) : (newLF S).usesDedup = false := by
  simp only [newLF]
  apply JoinForm.listF_noDedup
  intro f hf
  simp only [List.mem_append, List.mem_map] at hf
  rcases hf with ((⟨u, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨q, _, rfl⟩) | ⟨x, _, rfl⟩
  · exact guardedNewF_noDedup _ _ (ucViolF_noDedup _ _)
  · exact guardedNewF_noDedup _ _ (compileMC_noDedup _ _ _)
  · exact guardedNewF_noDedup _ _ (overLits_noDedup S q (JoinForm.compileJR_noDedup q))
  · exact guardedNewF_noDedup _ _ (xucViolF_noDedup x)

theorem commitN_fits (S : CSchema) (C P' I : List Fact) (hR : VerdictsFit S C) :
    Fits (commitNF S) (.q [popObj C, popObj P', popObj I]) := by
  refine ⟨⟨⟨trivial, trivial⟩, fun u hu => ?_⟩, fun _ => fits_pure _ rfl _, fun _ => fits_pure _ ?_ _⟩
  · rw [evF_pair] at hu
    simp only [evF_sel] at hu
    cases hu
    exact validLF_fits S C I hR
  · simp [Form.usesDedup, allNullF, listF, newLF_noDedup]

/-! ### The judged create -/

/-- The judged create over ⟨loaded facts, input⟩: the local create's closure (createLV) committed by commitNF. -/
def createNV (S : CSchema) : V :=
  form "COMP" [(commitNF S).toV,
    form "CONS" [form "COMP" [closeStrataV (strata S.rules), joinF.toV], (Form.sel 1).toV, (Form.sel 2).toV]]

def createNVLambda (S : CSchema) : String := vLambda (createNV S)

/-- What it answers: the local stratified model and T where the guarded constraints add no violation over it, else the
loaded facts, F and the violations each adds. -/
def createNSpec (S : CSchema) (P' I : List Fact) : Obj := commitNSpec S (stratSpec S.rules (P' ++ I)) P' I

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The judged create under the mu: lambda's evaluator, running createNV, answers createNSpec wherever the facts of
each fact type the mandatory constraints read are pairs in the loaded facts and the input, and VerdictsFit holds of the
local stratified model. -/
theorem createN_mu (hdd : DedupSpec defs reg) (S : CSchema) (hS : WF S) (P' I : List Fact)
    (h : BinOn S.binFTs (P' ++ I)) (hR : VerdictsFit S (stratSpec S.rules (P' ++ I))) :
    Den defs reg (createNV S) (Obj.q [popObj P', popObj I]).toV = some (createNSpec S P' I).toV := by
  have hb := hd.base
  have hC := closeStrataV_den (reg := reg) hd (strata S.rules) (P' ++ I)
  rw [createNV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ rfl _ _ (joinF_correct P' I)]
  simp only [Option.pure_def, Option.bind_some]
  rw [hC, bridge_pure hd (.sel 1) rfl _ (popObj P') (by rw [evF_sel]; rfl),
    bridge_pure hd (.sel 2) rfl _ (popObj I) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.map_some]
  have hq : V.q #[(popObj (stratSpec S.rules (P' ++ I))).toV, (popObj P').toV, (popObj I).toV] =
      (Obj.q [popObj (stratSpec S.rules (P' ++ I)), popObj P', popObj I]).toV := by simp [Obj.toV, Obj.toVL]
  rw [show closeStrata (strata S.rules) (P' ++ I) = stratSpec S.rules (P' ++ I) from rfl, hq,
    bridge hd (commitNF S) (fun _ => hdd) _ _ (commitN_fits S _ P' I hR)
      (commitN_correct S hS (stratSpec S.rules (P' ++ I)) P' I (stratSpec_binOn S.rules hS.2.1 _ h)
        (fun f hf hb => h f (List.mem_append_left _ hf) hb))]
  rfl

end mu

/-- Where the loaded facts validate the guarded constraints, the judged create answers the local create's verdict and
closure, its refusal naming each guarded constraint's violations over the local closure. -/
theorem createN_valid {S : CSchema} {P' I : List Fact} (hP : validOn S (guardOf S I) P' = true) :
    createNSpec S P' I =
      if validOn S (guardOf S I) (stratSpec S.rules (P' ++ I)) then .q [popObj (stratSpec S.rules (P' ++ I)), T]
      else .q [popObj P', F, .q ((violLSpec S (guardOf S I) (stratSpec S.rules (P' ++ I))).map .q)] := by
  have he : ∀ C : List Fact, (violLSpec S (guardOf S I) C).all (·.isEmpty) = validOn S (guardOf S I) C := by
    intro C
    apply Bool.eq_iff_iff.mpr
    rw [validOn_iff_noViol]
    simp [List.all_eq_true, List.isEmpty_iff]
  rw [createNSpec, commitNSpec, newLSpec_valid _ hP, he]

/-- Where the store validates and is closed under rules that each say a leg and derive no fact type a rule denies, the
loaded facts, its facts of the fact types readsF names, validate every constraint the input's guard picks. -/
theorem judged_store {S : CSchema} {P P' I : List Fact} (hf : Join.DeniedFixed S.rules)
    (hs : ∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) (hc : Sub (stepSpec S.rules P) P) (hP : validSpec S P = true)
    (hL : Same P' (restrict (rdU S (I.map (·.1))) P)) : validOn S (guardOf S I) P' = true := by
  have H := localHyp_of (I := I) hf hs hc
  have hon : validOn S (guardOf S I) P = true := by
    rw [validSpec_split S (guardOf S I), Bool.and_eq_true] at hP
    exact hP.1
  rw [← validOn_guard] at hon ⊢
  rw [validOn_congr S _ (A := P') (B := P) (fun fs hfs hg ft hft v => ?_)]
  · exact hon
  · have hrd := H.readsRd fs hfs hg ft hft
    rw [hL (ft, v), mem_restrict]
    simp [hrd]

/-- Beside the paper's results: a write is judged by the violations it adds. Over any loaded facts P' and input I whose
facts of each fact type the mandatory constraints read are pairs, and whose local stratified model VerdictsFit holds
of: lambda's evaluator answers the judged create (createNV over ⟨P', I⟩) as createNSpec says, the local stratified
model and T where no constraint the input's guard picks has a violation over it that P' does not have, else
P', F and each such constraint's added violations; it commits wherever the local create commits; where P' validates the
guarded constraints it answers the local create's verdict and closure, its refusal naming each guarded constraint's
violations; and P' validates them wherever it is the facts of a store that validates and is closed under rules that
each say a leg and derive no fact type a rule denies, of the fact types readsF names. -/
def JudgedWrite (reg : Reg) (S : CSchema) : Prop :=
  ∀ (P' I : List Fact), BinOn S.binFTs (P' ++ I) → VerdictsFit S (stratSpec S.rules (P' ++ I)) →
    Den dedupTable reg (createNV S) (Obj.q [popObj P', popObj I]).toV = some (createNSpec S P' I).toV ∧
    (validOn S (guardOf S I) (stratSpec S.rules (P' ++ I)) = true →
      createNSpec S P' I = .q [popObj (stratSpec S.rules (P' ++ I)), T]) ∧
    (validOn S (guardOf S I) P' = true →
      createNSpec S P' I =
        if validOn S (guardOf S I) (stratSpec S.rules (P' ++ I)) then .q [popObj (stratSpec S.rules (P' ++ I)), T]
        else .q [popObj P', F, .q ((violLSpec S (guardOf S I) (stratSpec S.rules (P' ++ I))).map .q)]) ∧
    (Join.DeniedFixed S.rules → (∀ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = false) →
      ∀ P, Sub (stepSpec S.rules P) P → validSpec S P = true → Same P' (restrict (rdU S (I.map (·.1))) P) →
        validOn S (guardOf S I) P' = true)

theorem judgedWrite (reg : Reg) (S : CSchema) (hS : WF S) : JudgedWrite reg S :=
  fun P' I h hR =>
    ⟨createN_mu dedupTable_defs.toCoreDefs (dedupSpec dedupTable_defs) S hS P' I h hR,
      fun hv => by simp [createNSpec, commitNSpec, newLSpec_of_validOn P' hv],
      createN_valid, fun hf hs _ hc hP hL => judged_store hf hs hc hP hL⟩

end Core
