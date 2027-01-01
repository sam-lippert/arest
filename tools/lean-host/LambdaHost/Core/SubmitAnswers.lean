import LambdaHost.Core.KeyedCost
import LambdaHost.Core.WriteCommands
/-
WHAT SUBMIT AND AN EDIT WRITE. A host is sent the address of a command that a representation advertised, with a value
for each of its fields. submit reads the representation again and writes only where it advertises exactly one command at
that address now, and where a value stands beside each of its fields, in the order they were shown (submitF_run). What
it writes is one fact, of the fact type that the advertised command names, not one that the caller names: the values,
with the subject in the role that the command names. It is written as assert writes it, so by the same signature and
judgment. Otherwise nothing is written, and the answer is that the address is stale, or that a value is missing. The
answer is the representation read again, with what became of the submission (replyF_run).

An edit is told the facts that an item is to have and those it was shown with. It adds the ones that are new, drops the
ones that are gone, and asks for no change where they are the same (editF_run).
-/
namespace Core
open Mu Algebra

theorem take_eq_range (l : List V) (k : Nat) : l.take k = (List.range (min k l.length)).map fun i => l[i]! := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp at h1
    rw [getElem!_pos l i (by omega)]

set_option maxRecDepth 4000 in
/-- theta:take: a sequence's first k members, or all of them where it has fewer. -/
theorem Den_take {defs : Defs} {reg : Reg} (h : OnBase defs) (l : List V) (k : Nat) (hl : l.length < 2 ^ 63 - 1) :
    Den defs reg (.s "theta:take") (.q #[.q l.toArray, .n k]) = some (.q (l.take k).toArray) := by
  have hd := h.dedupDefs
  have hb : defs["theta:take"]? = some L.«theta:take» :=
    ext_some h (by simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)
  rw [Den_def defs reg hb]
  show Den defs reg (lam% S(A("COMP"), S(A("ALPHA"), A("apply")), A("distr"), S(A("CONS"), S(A("COMP"),
    A("theta:iota"), S(A("COND"), S(A("COMP"), A("lt"), S(A("CONS"), N(2), S(A("COMP"), A("length"), N(1)))), N(2),
    S(A("COMP"), A("length"), N(1)))), N(1)))) _ = _
  have hn : Den defs reg (lam% S(A("COND"), S(A("COMP"), A("lt"), S(A("CONS"), N(2), S(A("COMP"), A("length"), N(1)))),
      N(2), S(A("COMP"), A("length"), N(1)))) (.q #[.q l.toArray, .n k]) = some (.n (min k l.length : Nat)) := by
    rw [eIf hd.base]
    have ht : Den defs reg (lam% S(A("COMP"), A("lt"), S(A("CONS"), N(2), S(A("COMP"), A("length"), N(1)))))
        (.q #[.q l.toArray, .n k]) = some (Mu.tv (decide ((k : Int) < l.length))) := by
      simp [eC hd.base, eS hd.base, compL, eN, select, Den_length_v hd, Den_lt_n hd]
    rw [ht]
    by_cases hk : k < l.length
    · have : ((k : Int) < l.length) := by omega
      simp [this, show isT (Mu.tv true) = true from rfl, eN, select, Nat.min_eq_left (Nat.le_of_lt hk)]
    · have : ¬ ((k : Int) < l.length) := by omega
      simp [this, show isT (Mu.tv false) = false from rfl, eC hd.base, compL, eN, select, Den_length_v hd,
          Nat.min_eq_right (Nat.le_of_not_lt hk)]
  have hio := Den_iota hd (reg := reg) (min k l.length) (by omega)
  have happ : ((nums 1 (min k l.length)).map fun y => V.q #[y, .q l.toArray]).mapM (Den defs reg (.s "apply")) =
      some (l.take k) := by
    rw [nums, List.map_map, mapM_map, take_eq_range, mapM_some _ (fun i : Nat => l[i]!)]
    intro i hi
    simp at hi
    simp only [Function.comp_apply]
    rw [Den_apply_v hd, eN, show ((1 + i : Nat) : Int) = ((i + 1 : Nat) : Int) by omega, sel_v l i (by omega),
      getElem!_pos l i (by omega)]
  simp only [eC hd.base, eS hd.base, eA hd.base, compL, Option.bind_eq_bind, Option.bind_some, List.mapM_cons,
    List.mapM_nil, hn, hio, Option.pure_def, Option.map_some, Den_distr_v hd]
  simp [eN, select, Den_distr_v hd]
  rw [eA hd.base, List.toList_toArray, happ]
  rfl

namespace Serve
open Publication Reach

/-! ## An edit -/

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- What an edit comes to: a change for what is new and what is gone, a write of what is new where nothing is gone, and
that there is nothing to do where the facts are the same. -/
noncomputable def edited (defs : Defs) (reg : Reg) (A : App) (db : Obj) (after before : List Fact) : Option V :=
  let add := after.filter fun f => !decide (f ∈ before)
  let drop := before.filter fun f => !decide (f ∈ after)
  if drop = [] then
    if add = [] then some (Obj.q [.a "committed", .q [], .q []]).toV else write defs reg A db add
  else change defs reg db add drop

/-- **An edit** adds the facts that are new and drops those that are gone. -/
theorem editF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A)) (db : Obj)
    (after before : List Fact) :
    Den defs reg (Crud.edit A).toV (Obj.q [db, popObj after, popObj before]).toV =
      edited defs reg A db after before := by
  let X := Obj.q [db, popObj after, popObj before]
  let add := after.filter fun f => !decide (f ∈ before)
  let drop := before.filter fun f => !decide (f ∈ after)
  have less : ∀ i j (P Q : List Fact), evF (.sel i) X = some (popObj P) → evF (.sel j) X = some (popObj Q) →
      evF (.comp diffF (.pair (.sel i) (.sel j))) X = some (popObj (P.filter fun f => !decide (f ∈ Q))) := by
    intro i j P Q hP hQ
    rw [evF_comp, evF_pair, hP, hQ]
    simp only [Option.bind_some, popObj, diffF_correct, Reach.except_emb (enc := Fact.obj) fun _ _ => obj_inj]
    exact congrArg (fun l : List Fact => some (Obj.q (l.map Fact.obj)))
      (List.filter_congr fun f _ => congrArg (!·) (decide_eq_decide.mpr Iff.rfl))
  have first : Ans defs reg (listF [.sel 1, .comp diffF (.pair (.sel 2) (.sel 3)),
      .comp diffF (.pair (.sel 3) (.sel 2))]) X (.q [db, popObj add, popObj drop]) :=
    .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd (by simp [Form.usesDedup, diffF_noDedup]) (less 2 3 _ _ rfl rfl))
      (.cons hd (.pure hd (by simp [Form.usesDedup, diffF_noDedup]) (less 3 2 _ _ rfl rfl)) (.nil hd)))
  have nul : ∀ i (P : List Fact), evF (.sel i) (Obj.q [db, popObj add, popObj drop]) = some (popObj P) →
      evF (.comp (.prim "null") (.sel i)) (Obj.q [db, popObj add, popObj drop]) = some (tv P.isEmpty) := by
    intro i P hP
    rw [evF_comp, hP, Option.bind_some, popObj, evF_prim, prim_null, List.isEmpty_map]
  show Den defs reg (Form.comp (.cond (.comp (.prim "null") (.sel 3)) (.cond (.comp (.prim "null") (.sel 2))
    (listF [.const (.a "committed"), .const (.q []), .const (.q [])]) (.comp (writeF A) (.pair (.sel 1) (.sel 2))))
      (.prim "app:change")) _).toV _ = _
  rw [Den_after hd first, Den_when hd rfl (nul 3 drop rfl), edited]
  by_cases h3 : drop = []
  · rw [ite_eq_left h3, show drop.isEmpty = true by rw [h3]; rfl, ite_eq_left (rfl : true = true),
      Den_when hd rfl (nul 2 add rfl)]
    by_cases h2 : add = []
    · rw [ite_eq_left h2, show add.isEmpty = true by rw [h2]; rfl, ite_eq_left (rfl : true = true)]
      exact Ans.pure hd rfl rfl
    · rw [if_neg h2, List.isEmpty_eq_false_iff.mpr h2, if_neg (by decide),
        Den_after hd (u := .q [db, popObj add]) (.pure hd rfl rfl), writeF_run hd un]
  · rw [if_neg h3, List.isEmpty_eq_false_iff.mpr h3, if_neg (by decide)]
    rfl

end

/-! ## A command submitted by its address -/

/-- A command as a representation advertises it: what it does, the fact that does it, and its fields. -/
structure Offered where
  transition : Obj
  /-- the fact type it writes a fact of -/
  factType : String
  /-- the subject's role in it, from 1 -/
  role : Nat
  goal : Obj
  /-- where it is submitted -/
  address : Obj
  /-- each field's key, and what is shown of it -/
  fields : List (String × List Obj)

def Offered.obj (o : Offered) : Obj :=
  .q [.q [.a "transition", o.transition], .q [.a "fact type", .a o.factType], .q [.a "role", .n o.role],
    .q [.a "to", o.goal], .q [.a "submit", o.address], .q [.a "fields", .q (o.fields.map fun f => .q (.a f.1 :: f.2))]]

/-- The address of a transition of an item. -/
def addressO (table id transition : String) : Obj := .q [.a "submit", .a table, .a id, .a transition]

/-- The fact a command writes: the values given, with the subject in its role. -/
def Offered.fact (o : Offered) (id : String) (values : List String) : Fact :=
  (o.factType, values.take (o.role - 1) ++ id :: values.drop (o.role - 1))

def missingO : Obj := .q [.a "refused", .q [.q [.a "Supply every required role in the displayed order."]]]
def staleO : Obj := .q [.a "stale", .q []]

/-- What a submission comes to, given what the representation offers now: the one fact written, or nothing. -/
noncomputable def submitted (defs : Defs) (reg : Reg) (A : App) (db : Obj) (who : String) (offers : List Offered)
    (table id transition : String) (entered : List (String × String)) : Option V :=
  match offers.filter fun o => Obj.beq (addressO table id transition) o.address with
  | [o] =>
    if entered.map Prod.fst = o.fields.map Prod.fst ∧ "" ∉ entered.map Prod.snd then
      signedWrite A who [o.fact id (entered.map Prod.snd)] (write defs reg A db [o.fact id (entered.map Prod.snd)])
    else some missingO.toV
  | _ => some staleO.toV

section
variable {defs : Defs} {reg : Reg} (hB : OnBase defs)
include hB

theorem Ans.take {xs : List Obj} {k : Nat} (hl : xs.length < 2 ^ 63 - 1) :
    Ans defs reg (.prim "theta:take") (.q [.q xs, .n k]) (.q (xs.take k)) := by
  have := Den_take (reg := reg) hB (xs.map Obj.toV) k (by simpa using hl)
  rw [← List.map_take] at this
  show Den defs reg (.s "theta:take") _ = _
  simpa [Obj.toV, toVL_eq] using this

theorem Ans.drop {xs : List Obj} {k : Nat} (hk : k ≤ xs.length) (hl : xs.length < 2 ^ 63 - 1) :
    Ans defs reg (.prim "theta:drop") (.q [.q xs, .n k]) (.q (xs.drop k)) := by
  have := Den_drop hB.dedupDefs (reg := reg) (xs.map Obj.toV) k (by simpa using hk) (by simpa using hl)
  rw [← List.map_drop] at this
  show Den defs reg (.s "theta:drop") _ = _
  simpa [Obj.toV, toVL_eq] using this

/-- What the last step of a submission does with the request and what became of it. -/
def replyF : Form := match Commands.transitionSubmitWith "verb:assert" with
  | .comp f _ => f
  | f => f

omit hB in
theorem atoms_inj {a b : List String} : a.map Obj.a = b.map Obj.a ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (List.map fun o => match o with | Obj.a s => s | _ => "") h
  simpa [List.map_map, Function.comp_def] using this

/-- **submit** writes the one fact of the command that the representation offers at the address now, where a value is
given for each of its fields, and else nothing; and answers with the representation as it is then. -/
theorem submitF_run {A : App} (un : Reach.Stands defs reg "app:unplaced" (unplacedF A))
    (asserts : Reach.Stands defs reg "verb:assert" (assertF A)) {db : Obj} {who table id transition : String}
    {given : List (String × String)} {more props : List Obj} {offers : List Offered} {name : Obj}
    (read : Ans defs reg (.prim "verb:resource") (.q [db, .a who, .q [.q [.a table, .a id]]]) (.q props))
    (shown : props[6]? = some (.q [name, .q (offers.map Offered.obj)]))
    (placed : ∀ o ∈ offers, 1 ≤ o.role ∧ o.role ≤ o.fields.length + 1) (small : given.length < 2 ^ 62) :
    let X := Obj.q [db, .a who, .q (.a table :: .a id :: .a transition ::
      .q (given.map fun p => .q [.a p.1, .a p.2]) :: more)]
    Den defs reg (Commands.transitionSubmitWith "verb:assert").toV X.toV =
      (submitted defs reg A db who offers table id transition given).bind fun v =>
        Den defs reg replyF.toV (.q #[X.toV, v]) := by
  intro X
  have hd := hB.coreDefs
  obtain ⟨L, found⟩ : ∃ L, L = offers.filter fun o => Obj.beq (addressO table id transition) o.address := ⟨_, rfl⟩
  let Y := Obj.q [X, .q (L.map Offered.obj)]
  let P := Obj.q [db, .a who, .q [.q [.a table, .a id]]]
  let act : Form := .comp (.sel 1) (.sel 2)
  let fields : Form := .comp (argF 4) (.sel 1)
  let values : Form := .comp (.alpha (.sel 2)) fields
  let keys : Form := .comp (.alpha (.sel 1)) fields
  let expected : Form := .comp (.alpha (.sel 1)) (.comp (.sel 2) (.comp (.sel 6) act))
  let ok : Form := .comp (.prim "and") (.pair (.comp (.prim "eq") (.pair keys expected))
    (.comp (.prim "not") (.comp (.prim "member") (.pair (.const (.a "")) values))))
  let before : Form := .comp (.prim "-") (.pair (.comp (.sel 2) (.comp (.sel 3) act)) (.const (.n 1)))
  let args : Form := .comp (.prim "cat") (.pair (.comp (.prim "theta:take") (.pair values before))
    (.comp (.prim "apndl") (.pair (.comp (argF 2) (.sel 1)) (.comp (.prim "theta:drop") (.pair values before)))))
  let fact : Form := .comp (.prim "apndl") (.pair (.comp (.sel 2) (.comp (.sel 2) act)) args)
  let write_ : Form := .comp (.prim "verb:assert")
    (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), listF [listF [fact]]])
  let missing : Form := listF [.const (.a "refused"),
    listF [listF [.const (.a "Supply every required role in the displayed order.")]]]
  let verdict : Form := .cond (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n 1))))
    (.cond ok write_ missing) (listF [.const (.a "stale"), .const (.q [])])
  -- the commands offered at the address now
  have hmenu : Ans defs reg (.comp (.alpha (.sel 2)) (.comp (.filter (.comp (.prim "eq") (.pair (.sel 1)
      (.comp (.sel 2) (.comp (.sel 5) (.sel 2)))))) (.comp (.prim "distl") (.pair
        (listF [.const (.a "submit"), argF 1, argF 2, argF 3]) (.comp (.sel 2) (.comp (.sel 7)
          (.comp (.prim "verb:resource") (listF [dbF, .sel 2, listF [.pair (argF 1) (argF 2)]])))))))) X
      (.q (L.map Offered.obj)) := by
    rw [found]
    have h1 : Ans defs reg (.comp (.prim "verb:resource") (listF [dbF, .sel 2, listF [.pair (argF 1) (argF 2)]])) X
        (.q props) := .comp hd (u := P) (.pure hd rfl rfl) read
    have h2 := Ans.comp hd (Ans.comp hd h1 (.pure (f := .sel 7) hd rfl (by rw [evF_sel]; exact shown)))
      (.pure (f := .sel 2) (v := .q (offers.map Offered.obj)) hd rfl rfl)
    have h3 := Ans.bin (k := "distl") (f := listF [.const (.a "submit"), argF 1, argF 2, argF 3])
      (a := addressO table id transition) hd rfl (.pure hd rfl rfl) h2 (prim_distl _ _)
    rw [List.map_map] at h3
    refine .comp hd (.comp hd h3 (.pure hd rfl (filter_ev
      (b := fun o => Obj.beq (addressO table id transition) o.address) fun o _ => ?_))) (.pure hd rfl (each_ev
        fun o _ => rfl))
    rw [evF_comp, show evF (.pair (.sel 1) (.comp (.sel 2) (.comp (.sel 5) (.sel 2)))) _ =
      some (.q [addressO table id transition, o.address]) from rfl, Option.bind_some, evF_prim, prim_eq]
  -- the submission is judged over ⟨the request, those commands⟩
  have judged : Den defs reg verdict.toV Y.toV = submitted defs reg A db who offers table id transition given := by
    have hlen : evF (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n 1)))) Y =
        some (tv (decide (L.length = 1))) := by
      have h1 : evF (.comp (.prim "length") (.sel 2)) Y = some (.n L.length) := by
        rw [evF_comp, show evF (.sel 2) Y = some (.q (L.map Offered.obj)) from rfl, Option.bind_some, evF_prim]
        simp [prim]
      rw [evF_comp, evF_pair, h1, evF_const]
      show prim "eq" (.q [.n L.length, .n 1]) = _
      rw [prim_eq]
      refine congrArg (fun b => some (tv b)) ?_
      rw [Bool.eq_iff_iff, DS.beq_iff, decide_eq_true_eq, Obj.n.injEq]
    rw [submitted, ← found, Den_when hd rfl hlen]
    rcases L with _ | ⟨o, _ | ⟨_, _⟩⟩
    · rw [decide_eq_false (by simp), ite_eq_right (by decide)]
      exact Ans.pure hd rfl rfl
    · rw [List.length_singleton, decide_eq_true rfl, ite_eq_left (rfl : true = true)]
      have ho : o ∈ offers := (List.mem_filter.mp (show o ∈ offers.filter _ from
        found ▸ List.mem_singleton.mpr rfl)).1
      have hY : Y = .q [X, .q [o.obj]] := rfl
      have hact : evF act Y = some o.obj := by rw [hY]; rfl
      have hfields : evF fields Y = some (.q (given.map fun p => .q [.a p.1, .a p.2])) := rfl
      have hvalues : evF values Y = some (.q ((given.map Prod.snd).map .a)) := by
        rw [evF_comp, hfields, Option.bind_some, List.map_map]
        exact each_ev fun _ _ => rfl
      have hkeys : evF keys Y = some (.q ((given.map Prod.fst).map .a)) := by
        rw [evF_comp, hfields, Option.bind_some, List.map_map]
        exact each_ev fun _ _ => rfl
      have hexpected : evF expected Y = some (.q ((o.fields.map Prod.fst).map .a)) := by
        rw [evF_comp, show evF (.comp (.sel 2) (.comp (.sel 6) act)) Y =
          some (.q (o.fields.map fun f => .q (.a f.1 :: f.2))) by rw [evF_comp, evF_comp, hact]; rfl, Option.bind_some,
          List.map_map]
        exact each_ev fun _ _ => rfl
      have hok : evF ok Y = some (tv (decide (given.map Prod.fst = o.fields.map Prod.fst ∧
          "" ∉ given.map Prod.snd))) := by
        have h1 : evF (.comp (.prim "eq") (.pair keys expected)) Y =
            some (tv (decide (given.map Prod.fst = o.fields.map Prod.fst))) := by
          rw [evF_comp, evF_pair, hkeys, hexpected]
          simp only [Option.bind_some, evF_prim, prim_eq]
          refine congrArg (fun b => some (tv b)) ?_
          rw [Bool.eq_iff_iff, DS.beq_iff, decide_eq_true_eq, Obj.q.injEq, atoms_inj]
        have h2 : evF (.comp (.prim "not") (.comp (.prim "member") (.pair (.const (.a "")) values))) Y =
            some (tv (!decide ("" ∈ given.map Prod.snd))) := by
          rw [evF_comp, evF_comp, evF_pair, evF_const, hvalues]
          simp only [Option.bind_some, evF_prim, prim_member, any_beq_atoms, prim_not]
        rw [evF_comp, evF_pair, h1, h2]
        simp only [Option.bind_some, evF_prim, prim_and]
        refine congrArg (fun b => some (tv b)) ?_
        rw [Bool.eq_iff_iff]
        simp
      rw [Den_when hd rfl hok]
      by_cases h : given.map Prod.fst = o.fields.map Prod.fst ∧ "" ∉ given.map Prod.snd
      · rw [decide_eq_true h, ite_eq_left (rfl : true = true)]
        refine Eq.trans ?_ (ite_eq_left h).symm
        have same : given.length = o.fields.length := by simpa using congrArg List.length h.1
        obtain ⟨r1, r2⟩ := placed o ho
        let vs := given.map Prod.snd
        have hvs : vs.length = given.length := List.length_map ..
        have hv : Ans defs reg values Y (.q (vs.map .a)) := .pure hd rfl hvalues
        have hb : Ans defs reg before Y (.n (o.role - 1)) := by
          refine .comp hd (u := .q [.n o.role, .n 1]) (.pure hd rfl ?_) ?_
          · rw [evF_pair, evF_comp, evF_comp, hact]; rfl
          · have := Den_minus hB.dedupDefs (reg := reg) (o.role : Int) 1 (by simp only [MIN]; omega)
              (by simp only [MAX]; omega)
            rw [show ((o.role : Int) - 1) = ((o.role - 1 : Nat) : Int) by omega] at this
            exact this
        have hl : (vs.map Obj.a).length < 2 ^ 63 - 1 := by rw [List.length_map]; omega
        have htake : Ans defs reg (.comp (.prim "theta:take") (.pair values before)) Y
            (.q ((vs.map .a).take (o.role - 1))) :=
          .comp hd (.pair hd hv hb) (Serve.Ans.take hB hl)
        have hdrop : Ans defs reg (.comp (.prim "theta:drop") (.pair values before)) Y
            (.q ((vs.map .a).drop (o.role - 1))) :=
          .comp hd (.pair hd hv hb) (Serve.Ans.drop hB (by rw [List.length_map]; omega) hl)
        have hargs : Ans defs reg args Y (.q ((o.fact id vs).2.map .a)) := by
          have h1 := Ans.bin (k := "apndl") (f := .comp (argF 2) (.sel 1)) (a := .a id) hd rfl (.pure hd rfl rfl) hdrop
            (prim_apndl _ _)
          have h2 : Ans defs reg (.prim "cat") (.q [.q ((vs.map .a).take (o.role - 1)),
              .q (.a id :: (vs.map .a).drop (o.role - 1))]) (.q ((o.fact id vs).2.map .a)) := by
            have := Den_cat_v hB.dedupDefs (reg := reg) (((vs.map Obj.a).take (o.role - 1)).map Obj.toV)
              ((Obj.a id :: (vs.map Obj.a).drop (o.role - 1)).map Obj.toV)
            rw [← List.map_append] at this
            show Den defs reg (.s "cat") _ = _
            rw [Offered.fact, List.map_append, List.map_cons, List.map_take, List.map_drop]
            simpa [Obj.toV, toVL_eq] using this
          exact .comp hd (.pair hd htake h1) h2
        have hfact : Ans defs reg fact Y (o.fact id vs).obj :=
          .bin (k := "apndl") hd rfl (.pure (v := .a o.factType) hd rfl (by rw [evF_comp, evF_comp, hact]; rfl)) hargs
            (prim_apndl _ _)
        have hcall : Ans defs reg (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), listF [listF [fact]]]) Y
            (.q [db, .a who, .q [popObj [o.fact id vs]]]) :=
          .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.cons hd (.cons hd hfact (.nil hd))
            (.nil hd)) (.nil hd)))
        show Den defs reg write_.toV Y.toV = _
        rw [Den_after hd hcall]
        show Den defs reg (.s "verb:assert") _ = _
        rw [asserts]
        exact assertF_run hd un db who [o.fact id vs] [] _ (.inl ⟨rfl, rfl⟩)
      · rw [decide_eq_false h, ite_eq_right (by decide)]
        exact (show Den defs reg missing.toV Y.toV = some missingO.toV from Ans.pure hd rfl rfl).trans
          (ite_eq_right h).symm
    · rw [decide_eq_false (by simp), ite_eq_right (by decide)]
      exact Ans.pure hd rfl rfl
  have both : Ans defs reg (.pair (.prim "id") _) X Y := .pair hd (.pure hd rfl (prim_id X)) hmenu
  have hb := hB.baseDefs
  show Den defs reg (form "COMP" [replyF.toV, form "COMP" [form "CONS" [(Form.sel 1).toV, verdict.toV], _]]) X.toV = _
  rw [Den_comp defs reg hb.base.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_comp defs reg hb.base.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  refine (congrArg (fun o : Option V => (o.bind (Den defs reg (form "CONS" [(Form.sel 1).toV, verdict.toV]))).bind
    (Den defs reg replyF.toV)) both).trans ?_
  rw [Option.bind_some, Den_cons reg hb.base]
  simp only [List.mapM_cons, List.mapM_nil, judged,
    show Den defs reg (Form.sel 1).toV Y.toV = some X.toV from Ans.pure (f := .sel 1) hd rfl rfl]
  cases submitted defs reg A db who offers table id transition given <;> rfl

/-- The status that tells a caller what became of a submission. -/
def statusOf (outcome : String) : String :=
  if outcome = "committed" then "200" else if outcome = "refused" then "422" else "409"

/-- **What submit answers**: the representation as it is read then, under the status of what became of the submission,
with that outcome and, of a refusal, its reasons. -/
theorem replyF_run {db : Obj} {who table id outcome : String} {rest props : List Obj} {first : Obj}
    {reasons : List (Obj × List Obj)}
    (read : Ans defs reg (.prim "verb:resource") (.q [db, .a who, .q [.q [.a table, .a id]]]) (.q (first :: props))) :
    Ans defs reg replyF (.q [.q [db, .a who, .q (.a table :: .a id :: rest)],
        .q [.a outcome, .q (reasons.map fun r => .q (r.1 :: r.2))]])
      (.q (.q [.a "status", .a (statusOf outcome)] :: props ++ [.q [.a "outcome", .a outcome],
        .q [.a "details", .q (if outcome = "refused" then reasons.map fun r => .q [r.1] else [])]])) := by
  have hd := hB.coreDefs
  let X := Obj.q [db, .a who, .q (.a table :: .a id :: rest)]
  let Z := Obj.q [X, .q [.a outcome, .q (reasons.map fun r => .q (r.1 :: r.2))]]
  let out : Form := .comp (.sel 1) (.sel 2)
  have is : ∀ t : String, evF (.comp (.prim "eq") (.pair out (.const (.a t)))) Z =
      some (tv (decide (outcome = t))) := by
    intro t
    rw [evF_comp, show evF (.pair out (.const (.a t))) Z = some (.q [.a outcome, .a t]) from rfl, Option.bind_some,
      evF_prim, prim_eq]
    refine congrArg (fun b => some (tv b)) ?_
    rw [Bool.eq_iff_iff, DS.beq_iff, decide_eq_true_eq, Obj.a.injEq]
  have status : Ans defs reg (.cond (.comp (.prim "eq") (.pair out (.const (.a "committed")))) (.const (.a "200"))
      (.cond (.comp (.prim "eq") (.pair out (.const (.a "refused")))) (.const (.a "422")) (.const (.a "409")))) Z
      (.a (statusOf outcome)) := by
    refine .when hd rfl (is _) (fun h => ?_) fun h => .when hd rfl (is _) (fun h' => ?_) fun h' => ?_
    · rw [statusOf, if_pos (of_decide_eq_true h)]; exact .const hd
    · rw [statusOf, if_neg (of_decide_eq_false h), if_pos (of_decide_eq_true h')]; exact .const hd
    · rw [statusOf, if_neg (of_decide_eq_false h), if_neg (of_decide_eq_false h')]; exact .const hd
  have details : Ans defs reg (.cond (.comp (.prim "eq") (.pair out (.const (.a "refused"))))
      (.comp (.alpha (listF [.sel 1])) (.comp (.sel 2) (.sel 2))) (.const (.q []))) Z
      (.q (if outcome = "refused" then reasons.map fun r => .q [r.1] else [])) := by
    refine .when hd rfl (is _) (fun h => ?_) fun h => ?_
    · rw [if_pos (of_decide_eq_true h)]
      exact .comp hd (.pure hd rfl rfl) (.each hd fun r _ => .pure hd rfl rfl)
    · rw [if_neg (of_decide_eq_false h)]; exact .const hd
  have again : Ans defs reg (.comp (.comp (.prim "verb:resource") (listF [dbF, .sel 2, listF [.pair (argF 1)
      (argF 2)]])) (.sel 1)) Z (.q (first :: props)) :=
    .comp hd (u := X) (.pure hd rfl rfl) (.comp hd (.pure hd rfl rfl) read)
  have head := Ans.bin (k := "apndl") hd rfl (.pair hd (.const hd (o := .a "status")) status)
    (.op (k := "tl") hd rfl again (prim_tl _ _)) (prim_apndl _ _)
  have tail_ : Ans defs reg (listF [.pair (.const (.a "outcome")) out, .pair (.const (.a "details")) _]) Z _ :=
    .cons hd (.pair hd (.const hd) (.pure hd rfl rfl)) (.cons hd (.pair hd (.const hd) details) (.nil hd))
  refine .comp hd (.pair hd head tail_) ?_
  have := Den_cat_v hB.dedupDefs (reg := reg) ((Obj.q [.a "status", .a (statusOf outcome)] :: props).map Obj.toV)
    ([Obj.q [.a "outcome", .a outcome], .q [.a "details", .q (if outcome = "refused" then
      reasons.map fun r => .q [r.1] else [])]].map Obj.toV)
  rw [← List.map_append] at this
  show Den defs reg (.s "cat") _ = _
  simpa [Obj.toV, toVL_eq] using this

end
end Serve
end Core
