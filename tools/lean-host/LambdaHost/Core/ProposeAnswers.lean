import LambdaHost.Core.ReadCommands
import LambdaHost.Core.DesignSteps
/-
WHAT THE FACTS SHOW OF A FACT TYPE (propose [fact type]).

The verb puts the facts that the store holds of a fact type through steps 4 and 5 of the design procedure (Core.Steps), and answers the
uniquenesses and mandatory roles that those facts show. They are what a modeler puts to the domain expert, and no constraint of the app:
the facts that come may show otherwise.
-/
namespace Core.Serve
open Mu Algebra Publication Reach

/-- What evidenceF answers of a fact type k with the players ps, the facts R and the instances ts of each object type. -/
def evidence (k : String) (ps : List String) (R : List (List String)) (ts : List (String × List String)) : Obj :=
  if R.isEmpty then .q [.a k, row ps, .q [], .q [], .a "0"] else
    let texts (K : List Nat) : Obj := .q (K.map fun i => .a (toString (1 + i)))
    .q [.a k, row ps, .q ((Steps.keys ps.length R).map texts), texts (((⟨k, ps, [], [], R⟩ : Steps.Design).withMust ts).must), .a (toString R.length)]

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) {one many whole : List Obj} {quote : String → String} {db caller : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}

/-- The instances of an object type, as the store files them. -/
def instancesOf (role : String → Nat → List String → List (List String)) (ik t : String) : List String :=
  (ddS ((role ik 1 [t]).map (ik, ·))).map fun f => f.2.headD ""

include hd

theorem instancesF_run (hq : DedupSpec defs reg) (h : Answered defs reg one many whole quote db w O role all) {ik : String} (wide : w ik = some 2)
    (said : (statement one (.q [.a ik, .n 2])).isSome) (t : String) :
    Ans defs reg (instancesF ik) (.q [db, .a t]) (Steps.typeObj (t, instancesOf role ik t)) := by
  obtain ⟨sql, said⟩ := Option.isSome_iff_exists.mp said
  have got := readRolesF_run hd hq h.implode (h.oneSaid _ _ _ said) (h.fewAt _ _ _) (h.byOne ik 1 sql said t)
  refine .pair hd (.pure hd rfl rfl) (.comp hd (.comp hd (.pure (v := .q [db, .q [.q [.q [.a ik, .n 2], .a t]]]) hd rfl rfl) (.named rfl h.roles got)) (.pure hd rfl ?_))
  rw [popObj, row, instancesOf, List.map_map]
  refine each_ev fun f m => ?_
  obtain ⟨vs, mv, rfl⟩ := List.mem_map.mp (mem_ddS.mp m)
  have := h.wide _ _ ((h.heldAt _ _ _ _).mp mv).1
  rw [wide] at this
  match vs, this with
  | [a, b], _ => rfl

/-- **What propose answers of a fact type is what steps 4 and 5 show of its facts** (Steps.mem_keys, Steps.mem_must). -/
theorem evidenceF_run (hS : Steps.StepDefs defs) (hq : DedupSpec defs reg) (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased whole)
    {ik : String} (wide : w ik = some 2) (said : (statement one (.q [.a ik, .n 2])).isSome) (k : String) (ps : List String)
    (fits : (⟨k, ps, [], [], rowsOf whole all k⟩ : Steps.Design).Fits) :
    Ans defs reg (evidenceF ik) (.q [db, .a k, row ps]) (evidence k ps (rowsOf whole all k) ((ddS ps).map fun t => (t, instancesOf role ik t))) := by
  let R := rowsOf whole all k
  let ts := (ddS ps).map fun t => (t, instancesOf role ik t)
  let X : Obj := .q [db, .a k, row ps]
  let d : Steps.Design := ⟨k, ps, [], [], R⟩
  have rows : Ans defs reg (.comp (.sel 2) (.comp (.sel 1) (.comp (.prim "app:load") (.pair (.sel 1) (listF [.sel 2]))))) X (.q (R.map row)) :=
    .comp hd (.comp hd (.comp hd (.pure (v := .q [db, .q ([k].map .a)]) hd rfl rfl) (load_run hd h fit [k])) (.pure hd rfl rfl)) (.pure hd rfl rfl)
  have first : Ans defs reg (listF [listF [.sel 2, .sel 3, .const (.q []), .const (.q []), .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "app:load") (.pair (.sel 1) (listF [.sel 2]))))]]) X (.q ([d].map Steps.Design.obj)) :=
    .cons hd (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.const hd) (.cons hd (.const hd) (.cons hd rows (.nil hd)))))) (.nil hd)
  have once : Ans defs reg (.comp (.prim "dedup") (.sel 3)) X (.q ((ddS ps).map .a)) := by
    rw [← dedupL_emb (enc := Obj.a) fun x y => by rw [Bool.eq_iff_iff, DS.beq_iff]; simp]
    exact .dedup hd hq (.pure hd rfl rfl) (by simpa using fits.roles)
  have types : Ans defs reg (.comp (.alpha (instancesF ik)) (.comp (.prim "distl") (.pair (.sel 1) (.comp (.prim "dedup") (.sel 3))))) X (.q (ts.map Steps.typeObj)) := by
    refine .comp hd (.comp hd (.pair hd (.pure (v := db) hd rfl rfl) once) (.pure (v := .q ((ddS ps).map fun t => .q [db, .a t])) hd rfl (by rw [evF_prim, prim_distl, List.map_map]; rfl))) ?_
    rw [List.map_map]
    exact .each hd fun t _ => instancesF_run hd hq h wide said t
  have s4 : Ans defs reg (.prim "csdp:s4") (Steps.state [d] ts) (Steps.state [{ d with keys := Steps.keys ps.length R }] ts) :=
    Steps.Den_s4 hS [d] ts fun e m => by rw [List.mem_singleton.mp m]; exact fits
  have s5 : Ans defs reg (.prim "csdp:s5") (Steps.state [{ d with keys := Steps.keys ps.length R }] ts) (Steps.state [({ d with keys := Steps.keys ps.length R } : Steps.Design).withMust ts] ts) :=
    Steps.Den_s5 hS [{ d with keys := Steps.keys ps.length R }] ts (fun e m => by rw [List.mem_singleton.mp m]; exact ⟨fits.wide, fits.roles, fits.rows⟩)
      fun e m p mp => by
        rw [List.mem_singleton.mp m] at mp
        exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, mem_ddS.mpr mp, rfl⟩, rfl⟩
  have design := Ans.comp hd (.comp hd (.comp hd (.comp hd (.pair hd first types) s4) s5) (.pure (f := .sel 1) hd rfl rfl)) (.pure (f := .sel 1) hd rfl rfl)
  refine .comp hd design ?_
  have num : ∀ K : List Nat, evF (.alpha (.prim "ntoa")) (Steps.roles K) = some (.q (K.map fun i => .a (toString (1 + i)))) := fun K =>
    each_ev fun i _ => Nested.given_ntoa _
  refine .when (b := R.isEmpty) hd rfl (by simp [evF_comp, evF_sel, evF_prim, prim_null, Steps.Design.obj, Steps.Design.withMust, d]) (fun e => ?_) fun e => ?_
  · rw [evidence, ite_eq_left (by exact e)]; exact .pure hd rfl rfl
  · rw [evidence, ite_eq_right (by simpa using e)]
    refine .cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.comp hd (.pure (v := .q ((Steps.keys ps.length R).map Steps.roles)) hd rfl rfl) (.pure hd rfl (each_ev fun K _ => num K)))
      (.cons hd (.comp hd (.pure (v := Steps.roles _) hd rfl rfl) (.pure hd rfl (num _)))
      (.cons hd (.comp hd (.comp hd (.pure (v := .q (R.map row)) hd rfl rfl) (.pure (v := .n R.length) hd rfl (by rw [evF_prim, prim_length, List.length_map]))) (.pure hd rfl (Nested.given_ntoa _))) (.nil hd)))))
omit hd in
/-- An instance is what the store files under the object type. -/
theorem mem_instances (h : Answered defs reg one many whole quote db w O role all) {ik t x : String} (wide : w ik = some 2) : x ∈ instancesOf role ik t ↔ O (ik, [x, t]) := by
  simp only [instancesOf, List.mem_map, mem_ddS]
  constructor
  · rintro ⟨_, ⟨vs, mv, rfl⟩, rfl⟩
    obtain ⟨o, at_⟩ := (h.heldAt _ _ _ _).mp mv
    have := h.wide _ _ o
    rw [wide] at this
    match vs, this with
    | [a, b], _ => simp [valueAt?] at at_; subst at_; exact o
  · intro o
    exact ⟨_, ⟨[x, t], (h.heldAt _ _ _ _).mpr ⟨o, by simp [valueAt?]⟩, rfl⟩, rfl⟩

omit hd in
/-- **A role is answered as mandatory exactly where the store holds an instance of its player, and every one that it holds plays the role.** -/
theorem shown_mandatory (h : Answered defs reg one many whole quote db w O role all) {ik k : String} (wide : w ik = some 2) {ps : List String}
    (there : (statement whole (.a k)).isSome) {i : Nat} (hi : i < ps.length) :
    i ∈ ((⟨k, ps, [], [], rowsOf whole all k⟩ : Steps.Design).withMust ((ddS ps).map fun t => (t, instancesOf role ik t))).must ↔
      (∃ x, O (ik, [x, ps[i]])) ∧ ∀ x, O (ik, [x, ps[i]]) → ∃ vs, O (k, vs) ∧ vs[i]?.getD "" = x := by
  have pop : Steps.popOf ((ddS ps).map fun t => (t, instancesOf role ik t)) ps[i] = instancesOf role ik ps[i] := by
    have m : ps[i] ∈ ddS ps := mem_ddS.mpr (List.getElem_mem hi)
    have : ∀ l : List String, ps[i] ∈ l → ((l.map fun t => (t, instancesOf role ik t)).filter fun p => p.1 == ps[i]).head? = some (ps[i], instancesOf role ik ps[i]) := by
      intro l
      induction l with
      | nil => intro m; cases m
      | cons t l ih =>
        intro m
        rw [List.map_cons, List.filter_cons]
        by_cases e : t = ps[i]
        · subst e; simp
        · rw [ite_eq_right (by simpa using e)]; exact ih ((List.mem_cons.mp m).resolve_left fun e' => e e'.symm)
    rw [Steps.popOf, this _ m]; rfl
  rw [Steps.mem_must]
  simp only [List.getElem?_eq_getElem hi, Option.getD_some, pop, hi, true_and, rowsOf, there, ite_true, h.held, ← mem_instances h wide]
  refine and_congr ⟨fun ne => ?_, fun ⟨x, m⟩ e => by rw [e] at m; cases m⟩ Iff.rfl
  obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨x, m⟩

/-- propose with no fact type named. -/
theorem propose_all (A : App) : Ans defs reg (proposeF A) (.q [db, caller, .q []]) (.q ((proposals A).map proposalO)) :=
  .when (b := true) hd rfl rfl (fun _ => .const hd) fun h => by cases h

theorem propose_found (A : App) (k : String) (v : Obj)
    (run : ∀ found, found = (proposals A).filter (fun p => p.1 == k) →
      Ans defs reg (.cond (.comp (.prim "null") (.sel 3)) (.comp Ask.strangeF (listF [.sel 2]))
        (.comp (evidenceF A.ik) (listF [.sel 1, .sel 2, .comp (.sel 2) (.comp (.sel 1) (.sel 3))]))) (.q [db, .a k, .q (found.map proposalO)]) v) :
    Ans defs reg (proposeF A) (.q [db, caller, .q [.a k]]) v := by
  refine .when (b := false) hd rfl rfl (fun h => by cases h) fun _ => .comp hd ?_ (run _ rfl)
  refine .pure hd rfl ?_
  have found : evF (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))) (.q ((proposals A).map fun p => .q [.a k, proposalO p])) =
      some (.q (((proposals A).filter fun p => p.1 == k).map fun p => .q [.a k, proposalO p])) :=
    filter_ev fun p _ => by
      simp only [evF_comp, evF_pair, evF_sel, proposalO, evF_prim, prim, Option.bind_some, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.reduceSub]
      refine congrArg (fun b => some (tv b)) ?_
      rw [Bool.eq_iff_iff, DS.beq_iff]; simp only [Obj.a.injEq, beq_iff_eq]; exact eq_comm
  have out : evF (.alpha (.sel 2)) (.q (((proposals A).filter fun p => p.1 == k).map fun p => .q [.a k, proposalO p])) = some (.q (((proposals A).filter fun p => p.1 == k).map proposalO)) :=
    each_ev fun p _ => rfl
  simp only [evF_listF, List.mapM_cons, List.mapM_nil, evF_comp, evF_pair, evF_sel, dbF, argF, evF_const, evF_prim, prim_distl, List.map_map, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Nat.reduceSub, Option.bind_some, Option.pure_def, Option.bind_eq_bind, Nat.sub_self]
  rw [show ((proposals A).map ((fun z => Obj.q [.a k, z]) ∘ proposalO)) = (proposals A).map fun p => .q [.a k, proposalO p] from rfl, found, Option.bind_some, out]
  rfl

/-- A name of no fact type is refused. -/
theorem propose_none (A : App) (k : String) (no : ∀ p ∈ proposals A, p.1 ≠ k) :
    Ans defs reg (proposeF A) (.q [db, caller, .q [.a k]]) (.q [.a "refused", .q [.q [.a "no fact type", .a k]]]) :=
  propose_found hd A k _ fun found e => by
    obtain rfl : found = [] := by rw [e]; exact List.filter_eq_nil_iff.mpr fun p m => by simpa using no p m
    exact .when (b := true) hd rfl rfl (fun _ => .pure hd rfl rfl) fun h => by cases h

/-- **propose [fact type] answers what steps 4 and 5 of the design procedure show of its facts** (evidenceF_run). -/
theorem propose_run (hS : Steps.StepDefs defs) (hq : DedupSpec defs reg) (h : Answered defs reg one many whole quote db w O role all) (fit : Phrased whole)
    (A : App) (wide : w A.ik = some 2) (said : (statement one (.q [.a A.ik, .n 2])).isSome) {p : String × List String × Obj × Obj} {rest : List (String × List String × Obj × Obj)}
    (there : (proposals A).filter (fun q => q.1 == p.1) = p :: rest) (fits : (⟨p.1, p.2.1, [], [], rowsOf whole all p.1⟩ : Steps.Design).Fits) :
    Ans defs reg (proposeF A) (.q [db, caller, .q [.a p.1]]) (evidence p.1 p.2.1 (rowsOf whole all p.1) ((ddS p.2.1).map fun t => (t, instancesOf role A.ik t))) :=
  propose_found hd A p.1 _ fun found e => by
    rw [e, there]
    exact .when (b := false) hd rfl rfl (fun h => by cases h) fun _ =>
      .comp hd (.pure (v := .q [db, .a p.1, row p.2.1]) hd rfl rfl) (evidenceF_run hd hS hq h fit wide said p.1 p.2.1 fits)
end

end Core.Serve
