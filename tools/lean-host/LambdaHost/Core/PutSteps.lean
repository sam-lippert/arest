import LambdaHost.Core.SqlForms
import LambdaHost.Core.ReachReads
/-
WHAT A WRITE SENDS TO THE STORE. app:put_steps and app:drop_steps take facts to one step for each, in their order: the
put or the drop statement of its fact type, at its values (steps_run). The statement of a fact type is a definition
named for the type, so a step costs the same however many fact types there are. What the store holds after the steps is
Sql.put_store and Sql.drop_store. A new store is made by the statements of its tables and the puts of what the readings
say, in one program (init_run).
-/
namespace Core.Sql
open Mu Algebra Publication Reach

/-- A step of a program: a statement at a fact's values, each bound as its text. -/
def stepO (sql : String) (vs : List String) : Obj := .q [.a "put", .a sql, .q (vs.map .a)]

/-- A table serves the statements of the plans that put facts, and of those that drop them, each by its name. -/
structure Steps (defs : Defs) (reg : Reg) (T : List (String × Plan)) : Prop where
  puts : ∀ k p, T.lookup k = some p → Reach.Stands defs reg ("put " ++ k) (.const (.a p.put))
  drops : ∀ k p, T.lookup k = some p → Reach.Stands defs reg ("drop " ++ k) (.const (.a p.drop))

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (himp : defs["implode"]? = none)
include hd himp

/-- One step for each fact, in their order, by whatever statement stands under its fact type's name. -/
theorem step_run {p : String} {sql : String → String} (R : List Fact)
    (said : ∀ f ∈ R, Reach.Stands defs reg (p ++ f.1) (.const (.a (sql f.1)))) :
    Ans defs reg (.alpha (stepF p)) (popObj R) (.q (R.map fun f => stepO (sql f.1) f.2)) := by
  refine .each hd fun f hf => ?_
  have name : "".intercalate (p :: [Obj.a f.1].map fun v => txt v.toV) = p ++ f.1 := by
    rw [List.map_cons, List.map_nil, String.intercalate_cons_cons, String.intercalate_singleton, String.append_empty]
    rfl
  have found : Ans defs reg (statementF p [.sel 1]) f.obj (.a (sql f.1)) :=
    statementF_run hd himp (vs := [.a f.1]) (by simp [isAtomV, Obj.toV]) (.cons hd (.pure hd rfl rfl) (.nil hd))
      (name ▸ said f hf)
  exact .cons hd (.const hd) (.cons hd found (.cons hd (.pure hd rfl (prim_tl _ _)) (.nil hd)))

/-- **What a write sends**: for each fact to add its fact type's put, for each to drop its drop, at its values. -/
theorem steps_run {T : List (String × Plan)} (served : Steps defs reg T) (R : List Fact)
    (h : ∀ f ∈ R, (T.lookup f.1).isSome) :
    Ans defs reg putStepsF (popObj R) (.q (R.map fun f => stepO (planAt T f.1).put f.2)) ∧
      Ans defs reg dropStepsF (popObj R) (.q (R.map fun f => stepO (planAt T f.1).drop f.2)) := by
  constructor
  · refine step_run hd himp R (sql := fun k => (planAt T k).put) fun f hf => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h f hf)
    simpa only [planAt, hp, Option.getD_some] using served.puts _ _ hp
  · refine step_run hd himp R (sql := fun k => (planAt T k).drop) fun f hf => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (h f hf)
    simpa only [planAt, hp, Option.getD_some] using served.drops _ _ hp

/-- **A new store** is what the database answers to one program: the statements of its tables, then a put of each
fact. -/
theorem init_run {T : List (String × Plan)} (served : Steps defs reg T)
    (put : Reach.Stands defs reg "app:put_steps" putStepsF)
    (ddl : List String) {db v : Obj} (R : List Fact) (h : ∀ f ∈ R, (T.lookup f.1).isSome)
    (runs : Ans defs reg (.prim "sqlite:program") (.q [db, .q (ddl.map (fun d => .q [.a "exec", .a d]) ++
      R.map fun f => stepO (planAt T f.1).put f.2)]) v) :
    Ans defs reg (initF ddl) (.q [db, popObj R]) v :=
  .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.comp hd (.pair hd (.const hd) (.comp hd
    (.pure (v := popObj R) hd rfl rfl) (.named rfl put (steps_run hd himp served R h).1)))
      (.pure hd rfl (by rw [evF_prim, prim_concat2])))) runs

end

/-- What is proved of the program that writes. -/
structure Writes (reg : Reg) : Prop where
  steps : ∀ defs, type_of% (@steps_run defs reg)
  init : ∀ defs, type_of% (@init_run defs reg)

theorem writes (reg : Reg) : Writes reg := ⟨fun defs => @steps_run defs reg, fun defs => @init_run defs reg⟩

end Core.Sql
