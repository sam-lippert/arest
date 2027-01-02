import LambdaHost.Core.StoreReads
import LambdaHost.Core.ReachReads
/-
WHAT A WRITE SENDS TO THE STORE. app:put_steps and app:drop_steps take facts to one step for each, in their order: what
the store's file:put or file:drop says of it (steps_run). Each asks the place of its fact type, a definition named for
the type, so a step costs the same however many fact types there are. What SQLite holds after its steps is
Sql.put_store and Sql.drop_store. A new store is made by the statements of its tables and the puts of what the readings
say, in one program (init_run).
-/
namespace Core.Sql
open Mu Algebra Publication Reach

/-- A table serves the steps that put these facts, and that drop them. -/
structure Steps (defs : Defs) (reg : Reg) (ok : Fact → Prop) (put drop : Fact → Obj) : Prop where
  puts : ∀ f, ok f → Ans defs reg (.prim "file:put") f.obj (put f)
  drops : ∀ f, ok f → Ans defs reg (.prim "file:drop") f.obj (drop f)

section
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) {ok : Fact → Prop} {put drop : Fact → Obj}
include hd

/-- **What a write sends**: for each fact to add the step that puts it, for each to drop the one that drops it. -/
theorem steps_run (served : Steps defs reg ok put drop) (R : List Fact) (h : ∀ f ∈ R, ok f) :
    Ans defs reg putStepsF (popObj R) (.q (R.map put)) ∧ Ans defs reg dropStepsF (popObj R) (.q (R.map drop)) :=
  ⟨.each hd fun f hf => served.puts f (h f hf), .each hd fun f hf => served.drops f (h f hf)⟩

/-- **A new store** is what the database answers to one program: the statements of its tables, then a put of each
fact. -/
theorem init_run (served : Steps defs reg ok put drop) (puts : Reach.Stands defs reg "app:put_steps" putStepsF)
    (ddl : List String) {db v : Obj} (R : List Fact) (h : ∀ f ∈ R, ok f)
    (runs : Ans defs reg (.prim "sqlite:program") (.q [db, .q (ddl.map (fun d => .q [.a "exec", .a d]) ++ R.map put)]) v) :
    Ans defs reg (initF ddl) (.q [db, popObj R]) v :=
  .comp hd (.pair hd (.pure (v := db) hd rfl rfl) (.comp hd (.pair hd (.const hd) (.comp hd
    (.pure (v := popObj R) hd rfl rfl) (.named rfl puts (steps_run hd served R h).1)))
      (.pure hd rfl (by rw [evF_prim, prim_concat2])))) runs

end

/-- What is proved of the program that writes. -/
structure Writes (reg : Reg) : Prop where
  steps : ∀ defs, type_of% (@steps_run defs reg)
  init : ∀ defs, type_of% (@init_run defs reg)

theorem writes (reg : Reg) : Writes reg := ⟨fun defs => @steps_run defs reg, fun defs => @init_run defs reg⟩

end Core.Sql
