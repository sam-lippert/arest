import LambdaHost.Core.KeyedCost
import LambdaHost.Core.Made
import LambdaHost.Core.ReachRun
import LambdaHost.Core.Sql

/-! # The store, as a program asks it

FILE is a cell of D, and a program says of it only what the functions file:read, file:at, file:among, file:put and
file:drop of lambda/base say: which fact type, which role, which values. Each asks the fact type's place, a definition
named for it. What makes places answer, and what file:values makes of values that are asked for, is the store's driver,
which a host registers. So whatever is proved here holds over any driver. -/
namespace Core.Files
open Mu Algebra Reach

/-- The name that a fact type's place is defined by. -/
def named (k : String) : String := "place " ++ k

/-- The definitions of a program that say where its fact types are: each an object, of which the driver's kind:table
makes what answers for the fact type. -/
def placeDefs (ps : List Sql.Place) : List (String × V) := ps.map fun x => (named x.ft, Made.madeV "kind:table" x.obj)

private def placeF : Nat → Form := Sql.nameF "place "
/-- ⟨store, fact type⟩ to its facts, each its values in role order. -/
def readF : Form := .comp (.prim "apply") (.pair (placeF 2) (.pair (.const (.a "read")) (.sel 1)))
/-- ⟨store, fact type, role counted from 1, values prepared⟩ to the facts that have one of the values there. -/
def amongF : Form := .comp (.prim "apply") (.pair (placeF 2) (listF [.const (.a "at"), .sel 1, .sel 3, .sel 4]))
/-- The same of values as they are. -/
def atF : Form := .comp (.prim "file:among") (listF [.sel 1, .sel 2, .sel 3, .comp (.prim "file:values") (.sel 4)])
/-- A fact to the step that puts it, or that drops it. -/
def stepF (op : String) : Form := .comp (.prim "apply") (.pair (placeF 1) (.pair (.const (.a op)) (.prim "tl")))

/-- They are what lambda/base says. -/
theorem are_lambdas : L.«file:read» = readF.lam.toV ∧ L.«file:among» = amongF.lam.toV ∧ L.«file:at» = atF.lam.toV ∧
    L.«file:put» = (stepF "put").lam.toV ∧ L.«file:drop» = (stepF "drop").lam.toV := ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8000 in
private theorem in_core : coreTable["file:read"]? = some L.«file:read» ∧ coreTable["file:among"]? = some L.«file:among» ∧
    coreTable["file:at"]? = some L.«file:at» ∧ coreTable["file:put"]? = some L.«file:put» ∧
    coreTable["file:drop"]? = some L.«file:drop» := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)
set_option maxRecDepth 8000 in
theorem made_core : coreTable["MADE"]? = some L.MADE := by
  simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl

section
variable {defs : Defs} {reg : Reg}

/-- Over lambda/base these names stand for the forms. -/
theorem stand (h : OnBase defs) : Reach.Stands defs reg "file:read" readF ∧ Reach.Stands defs reg "file:among" amongF ∧
    Reach.Stands defs reg "file:at" atF ∧ Reach.Stands defs reg "file:put" (stepF "put") ∧ Reach.Stands defs reg "file:drop" (stepF "drop") :=
  have say : ∀ {k : String} {v : V} {f : Form}, coreTable[k]? = some v → v = f.lam.toV → Reach.Stands defs reg k f := fun hk hv =>
    (Den_def defs reg (ext_some h hk)).trans (hv ▸ Made.Den_lam h.baseDefs _)
  ⟨say in_core.1 are_lambdas.1, say in_core.2.1 are_lambdas.2.1, say in_core.2.2.1 are_lambdas.2.2.1,
    say in_core.2.2.2.1 are_lambdas.2.2.2.1, say in_core.2.2.2.2 are_lambdas.2.2.2.2⟩

variable (hd : CoreDefs defs)
include hd

/-- A function asked for by its name, which is made of what is asked. -/
theorem asked {f g : Form} {x y v : Obj} {name : String} (hf : Ans defs reg f x (.a name)) (hg : Ans defs reg g x y)
    (h : Den defs reg (.s name) y.toV = some v.toV) : Ans defs reg (.comp (.prim "apply") (.pair f g)) x v := by
  refine .comp hd (.pair hd hf hg) ?_
  simp only [Ans, Form.toV, show primV "apply" = .s "apply" from rfl, toV_q, List.map_cons, List.map_nil]
  exact (Den_apply defs reg hd.base.apply _ _).trans h

/-- The place of the fact type that a request names. -/
theorem place_run {i : Nat} {x : Obj} {k : String} (hk : evF (.sel i) x = some (.a k)) : Ans defs reg (placeF i) x (.a (named k)) := by
  refine .pure hd rfl ?_
  rw [placeF, Sql.nameF, evF_comp, evF_pair, hk, evF_const]
  rw [Option.bind_some, Option.bind_some, Option.bind_some, evF_prim, show Obj.q [.a "place ", .a k] = .q (["place ", k].map .a) from rfl,
    Nested.prim_join, Nested.given_join]
  simp [named, String.join]

/-- **What a fact type's place answers is what is read of it.** -/
theorem read_run {k : String} {f : Form} {db v : Obj} (said : Reach.Stands defs reg "file:read" readF) (place : Reach.Stands defs reg (named k) f)
    (h : Ans defs reg f (.q [.a "read", db]) v) : Ans defs reg (.prim "file:read") (.q [db, .a k]) v :=
  .named rfl said (asked hd (place_run hd rfl) (.pure (v := .q [.a "read", db]) hd rfl rfl) ((congrFun place _).trans h))
theorem among_run {k : String} {f : Form} {db n b v : Obj} (said : Reach.Stands defs reg "file:among" amongF) (place : Reach.Stands defs reg (named k) f)
    (h : Ans defs reg f (.q [.a "at", db, n, b]) v) : Ans defs reg (.prim "file:among") (.q [db, .a k, n, b]) v :=
  .named rfl said (asked hd (place_run hd rfl) (.pure (v := .q [.a "at", db, n, b]) hd rfl rfl) ((congrFun place _).trans h))
theorem at_run {k : Obj} {db n xs b v : Obj} (said : Reach.Stands defs reg "file:at" atF) (bound : Ans defs reg (.prim "file:values") xs b)
    (h : Ans defs reg (.prim "file:among") (.q [db, k, n, b]) v) : Ans defs reg (.prim "file:at") (.q [db, k, n, xs]) v :=
  .named rfl said (.comp hd (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl) (.cons hd (.pure hd rfl rfl)
    (.cons hd (.comp hd (.pure (v := xs) hd rfl rfl) bound) (.nil hd))))) h)
theorem step_run {name op : String} {f : Form} {x : Fact} {v : Obj} (hn : primV name = .s name) (said : Reach.Stands defs reg name (stepF op))
    (place : Reach.Stands defs reg (named x.1) f) (h : Ans defs reg f (.q [.a op, .q (x.2.map .a)]) v) : Ans defs reg (.prim name) x.obj v :=
  .named hn said (asked hd (place_run hd rfl) (.pair hd (.const hd) (.pure hd rfl (prim_tl _ _))) ((congrFun place _).trans h))

end
end Core.Files
