import LambdaHost.Core.ReachRun
import LambdaHost.Core.Publication

/-! # The reads as they are asked

The loop reads through definitions the core also emits (app:roleSets, app:roles, app:load), which ask the store through
file:read, file:among and file:at. What the store answers to those is all that is taken as given here. -/
namespace Core.Reach
open Mu Algebra Publication Serve

/-! ## What the store is asked -/

/-- A fact's value at a position, and no value where there is none. -/
def valueAt? (f : Fact) (pos : Option Nat) : String := (pos.bind (f.2[·]?)).getD ""

/-- The store's answers: the facts of a type with one of these values at a role, and all of a type. -/
structure Store where
  role : String → Nat → List String → List Fact
  whole : String → List Fact

/-- What is given of the store. Q says which fact types have a place, each with its number of roles. The store answers a
role asked for some values with the rows that have one of them there, and a whole fact type with all its rows; O is what
it holds. Values are prepared once for all the roles that they are asked of. -/
structure Answered (defs : Defs) (reg : Reg) (Q : Sql.Places) (db : Obj)
    (w : String → Option Nat) (O : Fact → Prop) (role : String → Nat → List String → List (List String))
    (all : String → List (List String)) : Prop where
  roles : Stands defs reg "app:roles" Serve.readRolesF
  rows : Stands defs reg "app:rows" Serve.roleRowsF
  roleSets : Stands defs reg "app:roleSets" readRoleSetsF
  load : Stands defs reg "app:load" (Sql.loadF (Sql.namesIx Q))
  asked : Stands defs reg "file:at" Files.atF
  ofSome : ∃ bound : List String → Obj, (∀ xs, Ans defs reg (.prim "file:values") (.q (xs.map .a)) (bound xs)) ∧
    ∀ k j, Sql.atRole Q (k, j + 1) = true → ∀ xs,
      Ans defs reg (.prim "file:among") (.q [db, .a k, .n (j + 1), bound xs]) (.q ((role k j xs).map row))
  ofAll : ∀ k, Sql.placedIn Q k = true → Ans defs reg (.prim "file:read") (.q [db, .a k]) (.q ((all k).map row))
  heldAt : ∀ k j xs vs, vs ∈ role k j xs ↔ O (k, vs) ∧ valueAt? (k, vs) (some j) ∈ xs
  held : ∀ k vs, vs ∈ all k ↔ O (k, vs)
  fewAt : ∀ k j xs, (role k j xs).length < 2 ^ 62
  wide : ∀ k vs, O (k, vs) → w k = some vs.length

/-- Every fact asked for is answered, and only facts the store holds are. -/
structure Store.Answers (s : Store) (O : Fact → Prop) : Prop where
  role : ∀ k j xs f, O f → f.1 = k → valueAt? f (some j) ∈ xs → f ∈ s.role k j xs
  whole : ∀ k f, O f → f.1 = k → f ∈ s.whole k
  held : ∀ k j xs, ∀ f ∈ s.role k j xs, O f ∧ f.1 = k ∧ valueAt? f (some j) ∈ xs
  heldWhole : ∀ k, ∀ f ∈ s.whole k, O f ∧ f.1 = k

/-- What the store answers, as facts. -/
def rowsStore (role : String → Nat → List String → List (List String)) (all : String → List (List String)) : Store where
  role k j xs := if xs.isEmpty then [] else ddS ((role k j xs).map (k, ·))
  whole k := (all k).map (k, ·)

section
variable {defs : Defs} {reg : Reg} {Q : Sql.Places} {db : Obj}
  {w : String → Option Nat} {O : Fact → Prop} {role : String → Nat → List String → List (List String)}
  {all : String → List (List String)}

theorem Answered.answers (h : Answered defs reg Q db w O role all) :
    (rowsStore role all).Answers O where
  role := by
    rintro k j xs ⟨_, vs⟩ ho rfl hx
    have : xs.isEmpty = false := by cases xs <;> simp_all
    simp only [rowsStore, this, Bool.false_eq_true, ↓reduceIte, mem_ddS, List.mem_map]
    exact ⟨vs, (h.heldAt _ _ _ _).mpr ⟨ho, hx⟩, rfl⟩
  whole := by
    rintro k ⟨_, vs⟩ ho rfl
    exact List.mem_map.mpr ⟨vs, (h.held _ _).mpr ho, rfl⟩
  held := by
    intro k j xs f hf
    simp only [rowsStore] at hf
    split at hf
    · cases hf
    · obtain ⟨vs, hv, rfl⟩ := List.mem_map.mp (mem_ddS.mp hf)
      exact ⟨((h.heldAt _ _ _ _).mp hv).1, rfl, ((h.heldAt _ _ _ _).mp hv).2⟩
  heldWhole := by
    intro k f hf
    obtain ⟨vs, hv, rfl⟩ := List.mem_map.mp hf
    exact ⟨(h.held _ _).mp hv, rfl⟩

variable (hd : CoreDefs defs) (hq : DedupSpec defs reg)
include hd

/-- Rows to the facts of their type. -/
theorem tagged {k : String} {rows : List (List String)} {g : Form} {x : Obj}
    (h : Ans defs reg g x (.q [.a k, .q (rows.map row)])) :
    Ans defs reg (.comp (.alpha (.prim "apndl")) (.comp (.prim "distl") g)) x (popObj (rows.map (k, ·))) := by
  refine .comp hd (.comp hd h (.pure hd rfl (by rw [evF_prim, prim_distl]))) (.pure hd rfl ?_)
  rw [List.map_map, popObj, List.map_map]
  exact each_ev fun vs _ => rfl

omit hd in
/-- One batch of facts, joined. -/
theorem joined (fs : List Fact) : evF (.prim "concat") (.q [popObj fs]) = some (popObj fs) := by
  rw [evF_prim, popObj, show [Obj.q (fs.map Fact.obj)] = [fs.map Fact.obj].map .q from rfl, prim_concat]
  simp

/-- The facts with one of some values at a role, as they are asked for one role. -/
theorem Answered.at_ (h : Answered defs reg Q db w O role all) {k : String} {j : Nat} (hk : Sql.atRole Q (k, j + 1) = true)
    (xs : List String) : Ans defs reg (.prim "file:at") (.q [db, .a k, .n (j + 1), .q (xs.map .a)]) (.q ((role k j xs).map row)) :=
  let ⟨_, prepared, among⟩ := h.ofSome
  Files.at_run hd h.asked (prepared xs) (among k j hk xs)

include hq

/-- The reader of a role's facts for several values. The values are prepared once, and each role is asked with them. -/
theorem readRoleSetsF_run (h : Answered defs reg Q db w O role all) {k : String} {j : Nat}
    (hk : Sql.atRole Q (k, j + 1) = true) (xs : List String) :
    Ans defs reg readRoleSetsF (.q [db, .q [.q [.a k, .n (j + 1)]], .q (xs.map .a)])
      (popObj ((rowsStore role all).role k j xs)) := by
  obtain ⟨bound, prepared, among⟩ := h.ofSome
  refine .when (b := xs.isEmpty) hd rfl (by simp [evF_comp, evF_sel, evF_prim, prim_null]) (fun he => ?_) fun he => ?_
  · simp only [rowsStore, he, ↓reduceIte]
    exact .const hd
  simp only [rowsStore, he, Bool.false_eq_true, ↓reduceIte]
  let X := Obj.q [.q [db, bound xs], .q [.a k, .n (j + 1)]]
  have rows := Ans.comp hd (.cons hd (.pure (f := .comp (.sel 1) (.sel 1)) (x := X) (v := db) hd rfl rfl)
    (.cons hd (.pure (f := .comp (.sel 1) (.sel 2)) hd rfl rfl) (.cons hd (.pure (f := .comp (.sel 2) (.sel 2)) hd rfl rfl)
      (.cons hd (.pure (f := .comp (.sel 2) (.sel 1)) (v := bound xs) hd rfl rfl) (.nil hd))))) (among k j hk xs)
  have facts := tagged hd (.pair hd (.pure (f := .comp (.sel 1) (.sel 2)) (v := .a k) hd rfl rfl) rows)
  have : popObj (ddS ((role k j xs).map (k, ·))) = .q (dedupL (((role k j xs).map (k, ·)).map Fact.obj)) := by
    rw [dedupL_emb fun _ _ => obj_inj]; rfl
  rw [this]
  have start : Ans defs reg (.comp (.prim "distl") (.pair (.pair (.sel 1) (.comp (.prim "file:values") (.sel 3))) (.sel 2)))
      (.q [db, .q [.q [.a k, .n (j + 1)]], .q (xs.map .a)]) (.q [X]) :=
    .comp hd (.pair hd (.pair hd (.pure hd rfl rfl) (.comp hd (.pure (v := .q (xs.map .a)) hd rfl rfl) (prepared xs)))
      (.pure (v := .q [.q [.a k, .n (j + 1)]]) hd rfl rfl)) (.pure hd rfl rfl)
  exact .dedup hd hq (.comp hd (.comp hd start (.one hd facts)) (.pure hd rfl (joined _))) (by simpa using h.fewAt k j xs)

end

end Core.Reach
