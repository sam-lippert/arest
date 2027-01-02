import LambdaHost.Core.Files
import LambdaHost.Core.JoinForm
/-
WHOLE FACT TYPES READ. What a program keeps of its store is where each fact type is (Sql.Places), and it looks a name up
among those before it asks (has_name, has_list). app:load takes the names of fact types to each with what the store
answers for it, and one that the store has no place for to none (load_run). What the store answers is the driver's
(Core.SqliteDriver).
-/
namespace Core.Sql
open Mu Algebra Reach

section
variable {Q : Places} (few : Q.length < 2 ^ 62)
include few

private theorem has (k : Obj) : evF (.prim "theta:has_key") (.q [k, namesIx Q]) =
    some (tv ((Q.map fun p => Obj.q [.a p.1]).any fun r => Obj.beq (Keyed.headO r) k)) := by
  obtain ⟨ix, hix, look⟩ := Keyed.keyed_find (Q.map fun p => .q [.a p.1])
    (fun r hr => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using few)
  rw [namesIx, keyed, hix, Option.getD_some, evF_prim, JoinForm.prim_hasKey, (look k).2]

/-- A name is found exactly where it has a place. -/
theorem has_name (k : String) : evF (.prim "theta:has_key") (.q [.a k, namesIx Q]) = some (tv (placedIn Q k)) := by
  rw [has few, List.any_map]; rfl

/-- Only a name has one. -/
theorem has_list (xs : List Obj) : evF (.prim "theta:has_key") (.q [.q xs, namesIx Q]) = some (tv false) := by
  rw [has few, List.any_map, List.any_eq_false.mpr fun _ _ => by simp [Keyed.headO, Obj.beq]]

/-- **Fact types to each with what the store answers for it**, and one with no place to none. -/
theorem load_run {defs : Defs} {reg : Reg} (hd : CoreDefs defs) {db : Obj} {rows : String → Obj}
    {ks : List String} (reads : ∀ k ∈ ks, placedIn Q k = true → Ans defs reg (.prim "file:read") (.q [db, .a k]) (rows k)) :
    Ans defs reg (loadF (namesIx Q)) (.q [db, .q (ks.map .a)])
      (.q (ks.map fun k => .q [.a k, if placedIn Q k then rows k else .q []])) := by
  refine .comp hd (.pure (v := .q (ks.map fun k => .q [db, .a k])) hd rfl
    (by rw [evF_prim, prim_distl, List.map_map]; rfl)) (.each hd fun k hk => .pair hd (.pure hd rfl rfl) ?_)
  refine .when hd rfl (b := placedIn Q k) (by
    rw [evF_comp, show evF (.pair (.sel 2) (.const (namesIx Q))) (.q [db, .a k]) = some (.q [.a k, namesIx Q]) from rfl]
    exact has_name few k) (fun h => ?_) fun h => ?_
  · rw [h]; exact reads k hk h
  · rw [h]; exact .const hd

end

/-- How a program reads whole fact types. -/
structure Asks : Prop where
  /-- the names it finds are those with a place -/
  names : type_of% @has_name
  /-- and of those it is answered what the store holds -/
  load : type_of% @load_run

theorem asks : Asks := ⟨@has_name, @load_run⟩

end Core.Sql
