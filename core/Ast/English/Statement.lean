import Ast.Says.Kinds
/-! What stands in a Lean file for the things that sentences speak of. An entity is a value of its type, a fact is a fact type with
values, and a population says of each fact whether it holds. -/
namespace Ast

structure Fact where
  type : Obj
  values : List Obj
/-- A population is its characteristic function: that a fact is a member of it is application. -/
abbrev Population := Fact → Prop
/-- The population of a state. -/
def Meaning.population (M : Meaning) : Population := fun f => M.P f.type f.values

/-- A type of things, each of which is known by an object. -/
class Entity (T : Type) where
  obj : T → Obj
  of : Obj → T
  of_obj : ∀ x, of (obj x) = x
  obj_of : ∀ o, obj (of o) = o
export Entity (obj)

/-- `n is the count of x where S x`: as many as there are, where there is one. -/
def Count {T : Type} [Entity T] (n : Obj) (S : T → Prop) : Prop :=
  ∃ l : List T, l ≠ [] ∧ l.Nodup ∧ n = .atom (toString l.length) ∧ ∀ x, x ∈ l ↔ S x

/-! ### From statements of things to statements of objects -/

@[simp] theorem Entity.all {T : Type} [Entity T] {S : T → Prop} : (∀ x, S x) ↔ ∀ o, S (Entity.of o) :=
  ⟨fun h _ => h _, fun h x => Entity.of_obj x ▸ h (obj x)⟩
@[simp] theorem Entity.some {T : Type} [Entity T] {S : T → Prop} : (∃ x, S x) ↔ ∃ o, S (Entity.of o) :=
  ⟨fun ⟨x, h⟩ => ⟨obj x, (Entity.of_obj x).symm ▸ h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
@[simp] theorem Entity.same {T : Type} [Entity T] {a b : Obj} : (Entity.of a : T) = Entity.of b ↔ a = b :=
  ⟨fun h => by rw [← Entity.obj_of (T := T) a, h, Entity.obj_of], fun h => h ▸ rfl⟩
attribute [simp] Entity.obj_of

theorem lists_none {S : List Obj → Prop} : (∀ xs : List Obj, xs.length = 0 → S xs) ↔ S [] :=
  ⟨fun h => h [] rfl, fun h xs hx => by rw [List.length_eq_zero_iff.1 hx]; exact h⟩
theorem lists_more {S : List Obj → Prop} {n : Nat} : (∀ xs : List Obj, xs.length = n + 1 → S xs) ↔ ∀ x, ∀ xs : List Obj, xs.length = n → S (x :: xs) :=
  ⟨fun h x xs hx => h (x :: xs) (by simp [hx]), fun h xs hx => by cases xs with | nil => simp at hx | cons x xs => exact h x xs (by simpa using hx)⟩
theorem lists_two {S : List Obj → List Obj → Prop} {n m : Nat} :
    (∀ xs ys : List Obj, xs.length = n → ys.length = m → S xs ys) ↔ ∀ xs : List Obj, xs.length = n → ∀ ys : List Obj, ys.length = m → S xs ys :=
  ⟨fun h xs hx ys hy => h xs ys hx hy, fun h xs ys hx hy => h xs hx ys hy⟩
theorem list_none {S : List Obj → Prop} : (∃ xs : List Obj, xs.length = 0 ∧ S xs) ↔ S [] :=
  ⟨fun ⟨xs, hx, h⟩ => by rwa [List.length_eq_zero_iff.1 hx] at h, fun h => ⟨[], rfl, h⟩⟩
theorem list_more {S : List Obj → Prop} {n : Nat} : (∃ xs : List Obj, xs.length = n + 1 ∧ S xs) ↔ ∃ x, ∃ xs : List Obj, xs.length = n ∧ S (x :: xs) :=
  ⟨fun ⟨xs, hx, h⟩ => by cases xs with | nil => simp at hx | cons x xs => exact ⟨x, xs, by simpa using hx, h⟩,
    fun ⟨x, xs, hx, h⟩ => ⟨x :: xs, by simp [hx], h⟩⟩

end Ast
