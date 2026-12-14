import LambdaHost.Core.Readings
import LambdaHost.Core.Controls
/-
THE VIEW HIERARCHY IS THE UNIQUENESS STRUCTURE (the paper's Corollary 3). f is a child of g where a binary fact type of
f and g carries a uniqueness constraint on f's role alone, `Each f pred at most one g`, said in any reading that names
the fact type, the one it is declared in or an alternate (functionalsOf, childOfR, child_of_sentence): the mapping's
foreign key. The schema the readings compile to holds that constraint on one of the fact type's two roles
(functional_uc, functional_lt), the role whose noun is f, the other's being g (functional_nouns), so over every
population that validates, as every population the app commits does, the fact type maps each f to at most one g
(functional_one); on a fact type's first role, whose facts are pairs, that one is the value second reads off it, as the
app's machine reads an entity's stored status and a transition's event and target. Every uniqueness constraint the
schema holds on one role alone is such a sentence's (uc_functional), so the child relation is exactly the single-role
uniqueness the app validates. The ranking of the entity types the readings declare by that child relation is
Admissibility's (ranks, viewHierarchy).
-/
namespace Core
open Verbalization (Words)

/-- The fact types the readings make functional, each with the role the functional noun plays and the nouns of the two
roles, the functional one first: a uniqueness spanning one role (`Each A pred at most one B`), said in the reading the
fact type is declared in or an alternate, as the schema compiles it (ucOf). -/
def functionalsOf (objs : List Verbalization.Obj) : List (String × Nat × Words × Words) :=
  objs.flatMap fun o => match o with
    | .quantified q a p b t =>
      if uniqQ q then (firstRole (Join.resolve objs (qReading a p b t))).toList.map fun kj => (kj.1, kj.2, a, b)
      else []
    | _ => []

/-- f is a child of g where a functional fact type maps f's role to g: the mapping's foreign key. -/
def childOfR (objs : List Verbalization.Obj) (f g : Words) : Bool :=
  (functionalsOf objs).any fun x => x.2.2.1 == f && x.2.2.2 == g

/-- A uniqueness sentence said in a reading that names a fact type, the one it is declared in or an alternate, makes
the role its first role is functional, and its first noun a child of its second. -/
theorem child_of_sentence {objs : List Verbalization.Obj} {q : Verbalization.Quant} {a p b t : Words}
    (ho : Verbalization.Obj.quantified q a p b t ∈ objs) (hq : uniqQ q = true) {k : String}
    {pq : Option (List Nat × List Nat)} (h : Join.resolve objs (qReading a p b t) = some (k, pq)) :
    ∃ j, firstRole (Join.resolve objs (qReading a p b t)) = some (k, j) ∧ (k, j, a, b) ∈ functionalsOf objs ∧
      childOfR objs a b = true := by
  have hj : ∃ j, firstRole (Join.resolve objs (qReading a p b t)) = some (k, j) := by
    rw [h]
    cases pq with
    | none => exact ⟨0, rfl⟩
    | some pq =>
      obtain ⟨p', q'⟩ := pq
      obtain ⟨prim, -, hp⟩ := resolve_alt h
      have hl := (permOf_length hp).1
      cases p' with
      | nil => simp [qReading, Join.nounsOf] at hl
      | cons j _ => exact ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := hj
  have hf : (k, j, a, b) ∈ functionalsOf objs := List.mem_flatMap.mpr ⟨_, ho, by simp [hq, hj]⟩
  exact ⟨j, hj, hf, List.any_eq_true.mpr ⟨_, hf, by simp⟩⟩

/-- The entity types the readings declare. -/
def entityTypesOf (objs : List Verbalization.Obj) : List Words :=
  objs.filterMap fun o => match o with
    | .entityType n _ => some n
    | _ => none

/-- A binary fact type's two roles with x at role 0 where j is 0 and at role 1 otherwise, and y at the other: a fact,
or the fact type's nouns. -/
def atRole {α : Type} (j : Nat) (x y : α) : List α := if j = 0 then [x, y] else [y, x]

/-- A functional fact type's uniqueness is one the app validates. -/
theorem functional_uc (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) : (k, [j]) ∈ (schemaOf objs).ucs := by
  simp only [functionalsOf, List.mem_flatMap] at h
  obtain ⟨o, ho, hk⟩ := h
  simp only [schemaOf, List.mem_flatMap]
  refine ⟨o, ho, ?_⟩
  match o, hk with
  | .quantified q a' p b' t, hk =>
    simp only at hk
    split at hk
    · rename_i hq
      simp only [ucOf, hq, ite_true]
      obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      exact List.mem_map.mpr ⟨_, hkj, rfl⟩
    · simp at hk

/-- The role a functional fact type's uniqueness spans is one of its two. -/
theorem functional_lt (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) : j < 2 := by
  simp only [functionalsOf, List.mem_flatMap] at h
  obtain ⟨o, -, hk⟩ := h
  match o, hk with
  | .quantified q a' p b' t, hk =>
    simp only at hk
    split at hk
    · obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      have := firstRole_lt (Option.mem_toList.mp hkj)
      simpa [qReading, Join.nounsOf] using this
    · simp at hk

/-- A functional fact type, as it is declared, has the functional noun at the role its uniqueness spans and the other
noun at its other role. -/
theorem functional_nouns (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) : ∃ prim, ftKey objs prim = some k ∧ Join.nounsOf prim = atRole j a b := by
  simp only [functionalsOf, List.mem_flatMap] at h
  obtain ⟨o, -, hk⟩ := h
  match o, hk with
  | .quantified q a' p b' t, hk =>
    simp only at hk
    split at hk
    · obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      exact firstRole_nouns (Option.mem_toList.mp hkj) (by simp [qReading, Join.nounsOf])
    · simp at hk

/-- Every uniqueness constraint the readings give on one role alone is a functional sentence's: with functional_uc,
the child relation is exactly the single-role uniqueness the app validates. -/
theorem uc_functional (objs : List Verbalization.Obj) {k : String} {j : Nat} (h : (k, [j]) ∈ (schemaOf objs).ucs) :
    ∃ a b, (k, j, a, b) ∈ functionalsOf objs := by
  simp only [schemaOf, List.mem_flatMap] at h
  obtain ⟨o, ho, hk⟩ := h
  cases o
  case quantified q a p b t =>
    simp only [ucOf] at hk
    split at hk
    · rename_i hq
      obtain ⟨⟨k', j'⟩, hkj, he⟩ := List.mem_map.mp hk
      cases he
      refine ⟨a, b, List.mem_flatMap.mpr ⟨_, ho, ?_⟩⟩
      simp only [hq, ite_true]
      exact List.mem_map.mpr ⟨_, hkj, rfl⟩
    · simp at hk
  case combination ns r =>
    simp only [ucOf] at hk
    split at hk
    · split at hk <;> simp at hk
    · simp at hk
  all_goals simp [ucOf] at hk

theorem atRole_at {α : Type} {j : Nat} (hj : j < 2) (x y : α) : (atRole j x y)[j]? = some x := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [atRole]

theorem atRole_inj {α : Type} {j : Nat} {x y y' : α} (h : atRole j x y = atRole j x y') : y = y' := by
  by_cases hj : j = 0 <;> simp_all [atRole]

/-- Over a population that validates, a functional fact type maps each entity at its functional role to at most one;
on a first role, whose facts are pairs, that one is the value second reads off it. -/
theorem functional_one (objs : List Verbalization.Obj) {k : String} {j : Nat} {a b : Words}
    (h : (k, j, a, b) ∈ functionalsOf objs) (M : List Fact) (hv : validSpec (schemaOf objs) M = true) :
    (∀ x y y', atRole j x y ∈ ofType M k → atRole j x y' ∈ ofType M k → y' = y) ∧
      (j = 0 → Binary M k → ∀ x y, [x, y] ∈ ofType M k → second M k x = some y) := by
  have hj := functional_lt objs h
  have hU := uc_of_valid_at hv (functional_uc objs h)
  refine ⟨fun x y y' hy hy' => ?_, fun h0 hb x y hxy => ?_⟩
  · exact atRole_inj (uc_unique hU hy' hy (by simp [atRole_at hj]) (by simp [atRole_at hj]))
  · subst h0
    exact second_of_uc hU hb hxy

end Core
