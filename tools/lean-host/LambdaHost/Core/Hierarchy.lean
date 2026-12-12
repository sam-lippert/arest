import LambdaHost.Core.Readings
import LambdaHost.Core.Controls
/-
THE VIEW HIERARCHY IS THE UNIQUENESS STRUCTURE (the paper's Corollary 3). f is a child of g where the reading a binary
fact type of f and g is declared in carries a uniqueness constraint on f's role alone, "Each f pred at most one g"
(functionalsOf, childOfR): the mapping's foreign key. A uniqueness said in one of the fact type's alternate readings
gives the schema nothing (Core.Readings), so the relation is that of the declared readings. The schema the readings
compile to holds that constraint (functional_uc), so over every population that validates, as every population the app
commits does, whose facts of the fact type are pairs, the join maps each f to at most one g (functional_one), the value
second reads off it, as the app's machine reads an entity's status. Every uniqueness constraint the schema holds on one
role alone is such a reading's: on a fact type's first role it comes from one (uc_functional), and none is on a second
role alone (uc_not_second), so the child relation is exactly the single-role uniqueness the app validates. The ranking
of the entity types the readings declare by that child relation is Admissibility's (ranks, viewHierarchy).
-/
namespace Core
open Verbalization (Words)

/-- The fact types the readings make functional, each with the nouns of its two roles: a uniqueness spanning the first
role of the reading a binary fact type is declared in ("Each A pred at most one B"), as the schema compiles it (ucOf).
-/
def functionalsOf (objs : List Verbalization.Obj) : List (String × Words × Words) :=
  objs.flatMap fun o => match o with
    | .quantified q a p b t => if uniqQ q then (ftKey objs (qReading a p b t)).toList.map fun k => (k, a, b) else []
    | _ => []

/-- f is a child of g where a functional fact type maps f's role to g: the mapping's foreign key. -/
def childOfR (objs : List Verbalization.Obj) (f g : Words) : Bool :=
  (functionalsOf objs).any fun x => x.2.1 == f && x.2.2 == g

/-- The entity types the readings declare. -/
def entityTypesOf (objs : List Verbalization.Obj) : List Words :=
  objs.filterMap fun o => match o with
    | .entityType n _ => some n
    | _ => none

/-- A functional fact type's uniqueness is one the app validates. -/
theorem functional_uc (objs : List Verbalization.Obj) {k : String} {a b : Words} (h : (k, a, b) ∈ functionalsOf objs) :
    (k, [0]) ∈ (schemaOf objs).ucs := by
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
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hk
      cases he
      exact List.mem_map.mpr ⟨k, hk', rfl⟩
    · simp at hk

/-- Every uniqueness constraint the readings give on a fact type's first role alone is a functional reading's: with
functional_uc and uc_not_second, the child relation is exactly the single-role uniqueness the app validates. -/
theorem uc_functional (objs : List Verbalization.Obj) {k : String} (h : (k, [0]) ∈ (schemaOf objs).ucs) :
    ∃ a b, (k, a, b) ∈ functionalsOf objs := by
  simp only [schemaOf, List.mem_flatMap] at h
  obtain ⟨o, ho, hk⟩ := h
  cases o
  case quantified q a p b t =>
    simp only [ucOf] at hk
    split at hk
    · rename_i hq
      obtain ⟨k', hk', he⟩ := List.mem_map.mp hk
      cases he
      refine ⟨a, b, List.mem_flatMap.mpr ⟨_, ho, ?_⟩⟩
      simp only [hq, ite_true]
      exact List.mem_map.mpr ⟨k, hk', rfl⟩
    · simp at hk
  case combination ns r =>
    simp only [ucOf] at hk
    split at hk
    · split at hk <;> simp at hk
    · simp at hk
  all_goals simp [ucOf] at hk

/-- Over a population that validates, whose facts of a functional fact type are pairs, the fact type maps each entity to
at most one: the value second reads off it. -/
theorem functional_one (objs : List Verbalization.Obj) {k : String} {a b : Words} (h : (k, a, b) ∈ functionalsOf objs)
    (M : List Fact) (hv : validSpec (schemaOf objs) M = true) (hb : Binary M k) {x y : String}
    (hxy : [x, y] ∈ ofType M k) : second M k x = some y ∧ ∀ y', [x, y'] ∈ ofType M k → y' = y := by
  have hu := uc_of_valid hv (functional_uc objs h)
  refine ⟨second_of_uc hu hb hxy, fun y' hy' => ?_⟩
  have := second_of_uc hu hb hy'
  rw [second_of_uc hu hb hxy] at this
  exact (Option.some.inj this).symm

/-- No uniqueness constraint of the readings' schema spans a fact type's second role alone: a reading's uniqueness is
on its first role, or on both (ucOf). -/
theorem uc_not_second (objs : List Verbalization.Obj) (k : String) : (k, [1]) ∉ (schemaOf objs).ucs := by
  intro h
  simp only [schemaOf, List.mem_flatMap] at h
  obtain ⟨o, _, hu⟩ := h
  cases o <;> simp only [ucOf] at hu <;> (try simp at hu)
  all_goals (split at hu <;> (try split at hu) <;> simp_all)

end Core
