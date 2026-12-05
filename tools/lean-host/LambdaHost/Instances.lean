/-
WHAT AN INSTANCE IS, AND WHERE A MANDATORY IS JUDGED. An object is an instance of a type where it plays one of the
type's roles: a fact of a fact type whose role at some position the type plays, with the object at that position.
A mandatory role says each instance of its player plays it. The kernel reads instances so; a check that judges the
mandatory over the objects an instance-of fact files misses every instance no such fact files.

The model. A fact is its fact type and its role players in order. A schema says which type plays each fact type's
role at each position. A population is a list of facts; a filing is a list of <object, type> pairs.

Proved.
  filed_misses: judged over the filed objects alone, a mandatory finds no violation in a population where an object
    plays a role of the type and not the mandatory one, which the instances the roles say hold as a violation.
  judged_over_played_exact: judged over the objects the roles say are instances, the violations are exactly the
    instances that do not play the mandatory role.
  write_violations_local: a write that only adds facts leaves no new violation but on an object the write names: every
    violation after it was one before, or is an object of an added fact. So a write judges the objects it names.
-/
namespace Instances

/-- A fact: its fact type and the objects in its roles, in order. -/
structure Fact where
  ft : String
  args : List String

/-- A schema: the type that plays a fact type's role at a position. -/
abbrev Schema := String → Nat → String

/-- An object plays a role of type `T` in a population: some fact has it at a position the type plays. -/
def Plays (sch : Schema) (P : List Fact) (T x : String) : Prop :=
  ∃ f ∈ P, ∃ i, f.args[i]? = some x ∧ sch f.ft i = T

/-- An object plays the role at position `i` of fact type `ft`. -/
def Has (P : List Fact) (ft : String) (i : Nat) (x : String) : Prop :=
  ∃ f ∈ P, f.ft = ft ∧ f.args[i]? = some x

/-- A mandatory: the role at position `i` of `ft`, which its player `T` plays. The violations over a set of objects
taken as `T`'s instances: those that do not play it. -/
def Violation (P : List Fact) (ft : String) (i : Nat) (inst : String → Prop) (x : String) : Prop :=
  inst x ∧ ¬ Has P ft i x

/-- Judged over the objects the roles say are instances, the violations are exactly the instances that do not play
the mandatory role. -/
theorem judged_over_played_exact (sch : Schema) (P : List Fact) (T ft : String) (i : Nat) (x : String) :
    Violation P ft i (Plays sch P T) x ↔ Plays sch P T x ∧ ¬ Has P ft i x := Iff.rfl

/-- Judged over the filed objects alone, a mandatory finds no violation where an object plays a role of its type
and not the mandatory one, which the instances the roles say hold as a violation. -/
theorem filed_misses :
    ∃ (sch : Schema) (P : List Fact) (filed : List (String × String)) (T ft : String) (i : Nat) (x : String),
      Violation P ft i (Plays sch P T) x ∧ ∀ y, ¬ Violation P ft i (fun y => (y, T) ∈ filed) y := by
  -- one fact of `other`, whose role 0 type `T` plays, with `a` in it; the mandatory is role 0 of `needed`; nothing is
  -- filed
  refine ⟨fun ft _ => if ft = "other" then "T" else "U", [⟨"other", ["a"]⟩], [], "T", "needed", 0, "a", ?_, ?_⟩
  · refine ⟨⟨⟨"other", ["a"]⟩, by simp, 0, by simp, by simp⟩, ?_⟩
    rintro ⟨f, hf, hft, _⟩
    simp at hf
    subst hf
    simp at hft
  · intro y ⟨hy, _⟩
    simp at hy

/-- A write that only adds facts leaves no new violation but on an object the write names: each violation after it
was one before, or is an object in an added fact. -/
theorem write_violations_local (sch : Schema) (P W : List Fact) (T ft : String) (i : Nat) (x : String)
    (h : Violation (P ++ W) ft i (Plays sch (P ++ W) T) x) :
    Violation P ft i (Plays sch P T) x ∨ ∃ f ∈ W, x ∈ f.args := by
  obtain ⟨⟨f, hf, j, hj, hT⟩, hnot⟩ := h
  rcases List.mem_append.mp hf with hfP | hfW
  · left
    refine ⟨⟨f, hfP, j, hj, hT⟩, ?_⟩
    rintro ⟨g, hg, hgft, hgi⟩
    exact hnot ⟨g, List.mem_append_left _ hg, hgft, hgi⟩
  · right
    exact ⟨f, hfW, List.mem_of_getElem? hj⟩

end Instances
