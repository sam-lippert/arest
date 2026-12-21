import LambdaHost.Verbalization

/-!
An object type's independence (Halpin, Information Modeling and Relational Databases, §6.3).
The unary reading `Country is independent` says of the object type Country what the
metamodel says as `Object Type 'Country' is independent`. Its instances may play
none of their fact roles. The declaration concerns all those roles together.

The parser reads the same surface form in a declaration of a unary fact type.
Interpret it over the whole vocabulary so a declaration may follow the reading.
The metamodel's own `Object Type is independent` declares the unary predicate.
-/
namespace Verbalization

def independence (n : Words) : Obj := .factType ⟨n, [], ["is", "independent"]⟩ false

def independentFact (n : Words) : Obj :=
  .fact ⟨["Object", "Type"], [], ["is", "independent"]⟩ [String.intercalate " " n]

theorem parse_independence (S : Segmenter) (n : Words) (h : wf S (independence n) = true) :
    parse S (ws (n ++ ["is", "independent"])) = some (independence n) := by
  simpa [independence, verbalize, BReading.words, BReading.unbind, Reading.words] using
    parse_verbalize S (independence n) h

private def typeName? : Obj → Option Words
  | .entityType n _ | .valueType n | .objectifies n _ => some n
  | _ => none

private def subtypes? : Obj → Option (List Words)
  | .subtype n _ => some [n]
  | .exclusiveSubtypes ns _ => some ns
  | _ => none

/-- Declared object types, including nested types, excluding subtypes. -/
def primitiveNouns (objs : List Obj) : List Words :=
  let subs := (objs.filterMap subtypes?).flatten
  (objs.filterMap typeName?).eraseDups.filter fun n => !subs.contains n

/-- The bare form abbreviates a fact of the metamodel. Its own unary declaration
and quoted population facts remain available to the usual reader. -/
def isIndependence (objs : List Obj) : Obj → Bool
  | .factType r false => r.mids.isEmpty && r.tail == ["is", "independent"] &&
    r.head != ["Object", "Type"] && (primitiveNouns objs).contains r.head
  | _ => false

def withoutIndependence (objs : List Obj) : List Obj :=
  objs.filter fun o => !isIndependence objs o

/-- Restrict the search to sentences ending in the unary predicate before
looking up both spellings for each declared noun. -/
private def candidate : Obj → Bool
  | .factType r false | .fact r [_] => r.tail == ["is", "independent"]
  | _ => false

def independentOf (objs : List Obj) : List Words :=
  let claims := objs.filter candidate
  (primitiveNouns objs).filter fun n =>
    (n != ["Object", "Type"] && claims.contains (independence n)) || claims.contains (independentFact n)

theorem mem_independentOf {objs : List Obj} {n : Words} :
    n ∈ independentOf objs ↔ n ∈ primitiveNouns objs ∧
      ((n ≠ ["Object", "Type"] ∧ independence n ∈ objs) ∨ independentFact n ∈ objs) := by
  simp [independentOf, candidate, independence, independentFact]

theorem mem_independentOf_perm {objs objs' : List Obj} {n : Words} (h : objs.Perm objs') :
    n ∈ independentOf objs ↔ n ∈ independentOf objs' := by
  have pn : n ∈ primitiveNouns objs ↔ n ∈ primitiveNouns objs' := by
    simp [primitiveNouns, (h.filterMap typeName?).mem_iff, (h.filterMap subtypes?).flatten.mem_iff]
  rw [mem_independentOf, mem_independentOf, pn, h.mem_iff, h.mem_iff]

private theorem names_withoutIndependence {α : Type} (objs : List Obj) (f : Obj → Option α)
    (hf : ∀ r, f (.factType r false) = none) :
    (withoutIndependence objs).filterMap f = objs.filterMap f := by
  rw [withoutIndependence, List.filterMap_filter]
  congr 1
  funext o
  cases o with
  | factType r d => cases d <;> simp [isIndependence, hf]
  | _ => simp [isIndependence]

theorem withoutIndependence_idem (objs : List Obj) :
    withoutIndependence (withoutIndependence objs) = withoutIndependence objs := by
  have pn : primitiveNouns (withoutIndependence objs) = primitiveNouns objs := by
    unfold primitiveNouns
    rw [names_withoutIndependence objs typeName? (by intros; rfl),
      names_withoutIndependence objs subtypes? (by intros; rfl)]
  have same : isIndependence (withoutIndependence objs) = isIndependence objs := by
    funext o
    cases o with
    | factType r d => cases d <;> simp [isIndependence, pn]
    | _ => rfl
  rw [withoutIndependence, same]
  simp [withoutIndependence, List.filter_filter]

example : parse (vocabulary [["Country"]]) (ws ["Country", "is", "independent"]) =
    some (independence ["Country"]) := by decide

example : independentOf [independence ["Home", "Country"], .entityType ["Home", "Country"] "id",
    independentFact ["Home", "Country"]] = [["Home", "Country"]] := by decide

example : withoutIndependence [.entityType ["Object", "Type"] "id", independence ["Object", "Type"],
    .entityType ["Country"] "id", independence ["Country"], independentFact ["Country"]] =
    [.entityType ["Object", "Type"] "id", independence ["Object", "Type"],
     .entityType ["Country"] "id", independentFact ["Country"]] := by decide

example : independentOf [.entityType ["City"] "id", .subtype ["City"] ["Place"],
    independence ["City"], independence ["Undeclared"]] = [] := by decide

end Verbalization
