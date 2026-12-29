import LambdaHost.Core.Bounds
/-!
AN ORDERED SET. What stands in an order has a position in it, which nothing else of the same set has, and the positions
follow one another from the first (Halpin 2001, section 9.7: `Position values are sequential from 1`). The uniqueness is a
constraint of its own. That the positions follow one another is said of the values at the end of a path:

`For each Chat, message.position values are sequential from 0.` is said over `Message belongs to Chat` and `Message has
Position`, and `For each Paper, Position values are sequential from 1.` over `Paper was authored by Person in Position`.

No join says that a value is the next of another, so the sentence is read as what it says of how many values there are: a
fact type that holds their count, derived by a rule (given), and that no value is less than the first, or as far from it as
there are values (tests). The values of a set are exactly the first and those that follow it where neither test finds one
(sequential_iff).
-/
namespace Core.Sequences
open Verbalization (Words BReading Atom Term)
open Wording (Item)
open Counts (after cut noun)

/-- **Distinct numbers follow one another from the first exactly where none is less than it, or as far from it as there
are numbers.** -/
theorem sequential_iff (first : Nat) (l : List Nat) (hd : l.Nodup) :
    (∀ x ∈ l, ¬ x < first ∧ ¬ first + l.length ≤ x) ↔ l.Perm (List.range' first l.length) := by
  constructor
  · intro h
    have hs : ∀ x ∈ l, x ∈ List.range' first l.length := fun x hx =>
      List.mem_range'_1.mpr ⟨Nat.le_of_not_lt (h x hx).1, Nat.lt_of_not_le (h x hx).2⟩
    refine (List.perm_ext_iff_of_nodup hd List.nodup_range').mpr fun x => ⟨hs x, fun hx => ?_⟩
    refine Classical.byContradiction fun hn => ?_
    have := (List.nodup_cons.mpr ⟨hn, hd⟩).length_le_of_subset (l₂ := List.range' first l.length) fun y hy =>
      (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (hs y)
    simp only [List.length_cons, List.length_range'] at this
    omega
  · intro h x hx
    obtain ⟨a, b⟩ := List.mem_range'_1.mp (h.mem_iff.mp hx)
    exact ⟨by omega, by omega⟩

/-- The values at one end of a path of fact types, for each object at the other. -/
structure Placed where
  /-- the facts that lead from what the values are said for to the values, their roles bound -/
  path : List Atom
  /-- what the values are said for, and the number its variable is said with -/
  whole : Words × Nat
  /-- the values, and the number their variable is said with -/
  place : Words × Nat
  /-- what stands at the values, where the sentence says it -/
  member : Words
  first : Nat
deriving DecidableEq, Repr

/-- The reading of the fact type that holds how many values there are: `Chat places message by position Occurrence Count
times`. -/
def Placed.reading (c : Placed) : BReading :=
  ⟨c.whole.1, [("places" :: (if c.member.isEmpty then [] else Counts.within c.member ++ ["by"]) ++ Counts.within c.place.1, [], noun)], ["times"]⟩

/-- How many values there are, over the readings: the fact type, its rule, and one count for each whole. -/
def Placed.given (c : Placed) : List Verbalization.Obj :=
  [.valueType noun, .dataType noun "integer", .factType c.reading true,
    .agg true ⟨c.reading, [{ sub := some c.whole.2 }, {}]⟩ (noun, none) .count (c.place.1, some c.place.2) (c.path.map (false, ·)),
    .forEach [] c.whole.1 ⟨c.reading, [{ q := .that }, { q := .quant .atMostOne }]⟩]

/-- That no value is less than the first, or as far from it as there are values. -/
def Placed.tests (c : Placed) (duty : Bool) : List Verbalization.Obj :=
  let some' := c.path.map fun a => { a with ts := a.ts.map fun t => { t with q := .some } }
  let place : Term := { q := .that, sub := some c.place.2 }
  let past := if c.first = 0 then Join.Op.ge else .gt
  [.impossible duty (some' ++ [⟨⟨c.place.1, [(Bounds.says .lt, [], c.place.1)], []⟩, [place, { val := some (toString c.first) }]⟩]),
    .impossible duty (some' ++ [⟨c.reading, [{ q := .that, sub := some c.whole.2 }, { q := .some }]⟩,
      ⟨⟨c.place.1, [(Bounds.says past, [], noun)], []⟩, [place, { q := .that }]⟩])]

/-- The one role of a reading that an object type plays by its own name. -/
def roleOf (r : BReading) (n : Words) : Option Nat :=
  match (Counts.rolesOf r).filter fun j => Counts.within (Join.nounAt r j) == Counts.within n with
  | [j] => some j
  | _ => none

/-- The one fact type that joins two object types, each at one role of its own. An app that declares a library's fact type
again, to say that it is derived, says the same one twice. -/
def joining (facts : List BReading) (a b : Words) : Option (BReading × Nat × Nat) :=
  match (facts.filterMap fun r => do some (r, ← roleOf r a, ← roleOf r b)).eraseDups with
  | [f] => some f
  | _ => none

/-- An atom of a reading, two of whose roles are said with these numbers and each other with one of its own. -/
def atomOf (r : BReading) (i ni j nj : Nat) : Atom :=
  ⟨r, (Counts.rolesOf r).map fun k =>
    if k = i then { q := .that, sub := some ni } else if k = j then { q := .that, sub := some nj }
    else { q := .some, sub := some (k + 4) }⟩

/-- `For each Chat, message.position values are sequential from 0`: what is ordered, the path to its positions, and the
first of them. A path names the object type at its end after the one at its start, or the values alone where one fact type
joins them to the whole. -/
def placed (facts : List BReading) (is : List Item) : Option Placed := do
  let (whole, rest) ← cut ["values", "are", "sequential", "from"] (← after ["for", "each"] is)
  let first ← match rest with
    | [.w s] => s.toNat?
    | _ => none
  if 1 < first then none else
  let words := fun (is : List Item) => is.mapM fun | .w s => some s | _ => none
  match Counts.atCommas whole with
  | [whole, said] => do
    let whole ← words whole
    match (" ".intercalate (← words said)).splitOn "." with
    | [place] => do
      let (r, i, j) ← joining facts whole (place.splitOn " ")
      some ⟨[atomOf r i 1 j 3], (Join.nounAt r i, 1), (Join.nounAt r j, 3), [], first⟩
    | [member, place] => do
      let binary := facts.filter (·.mids.length == 1)
      let (r, i, j) ← joining binary whole (member.splitOn " ")
      let (s, k, l) ← joining binary (member.splitOn " ") (place.splitOn " ")
      some ⟨[atomOf r i 1 j 2, atomOf s k 2 l 3], (Join.nounAt r i, 1), (Join.nounAt s l, 3), Join.nounAt r j, first⟩
    | _ => none
  | _ => none

/-- That positions follow one another, or an obligation of it, as the sentences that say it. -/
def said (facts : List BReading) (is : List Item) : Option (List Verbalization.Obj) := do
  let duty := after ["it", "is", "obligatory", "that"] is
  let c ← placed facts (duty.getD is)
  some (c.given ++ c.tests duty.isSome)

end Core.Sequences
