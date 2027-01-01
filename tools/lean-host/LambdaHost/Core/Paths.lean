import LambdaHost.Core.Coverage

/- The remaining joins include repeated visits to a fact type, comparisons
and projections of both sides of a subset. Each occurrence of a step has
its own arguments. A position orders arguments within that occurrence. -/
namespace Core.Bootstrap

def occurs := "ConstraintOccursAtDeclarationOrder"
def pathKind := "RolePathHasPathKind"
def pathName := "RolePathHasName"
def pathOrder := "RolePathHasDeclarationOrder"
def within := "PathStepIsInRolePath"
def place := "PathStepHasPosition"
def readsFt := "PathStepReadsFactType"
def readsValues := "PathStepTestsValuesOfObjectType"
def denies := "PathStepIsNegated"
def compares := "PathStepComparesByValueComparisonOperator"
def argument := "PathStepBindsVariableNumberAtPosition"
def constantValue := "PathStepTakesLexicalValueAtPosition"
def width := "PathStepHasArity"
def foldOp := "RolePathAppliesAggregateOperator"
def groupBy := "RolePathGroupsByArgumentLength"
def foldAt := "RolePathFoldsIntoPosition"
def calculates := "RolePathCalculatesByImplementation"
def rangeOrder := "ValueRangeHasDeclarationOrder"
def ranges := "ObjectTypeHasValueRange"

def pathRelations := [assertedAt, occurs, pathKind, pathName, pathOrder, within, place, readsFt, readsValues,
  denies, compares, argument, constantValue, width, foldOp, groupBy, foldAt, calculates, rangeOrder, ranges]

def exported := relations ++ pathRelations

private def argsOfStep (id : String) (args : List Join.Arg) : List Fact :=
  (width, [id, toString args.length]) :: args.zipIdx.map fun (arg, i) =>
    match arg with
    | .var j => (argument, [id, toString (j+1), toString (i+1)])
    | .val v => (constantValue, [id, v, toString (i+1)])

/-- A generated object is named within what it belongs to, by its place among its fellows there. A declaration added
elsewhere leaves the name as it was, so what the store says of the object stands. The counts are those of the names
given so far. -/
abbrev Counts := Std.HashMap String Nat

def Counts.next (seen : Counts) (owner kind : String) : String × Counts :=
  let base := owner ++ kind
  let k := seen.getD base 0 + 1
  (base ++ toString k, seen.insert base k)

/-- The projection shares its path's identity. Steps have independent identities
even when two visits read the same roles. A comparison has two arguments. -/
def pathFacts (id : String) (n : Nat) (kind : String) (r : Join.JRule) (agg : Option Agg.ARule := none) :
    List Fact := Id.run do
  let mut rows : Array Fact := #[(pathKind, [id, kind]), (pathName, [id, r.head]), (pathOrder, [id, toString n])]
  rows := rows ++ (argsOfStep id r.out).toArray
  for (l, i) in r.legs.zipIdx do
    let step := id ++ ".step." ++ toString (i+1)
    rows := rows ++ #[(within, [step, id]), (place, [step, toString (i+1)])]
    if l.ft.startsWith "VC " then rows := rows.push (readsValues, [step, (l.ft.drop 3).toString])
    else rows := rows.push (readsFt, [step, l.ft])
    if l.neg then rows := rows.push (denies, [step])
    rows := rows ++ (argsOfStep step l.args).toArray
  for (cmp, i) in r.cmps.zipIdx do
    let step := id ++ ".comparison." ++ toString (i+1)
    rows := rows ++ #[(within, [step, id]), (place, [step, toString (r.legs.length + i+1)])]
    rows := rows.push (compares, [step, opText cmp.op])
    rows := rows ++ (argsOfStep step [cmp.a, cmp.b]).toArray
  if let some a := agg then
    rows := rows.push (match a.op with
      | .count => (foldOp, [id, "count"])
      | .sum => (foldOp, [id, "sum"])
      | .avg => (foldOp, [id, "avg"])
      | .max => (foldOp, [id, "max"])
      | .min => (foldOp, [id, "min"])
      | .calc f => (calculates, [id, f]))
    rows := rows.push (groupBy, [id, toString a.nkey])
    rows := rows.push (foldAt, [id, toString (a.pos+1)])
  return rows.toList

/-- The schema's value constraints enumerate singleton inclusive ranges.
The declaration order preserves the literal facts' order in the program. -/
def valueFacts (range : String) (n : Nat) (f : Fact) : Except String (List Fact) := do
  let [v] := f.2 | throw s!"invalid literal of {f.1}"
  if !f.1.startsWith "VC " then throw s!"unknown literal relation {f.1}"
  let b := range ++ ".bound"
  return [(ranges, [(f.1.drop 3).toString, range]), (rangeOrder, [range, toString n]),
    (lower, [range, b]), (upper, [range, b]), (lexical, [b, v]), (clusivity, [b, "inclusive"])]

def planIndex (p : List Fact) : Index := Id.run do
  let mut ix := comparisonIndex p
  for (k, vs) in p do
    if !pathRelations.contains k then continue
    if let [step, path] := vs then if k == within then ix := ix.insert (k, path) ([step] :: ix.getD (k, path) [])
    if let id :: rest := vs then
      if k != within then ix := ix.insert (k, id) (rest :: ix.getD (k, id) [])
  return ix

private def ordinal (s : String) : Except String Nat := do
  let some (i+1) := s.toNat? | throw s!"invalid ordinal {s}"
  return i

private def orderedValues {α : Type} (id : String) (xs : List (Nat × α)) : Except String (List α) := do
  let ys := xs.mergeSort fun a b => decide (a.1 ≤ b.1)
  if ys.map Prod.fst != List.range ys.length then throw s!"missing or ambiguous position of {id}"
  return ys.map Prod.snd

private def readArgsOfStep (ix : Index) (id : String) : Except String (List Join.Arg) := do
  let mut args := []
  for k in [argument, constantValue] do
    for row in ix.getD (k, id) [] do
      let [v, pos] := row | throw s!"invalid argument of {id}"
      let arg ← if k == argument then do pure (Join.Arg.var (← ordinal v)) else pure (.val v)
      args := (← ordinal pos, arg) :: args
  if (← one ix width id) != toString args.length then throw s!"incomplete arguments of {id}"
  orderedValues id args

def readPath (ix : Index) (id : String) : Except String Join.JRule := do
  let mut steps := []
  for row in ix.getD (within, id) [] do
    let [s] := row | throw s!"invalid step of {id}"
    steps := (← ordinal (← one ix place s), s) :: steps
  let mut legs := #[]
  let mut cmps := #[]
  for step in ← orderedValues id steps do
    let args ← readArgsOfStep ix step
    let [k] := [readsFt, readsValues, compares].filter (fun k => ix.contains (k, step))
      | throw s!"missing or ambiguous predicate of {step}"
    let v ← one ix k step
    let neg := ix.getD (denies, step) []
    if k == compares then
      let [a, b] := args | throw s!"expected two operands at {step}"
      if !neg.isEmpty then throw s!"unexpected negation at {step}"
      let some op := opNamed v | throw s!"invalid operator of {step}"
      cmps := cmps.push (Join.Comp.mk op a b)
    else
      if !cmps.isEmpty || (!neg.isEmpty && neg != [[]]) then throw s!"invalid visit at {step}"
      legs := legs.push (Join.Leg.mk (if k == readsValues then "VC " ++ v else v) args (!neg.isEmpty))
  return ⟨← one ix pathName id, ← readArgsOfStep ix id, legs.toList, cmps.toList⟩

def readFold (ix : Index) (id : String) (jr : Join.JRule) : Except String Agg.ARule := do
  let op : Agg.AggOp ← if ix.contains (calculates, id) then
      if ix.contains (foldOp, id) then throw s!"a fold and a calculation of {id}"
      pure (.calc (← one ix calculates id))
    else match ← one ix foldOp id with
      | "count" => pure .count
      | "sum" => pure .sum
      | "avg" => pure .avg
      | "max" => pure .max
      | "min" => pure .min
      | _ => throw s!"invalid fold of {id}"
  let some n := (← one ix groupBy id).toNat? | throw s!"invalid grouping of {id}"
  let pos ← ordinal (← one ix foldAt id)
  if n >= jr.out.length || pos > n then throw s!"invalid fold of {id}"
  return ⟨jr.head, jr, n, pos, op⟩

/-- Spans, paths and literal ranges have one declaration order. Keep repeated
occurrences of a constraint distinct. The identifiers themselves are opaque.
An ordinal can be left out, as where a declaration was retired or one can
still come between two others, and none can be of two occurrences. -/
def schedule (p : List Fact) : Except String (List (String × String)) := do
  let mut entries := []
  for (k, vs) in p do
    if ![occurs, pathOrder, rangeOrder].contains k then continue
    let [id, pos] := vs | throw s!"invalid order in {k}"
    entries := (← ordinal pos, k, id) :: entries
  let sorted := entries.mergeSort fun a b => decide (a.1 ≤ b.1)
  if (sorted.zip sorted.tail).any fun (a, b) => a.1 == b.1 then throw "two occurrences at one Declaration Order"
  return sorted.map Prod.snd

end Core.Bootstrap
