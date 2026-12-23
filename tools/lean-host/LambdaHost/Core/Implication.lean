import LambdaHost.Core.Readings
import LambdaHost.Core.Seed
import LambdaHost.Core.DedupRuns
import Std.Data.HashMap

/- A set comparison has two numbered sequences. The shared positions are the
arguments of the comparison. Positions above its argument length are local to
a sequence. The consequent's declaration determines what to do with a gap. -/
namespace Core.Bootstrap

def mode := "FactTypeHasDerivationMode"
def sequenceNo := "ConstraintSpanHasSequenceNumber"
def spanPos := "ConstraintSpanHasPosition"
def argLength := "SetComparisonConstraintHasArgumentLength"
def negated := "ConstraintSpanIsNegated"
def hasRange := "ConstraintSpanHasValueRange"
def lower := "ValueRangeHasLowerBound"
def upper := "ValueRangeHasUpperBound"
def lexical := "BoundHasLexicalValue"
def clusivity := "BoundHasClusivity"
def visits := "ConstraintVisitsFactTypeAtDeclarationOrder"
def binds := "ConstraintBindsPositionToVariableNumber"

def comparisonRelations := [mode, sequenceNo, spanPos, argLength, negated, hasRange,
  lower, upper, lexical, clusivity, visits, binds, "ConstraintComparesByValueComparisonOperator"]

abbrev Modes := List (String × String)

structure Implication where
  name : String
  equality : Bool
  rule : Join.JRule
deriving Repr, DecidableEq

def Implication.fills (a : Implication) (modes : Modes) : Bool :=
  (modes.lookup a.rule.head).isSome

def Implication.tests (a : Implication) : List Join.JRule :=
  [testOfJ a.rule] ++ if a.equality then converseTests a.rule else []

/-- A single occurrence of each participating fact type fits the uniqueness
of (Constraint, Role). Every consequent variable must have a positive witness.
Comparisons between values and repeated occurrences need richer paths. -/
def representable (r : Join.JRule) : Bool :=
  let names := r.head :: r.legs.map (·.ft)
  !r.legs.isEmpty && names.eraseDups == names && r.cmps.isEmpty &&
    decide (Join.saidFirst r.legs = r.legs) && testable r &&
    (Join.vars r.out).all fun i => (saidVars r).contains i

/-- The form used for both outcomes of a forward step. -/
def missingF (r : Join.JRule) : Form := .comp (.prim "dedup") (freshF [r])

/-- For every comparison the bootstrap accepts, the agent sees an empty
preview exactly when the forward membership test has no witnesses. -/
theorem missingF_empty {r : Join.JRule} (hr : representable r = true) (p : List Fact) :
    evF (missingF r) (popObj p) = some (popObj []) ↔ Join.derive p (testOfJ r) = [] := by
  simp only [representable, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at hr
  rw [testOfJ_nil_iff_newSpec_nil hr.1.1.2 hr.1.2 hr.2, missingF, evF, freshF_correct]
  change some (Obj.q (dedupL ((freshSpec [r] p).map Fact.obj))) = some (Obj.q []) ↔ _
  simp only [Option.some.injEq, Obj.q.injEq]
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [mem_dedupL, ← List.eq_nil_iff_forall_not_mem, List.map_eq_nil_iff]
  simp [List.eq_nil_iff_forall_not_mem, newSpec, mem_ddS]

/-- Preserve every variable, including a variable local to one denied leg.
The shared ones receive the leading positions, in consequent role order. -/
def variables (r : Join.JRule) : List Nat :=
  (Join.vars (r.out ++ r.legs.flatMap (·.args))).eraseDups

private def singleton (id v : String) : List Fact :=
  let range := id ++ ".range"
  let b := range ++ ".bound"
  [(hasRange, [id, range]), (lower, [range, b]), (upper, [range, b]),
   (lexical, [b, v]), (clusivity, [b, "inclusive"])]

def Implication.describe (a : Implication) (fts : List FT) : Except String (List Fact) := do
  let c := a.name
  let r := a.rule
  let vars := variables r
  let mut next := vars.length
  let mut rows : Array Fact := #[(classified, [c, if a.equality then "EQ" else "SS"]),
    (modality, [c, "Alethic"]), (argLength, [c, toString (Join.vars r.out).eraseDups.length])]
  for (v, i) in vars.zipIdx do
    rows := rows.push (binds, [c, toString (i+1), toString (v+1)])
  for (l, i) in r.legs.zipIdx do
    rows := rows.push (visits, [c, l.ft, toString (i+1)])
  for l in r.legs ++ [consLeg r false] do
    let some ft := fts.find? (·.name == l.ft) | throw s!"unknown fact type {l.ft} in {c}"
    if ft.roles.length != l.args.length then throw s!"wrong arity of {l.ft} in {c}"
    for (((role, _), arg), j) in (ft.roles.zip l.args).zipIdx do
      let id := c ++ "." ++ role
      rows := rows.push (spans, [c, role])
      rows := rows.push (sequenceNo, [id, if l.ft == r.head then "2" else "1"])
      if l.neg && j == 0 then rows := rows.push (negated, [id])
      match arg with
      | .var i => rows := rows.push (spanPos, [id, toString (vars.idxOf i + 1)])
      | .val v =>
        next := next + 1
        rows := rows.push (spanPos, [id, toString next])
        rows := rows ++ (singleton id v).toArray
  return rows.toList

/-- Provenance is a consequence of the declaration. It supplies no executable
text and is never consulted to choose between checking and completing. -/
def Implication.provenance (a : Implication) (modes : Modes) : List Fact :=
  let id := a.name ++ ".rule"
  if a.fills modes then
    ("DerivationRuleIsProvidedByConstraint", [id, a.name]) ::
    ("DerivationRuleProducesFactType", [id, a.rule.head]) ::
    a.rule.legs.map fun l => ("DerivationRuleHasAntecedentFactType", [id, l.ft])
  else []

def readModes (rows : List (String × String)) (fts : List FT) : Except String Modes := do
  let mut out := []
  for (k, m) in rows do
    if !(fts.any (·.name == k)) || (out.lookup k).isSome ||
        !["fully-derived", "derived-and-stored", "semi-derived", "semi-derived-and-stored"].contains m then
      throw s!"invalid derivation mode of {k}"
    out := (k, m) :: out
  return out

abbrev Index := Std.HashMap (String × String) (List (List String))

def comparisonIndex (p : List Fact) : Index := Id.run do
  let mut ix := {}
  for (k, vs) in p do
    if !comparisonRelations.contains k then continue
    if let id :: rest := vs then
      ix := ix.insert (k, id) (rest :: ix.getD (k, id) [])
  return ix

def one (ix : Index) (k id : String) : Except String String := do
  let [[v]] := ix.getD (k, id) [] | throw s!"missing or ambiguous {k} of {id}"
  return v

def rangeValue (ix : Index) (range : String) : Except String String := do
  let lo ← one ix lower range
  let hi ← one ix upper range
  let v ← one ix lexical lo
  if (← one ix lexical hi) != v || (← one ix clusivity hi) != "inclusive" ||
      (← one ix clusivity lo) != "inclusive" then
    throw s!"expected a singleton range at {range}"
  return v

private def literal (ix : Index) (id : String) : Except String (Option String) := do
  if !ix.contains (hasRange, id) then return none
  let range ← one ix hasRange id
  return some (← rangeValue ix range)

/-- The spanned roles determine the join. The order of evaluation and variable
names also matter for the exact binding lists returned by a failed test. -/
private def arrange (ix : Index) (c : String) (r : Join.JRule) : Except String Join.JRule := do
  let mut vars := []
  for row in ix.getD (binds, c) [] do
    let [pos, num] := row | throw s!"invalid binding of {c}"
    let some (i+1) := pos.toNat? | throw s!"invalid position of {c}"
    let some (j+1) := num.toNat? | throw s!"invalid variable of {c}"
    if (vars.lookup i).isSome || (vars.map Prod.snd).contains j then throw s!"ambiguous binding of {c}"
    vars := (i, j) :: vars
  if !(vars.map Prod.fst).isPerm (variables r) then throw s!"incomplete bindings of {c}"
  let rename : Join.Arg → Join.Arg
    | .val v => .val v
    | .var i => .var ((vars.lookup i).getD i)
  let mut steps := []
  for row in ix.getD (visits, c) [] do
    let [k, n] := row | throw s!"invalid step of {c}"
    steps := (n, k) :: steps
  if !(steps.map Prod.snd).isPerm (r.legs.map (·.ft)) then throw s!"incomplete steps of {c}"
  let legs ← (List.range r.legs.length).mapM fun i => do
    let some k := steps.lookup (toString (i+1)) | throw s!"invalid step order of {c}"
    let some l := r.legs.find? (·.ft == k) | throw s!"unknown step of {c}"
    return { l with args := l.args.map rename }
  if Join.saidFirst legs != legs then throw s!"denial before binding in {c}"
  return { r with out := r.out.map rename, legs }

/-- Resolve a span by role identity and recover the arguments in primary
order. A negated entry denies the whole leg, including its local positions. -/
def readImplication (ix : Index) (owners : Std.HashMap String (FT × Nat))
    (c kind : String) (roles : List String) : Except String Implication := do
  let some n := (← one ix argLength c).toNat? | throw s!"invalid argument length of {c}"
  let mut fts : List FT := []
  for role in roles do
    let some (f, _) := owners[role]? | throw s!"unknown role {role} of {c}"
    if !fts.contains f then fts := f :: fts
  if !roles.isPerm (fts.flatMap fun f => f.roles.map Prod.fst) then throw s!"incomplete role sequence of {c}"
  let mut head : Option Join.Leg := none
  let mut legs := #[]
  let mut literals := []
  let mut positions := []
  for f in fts do
    let mut seq := ""
    let mut args := #[]
    let mut neg := false
    for (role, _) in f.roles do
      let id := c ++ "." ++ role
      let s ← one ix sequenceNo id
      if (seq != "" && s != seq) || (s != "1" && s != "2") then throw s!"invalid sequence of {c}"
      seq := s
      if ix.contains (negated, id) then
        if neg || s == "2" || ix.getD (negated, id) [] != [[]] then throw s!"invalid negation at {id}"
        neg := true
      let some (i+1) := (← one ix spanPos id).toNat? | throw s!"invalid position of {id}"
      let slot := (s, i)
      if literals.contains slot then throw s!"shared literal position of {id}"
      if let some v ← literal ix id then
        if i < n || positions.contains slot then throw s!"invalid literal position of {id}"
        literals := slot :: literals
        args := args.push (Join.Arg.val v)
      else
        if s == "2" && i >= n then throw s!"unprojected consequent of {c}"
        args := args.push (Join.Arg.var i)
      positions := slot :: positions
    let leg : Join.Leg := ⟨f.name, args.toList, neg⟩
    if seq == "1" then legs := legs.push leg
    else
      if head.isSome then throw s!"multiple consequents of {c}"
      head := some leg
  let some h := head | throw s!"missing consequent of {c}"
  let ordered := legs.toList.filter (!·.neg) ++ legs.toList.filter (·.neg)
  let r : Join.JRule := { head := h.ft, out := h.args, legs := ordered }
  if (Join.vars r.out).eraseDups.length != n || !representable r then
    throw s!"unbound or ambiguous arguments of {c}"
  return ⟨c, kind == "EQ", ← arrange ix c r⟩

end Core.Bootstrap
