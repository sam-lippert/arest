import LambdaHost.Core.Paths

namespace Core
deriving instance DecidableEq for CSchema

namespace Bootstrap

/-- What a test's path is counted under: the fact type its consequent is of, or, where a sentence names it, the one its
first leg reads. -/
def testOwner (t : Join.JRule) : String :=
  if t.head.endsWith "." then ((t.legs.head?).map (·.ft)).getD t.head else t.head

/-- Emit one occurrence per source constraint in diagnostic order. The
spanned implications use the same positions whether checked or completed.
A path records a join that needs distinct occurrences, a comparison,
a projection, or a fold. Literal populations are ordinary value ranges.
The path of a value comparison constraint is named after the constraint. -/
def programFacts (s : Schema) (cs : CSchema) (modes : Modes) (sentences : List Implication)
    (comparisons : List (ValueComparison × Join.JRule) := []) : Except String (List Fact) := do
  let mut rows := #[]
  let mut n := 1
  let mut seen : Counts := {}
  for (k, ks) in cs.ucs do
    let some u := s.ucs.find? (fun u => u.ft == k && positions s u == ks)
      | throw s!"unknown uniqueness occurrence of {k}"
    rows := rows.push (occurs, [u.name, toString n])
    n := n + 1
  for (_, k, j) in cs.mcs do
    let some (role, _) := (s.fts.find? (·.name == k)).bind (·.roles[j]?)
      | throw s!"unknown mandatory occurrence of {k}"
    rows := rows.push (occurs, [role ++ ".mc", toString n])
    n := n + 1
  let mut todo := sentences
  for r in cs.rules do
    if let some a := todo.find? (fun a => a.fills modes && a.rule == r) then
      rows := rows.push (occurs, [a.name, toString n])
      todo := todo.erase a
    else
      let (id, s) := seen.next r.head ".path."
      seen := s
      rows := rows ++ (pathFacts id n "implication" r).toArray
    n := n + 1
  let mut tests := cs.tests
  for _ in cs.tests do
    let t :: ts := tests | break
    if let some a := todo.find? (fun a => !a.fills modes && tests.take a.tests.length == a.tests) then
      rows := rows.push (occurs, [a.name, toString n])
      tests := tests.drop a.tests.length
      todo := todo.erase a
    else
      let (id, s) := match comparisons.find? (·.2 == t) with
        | some (v, _) => (v.path, seen)
        | none => seen.next (testOwner t) ".path."
      seen := s
      rows := rows ++ (pathFacts id n "prohibition" t).toArray
      tests := ts
    n := n + 1
  if let a :: _ := todo then throw s!"no occurrence of {a.name}"
  for f in cs.lits do
    let (id, s) := seen.next (f.1.drop 3).toString ".range."
    seen := s
    rows := rows ++ (← valueFacts id n f).toArray
    n := n + 1
  for r in cs.xucs do
    let (id, s) := seen.next r.head ".path."
    seen := s
    rows := rows ++ (pathFacts id n "external uniqueness" r).toArray
    n := n + 1
  for (a, b) in cs.subs do
    let (one, s) := seen.next a.head ".path."
    let (two, s) := s.next b.head ".path."
    seen := s
    rows := rows ++ (pathFacts one n "subset" a).toArray ++ (pathFacts two (n+1) "superset" b).toArray
    n := n + 2
  for a in cs.aggs do
    let (id, s) := seen.next a.jr.head ".path."
    seen := s
    rows := rows ++ (pathFacts id n "aggregate" a.jr (some a)).toArray
    n := n + 1
  return rows.toList

/-- Recover all eight parts of the executable schema. There is no argument
for the original corpus or a previously compiled schema. -/
private def executable (m : Model) (p : List Fact) : Except String CSchema := do
  let ix := planIndex p
  let keys := (m.schema.ucs.map (·.name)).zip m.keys
  let mandatory ← coverage m p
  let mut remaining := (keys.map Prod.fst) ++ mandatory.map Prod.fst ++ m.implications.map (·.name) ++
    m.comparisons.map (·.name)
  let mut ucs := #[]
  let mut mcs := #[]
  let mut rules := #[]
  let mut tests := #[]
  let mut lits := #[]
  let mut xucs := #[]
  let mut subs := #[]
  let mut aggs := #[]
  let mut pending : Option Join.JRule := none
  let mut paths : Std.HashSet String := {}
  let values := ofType p ranges
  for (k, id) in ← schedule p do
    if k == occurs then
      remaining := remaining.erase id
      if let some key := keys.lookup id then ucs := ucs.push key
      else if let some mc := mandatory.lookup id then mcs := mcs.push mc
      else if let some a := m.implications.find? (·.name == id) then
        if a.fills m.modes then rules := rules.push a.rule
        else tests := tests ++ a.tests.toArray
      else throw s!"unknown constraint occurrence {id}"
    else if k == rangeOrder then
      let [noun] := (values.filterMap fun
        | [t, range] => if range == id then some t else none
        | _ => none) | throw s!"missing or ambiguous owner of {id}"
      lits := lits.push ("VC " ++ noun, [← rangeValue ix id])
    else
      if paths.contains id then throw s!"duplicate path {id}"
      paths := paths.insert id
      let r ← readPath ix id
      let kind ← one ix pathKind id
      if pending.isSome && kind != "superset" then throw s!"missing superset before {id}"
      match kind with
      | "implication" =>
        if (m.modes.lookup r.head).isSome then rules := rules.push r
        else if testable r then tests := tests.push (testOfJ r)
        else throw s!"uncheckable implication {id}"
      | "prohibition" =>
        if let some v := m.comparisons.find? (·.path == id) then
          unless (ValueComparison.of m.schema.fts v.name r).any v.agrees do throw s!"{id} is no path of {v.name}"
          remaining := remaining.erase v.name
        tests := tests.push r
      | "external uniqueness" => xucs := xucs.push r
      | "subset" => pending := some r
      | "superset" =>
        let some left := pending | throw s!"missing subset of {id}"
        subs := subs.push (left, r)
        pending := none
      | "aggregate" => aggs := aggs.push (← readFold ix id r)
      | _ => throw s!"unknown path kind at {id}"
  if pending.isSome then throw "missing superset"
  if let c :: _ := remaining then throw s!"missing occurrence of {c}"
  if paths.size != (ofType p pathKind).length then throw "missing path order"
  if lits.size != values.length then throw "missing order of a value range"
  let primaries := m.speech.filterMap fun ft => do
    let t ← ft.readings.head?
    return (Verbalization.bind (Verbalization.render ft t), ft.name)
  let ps := participation m.controls primaries (← assertedRoles m.fts m.modes p) m.mandatory
  return ⟨ucs.toList, mcs.toList, rules.toList, tests.toList ++ ps.tests, lits.toList, xucs.toList,
    aggs.toList, subs.toList⟩

/-- Reopen from declaration cells alone. Canonical enumeration also makes
a failure independent of which offending row reached the host first. -/
def replay (p : List Fact) : Except String (Model × CSchema) :=
  match rebuild p with
  | .error e => .error e
  | .ok m =>
    match executable m (p.mergeSort leRow) with
    | .error e => .error e
    | .ok s =>
      if wfB s && joinsWFB s && stratB s.lv then .ok (m, s)
      else .error "invalid or unstratified executable schema"

/-- A successful read of any population, even one no corpus supplied,
meets the admission conditions of the execution proofs. -/
theorem replay_admitted {p : List Fact} {m : Model} {s : CSchema}
    (h : replay p = .ok (m, s)) : readC? (describeC s) = some s := by
  unfold replay at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    cases h
    exact readC?_describeC _ ((wfB_iff _).mp ok.1.1) ((joinsWFB_iff _).mp ok.1.2) ok.2
  · cases h

theorem replay_perm {p q : List Fact} (h : p.Perm q) : replay p = replay q := by
  unfold replay
  rw [rebuild_perm h, sorted_perm h]

end Bootstrap
end Core
