import LambdaHost.Core.Paths

namespace Core
namespace Bootstrap

/-- What a test's path is counted under: the fact type its consequent is of, or, where a sentence names it, the one its
first leg reads. -/
def testOwner (t : Join.JRule) : String :=
  if t.head.endsWith "." then ((t.legs.head?).map (·.ft)).getD t.head else t.head

/-- Things that wait for what is theirs, by a name each has, those of one name in their order. -/
structure Waiting (α : Type) where
  under : Std.HashMap String (List α) := {}

def Waiting.of {α : Type} (name : α → String) (xs : List α) : Waiting α :=
  ⟨xs.foldr (fun x m => m.insert (name x) (x :: m.getD (name x) [])) {}⟩

/-- The first of a name that a test holds of, and what waits without it. -/
def Waiting.take {α : Type} (w : Waiting α) (name : String) (p : α → Bool) : Option (α × Waiting α) :=
  let xs := w.under.getD name []
  (xs.find? p).map fun x => (x, ⟨w.under.insert name (xs.eraseP p)⟩)

#guard ((Waiting.of (·.1) [("a", 1), ("b", 2), ("a", 3)]).take "a" (·.2 > 1)).map (fun x => (x.1, x.2.under.getD "a" [])) ==
  some (("a", 3), [("a", 1)])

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
  -- the sentences that fill what a rule derives, by that, and the others by what the first of their tests is of, so each
  -- rule and test looks among those alone that may be its own
  let derived := Std.HashSet.ofList (modes.map Prod.fst)
  let (filling, checking) := sentences.partition fun a => derived.contains a.rule.head
  let mut fills := Waiting.of (·.rule.head) filling
  let mut checks := Waiting.of (fun (x : Implication × List Join.JRule) => (x.2.head?.map testOwner).getD "")
    (checking.map fun a => (a, a.tests))
  let mut used : Std.HashSet String := {}
  for r in cs.rules do
    if let some (a, rest) := fills.take r.head (·.rule == r) then
      rows := rows.push (occurs, [a.name, toString n])
      fills := rest
      used := used.insert a.name
    else
      let (id, s) := seen.next r.head ".path."
      seen := s
      rows := rows ++ (pathFacts id n "implication" r).toArray
    n := n + 1
  let mut tests := cs.tests
  for _ in cs.tests do
    let t :: ts := tests | break
    if let some ((a, own), rest) := checks.take (testOwner t) (fun x => tests.take x.2.length == x.2) then
      rows := rows.push (occurs, [a.name, toString n])
      tests := tests.drop own.length
      checks := rest
      used := used.insert a.name
    else
      let (id, s) := match comparisons.find? (·.2 == t) with
        | some (v, _) => (v.path, seen)
        | none => seen.next (testOwner t) ".path."
      seen := s
      rows := rows ++ (pathFacts id n "prohibition" t).toArray
      tests := ts
    n := n + 1
  if let some a := sentences.find? (!used.contains ·.name) then throw s!"no occurrence of {a.name}"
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

/-! ### The obligations

A deontic constraint warns of what an alethic one refuses, and is a Constraint as that one is, of Modality Type
'Deontic' (metamodel/core.md). A uniqueness and a mandatory role are said by the roles they span. Any other is a path
whose rows the population is not to hold, named after its constraint, and a subset the two paths of its sides. They
occur after the alethic ones, in the order the deontic schema has them. A deontic constraint that a Predicate decides
occurs nowhere and has no path, and gives the schema nothing. -/

def dutyPath (c : String) := c ++ ".path"
def dutySubset (c : String) := c ++ ".subset"
def dutySuperset (c : String) := c ++ ".superset"

/-- The name of each constraint of the deontic schema D, after the fact type it is of, in the order the facts say
them. -/
def dutyNames (D : CSchema) : List String := Id.run do
  let mut seen : Counts := {}
  let mut out := #[]
  for owner in D.ucs.map Prod.fst ++ D.mcs.map (·.2.1) ++ D.tests.map testOwner ++ D.xucs.map (·.head) ++
      D.subs.map (·.1.head) do
    let (c, counted) := seen.next owner ".duty."
    seen := counted
    out := out.push c
  return out.toList

/-- The facts that say the deontic schema D, its constraints occurring from the ordinal first on. -/
def dutyFacts (s : Schema) (D : CSchema) (first : Nat) : Except String (List Fact) := do
  let mut rows : Array Fact := #[]
  let mut n := first
  let mut names := dutyNames D
  let rolesOf := fun (k : String) => ((s.fts.find? (·.name == k)).map (·.roles.map Prod.fst)).getD []
  let read := fun (rs : List Join.JRule) => (rs.flatMap fun r => r.legs.flatMap fun l => rolesOf l.ft).eraseDups
  let say := fun (c kind : String) (roles : List String) =>
    [(classified, [c, kind]), (modality, [c, "Deontic"])] ++ roles.map (fun r => (spans, [c, r])) ++ numbering c roles
  for (k, ks) in D.ucs do
    let some roles := ks.mapM fun j => (rolesOf k)[j]? | throw s!"unknown uniqueness obligation on {k}"
    let c :: more := names | break
    names := more
    rows := rows.push (occurs, [c, toString n]) ++ (say c "UC" roles).toArray
    n := n + 1
  for (_, k, j) in D.mcs do
    let some role := (rolesOf k)[j]? | throw s!"unknown mandatory obligation of {k}"
    let c :: more := names | break
    names := more
    rows := rows.push (occurs, [c, toString n]) ++ (say c "MC" [role]).toArray
    n := n + 1
  for t in D.tests do
    let c :: more := names | break
    names := more
    rows := rows ++ (say c "DF_pop" (read [t])).toArray ++ (pathFacts (dutyPath c) n "prohibition" t).toArray
    n := n + 1
  for x in D.xucs do
    let c :: more := names | break
    names := more
    rows := rows ++ (say c "UC" (read [x])).toArray ++ (pathFacts (dutyPath c) n "external uniqueness" x).toArray
    n := n + 1
  for (a, b) in D.subs do
    let c :: more := names | break
    names := more
    rows := rows ++ (say c "SS" (read [a, b])).toArray ++ (pathFacts (dutySubset c) n "subset" a).toArray ++
      (pathFacts (dutySuperset c) (n + 1) "superset" b).toArray
    n := n + 2
  return rows.toList

/-- The deontic constraints among the facts, and the paths each can have. -/
structure Duties where
  names : Std.HashSet String
  paths : Std.HashSet String

def Duties.of (p : List Fact) : Duties :=
  let names := (ofType p modality).filterMap fun
    | [c, "Deontic"] => some c
    | _ => none
  ⟨.ofList names, .ofList (names.flatMap fun c => [dutyPath c, dutySubset c, dutySuperset c])⟩

/-- Whether an occurrence is of a deontic constraint. -/
def Duties.holds (d : Duties) (k id : String) : Bool :=
  if k == occurs then d.names.contains id else k == pathOrder && d.paths.contains id

/-- The deontic schema read back from the facts. -/
private def obligations (m : Model) (p : List Fact) : Except String CSchema := do
  let ix := planIndex p
  let duties := Duties.of p
  let mut kinds : Std.HashMap String String := {}
  for row in ofType p classified do
    if let [c, k] := row then kinds := kinds.insert c k
  let mut spanned : Std.HashMap String (List String) := {}
  for row in ofType p spans do
    if let [c, r] := row then
      if duties.names.contains c then spanned := spanned.insert c (r :: spanned.getD c [])
  let mut owners : Std.HashMap String (String × Nat) := {}
  for f in m.schema.fts do
    for ((r, _), j) in f.roles.zipIdx do owners := owners.insert r (f.name, j)
  let mut ucs := #[]
  let mut mandatory := #[]
  let mut tests := #[]
  let mut xucs := #[]
  let mut subs := #[]
  let mut pending : Option Join.JRule := none
  for (k, id) in ← schedule p do
    unless duties.holds k id do continue
    if k == occurs then
      let mut roles := []
      for r in spanned.getD id [] do
        let some n := (← one ix spanPos (id ++ "." ++ r)).toNat? | throw s!"invalid span numbering of {id}"
        let some place := owners[r]? | throw s!"unknown role of {id}"
        roles := (n, place) :: roles
      match kinds[id]?, (roles.mergeSort fun a b => decide (a.1 ≤ b.1)).map Prod.snd with
      | some "UC", (ft, j) :: rest =>
        unless rest.all (·.1 == ft) do throw s!"{id} spans two fact types"
        ucs := ucs.push (ft, j :: rest.map Prod.snd)
      | some "MC", [(ft, j)] => mandatory := mandatory.push (id, ft, j)
      | _, _ => throw s!"unknown obligation {id}"
    else
      let r ← readPath ix id
      match ← one ix pathKind id, pending with
      | "prohibition", none => tests := tests.push r
      | "external uniqueness", none => xucs := xucs.push r
      | "subset", none => pending := some r
      | "superset", some left =>
        subs := subs.push (left, r)
        pending := none
      | _, _ => throw s!"unknown path of the obligation at {id}"
  if pending.isSome then throw "missing superset of an obligation"
  let mcs ← covered m p mandatory.toList
  return { noDuties with
    ucs := ucs.toList, mcs := mcs.map Prod.snd, tests := tests.toList, xucs := xucs.toList, subs := subs.toList }

/-- Recover all eight parts of the executable schema. There is no argument
for the original corpus or a previously compiled schema. The deontic
constraints are read apart (obligations). -/
private def executable (m : Model) (p : List Fact) : Except String CSchema := do
  let ix := planIndex p
  let keys := (m.schema.ucs.map (·.name)).zip m.keys
  let mandatory ← coverage m p
  let named := (keys.map Prod.fst) ++ mandatory.map Prod.fst ++ m.implications.map (·.name) ++
    m.comparisons.map (·.name)
  if (Std.HashSet.ofList named).size != named.length then throw "two constraints of one name"
  let mut occurring : Std.HashSet String := {}
  let keyOf := Std.HashMap.ofList keys
  let mandatoryOf := Std.HashMap.ofList mandatory
  let impliedOf := Std.HashMap.ofList (m.implications.map fun a => (a.name, a))
  let derived := Std.HashSet.ofList (m.modes.map Prod.fst)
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
  let duties := Duties.of p
  for (k, id) in ← schedule p do
    if duties.holds k id then continue
    if k == occurs then
      occurring := occurring.insert id
      if let some key := keyOf[id]? then ucs := ucs.push key
      else if let some mc := mandatoryOf[id]? then mcs := mcs.push mc
      else if let some a := impliedOf[id]? then
        if derived.contains a.rule.head then rules := rules.push a.rule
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
        if derived.contains r.head then rules := rules.push r
        else if testable r then tests := tests.push (testOfJ r)
        else throw s!"uncheckable implication {id}"
      | "prohibition" =>
        if let some v := m.comparisons.find? (·.path == id) then
          unless (ValueComparison.of m.schema.fts v.name r).any v.agrees do throw s!"{id} is no path of {v.name}"
          occurring := occurring.insert v.name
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
  if let some c := named.find? (!occurring.contains ·) then throw s!"missing occurrence of {c}"
  let ours := (ofType p pathKind).filter fun row => !duties.paths.contains (row.headD "")
  if paths.size != ours.length then throw "missing path order"
  if lits.size != values.length then throw "missing order of a value range"
  let primaries := m.speech.filterMap fun ft => do
    let t ← ft.readings.head?
    return (Verbalization.bind (Verbalization.render ft t), ft.name)
  let ps := participation (m.controls ++ excused p) primaries (← assertedRoles m.fts m.modes p) m.mandatory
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
      match obligations m (p.mergeSort leRow) with
      | .error e => .error e
      | .ok duties =>
        if wfB s && joinsWFB s && stratB s.lv then .ok ({ m with duties }, s)
        else .error "invalid or unstratified executable schema"

/-- replay, the raw cells booted beside the sorting of the rows, which are sorted once, and the constraints that warn read
beside the others. -/
def replayFast (p : List Fact) : Except String (Model × CSchema) :=
  let seed := Task.spawn fun _ => KernelLoader.load givenFuel p
  let rows := sortBeside leRow 3 p
  match rebuiltFrom seed.get rows with
  | .error e => .error e
  | .ok m =>
    let owed := Task.spawn fun _ => obligations m rows
    match executable m rows with
    | .error e => .error e
    | .ok s =>
      match owed.get with
      | .error e => .error e
      | .ok duties =>
        let joins := Task.spawn fun _ => joinsWFB s
        let strata := Task.spawn fun _ => stratB s.lv
        if wfB s && joins.get && strata.get then .ok ({ m with duties }, s)
        else .error "invalid or unstratified executable schema"

@[csimp] theorem replay_eq_replayFast : @replay = @replayFast := by
  funext p
  simp only [replay, replayFast, rebuild_from, sortBeside_eq]
  rfl

/-- replay, where it is known which model and which rules the rows should say: what is read with the model is read with
that one while the model itself is read, and those rules are checked beside both. Of another model or other rules it is
all asked again. -/
def replayLike (like : Model) (source : Task CSchema) (p : List Fact) : Except String (Model × CSchema) :=
  let seed := Task.spawn fun _ => KernelLoader.load givenFuel p
  let rows := sortBeside leRow 3 p
  let run := Task.spawn fun _ => executable like rows
  let owed := Task.spawn fun _ => obligations like rows
  let fits := Task.spawn fun _ => wfB source.get
  let joins := Task.spawn fun _ => joinsWFB source.get
  let strata := Task.spawn fun _ => stratB source.get.lv
  match rebuiltFrom seed.get rows with
  | .error e => .error e
  | .ok m =>
    let known := decide (m = like)
    match (if known then run.get else executable m rows) with
    | .error e => .error e
    | .ok s =>
      match (if known then owed.get else obligations m rows) with
      | .error e => .error e
      | .ok duties =>
        if (if s = source.get then fits.get && joins.get && strata.get else wfB s && joinsWFB s && stratB s.lv) then
          .ok ({ m with duties }, s)
        else .error "invalid or unstratified executable schema"

/-- **What should be said decides nothing of what is.** -/
theorem replayLike_eq (like : Model) (source : Task CSchema) (p : List Fact) : replayLike like source p = replay p := by
  rw [replay_eq_replayFast]
  have one : ∀ (rows : List Fact) (m : Model),
      (if decide (m = like) = true then executable like rows else executable m rows) = executable m rows := by
    intro rows m
    by_cases h : m = like <;> simp [h]
  have two : ∀ (rows : List Fact) (m : Model),
      (if decide (m = like) = true then obligations like rows else obligations m rows) = obligations m rows := by
    intro rows m
    by_cases h : m = like <;> simp [h]
  have three : ∀ s : CSchema, (if s = source.get then wfB source.get && joinsWFB source.get && stratB source.get.lv
      else wfB s && joinsWFB s && stratB s.lv) = (wfB s && joinsWFB s && stratB s.lv) := by
    intro s
    by_cases h : s = source.get <;> simp [h]
  simp only [replayLike, replayFast, Task.spawn, one, two, three]
  rfl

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
