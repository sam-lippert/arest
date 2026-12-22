import LambdaHost.Core.Program
import LambdaHost.Core.ReadingMeaning

/- The declaration path and the reopened-store path meet at rebuild. A package
retains ordinary instances of the metamodel relations, with no compiled schema
serialized into an auxiliary table. -/
namespace Core.Bootstrap
open Verbalization (BReading Words)


structure Result where
  facts : List Fact
  model : Model
  program : CSchema

/-- The parser declares a semi-derived reading twice. A doubled mark also
asks for storage. Both distinctions belong to the fact type. -/
private def modesOf (ds : Named) (dk : List (String × Bool))
    (stored : List BReading) : Modes :=
  let keep := stored.filterMap (ftKeyIn ds)
  (dk.filterMap fun (k, d) =>
    if !d then none else
      let m := if dk.contains (k, false) then
          if keep.contains k then "semi-derived-and-stored" else "semi-derived"
        else if keep.contains k then "derived-and-stored" else "fully-derived"
      some (k, m)).eraseDups

/-- Reflect only joins actually selected by the source compiler. In particular
retain its stratification, and never turn a skipped definition into a test. -/
private def sentencesOf (objs : List Verbalization.Obj) (cs : CSchema) (modes : Modes) :
    List Implication := Id.run do
  let ds := namedOf objs
  let jr := Join.jruleOfIn (Join.subPairs objs) (resolveIn ds (altsOf objs))
  let current := ftKeyIn ds ⟨Join.instanceNoun, [(["is", "currently", "in"], [], ["Status"])], []⟩
  -- the fact types modes derive, a set asked for each implication (Implication.fills scans modes for each)
  let filled := Std.HashSet.ofList (modes.map (·.1))
  let mut out := #[]
  for o in objs do
    let some (eq, r) := jr (boundOf o) | continue
    if current == some r.head || !representable r then continue
    let a : Implication := ⟨r.head ++ ".comparison." ++ toString (out.size + 1), eq, r⟩
    if filled.contains a.rule.head then
      if !cs.rules.contains r then continue
    else
      if !a.tests.all cs.tests.contains || (eq && (converseTests r).isEmpty) then continue
    out := out.push a
  return out.toList

/-- RMAP considers the first declared uniqueness when choosing a physical key.
Preserve that choice explicitly, independently of the id assigned to the constraint. -/
private def constraintsOf (s : Schema) (cs : CSchema) : Except String (List Fact) := do
  let mut rows := #[]
  let mut i := 0
  for (k, ks) in cs.ucs.eraseDups do
    let some u := s.ucs.find? (fun u => u.ft == k && positions s u == ks)
      | throw s!"unknown uniqueness span on {k}"
    i := i + 1
    rows := rows.push (cOrder, [u.name, toString i])
    rows := rows ++ (numbering u.name u.roles).toArray
  for (k, j) in (cs.mcs.map Prod.snd).eraseDups do
    let some (r, _) := (s.fts.find? (·.name == k)).bind (·.roles[j]?)
      | throw s!"unknown mandatory role of {k}"
    let c := r ++ ".mc"
    i := i + 1
    rows := rows.push (cOrder, [c, toString i])
    rows := rows.push (classified, [c, "MC"])
    rows := rows.push (modality, [c, "Alethic"])
    rows := rows.push (spans, [c, r])
    rows := rows ++ (numbering c [r]).toArray
  return rows.toList

/-- State the identification path chosen by RMAP, so that a subtype with multiple
supertypes uses the same one when the links are read in another order. -/
private def pathsOf (objs : List Verbalization.Obj) : List Fact :=
  let text := " ".intercalate
  let links := (subtypePairs objs).eraseDups.map fun (a,b) => (sub, [text a, text b])
  let modes := (objs.filterMap fun o => match o with
    | .entityType a m => if m.isEmpty then none else some (refMode, [text a, m])
    | _ => none).eraseDups
  let ps := absorbPairs objs
  let used := (ps.map Prod.fst).eraseDups.filterMap fun a => do
    let b ← ps.lookup a
    return (preferred, [subName (text a) (text b)])
  links ++ modes ++ used

/-- Absorption choices are authored binary facts. Resolve them like other
populations, so an alternate reading cannot swap the target and the choice. -/
def absorptionFacts (objs : List Verbalization.Obj) : List Fact :=
  let reader := instanceOfIn (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs))
  (objs.filterMap fun o => do
    let .fact _ _ := o | none
    let some (f, _) := reader o | none
    guard (f.1 == absorption)
    return f).eraseDups

/-- Each declared type contributes one kind. A subtype of a value type
inherits its kind, including over a non-preferred identification path. -/
def kindFacts (objs : List Verbalization.Obj) : List Fact :=
  let sups := subtypePairs objs
  let values := objs.filterMap fun
    | .valueType n => some n
    | _ => none
  let ns := objs.flatMap fun
    | .entityType n _ | .valueType n | .subtype n _ | .objectifies n _ => [n]
    | .exclusiveSubtypes subs _ => subs
    | _ => []
  ns.eraseDups.map fun n =>
    let value := (upsOf sups sups.length n).any values.contains
    (objectKind, [" ".intercalate n, if value then "value" else "entity"])

private def typeFacts (objs : List Verbalization.Obj) : List Fact :=
  pathsOf objs ++ kindFacts objs ++
    (Verbalization.independentOf objs).map fun n => (independent, [" ".intercalate n])

/-- The mandatory checks over typed instances complement those over
values found through roles. Both the reader and replay use assertion
order to enumerate the roles, including roles on semi-derived types. -/
private def participationOf (objs : List Verbalization.Obj) (cs : CSchema) : Participation :=
  let ds := namedOf objs
  let asserted := objs.filterMap fun
    | .factType r false | .readings r _ false =>
      (ftKeyIn ds r).map fun k => (k, Join.nounsOf r)
    | _ => none
  let primaries := ds.list.mapIdx fun i (r, _) => (r, nameAt ds r i)
  participation (typeFacts objs) primaries asserted (cs.mcs.map Prod.snd)

/-- An explicitly declared disjunction also quantifies over the reference
population. Independence leaves this constraint in force. The schema comes with
the fact types its rules derive short, and a disjunction over one tests nothing. -/
private def withChoices (objs : List Verbalization.Obj) (c : CSchema × List String) : CSchema :=
  let ds := namedOf objs
  if (ftKeyIn ds instReading).isNone then c.1 else
  let resolve := resolveIn ds (altsOf objs)
  let roots := Verbalization.primitiveNouns objs
  let typed := fun (n : Words) (rs : Option RoleSet) => do
    let roles ← rs
    guard (roots.contains n && !roles.isEmpty && !roles.any fun r => c.2.contains r.1)
    return participationTest instances (" ".intercalate n) roles
  let extra := objs.filterMap fun
    | .disj e x as => typed x (jointRoles resolve e x as)
    | .choiceOf h [] x as => if inclH h then typed x (disjRoles resolve false x as) else none
    | .choice h x ks => if inclH h then typed x ((clauseFTs resolve x ks).map fun fs =>
        fs.map fun k => (k, 1, 0)) else none
    | _ => none
  { c.1 with tests := c.1.tests ++ extra }

/-- The schema with its tests over typed instances: those of its disjunctions and
those of its mandatory roles. -/
def withParticipation (objs : List Verbalization.Obj) (c : CSchema × List String) : CSchema :=
  { c.1 with tests := (withChoices objs c).tests ++ (participationOf objs c.1).tests }

/-- Each named primary is declared once, even when a semi-derived fact type has
both asserted and derived declarations. Alternate readings share its predicate. -/
private def author (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading) :
    Except String (Option (List Fact × List (List BReading))) := do
  let cs := c.1
  let named := namedOf objs
  if !named.list.any (·.2 == atPos) && !named.list.any (·.2 == hasRole) then return none
  let alts := altsOf objs
  let mut seen : Std.HashSet BReading := {}
  let mut decls : Array SeedDecl := #[]
  let mut words : Array (List BReading) := #[]
  for ((r, _), i) in named.list.zipIdx do
    if seen.contains r then continue
    seen := seen.insert r
    let k := nameAt named r i
    let rs := (alts.filter (·.1 == r)).map Prod.snd |>.eraseDups
    let some ps := rs.mapM (fun a => (Join.permOf r a).map Prod.fst)
      | throw s!"ambiguous alternate of {k}"
    let ks := ((cs.ucs.filter (·.1 == k)).map Prod.snd).eraseDups
    decls := decls.push ⟨k, (Join.nounsOf r).map (" ".intercalate ·), ks, ps⟩
    words := words.push (r :: rs)
  -- A Subtype Fact is itself a Fact Type. Reflect each direct link once even
  -- when a different link supplies the preferred identifier.
  for (a, b) in (subtypePairs objs).eraseDups do
    let x := " ".intercalate a
    let y := " ".intercalate b
    let r : BReading := ⟨a, [(["is", "a", "subtype", "of"], [], b)], []⟩
    decls := decls.push ⟨subName x y, [x,y], [], []⟩
    words := words.push [r]
  let s := seedProjection decls.toList
  let texts := (s.fts.zip words.toList).zipIdx.flatMap fun ((f, rs), i) =>
    (ftOrder, [f.name, toString (i+1)]) ::
      (((f.primary :: f.alts.map Prod.fst).zip rs).flatMap fun (id, r) =>
        [(textOf, [id, " ".intercalate r.words]), (uses, [id, "p" ++ f.name])])
  let keys ← constraintsOf s cs
  let modes := modesOf named (declsIn named objs) stored
  let sentences := sentencesOf objs cs modes
  let start := (ofType keys cOrder).length
  let mut comparisons := #[]
  for (a, i) in sentences.zipIdx do
    comparisons := comparisons.push (cOrder, [a.name, toString (start+i+1)])
    comparisons := comparisons ++ (← a.describe s.fts).toArray ++ (a.provenance modes).toArray
  let facts := describe s ++ texts ++ keys ++ typeFacts objs ++ absorptionFacts objs ++
    (participationOf objs cs).facts s ++
    modes.map (fun (k, m) => (mode, [k, m])) ++ comparisons.toList
  return some (facts ++ assertionOrder objs ++ (← programFacts s (withChoices objs c) modes sentences), words.toList)

/-- The relations exported by declarations. Other population facts such
as a provided rule's provenance supply no input to the executable reader. -/
def declarations (p : List Fact) : List Fact := p.filter fun f => exported.contains f.1

private def renders (m : Model) (words : List (List BReading)) : Bool :=
  m.speech.length == words.length && (m.speech.zip words).all fun (ft, rs) =>
    (ft.readings.map (Verbalization.render ft)) == rs.map BReading.unbind

private def mismatch (a b : CSchema) : String :=
  let field := if a.ucs != b.ucs then "uniqueness" else if a.mcs != b.mcs then "mandatory"
    else if a.rules != b.rules then "rules" else if a.tests != b.tests then "tests"
    else if a.lits != b.lits then "literals" else if a.xucs != b.xucs then "external uniqueness"
    else if a.subs != b.subs then "join subsets" else "aggregates"
  "the declarations change the compiled " ++ field

/-- Translation validation at the publication boundary. The value installed
is the reader's independent result. The source only supplies the comparison
and diagnostic, never a replacement for a missing rule or test. -/
def fromReadings (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading := []) :
    Except String (Option Result) :=
  match author objs c stored with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some (facts, words)) =>
    match replay (declarations facts) with
    | .error e => .error e
    | .ok (m, program) =>
      if !renders m words || !ReadingMeaning.aligned objs m then
        .error "stored readings disagree with the declared predicates, players or role placements"
      else if program = withParticipation objs c then .ok (some ⟨facts, m, program⟩)
      else .error (mismatch (withParticipation objs c) program)

/-- Every successfully published metamodel package, in every enumeration of
its declaration rows, gives exactly the schema of the readings. This includes
multiplicity and ordering of violations and join bindings. The theorem also
identifies the compiler's installed value and the internal proof description. -/
theorem fromReadings_replay {objs : List Verbalization.Obj} {stored : List BReading} {b : Result}
    (h : fromReadings objs (compileFast objs) stored = .ok (some b)) {p : List Fact}
    (hp : p.Perm (declarations b.facts)) :
    replay p = .ok (b.model, withParticipation objs (schemaOf objs, shortHeads objs)) ∧
    b.program = withParticipation objs (schemaOf objs, shortHeads objs) ∧
    readC? (describeC b.program) = some (withParticipation objs (schemaOf objs, shortHeads objs)) := by
  rw [replay_perm hp]
  unfold fromReadings at h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  rename_i m program hread
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i heq
  cases h
  rw [compileFast_eq] at heq
  subst program
  exact ⟨hread, rfl, replay_admitted hread⟩

/-- Successful publication checks the whole independent source inventory.
For each admitted spelling the database query has its specified truth
conditions, including all permutations of repeated players. -/
theorem fromReadings_meaning {objs : List Verbalization.Obj} {stored : List BReading} {b : Result}
    {c : CSchema × List String} (h : fromReadings objs c stored = .ok (some b))
    (S : Verbalization.Segmenter)
    (hw : ∀ e ∈ ReadingMeaning.stored b.model, Verbalization.wfB S e.phrase) :
    ReadingMeaning.Agreement S objs b.model := by
  apply ReadingMeaning.agreement
  rw [ReadingMeaning.checked, Bool.and_eq_true]
  refine ⟨?_,List.all_eq_true.mpr hw⟩
  unfold fromReadings at h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i clean
  split at h
  · cases h
    simp at clean
    exact clean.2
  · cases h

end Core.Bootstrap
