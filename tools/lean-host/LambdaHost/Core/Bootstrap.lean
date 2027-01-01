import LambdaHost.Core.Defined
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
  let jr := Join.jruleOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn ds (altsOf objs))
  let current := ftKeyIn ds ⟨Join.instanceNoun, [(["is", "currently", "in"], [], ["Status"])], []⟩
  -- the fact types modes derive, a set asked for each implication (Implication.fills scans modes for each)
  let filled := Std.HashSet.ofList (modes.map (·.1))
  let rules := byKey Join.JRule.head cs.rules
  let tests := byKey Join.JRule.head cs.tests
  let mut out := #[]
  let mut seen : Counts := {}
  for o in objs do
    let some (eq, r) := jr (boundOf o) | continue
    if current == some r.head || !representable r then continue
    let (id, counted) := seen.next r.head ".comparison."
    let a : Implication := ⟨id, eq, r⟩
    if filled.contains a.rule.head then
      if !(rules.getD r.head []).contains r then continue
    else
      if !a.tests.all (fun t => (tests.getD t.head []).contains t) || (eq && (converseTests r).isEmpty) then continue
    seen := counted
    out := out.push a
  return out.toList

/-- The value comparison constraints the source compiler checks, each with its test. A comparison with a constant spans
no second role, and is a path alone (ValueComparison.of). -/
private def comparedIn (objs : List Verbalization.Obj) (s : Schema) : List (ValueComparison × Join.JRule) := Id.run do
  let res := resolveIn (namedOf objs) (altsOf objs)
  let tests := (objs.flatMap (comparisonsIn (Join.subPairs objs) res (valueNouns objs).contains [])).eraseDups
  let mut out := #[]
  let mut seen : Counts := {}
  for t in tests do
    let (id, counted) := seen.next (testOwner t) ".value-comparison."
    let some v := ValueComparison.of s.fts id t | continue
    seen := counted
    out := out.push (v, t)
  return out.toList

/-- RMAP considers the first declared uniqueness when choosing a physical key.
Preserve that choice explicitly, independently of the id assigned to the constraint. -/
private def constraintsOf (s : Schema) (cs : CSchema) : Except String (List Fact) := do
  let mut rows := #[]
  let mut i := 0
  let ucsOf := byKey UC.ft s.ucs
  let ftOf := byName (fun (f : FT) => some f.name) s.fts
  for (k, ks) in eraseDupsH cs.ucs do
    let some u := (ucsOf.getD k []).find? (fun u => positions s u == ks)
      | throw s!"unknown uniqueness span on {k}"
    i := i + 1
    rows := rows.push (cOrder, [u.name, toString i])
    rows := rows ++ (numbering u.name u.roles).toArray
  for (k, j) in eraseDupsH (cs.mcs.map Prod.snd) do
    let some (r, _) := (ftOf[k]?).bind (·.roles[j]?)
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

/-- The facts said of some fact types that the design is made from. Resolve them like other populations, so an alternate
reading cannot swap two roles, as the target and the choice of an absorption. -/
def saidOf (ks : List String) (objs : List Verbalization.Obj) : List Fact :=
  let asked := (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs)).asked objs
  let reader := asked.instanceOf
  (objs.filterMap fun o => do
    let .fact _ _ := o | none
    let some (f, _) := reader o | none
    guard (ks.contains f.1)
    return f).eraseDups

/-- The absorption choices: authored binary facts. -/
def absorptionFacts : List Verbalization.Obj → List Fact := saidOf [absorption]

/-- Each declared type contributes one kind. A subtype of a value type
inherits its kind, including over a non-preferred identification path. -/
def kindFacts (objs : List Verbalization.Obj) : List Fact :=
  let sups := subtypePairs objs
  let values : Std.HashSet Verbalization.Words := .ofList (objs.filterMap fun
    | .valueType n => some n
    | _ => none)
  let ns := objs.flatMap fun
    | .entityType n _ | .valueType n | .subtype n _ | .objectifies n _ => [n]
    | .exclusiveSubtypes subs _ => subs
    | _ => []
  (eraseDupsH ns).map fun n =>
    let value := (upsOf sups sups.length n).any values.contains
    (objectKind, [" ".intercalate n, if value then "value" else "entity"])

/-- What RMAP unpacks into an entity type's key: the value type a reference mode of one part names, where the
readings declare that value type. The identifying fact type is erased before the mapping and its value unpacked into
the key (Halpin's Rmap steps 0 and 4), so it is no fact type of the map and the value type plays no role of one: this
row is where the design uses it. A rule reads the same fact as an identity (InFull.identifiedBy). -/
def identityFacts (objs : List Verbalization.Obj) : List Fact :=
  let values : Std.HashSet Verbalization.Words := .ofList (objs.filterMap fun
    | .valueType n => some n
    | _ => none)
  (objs.filterMap fun
    | .entityType n m =>
      let v := (((m.splitOn " ").filter (!·.isEmpty)).map undot).filter (!·.isEmpty)
      if (refParts m).isEmpty && values.contains v then
        some (identifiedBy, [" ".intercalate n, " ".intercalate v])
      else none
    | _ => none).eraseDups

private def typeFacts (objs : List Verbalization.Obj) : List Fact :=
  pathsOf objs ++ kindFacts objs ++ identityFacts objs ++ saidOf [machineOf, machineStart] objs ++
    ((Verbalization.independentOf objs).map fun n => (independent, [" ".intercalate n])) ++
    (Unknown.openSaid objs).map fun n => (Unknown.assumption, [" ".intercalate n, "open"])

/-- The fact types that are declared to be entered, in full or in part, each with the players of its roles. -/
def assertedOf (objs : List Verbalization.Obj) : List (String × List Verbalization.Words) :=
  let ds := namedOf objs
  objs.filterMap fun
    | .factType r false | .readings r _ false =>
      (ftKeyIn ds r).map fun k => (k, Join.nounsOf r)
    | _ => none

/-- The mandatory checks over typed instances complement those over
values found through roles. Both the reader and replay use assertion
order to enumerate the roles, including roles on semi-derived types. -/
def participationOf (objs : List Verbalization.Obj) (cs : CSchema) : Participation :=
  let ds := namedOf objs
  let asserted := assertedOf objs
  let primaries := ds.list.mapIdx fun i (r, _) => (r, nameAt ds r i)
  let ts := typeFacts objs
  participation (ts ++ excused ts) primaries asserted (cs.mcs.map Prod.snd)

/-- The subtypes whose members the definitions say, all of them, each with the fact type that says who they are
(InFull.memberObjs): nobody is entered as a member of one. A subtype of which a rule says only some members has a rule
for those entered. -/
def definedOf (objs : List Verbalization.Obj) : List (Words × String) :=
  let ds := namedOf objs
  let subs := Std.HashSet.ofList ((subtypePairs objs).map Prod.fst)
  let entered : Std.HashSet BReading := .ofList (objs.filterMap fun
    | .drule _ c as => if as.any (·.2.r == instReading) then some c.r else none
    | _ => none)
  (objs.filterMap fun
    | .factType r true => match r.mids with
      | [(["is"], [], n)] =>
        if r.tail.isEmpty && subs.contains n && !entered.contains r then (ftKeyIn ds r).map (n, ·) else none
      | _ => none
    | _ => none).eraseDups

/-- What is asked of a defined subtype and of its subtypes that no definition says: whoever plays a role that is said to be
of one of them, or is filed as an instance of one, is a member. Each under the fact type that says who the members are. -/
private def membersPlay (objs : List Verbalization.Obj) (short : List String) : List (String × List Join.JRule) :=
  let defined := definedOf objs
  if defined.isEmpty then [] else
  let sp := Join.subPairs objs
  let under := fun (n p : Words) => p == n || Join.isSubOf sp sp.length p n && !defined.any (·.1 == p)
  let roles := eraseDupsH ((assertedOf objs).flatMap fun (k, ns) => ns.zipIdx.map fun (n, i) => (n, k, ns.length, i))
  let types := eraseDupsH ((subtypePairs objs).map Prod.fst)
  (defined.filter fun d => !short.contains d.2).map fun (n, key) =>
    (key, ((roles.filter fun (p, k, _) => k != key && k != instances && under n p).map fun (_, role) =>
        playerTest (" ".intercalate n ++ " participates") role [(key, 2, 0)]) ++
      (types.filter (under n)).map fun p => participationTest instances (" ".intercalate p) [(key, 2, 0)])

/-- What each role of a defined subtype asks of its members where it is mandatory, each of them, whether it plays another
role of the subtype or none. -/
private def membersOwe (objs : List Verbalization.Obj) (short : List String) : List ((String × Nat) × Join.JRule) :=
  let defined := (definedOf objs).filter fun d => !short.contains d.2
  if defined.isEmpty then [] else
  (assertedOf objs).flatMap fun (k, ns) => if short.contains k then [] else ns.zipIdx.filterMap fun (n, j) =>
    (defined.lookup n).map fun key =>
      ((k, j), playerTest (" ".intercalate n ++ " participates") (key, 2, 0) [(k, ns.length, j)])

/-- What these mandatory roles ask of the members (membersOwe). -/
private def owedAt (owe : List ((String × Nat) × Join.JRule)) (must : List (String × Nat)) : List Join.JRule :=
  (must.filter fun m => owe.any (·.1 == m)).eraseDups.filterMap fun m => owe.lookup m

/-- An explicitly declared disjunction also quantifies over the reference
population: the test each of the sentences os gives over it. Independence leaves
this constraint in force. A disjunction over a fact type short of facts, which
the rules derive, tests nothing. And the first definition of a subtype that is defined in full says who plays its
roles (membersPlay). -/
private def filedTests (objs : List Verbalization.Obj) (short : List String) (os : List Verbalization.Obj) :
    List (List Join.JRule) :=
  let ds := namedOf objs
  if (ftKeyIn ds instReading).isNone then os.map fun _ => [] else
  let resolve := resolveIn ds (altsOf objs)
  let roots := Verbalization.primitiveNouns objs
  let typed := fun (n : Words) (rs : Option RoleSet) (subs : List String) => do
    let roles ← rs
    guard (roots.contains n && !(roles.isEmpty && subs.isEmpty) && !roles.any fun r => short.contains r.1)
    guard (subs.isEmpty || !short.contains instances)
    return participationTest instances (" ".intercalate n) roles subs
  let clauses := clausesIn (Join.subPairs objs) (valueNouns objs).contains resolve
  let play := membersPlay objs short
  let first := fun (o : Verbalization.Obj) (r : BReading) => (objs.find? fun
    | .drule _ c _ => c.r == r
    | _ => false) == some o
  os.map fun o => match o with
    | .drule _ c _ => match (ftKeyIn ds c.r).bind fun k => play.lookup k with
      | some tests => if first o c.r then tests else []
      | none => []
    | o => Option.toList <| match o with
    | .disj e x as => typed x (jointRoles resolve e x as) []
    | .choiceOf h [] x as => if inclH h then typed x (disjRoles resolve false x as) [] else none
    | .choice h x ks => do
      guard (inclH h)
      let said ← clauses x ks
      let filed := fun (k : Clause) => match k.after with | [some n] => k.ft == instances && !n.isEmpty | _ => false
      typed x (some ((said.filter (!filed ·)).map fun k => (k.ft, k.after.length + 1, 0)))
        ((said.filter filed).flatMap fun k => k.after.filterMap id)
    | _ => none

/-- The schema with the tests of its disjunctions over the reference population, and those of its defined subtypes. -/
private def withChoices (objs : List Verbalization.Obj) (c : CSchema × List String) : CSchema :=
  { c.1 with tests := c.1.tests ++ (filedTests objs c.2 objs).flatten ++ owedAt (membersOwe objs c.2) (c.1.mcs.map Prod.snd) }

/-- The schema with its tests over typed instances: those of its disjunctions and
those of its mandatory roles. -/
def withParticipation (objs : List Verbalization.Obj) (c : CSchema × List String) : CSchema :=
  { c.1 with tests := (withChoices objs c).tests ++ (participationOf objs c.1).tests }

/-- What each sentence gives, with its tests over typed instances: a violation of one is answered with the sentence, as
one of the others is. over is participationOf of the readings and the schema, which its callers ask more than once. -/
def withFiled (objs : List Verbalization.Obj) (c : CSchema × List String) (over : Participation)
    (held : List (Verbalization.Obj × CSchema)) : List CSchema :=
  let required := over.explicit
  let owe := membersOwe objs c.2
  (held.zip (filedTests objs c.2 (held.map Prod.fst))).map fun ((_, g), t) =>
    let roles := required.filter fun p => p.2.any fun r => g.mcs.any fun m => m.2 == (r.1, r.2.2)
    { g with tests := g.tests ++ t ++ owedAt owe (g.mcs.map Prod.snd) ++
        roles.map fun (noun, rs) => participationTest instances noun rs }

/-- The obligations with their tests over typed instances, as the constraints that refuse have theirs. An instance that
plays no role is only there where its type is independent or excused, and any other is found at the roles it plays. -/
def withDuties (objs : List Verbalization.Obj) (short : List String) (D : CSchema) : CSchema :=
  let free := (Verbalization.independentOf objs).map (" ".intercalate ·) ++
    (excused (typeFacts objs)).flatMap Prod.snd
  { D with tests := D.tests ++ (filedTests objs short (objs.flatMap obliged)).flatten ++
      owedAt (membersOwe objs short) (D.mcs.map Prod.snd) ++
      ((participationOf objs D).explicit.filter (free.contains ·.1)).map fun (noun, roles) =>
        participationTest instances noun roles }

/-- What a type that is not independent has to do, in the words of the readings: each instance plays a role of it, or is
one of a subtype. No sentence says it, and one that breaks it is answered with this one. -/
def withImplied (objs : List Verbalization.Obj) (over : Participation) : List (CSchema × Verbalization.Obj) :=
  let ds := namedOf objs
  let named := (ds.list.zipIdx.map fun ((r, _), i) => (nameAt ds r i, r)).foldr (fun (k, r) m => m.insert k r)
    ({} : Std.HashMap String BReading)
  over.implied.map fun (noun, roles, subs) =>
    let clause := fun (r : BReading) (j : Nat) =>
      ({ r, ts := (List.range (Join.nounsOf r).length).map fun i => { q := if i == j then .that else .some } } :
        Verbalization.Atom)
    let n := noun.splitOn " "
    let atoms := (roles.filterMap fun (k, _, j) => named[k]?.map (clause · j)) ++
      subs.map fun s => clause ⟨n, [(["is"], [], s.splitOn " ")], []⟩ 0
    ({ ucs := [], mcs := [], rules := [], tests := [participationTest instances noun roles subs] },
      .disj (roles.all (·.2.2 == 0)) n atoms)

/-- The facts that say the model, and what those of the program are written with. -/
structure Outline where
  facts : List Fact
  words : List (List BReading)
  schema : Schema
  modes : Modes
  sentences : List Implication
  compared : List (ValueComparison × Join.JRule)

/-- Each named primary is declared once, even when a semi-derived fact type has
both asserted and derived declarations. Alternate readings share its predicate. -/
def outline (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading) :
    Except String (Option Outline) := do
  let cs := c.1
  let named := namedOf objs
  if !named.list.any (·.2 == atPos) && !named.list.any (·.2 == hasRole) then return none
  let alts := byKey Prod.fst (altsOf objs)
  let keysOf := byKey Prod.fst cs.ucs
  let absorbed := Task.spawn fun _ => absorptionFacts objs
  let played := Task.spawn fun _ => participationOf objs cs
  let types := Task.spawn fun _ => typeFacts objs
  let modes := modesOf named (declsIn named objs) stored
  let implied := Task.spawn fun _ => sentencesOf objs cs modes
  let mut seen : Std.HashSet BReading := {}
  let mut decls : Array SeedDecl := #[]
  let mut words : Array (List BReading) := #[]
  for ((r, _), i) in named.list.zipIdx do
    if seen.contains r then continue
    seen := seen.insert r
    let k := nameAt named r i
    let rs := (alts.getD r []).map Prod.snd |>.eraseDups
    let some ps := rs.mapM (fun a => (Join.permOf r a).map Prod.fst)
      | throw s!"ambiguous alternate of {k}"
    let ks := ((keysOf.getD k []).map Prod.snd).eraseDups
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
  let sentences := implied.get
  let start := (ofType keys cOrder).length
  let mut comparisons := #[]
  for (a, i) in sentences.zipIdx do
    comparisons := comparisons.push (cOrder, [a.name, toString (start+i+1)])
    comparisons := comparisons ++ (← a.describe s.fts).toArray ++ (a.provenance modes).toArray
  let compared := comparedIn objs s
  let after := start + sentences.length
  for ((v, _), i) in compared.zipIdx do
    comparisons := comparisons.push (cOrder, [v.name, toString (after+i+1)]) ++ v.describe.toArray
  let facts := describe s ++ texts ++ keys ++ types.get ++ absorbed.get ++ played.get.facts s ++
    modes.map (fun (k, m) => (mode, [k, m])) ++ comparisons.toList
  return some { facts, words := words.toList, schema := s, modes, sentences, compared }

/-- The facts that say the program and the constraints that warn, beside those of the model. -/
def programSaid (objs : List Verbalization.Obj) (c : CSchema × List String) (duties : CSchema) (o : Outline) :
    Except String (List Fact) := do
  let program ← programFacts o.schema (withChoices objs c) o.modes o.sentences o.compared
  let ordered := program.filter fun f => [occurs, pathOrder, rangeOrder].contains f.1
  return assertionOrder objs ++ program ++ (← dutyFacts o.schema duties (ordered.length + 1))

/-- The facts that say what the readings give, and the readings of each fact type. -/
def author (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading)
    (duties : CSchema) : Except String (Option (List Fact × List (List BReading))) :=
  match outline objs c stored with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some o) =>
    match programSaid objs c duties o with
    | .error e => .error e
    | .ok more => .ok (some (o.facts ++ more, o.words))

/-! ### The ordinals a declaration keeps

What a compile says is entered beside what the compile before said (Serve.Install), so a declaration that was there
keeps its ordinal, and one that is new takes one between those of its neighbors. A declaration in the middle then
changes no fact of the others. What is read back from the facts is the program of the readings whatever the ordinals
are (fromReadings). -/

/-- The sequence an ordinal is of. The occurrences in the program have one, whichever kind they are. -/
private def sequenceOf (k : String) : Option String :=
  if [occurs, pathOrder, rangeOrder].contains k then some occurs
  else if [ftOrder, cOrder, assertedAt].contains k then some k else none

/-- The places in a sequence of numbers that make a longest part of it that increases. -/
def increasing (xs : Array Nat) : Std.HashSet Nat := Id.run do
  -- the place of the least number each length of such a part can end in, and the place before each
  let mut ends : Array Nat := #[]
  let mut before : Array (Option Nat) := #[]
  for (x, i) in xs.zipIdx do
    let mut (lo, hi) := (0, ends.size)
    for _ in [0:ends.size] do
      if lo ≥ hi then break
      let mid := (lo + hi) / 2
      if xs.getD (ends.getD mid 0) 0 < x then lo := mid + 1 else hi := mid
    before := before.push (if lo == 0 then none else ends[lo - 1]?)
    ends := if lo < ends.size then ends.set! lo i else ends.push i
  let mut out := {}
  let mut at_ := ends.back?
  for _ in [0:ends.size] do
    let some i := at_ | break
    out := out.insert i
    at_ := (before[i]?).join
  return out

/-- What lies between two ordinals that are given afresh. -/
def ordinalGap := 1024

/-- Ordinals for things in their order, some of which had one. As many as can keep theirs do. Those between two of these
share the space there, and where that is too little they take the next one's with it. -/
def ordinals (had : Array (Option Nat)) : Array Nat := Id.run do
  let old := had.zipIdx.filterMap fun (n, i) => n.map (·, i)
  let part := increasing (old.map (·.1))
  let keeps : Std.HashSet Nat := .ofList (old.zipIdx.toList.filterMap fun ((_, i), j) => if part.contains j then some i else none)
  let mut out := #[]
  let mut last := 0
  -- the things since the last that kept its ordinal
  let mut run := 0
  for (n, i) in had.zipIdx do
    run := run + 1
    let some n := n | continue
    if keeps.contains i && last < n && (run == 1 || 4 * run ≤ n - last) then
      for j in [1:run] do out := out.push (last + (n - last) * j / run)
      out := out.push n
      last := n
      run := 0
  for j in [1:run + 1] do out := out.push (last + j * ordinalGap)
  return out

/-- The facts a compile says with the ordinals the compile before gave (ordinals), where they are for a store. -/
def placed (before : Option (List Fact)) (facts : List Fact) : List Fact := Id.run do
  let some before := before | return facts
  let ident := fun (k id : String) => k ++ "\t" ++ id
  let mut had : Std.HashMap String (List Nat) := {}
  for (k, vs) in before do
    if (sequenceOf k).isNone then continue
    let [id, n] := vs | continue
    let some n := n.toNat? | continue
    had := had.insert (ident k id) ((n :: had.getD (ident k id) []).mergeSort)
  let mut sequences : Std.HashMap String (Array (Nat × String)) := {}
  for (k, vs) in facts do
    let some s := sequenceOf k | continue
    let [id, n] := vs | continue
    let some n := n.toNat? | continue
    sequences := sequences.insert s ((sequences.getD s #[]).push (n, ident k id))
  let mut given : Std.HashMap (String × Nat) Nat := {}
  for (s, xs) in sequences.toList do
    let xs := xs.qsort fun a b => a.1 < b.1
    let mut olds := #[]
    for (_, id) in xs do
      -- a constraint that occurs twice keeps its ordinals in their order
      let ns := had.getD id []
      olds := olds.push ns.head?
      had := had.insert id ns.tail
    for ((n, _), m) in xs.zip (ordinals olds) do given := given.insert (s, n) m
  return facts.map fun f => match sequenceOf f.1, f.2 with
    | some s, [id, n] => (f.1, [id, ((n.toNat?.bind fun n => given[(s, n)]?).map toString).getD n])
    | _, _ => f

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
and diagnostic, never a replacement for a missing rule or test. The same is
asked of the constraints that warn, the deontic schema (withDuties). Over a store, the
declarations keep the ordinals the compile before said (placed). -/
def fromReadings (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading := [])
    (before : Option (List Fact) := none) (duties : CSchema := withDuties objs c.2 (deonticOfFast objs)) :
    Except String (Option Result) :=
  match author objs c stored duties with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some (facts, words)) =>
    match replay (declarations (placed before facts)) with
    | .error e => .error e
    | .ok (m, program) =>
      if !renders m words || !ReadingMeaning.aligned objs m then
        .error "stored readings disagree with the declared predicates, players or role placements"
      else if program = withParticipation objs c then
        if m.duties = duties then .ok (some ⟨placed before facts, m, program⟩)
        else .error (mismatch duties m.duties ++ " obligations")
      else .error (mismatch (withParticipation objs c) program)

/-- fromReadings, the program that the readings give made beside the one that the facts are read back as. -/
def fromReadingsFast (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading)
    (before : Option (List Fact)) (duties : CSchema) : Except String (Option Result) :=
  let given := Task.spawn fun _ => withParticipation objs c
  match author objs c stored duties with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some (facts, words)) =>
    let facts := placed before facts
    match replay (declarations facts) with
    | .error e => .error e
    | .ok (m, program) =>
      let aligned := Task.spawn fun _ => ReadingMeaning.aligned objs m
      if !renders m words || !aligned.get then
        .error "stored readings disagree with the declared predicates, players or role placements"
      else if program = given.get then
        if m.duties = duties then .ok (some ⟨facts, m, program⟩)
        else .error (mismatch duties m.duties ++ " obligations")
      else .error (mismatch given.get program)

@[csimp] theorem fromReadings_eq_fromReadingsFast : @fromReadings = @fromReadingsFast := by
  funext objs c stored before duties
  rfl

/-- What the written facts are read as, held against the readings: source is the program that these give. -/
def readAs (read : Except String (Model × CSchema)) (objs : List Verbalization.Obj) (duties : CSchema)
    (source : Task CSchema) (facts : List Fact) (words : List (List BReading)) : Except String (Option Result) :=
  match read with
  | .error e => .error e
  | .ok (m, program) =>
    let aligned := Task.spawn fun _ => ReadingMeaning.aligned objs m
    if !renders m words || !aligned.get then
      .error "stored readings disagree with the declared predicates, players or role placements"
    else if program = source.get then
      if m.duties = duties then .ok (some ⟨facts, m, program⟩)
      else .error (mismatch duties m.duties ++ " obligations")
    else .error (mismatch source.get program)

/-- fromReadings, of facts that are written. -/
def readBack (objs : List Verbalization.Obj) (duties : CSchema) (source : Task CSchema) (facts : List Fact)
    (words : List (List BReading)) : Except String (Option Result) :=
  readAs (replay (declarations facts)) objs duties source facts words

/-- What the readings give, handed on while it is read back from its facts: the model as its own facts say it, and the
program and the constraints that warn as the readings give them. -/
structure Handed where
  result : Result
  back : Task (Except String (Option Result))

/-- What was read back already. -/
def Handed.of (b : Result) : Handed := ⟨b, .pure (.ok (some b))⟩

/-- What is read back, where it is what was handed on: nothing is written of what was not. -/
def Handed.settled (h : Handed) : Except String Result :=
  match h.back.get with
  | .error e => .error e
  | .ok none => .error "the declarations say no schema"
  | .ok (some b) =>
    if b.model = h.result.model ∧ b.program = h.result.program ∧ b.facts = h.result.facts then .ok h.result
    else .error "what the declarations say is not what was handed on"

/-- fromReadings, its result handed on before the facts are read back. Where the model's own facts say none, the
readings are taken as fromReadings takes them, for what it says of that. -/
def handed (objs : List Verbalization.Obj) (c : CSchema × List String) (stored : List BReading)
    (before : Option (List Fact)) (duties : CSchema) : Except String (Option Handed) :=
  let whole := fun (_ : Unit) => (fromReadings objs c stored before duties).map fun b =>
    b.map Handed.of
  let given := Task.spawn fun _ => withParticipation objs c
  match outline objs c stored with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some o) =>
    let said := Task.spawn fun _ => (programSaid objs c duties o).map fun more => placed before (o.facts ++ more)
    match readModel metaSchema (sortBeside leRow 3 (declarations o.facts)), said.get with
    | .ok m, .ok facts =>
      .ok (some ⟨⟨facts, { m with duties }, given.get⟩, Task.spawn fun _ =>
        readAs (replayLike m given (declarations facts)) objs duties given facts o.words⟩)
    | _, _ => whole ()

/-- **What is handed on and settled is what fromReadings answers.** -/
theorem handed_settled {objs : List Verbalization.Obj} {c : CSchema × List String} {stored : List BReading}
    {before : Option (List Fact)} {duties : CSchema} {h : Handed} {b : Result}
    (hh : handed objs c stored before duties = .ok (some h)) (hs : h.settled = .ok b) :
    fromReadings objs c stored before duties = .ok (some b) := by
  have settle : ∀ {r : Except String (Option Result)}, h.back.get = r → r = .ok (some b) := by
    intro r hr
    unfold Handed.settled at hs
    rw [hr] at hs
    split at hs
    · cases hs
    · cases hs
    · rename_i b'
      split at hs
      · rename_i same
        cases hs
        obtain ⟨h1, h2, h3⟩ := same
        cases b'
        cases hr' : h.result
        simp_all
      · cases hs
  unfold handed at hh
  split at hh
  · cases hh
  · cases hh
  rename_i o ho
  dsimp only at hh
  split at hh
  · rename_i m facts _ hf
    injection hh with hh
    injection hh with hh
    have back := settle (r := readBack objs duties (Task.spawn fun _ => withParticipation objs c) facts o.words) (by
      rw [← hh, readBack, ← replayLike_eq m (Task.spawn fun _ => withParticipation objs c)]; rfl)
    rw [fromReadings_eq_fromReadingsFast]
    unfold fromReadingsFast author
    rw [ho]
    dsimp only
    cases hp : programSaid objs c duties o with
    | error e => rw [show (Task.spawn _).get = _ from rfl, hp] at hf; cases hf
    | ok more =>
      rw [show (Task.spawn _).get = _ from rfl, hp] at hf
      cases hf
      exact back
  · cases hw : fromReadings objs c stored before duties with
    | error e => rw [hw] at hh; cases hh
    | ok r =>
      rw [hw] at hh
      cases r with
      | none => cases hh
      | some b' =>
        injection hh with hh
        injection hh with hh
        have := settle (r := .ok (some b')) (by rw [← hh]; rfl)
        exact this

/-- Every successfully published metamodel package, in every enumeration of
its declaration rows, gives exactly the schema of the readings. This includes
multiplicity and ordering of violations and join bindings, and the
constraints that warn. The theorem also identifies the compiler's installed value and the internal proof description. -/
theorem fromReadings_replay {objs : List Verbalization.Obj} {stored : List BReading} {before : Option (List Fact)}
    {b : Result} (h : fromReadings objs (compileFast objs) stored before = .ok (some b)) {p : List Fact}
    (hp : p.Perm (declarations b.facts)) :
    replay p = .ok (b.model, withParticipation objs (schemaOf objs, shortHeads objs)) ∧
    b.program = withParticipation objs (schemaOf objs, shortHeads objs) ∧
    readC? (describeC b.program) = some (withParticipation objs (schemaOf objs, shortHeads objs)) ∧
    b.model.duties = withDuties objs (shortHeads objs) (deonticOf objs) := by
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
  split at h <;> try contradiction
  rename_i duties
  cases h
  rw [compileFast_eq] at heq
  subst program
  exact ⟨hread, rfl, replay_admitted hread, duties.trans (by rw [compileFast_eq, deonticOfFast_eq])⟩

/-- Successful publication checks the whole independent source inventory.
For each admitted spelling the database query has its specified truth
conditions, including all permutations of repeated players. -/
theorem fromReadings_meaning {objs : List Verbalization.Obj} {stored : List BReading} {before : Option (List Fact)}
    {b : Result} {c : CSchema × List String} (h : fromReadings objs c stored before = .ok (some b))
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
  · split at h
    · cases h
      simp at clean
      exact clean.2
    · cases h
  · cases h

end Core.Bootstrap
