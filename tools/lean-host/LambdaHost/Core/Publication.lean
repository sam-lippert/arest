import LambdaHost.Core.ChangeApp
import LambdaHost.Core.CallEffects
import LambdaHost.Core.DomainMeaning
import LambdaHost.Core.ProgramReadings
import LambdaHost.Core.Crud
import LambdaHost.Core.NavIndexes
import LambdaHost.Core.Frames
import LambdaHost.Core.PaneProgram
import LambdaHost.Core.WatchPlan

/-! The package boundary is information that a schema alone cannot recover.
The publisher states which inputs belong to submit. These statements are
part of the trusted program, never supplied by a submit request or read
from a table of user-editable assertions. Runtime grants stay in the store. -/
namespace Core.Publication
open Serve

def factInput := "FunctionAcceptsInputForFactType"
def entityInput := "FunctionAcceptsInputForEntityType"
def anonymous := "FunctionPermitsAnonymousAccessByDefault"
def commits := "FunctionCanCommitLocally"
def storedThrough := "ObjectTypeIsStoredThroughFunction"
def objectifies := "ObjectTypeObjectifiesFactType"

def ruleText := "DerivationRuleHasText"

def fixed := (DomainKeys.publicationKeys.map Prod.fst ++ [storedThrough, Bootstrap.instances] ++
  SurfacePlan.fields).eraseDups

def extra := (SurfacePlan.relations ++ fixed).filter fun k => !Bootstrap.exported.contains k

def inputs (facts entities reserved : List String) (users standalone : Bool) : List Fact :=
  ((facts.filter fun k => !reserved.contains k).eraseDups.map fun k => (factInput, ["submit", k])) ++
  (entities.eraseDups.map fun n => (entityInput, ["submit", n])) ++
  (if users then [] else [(anonymous, ["submit"])]) ++
  (if standalone then [(commits, ["submit"])] else [])

theorem input_iff (facts entities reserved : List String) (users standalone : Bool) (k : String) :
    (factInput, ["submit",k]) ∈ inputs facts entities reserved users standalone ↔
      k ∈ facts ∧ k ∉ reserved := by
  cases users <;> cases standalone <;>
    simp [inputs, factInput, entityInput, anonymous, commits]

def project (A : App) (facts entities reserved : List String) (users standalone : Bool) :=
  let names := Crud.withheld A
  inputs (facts.filter (Crud.eligibleIn names A)) entities reserved users standalone

theorem noDerived (A : App) (facts entities reserved : List String) (users standalone : Bool)
    {k : String} (derived : k ∈ ruleHeads A.S.lv) (whole : k ∉ A.enters.map (·.ft)) :
    (factInput, ["submit", k]) ∉ project A facts entities reserved users standalone := by
  simp [project, input_iff, Crud.eligibleIn, Crud.withheld, derived]
  exact fun _ d hd h => absurd (h ▸ List.mem_map_of_mem hd) whole

theorem local_iff (facts entities reserved : List String) (users standalone : Bool) :
    (commits, ["submit"]) ∈ inputs facts entities reserved users standalone ↔ standalone := by
  cases users <;> cases standalone <;>
    simp [inputs, factInput, entityInput, anonymous, commits]

theorem default_iff (facts entities reserved : List String) (users standalone : Bool) :
    (anonymous, ["submit"]) ∈ inputs facts entities reserved users standalone ↔ users = false := by
  cases users <;> cases standalone <;>
    simp [inputs, factInput, entityInput, anonymous, commits]

def targets (p : List Fact) (k : String) := (ofType p k).filterMap fun
  | ["submit", n] => some n
  | _ => none

/-- The identifier is the one in the comparison's provenance. A rule that
needs a role path instead uses the name of that path (Bootstrap.programFacts).
The order of the input populations is immaterial.
A sealed conclusion or antecedent excludes the whole explanation. -/
def explainable (m : Bootstrap.Model) (A : App) : List (String × Join.JRule) := Id.run do
  let derived := Std.HashSet.ofList (m.modes.map Prod.fst)
  let mut remaining := Bootstrap.Waiting.of (·.rule.head) (m.implications.filter fun a => derived.contains a.rule.head)
  let mut out := #[]
  let mut seen : Bootstrap.Counts := {}
  let closed := Std.HashSet.ofList ((A.fts.filter (·.2.any A.sealed.contains)).map Prod.fst)
  let hidden := closed.contains
  for r in A.S.rules do
    let mut source := ""
    if let some (x, rest) := remaining.take r.head (·.rule == r) then
      remaining := rest
      source := x.name
    else (source, seen) := seen.next r.head ".path."
    if hidden r.head || r.legs.any (fun l => hidden l.ft) then continue
    out := out.push (source ++ ".rule", r)
  return out.toList

/-- Bind an author's sentence to its compiled rule once at publication.
The wording supplies no executable code or authority. -/
def wording (index : List (String × Join.JRule)) (source : List (Join.JRule × String)) :
    List Fact := Id.run do
  let mut remaining := Bootstrap.Waiting.of (·.2.head) index
  let mut out := #[]
  for (r,text) in source do
    let some (entry, rest) := remaining.take r.head (·.2 == r) | continue
    remaining := rest
    out := out.push (ruleText, [entry.1, text])
  return out.toList

/-- A rule's sentence as a window prints it. One of more than 25 words has each condition on a line of its own, broken
before an "and" that no quoted value holds. The words and their order are the author's. A sentence that uses a fact type
with an "and" in its name stays on one line, since that "and" joins no conditions. -/
def laid (r : Join.JRule) (sentence : String) : String :=
  let words := sentence.splitOn " "
  if words.length ≤ 25 || (r.head :: r.legs.map (·.ft)).any (·.contains "And") then sentence else
    (words.foldl (fun (quoted, out) w =>
      let quotes := (w.toList.filter (· == '\'')).length
      let gap := if out.isEmpty then "" else if w == "and" && !quoted then "\n  " else " "
      (quoted != (quotes % 2 == 1), out ++ gap ++ w)) (false, "")).2

def notes (index : List (String × Join.JRule)) (p : List Fact) : Except String (List (String × String)) := do
  let mut seen := []
  let mut out := #[]
  for row in ofType p ruleText do
    let [id,text] := row | throw "invalid derivation wording"
    let some rule := index.lookup id | throw s!"unknown or protected derivation {id}"
    if seen.contains id then throw s!"ambiguous wording for derivation {id}"
    seen := id :: seen
    out := out.push (rule.head, laid rule text)
  return out.toList

def validation (m : Bootstrap.Model) (p : List Fact) : Except String Unit := do
  let es := ReadingMeaning.stored m
  for entry in DomainKeys.publicationKeys do
    unless DomainMeaning.matchesKey es entry do throw s!"missing publication reading {entry.1}"
  unless p.contains (commits, ["submit"]) do throw "no publication for local submission"
  for (k,row) in p do
    unless (m.fts.lookup k).any (·.length == row.length) do throw s!"invalid publication role in {k}"
    if [factInput, entityInput, anonymous, commits].contains k && row.head? != some "submit" then
      throw s!"unexpected function in {k}"
  for n in targets p factInput do
    unless (m.fts.lookup n).isSome do throw s!"unknown input predicate {n}"
  let kinds := ofType m.controls Bootstrap.objectKind
  for n in targets p entityInput do
    unless kinds.contains [n, "entity"] do throw s!"unknown input entity {n}"

/-- Preserve the immutable publication when re-exporting a trusted snapshot.
Only view design and structural cells are selected from the database. -/
def declarations (names : List String) (p : List Fact) : Form :=
  let keys := names.filter fixed.contains
  let dynamic := cellsF (Bootstrap.exported ++ names.filter fun k => !fixed.contains k)
  let rows := (p.filter fun f => keys.contains f.1).mergeSort Bootstrap.leRow
  if keys.isEmpty then dynamic else
    .comp (.prim "concat") (.pair dynamic (.const (tblObj (keys.map fun k => (k, ofType rows k)))))

def speech (m : Bootstrap.Model) :=
  m.speech.filterMap fun ft => do
        let r ← ft.readings.head?
        let u := Verbalization.render ft r
        return (ft.name, " ".intercalate u.head, u.mids.map (fun m => " ".intercalate (m.1 ++ m.2)),
          " ".intercalate u.tail, ft.players.map (" ".intercalate ·))

/-- The reading of each fact type, by which a page leads to the list of its facts. -/
def captions (rd : List (String × String × List String × String × List String)) : List (String × String) :=
  rd.reverse.map fun (k, h, ms, t, _) => (k, Calls.wordsOf (h, ms, t))

abbrev Definitions := List (String × (Unit → V))

/-- The keys of rows that each hold a statement, as the texts an index finds them by. -/
def stated (rows : List Obj) : Std.HashSet String :=
  .ofList (rows.filterMap fun
    | .q (k :: .a _ :: _) => some (DS.vt k)
    | _ => none)

/-- Whether an index can be made of rows that each hold a statement. -/
def phrased (rows : List Obj) : Bool :=
  decide (rows.length < 2 ^ 62) && rows.all fun
    | .q (_ :: .a _ :: _) => true
    | _ => false

/-- The reads of a change with no statement to ask the store by, among the statements for several values of a role and
those of a whole fact type. -/
def unasked (asks : List (String × Option Nat)) (many whole : List Obj) : List (String × Option Nat) :=
  let (manys, wholes) := (stated many, stated whole)
  asks.filter fun (k, j) => match j with
    | some j => !manys.contains (DS.vt (.q [.a k, .n j]))
    | none => !wholes.contains (DS.vt (.a k))

/-- What reads and writes the store by its statements. -/
def stores (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) (ix : Obj) (served : List String) :
    Definitions :=
  let sch := A.whole
  let asked := Bootstrap.withKept mapping.group fts
  [
        ("app:model", fun _ => Core.Parts.model Core.Parts.called (Core.strataA sch)),
        ("app:roleSets", fun _ => readRoleSetsF.toV),
        ("app:roles", fun _ => (Core.Serve.readRolesF Sql.oneAt).toV),
        ("app:rows", fun _ => (Core.Serve.roleRowsF Sql.oneAt).toV),
        ("app:read_sql", fun _ => (Core.Sql.readSqlF ix).toV),
        ("app:put_steps", fun _ => Core.Sql.putStepsF.toV),
        ("app:drop_steps", fun _ => Core.Sql.dropStepsF.toV),
        ("app:read", fun _ => (Core.Sql.readF ix).toV),
        ("app:load", fun _ => (Core.Sql.loadF ix).toV),
        ("app:query", fun _ => (Core.Ask.queryF ix).toV),
        ("app:tools", fun _ => (Core.Serve.toolsF served).toV),
        ("app:checked", fun _ =>
          (Core.Serve.toolsF (served.filter Core.Serve.checkedVerbs.contains)).toV)] ++
  (Sql.roleDefs Sql.oneAt (Sql.roleRows mapping.top mapping.own mapping.group asked) ++
    Sql.roleDefs Sql.manyAt (roleSetRows mapping asked) ++
    Sql.planDefs (mapping.statements fts ++ [Sql.sinceRow])).map
      (fun (x : String × Form) => (x.1, fun (_ : Unit) => x.2.toV))

/-- Both publishers emit the very same parameterized operations. Initialization,
external calls and raw maintenance verbs belong to the original host alone. -/
def operations (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (ix : Obj) (served : List String) (wording : List (Join.JRule × String) := []) : Definitions :=
  stores mapping fts A ix served ++ (Change.sourceOf A wording).definitions ++ Change.kindsOf A ++
    (Parts.ofModel A.whole).flatMap Parts.Part.definitions

/-- What a host asks beside the verbs, each formed where it is written (Share.rowsOf). -/
def controls (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (appUsers armed : Bool) (aliases : List (String × String)) (edits : Unit → Form)
    (known : Unit → Obj := fun _ => Resource.plans mapping fts)
    (granted : Unit → Form := fun _ => Core.Serve.Commands.access mapping fts (some A) A.names A.ik appUsers aliases) :
    Definitions :=
  [("app:access", fun _ => (granted ()).toV),
   ("app:lists", fun _ => (Core.Serve.Commands.listed mapping fts).toV),
   ("app:watchPlan", fun _ => (Core.WatchPlan.plan mapping fts A).toV),
   ("app:watchWrites", fun _ => (Core.WatchPlan.writes mapping fts).toV),
   ("app:editPlan", fun _ => (edits ()).toV),
   ("app:menu", fun _ => Core.Serve.Crud.menu.toV),
   ("app:offers", fun _ => (Core.Serve.Commands.offers mapping fts (known ())).toV),
   ("app:edit", fun _ => (if armed then Core.Calls.afterF (Core.Serve.Crud.edit A) (.prim "app:effects")
      else Core.Serve.Crud.edit A).toV),
   ("app:weigh", fun _ => (Core.Serve.weighF A).toV),
   ("app:suppose", fun _ => (Core.Serve.changeF A).toV),
   ("app:unplaced", fun _ => (Core.Serve.unplacedF A).toV),
   ("app:change", fun _ => (Core.Serve.commitF A).toV)]

def taken (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) (p : List Fact) : List String :=
  Crud.taken mapping fts A (targets p factInput)

def editPlan (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) (p : List Fact) :=
  Crud.plan mapping fts A (targets p factInput) (targets p entityInput) [] p

/-- Reopen only the transactional, policy-checked hypermedia entry points.
Host dispatch can call every verb by name, including unadvertised verbs. -/
def writer (rows : List Fact) (m : Bootstrap.Model) (s : CSchema) :
    Except String Definitions := do
  let p := (rows.filter fun f => fixed.contains f.1).mergeSort Bootstrap.leRow
  validation m p
  let (ms, unread) := inputMachines m s
  unless unread.isEmpty do throw "incomplete transition declaration"
  let sealed := (ofType p storedThrough).filterMap List.head?
  let given := (rows.filter fun f => (answeredBy.map Prod.fst).contains f.1).mergeSort Bootstrap.leRow
  let A := replayApp { m with controls := m.controls ++ p } s ms (reads := readPlaces m s given)
  let A := { A with
    sealed, says := { A.says with rd := speech m }
    signed := Actor.rolesOf ((rows.filter fun f : Fact => Actor.saidIn.contains f.1).mergeSort Bootstrap.leRow) }
  let names := Crud.withheld A
  unless (targets p factInput).all (Crud.eligibleIn names A) do throw "publication includes a protected input"
  let mapping := shownMap m s
  let whole := storedMap m s
  let A := { A with counted := Crud.counting m mapping A p }
  let fts := m.fts
  let stored := keptTypes A.enters fts
  if let some why := Bootstrap.membershipFault mapping.group fts m.links then throw why
  unless A.follows do throw "what follows from a membership is not certain"
  let ix := Sql.keyed (whole.statements stored)
  unless (unasked (Change.asked A) (roleSetRows whole (Bootstrap.withKept whole.group stored)) whole.plans).isEmpty do
    throw "what a change reaches is not certain"
  let edits := fun (_ : Unit) => editPlan mapping fts A p
  let users := !p.contains (anonymous, ["submit"])
  let rules ← notes (explainable m A) p
  let resource := Commands.resourceWith "app:say" mapping fts ms true true A.cur rules (captions A.says.rd) A.sealed
  let moments := FieldDesign.moments (A.S.lits ++ p) (A.fts.flatMap Prod.snd)
  let diagram := Commands.ranked fts s.ucs ((targets p entityInput).mergeSort.map (·.splitOn " ")) (captions A.says.rd)
  let served : List (String × Form) := [("resource", Commands.diagrammed mapping fts diagram true (Commands.rooted mapping fts
      (EntityFields.fielded mapping fts (captions A.says.rd) (A.S.lits ++ p ++ m.controls) resource))),
    ("navigate", navigateWith (SurfacePlan.resolve ((rows.filter fun f => SurfacePlan.relations.contains f.1).mergeSort Bootstrap.leRow))),
    ("panes", PaneProgram.verb), ("actions", Commands.actionsFor A moments),
    ("submit", Commands.submitWith A "app:submitAssert" moments)]
  let formed (defs : List (String × Form)) : Definitions := defs.map fun (k,v) => (k, fun _ => v.toV)
  return operations whole stored A ix (served.map (·.1)) ++ formed (served.map fun (k,v) => ("verb:" ++ k,v)) ++
    controls mapping fts A users false m.aliases edits ++
    formed ([("app:submitAssert", assertF A), ("app:say", sayF m)] ++ routeDefs)

/-- Reconstructing the service is a pure operation. It neither reads nor
initializes the store that will later supply grants and application data. -/
def reopen (rows : List Fact) : Except String Definitions := do
  let (m,s) ← Bootstrap.replay (Bootstrap.declarations rows)
  writer rows m s

theorem writer_perm {p q : List Fact} (h : p.Perm q) (m : Bootstrap.Model) (s : CSchema) :
    writer p m s = writer q m s := by
  unfold writer
  rw [Bootstrap.sorted_perm (h.filter (fun f => fixed.contains f.1)),
      Bootstrap.sorted_perm (h.filter (fun f => (answeredBy.map Prod.fst).contains f.1)),
      Bootstrap.sorted_perm (h.filter (fun f => Actor.saidIn.contains f.1)),
      Bootstrap.sorted_perm (h.filter (fun f => SurfacePlan.relations.contains f.1))]

theorem reopen_perm {p q : List Fact} (h : p.Perm q) : reopen p = reopen q := by
  unfold reopen
  have hm : Bootstrap.replay (Bootstrap.declarations p) = Bootstrap.replay (Bootstrap.declarations q) :=
    Bootstrap.replay_perm (h.filter _)
  rw [hm, show writer p = writer q from funext fun m => funext (writer_perm h m)]

/-- Once the readings identify every role, even a different enumeration
of the recovered facts produces the same executable definitions. -/
theorem english {S es p q ss}
    (hw : ProgramReadings.writeAll S es p = some ss)
    (hr : ProgramReadings.readAll S es ss = some q) {rows : List Fact} (h : rows.Perm q) :
    reopen rows = reopen p := by
  have eq := Option.some.inj (hr.symm.trans (ProgramReadings.recoverAll hw))
  subst q
  exact reopen_perm h

structure Correct : Prop where
  accepts : ∀ facts entities reserved users standalone k,
    (factInput, ["submit",k]) ∈ inputs facts entities reserved users standalone ↔ k ∈ facts ∧ k ∉ reserved
  protectedInputs : ∀ (A : App) facts entities reserved users standalone {k}, k ∈ ruleHeads A.S.lv →
    k ∉ A.enters.map (·.ft) → (factInput, ["submit", k]) ∉ project A facts entities reserved users standalone
  commitsLocally : ∀ facts entities reserved users standalone,
    (commits, ["submit"]) ∈ inputs facts entities reserved users standalone ↔ standalone = true
  publicDefault : ∀ facts entities reserved users standalone,
    (anonymous, ["submit"]) ∈ inputs facts entities reserved users standalone ↔ users = false
  order : ∀ {p q : List Fact}, p.Perm q → reopen p = reopen q
  executable : ∀ {S es p q ss}, ProgramReadings.writeAll S es p = some ss →
    ProgramReadings.readAll S es ss = some q → ∀ {rows : List Fact}, rows.Perm q → reopen rows = reopen p

theorem correct : Correct := ⟨input_iff, noDerived, local_iff, default_iff, reopen_perm, english⟩

end Core.Publication
