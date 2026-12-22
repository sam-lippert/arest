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
  inputs (facts.filter (Crud.eligible A)) entities reserved users standalone

theorem noDerived (A : App) (facts entities reserved : List String) (users standalone : Bool)
    {k : String} (derived : k ∈ ruleHeads A.S.lv) :
    (factInput, ["submit", k]) ∉ project A facts entities reserved users standalone := by
  simp [project, input_iff, Crud.eligible, derived]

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
needs a role path instead uses its occurrence in the declaration schedule
(Bootstrap.programFacts). The order of the input populations is immaterial.
A sealed conclusion or antecedent excludes the whole explanation. -/
def explainable (m : Bootstrap.Model) (A : App) : List (String × Join.JRule) := Id.run do
  let mut remaining := m.implications
  let mut out := #[]
  let first := A.S.ucs.length + A.S.mcs.length + 1
  let hidden := fun k => (A.fts.lookup k).any (·.any A.sealed.contains)
  for (r,i) in A.S.rules.zipIdx do
    let a := remaining.find? (fun a => a.fills m.modes && a.rule == r)
    if let some x := a then remaining := remaining.erase x
    if hidden r.head || r.legs.any (fun l => hidden l.ft) then continue
    let source := (a.map (·.name)).getD ("path." ++ toString (first+i))
    out := out.push (source ++ ".rule", r)
  return out.toList

/-- Bind an author's sentence to its compiled rule once at publication.
The wording supplies no executable code or authority. -/
def wording (index : List (String × Join.JRule)) (source : List (Join.JRule × String)) :
    List Fact := Id.run do
  let mut remaining := index
  let mut out := #[]
  for (r,text) in source do
    let some entry := remaining.find? (·.2 == r) | continue
    remaining := remaining.erase entry
    out := out.push (ruleText, [entry.1, text])
  return out.toList

def notes (index : List (String × Join.JRule)) (p : List Fact) : Except String (List (String × String)) := do
  let mut seen := []
  let mut out := #[]
  for row in ofType p ruleText do
    let [id,text] := row | throw "invalid derivation wording"
    let some rule := index.lookup id | throw s!"unknown or protected derivation {id}"
    if seen.contains id then throw s!"ambiguous wording for derivation {id}"
    seen := id :: seen
    out := out.push (rule.head,text)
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

abbrev Definitions := List (String × (Unit → V))

/-- The same RMAP projection and presence condition as Sql.roleReads.
The values are one bound JSON array. No identifier becomes SQL text.
IN admits exactly the union of the scalar replies. -/
def roleSetRows (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) : List Obj :=
  fts.flatMap fun (k, ns) =>
    match Sql.projectionIn mapping.top mapping.own mapping.group k ns with
    | none => []
    | some p => p.columns.mapIdx fun i col =>
      let andWhere := if p.group.isSome then " AND " else " WHERE "
      let sql := p.selectCols p.columns ++ andWhere ++ col ++ " IN (SELECT value FROM json_each(?1))"
      Obj.q [.q [.a k, .n (i + 1)], .a sql]

/-- ⟨db, distinct roles, distinct identifiers⟩. Keep the indexed scalar
path for a single player. For many, quote each value just once via the
base library, then send one parameterized statement per requested role. -/
def readRoleSetsF (ix : Obj) : Form :=
  let empty := Form.const (.q [])
  let nil := fun x => Form.comp (.prim "null") x
  let singleton := Form.comp (.prim "app:roles") (.pair (.sel 1)
    (.comp (.prim "distr") (.pair (.sel 2) (.comp (.sel 1) (.sel 3)))))
  let join := fun sep xs => Form.comp (.prim "implode") (.pair (.const (.a sep)) xs)
  let strings := Form.comp (.alpha (.prim "quote_str")) (.sel 3)
  let array := join "" (listF [.const (.a "["), join "," strings, .const (.a "]")])
  let packed := Form.comp (.prim "distr") (.pair (.sel 2) array)
  let batch := Form.comp (readRolesF ix) (.pair (.sel 1) packed)
  .cond (nil (.sel 2)) empty (.cond (nil (.sel 3)) empty
    (.cond (nil (.comp (.prim "tl") (.sel 3))) singleton batch))

/-- The keys of rows that each hold a statement, as the texts an index finds them by. -/
def stated (rows : List Obj) : Std.HashSet String :=
  .ofList (rows.filterMap fun
    | .q (k :: .a _ :: _) => some (DS.vt k)
    | _ => none)

/-- The reads of a plan with no statement to ask the store by: one for a role takes a statement for one value and one
for several, and one of a whole fact type its own. -/
def unstated (p : Reach.Plan) (one many whole : List Obj) : List Reach.Node :=
  let (ones, manys, wholes) := (stated one, stated many, stated whole)
  (p.reads.map (·.1)).filter fun n => match n.pos with
    | some j =>
      let role := DS.vt (.q [.a n.ft, .n (j + 1)])
      !(ones.contains role && manys.contains role)
    | none => !wholes.contains (DS.vt (.a n.ft))

/-- Whether an index can be made of rows that each hold a statement. -/
def phrased (rows : List Obj) : Bool :=
  decide (rows.length < 2 ^ 62) && rows.all fun
    | .q (_ :: .a _ :: _) => true
    | _ => false

/-- Whether each read of the plan has its statements in indexes made of these rows. -/
def readable (p : Reach.Plan) (one many whole : List Obj) : Bool :=
  phrased one && phrased many && phrased whole && (unstated p one many whole).isEmpty

/-- Both publishers emit the very same parameterized operations. Initialization,
external calls and raw maintenance verbs belong to the original host alone. -/
def operations (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (ix : Obj) (rdT : List (String × List String)) (served : List (String × Form)) : Definitions :=
  let sch := A.S
  let P := A.P
  [
        ("app:create", fun _ => Core.createWV sch),
        ("app:create_local", fun _ => Core.placedTV P sch),
        ("app:close", fun _ => Core.closeStrataV (Core.strata sch.rules)),
        ("app:reads", fun _ => (Core.tblReadsF rdT).toV),
        ("app:judge", fun _ => Core.placedJV P sch),
        ("app:model", fun _ => Core.defaultModelV sch A.dflts),
        ("app:repair_model", fun _ => Core.repairModelV (A.reach.limit (Core.marked sch A.dflts))),
        ("app:reach", fun _ => A.reach.reachV loadFactsF A.arity),
        ("app:roleSets", fun _ => (readRoleSetsF (Sql.keyed (roleSetRows mapping fts))).toV),
        ("app:roles", fun _ => (Core.Serve.readRolesF
          (Core.Sql.roleReads mapping.top mapping.own mapping.group fts)).toV),
        ("app:read_sql", fun _ => (Core.Sql.readSqlF ix).toV),
        ("app:put_steps", fun _ => (Core.Sql.putStepsF ix).toV),
        ("app:drop_steps", fun _ => (Core.Sql.dropStepsF ix).toV),
        ("app:read", fun _ => (Core.Sql.readF ix).toV),
        ("app:load", fun _ => (Core.Sql.loadF ix).toV),
        ("app:query", fun _ => (Core.Ask.queryF ix).toV),
        ("app:tools", fun _ => (Core.Serve.toolsF (served.map (·.1))).toV)] ++
  if A.dflts.isEmpty then [] else [("app:asked", fun _ => Core.askedV sch A.dflts),
    ("app:asked_reached", fun _ => Core.askedV (A.reach.limit sch) A.dflts)]

def controls (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (appUsers armed : Bool) (aliases : List (String × String)) (edits : Form) (impact : Impact) :
    List (String × Form) :=
      [("app:access", Core.Serve.Commands.access mapping fts (some A) A.names A.ik appUsers aliases)] ++
      [("app:watchPlan", Core.WatchPlan.plan mapping fts A), ("app:watchWrites", Core.WatchPlan.writes mapping fts),
       ("app:editPlan", edits), ("app:menu", Core.Serve.Crud.menu),
       ("app:offers", Core.Serve.Commands.offers mapping fts),
       ("app:edit", if armed then Core.Calls.afterF (Core.Serve.Crud.edit A) (.prim "app:effects")
          else Core.Serve.Crud.edit A)] ++
      [("app:suppose", Core.Serve.changeF A impact),
       ("app:change", Core.Serve.commitF A)]

def editPlan (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) (p : List Fact) :=
  Crud.plan mapping fts A (targets p factInput) (targets p entityInput) [] p

/-- Reopen only the transactional, policy-checked hypermedia entry points.
Host dispatch can call every verb by name, including unadvertised verbs. -/
def writer (rows : List Fact) (m : Bootstrap.Model) (s : CSchema) :
    Except String Definitions := do
  let p := (rows.filter fun f => fixed.contains f.1).mergeSort Bootstrap.leRow
  validation m p
  let (ms, unread) := inputMachines m
  unless unread == 0 do throw "incomplete transition declaration"
  let sealed := (ofType p storedThrough).filterMap List.head?
  let A := { replayApp { m with controls := m.controls ++ p } s ms with
    sealed, says := { rd := speech m } }
  let A := A.withReach
  unless (targets p factInput).all (Crud.eligible A) do throw "publication includes a protected input"
  let mapping := m.mapping
  let fts := m.fts
  let ix := Sql.keyed mapping.plans
  unless A.reachOk && readable A.reach (Sql.roleRows mapping.top mapping.own mapping.group fts)
      (roleSetRows mapping fts) mapping.plans do throw "what a change reaches is not certain"
  let impact := impactOf A.repairSchema (A.ik :: A.cur :: A.passed :: A.P.map Prod.fst)
  let edits := editPlan mapping fts A p
  let users := !p.contains (anonymous, ["submit"])
  let rules ← notes (explainable m A) p
  let served : List (String × Form) := [("resource", Commands.resourceWith "app:say" mapping fts ms true true A.cur rules),
    ("navigate", navigateWith (SurfacePlan.resolve ((rows.filter fun f => SurfacePlan.relations.contains f.1).mergeSort Bootstrap.leRow))),
    ("panes", PaneProgram.verb), ("actions", Commands.actions mapping fts A),
    ("submit", Commands.submitWith A.ik "app:submitAssert")]
  let internal := controls mapping fts A users false m.aliases edits impact ++
    [("app:submitAssert", assertF A), ("app:say", sayF m)] ++ routeDefs
  let defs : List (String × Form) := (served.map fun (k,v) => ("verb:" ++ k,v)) ++ internal
  let forms : Definitions := defs.map fun (k,v) => (k, fun _ => v.toV)
  return operations mapping fts A ix (rdTable s) served ++ forms

/-- Reconstructing the service is a pure operation. It neither reads nor
initializes the store that will later supply grants and application data. -/
def reopen (rows : List Fact) : Except String Definitions := do
  let (m,s) ← Bootstrap.replay (Bootstrap.declarations rows)
  writer rows m s

theorem writer_perm {p q : List Fact} (h : p.Perm q) (m : Bootstrap.Model) (s : CSchema) :
    writer p m s = writer q m s := by
  unfold writer
  rw [Bootstrap.sorted_perm (h.filter (fun f => fixed.contains f.1)),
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
    (factInput, ["submit", k]) ∉ project A facts entities reserved users standalone
  commitsLocally : ∀ facts entities reserved users standalone,
    (commits, ["submit"]) ∈ inputs facts entities reserved users standalone ↔ standalone = true
  publicDefault : ∀ facts entities reserved users standalone,
    (anonymous, ["submit"]) ∈ inputs facts entities reserved users standalone ↔ users = false
  order : ∀ {p q : List Fact}, p.Perm q → reopen p = reopen q
  executable : ∀ {S es p q ss}, ProgramReadings.writeAll S es p = some ss →
    ProgramReadings.readAll S es ss = some q → ∀ {rows : List Fact}, rows.Perm q → reopen rows = reopen p

theorem correct : Correct := ⟨input_iff, noDerived, local_iff, default_iff, reopen_perm, english⟩

end Core.Publication
