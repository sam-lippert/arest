import LambdaHost.Core.Ask
import LambdaHost.Core.Scope
import LambdaHost.Core.Controls
import LambdaHost.Core.Program
import LambdaHost.Core.GuardPlan
import LambdaHost.Core.Observe
import LambdaHost.Core.Check
import LambdaHost.Core.DefaultForms
/-
THE VERBS AN APP IS SERVED BY. A host serves an app by asking the DEFs its census writes, by name, and each verb the
core serves is one of them, verb:<name>, over ⟨database, caller, arguments⟩: the arguments as the call gives them, each
number as its numeral's text, since the store holds every value as text. What a verb answers the host writes as JSON,
a sequence as an array and an atom as a string; a verb that does not apply to its arguments answers nothing. The tools
a host lists are the served verbs the store describes (app:tools): the rows of Function has Description whose Function
is a served verb.

An additive write goes through app:create_db. Changes that can withdraw facts, including
machine steps, go through app:change. Both check new violations before committing.
-/
namespace Core.Serve
open Core

/-- The database a verb is asked over. -/
def dbF : Form := .sel 1

/-- The verb's k-th argument, counted from 1. -/
def argF (k : Nat) : Form := .comp (.sel k) (.sel 3)

/-- Each constraint's name, in the order a judged write lists their violations (newDSpec): the uniqueness constraints,
the mandatory ones, each by the player of its role (player, by fact type and role), the membership tests, the external
uniqueness constraints and the join subsets. Roles count from 1. -/
def vnames (S : CSchema) (player : String → Nat → String := fun _ _ => "object") : List String :=
  S.ucs.map (fun u => s!"uniqueness of {u.1} over roles {u.2.map (· + 1)}") ++
    S.mcs.map (fun m => s!"mandatory: each {player m.2.1 m.2.2} plays role {m.2.2 + 1} of {m.2.1}") ++
      S.tests.map (fun q => s!"{q.head} over {q.legs.map (·.ft)}") ++
        S.xucs.map (fun x => s!"external uniqueness {x.head} over {x.legs.map (·.ft)}") ++
          S.subs.map fun s => s!"subset of {joinReads s.2} over {joinReads s.1}"

/-- A list of each constraint's added violations, in the order of the names ns, to each list that holds one beside its
constraint's name. -/
def namedF (ns : List String) : Form :=
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (listF (ns.mapIdx fun i n => .pair (.const (.a n)) (.sel (i + 1))))

/-- A row, ⟨⟨collection, id⟩, ⟨fact type, value⟩, …⟩, to its facts: each fact type with the id and the value, or with
the id alone where the fact type has a place of one role and none of two. -/
def rowFactsF (P : List (String × Nat)) : Form :=
  .comp (.alpha (.cond (.comp (unfitTF P) (listF [.comp (.sel 1) (.sel 2), .sel 1, .comp (.sel 2) (.sel 2)]))
      (listF [.comp (.sel 1) (.sel 2), .sel 1]) (listF [.comp (.sel 1) (.sel 2), .sel 1, .comp (.sel 2) (.sel 2)])))
    (.comp (.prim "distl") (.pair (.comp (.sel 2) (.sel 1)) (.prim "tl")))

/-- query [recipe]: the rows the recipe answers over the store (Core.Ask, app:query). -/
def queryF : Form := .comp (.prim "app:query") (.pair dbF (argF 1))

/-- cells: each fact type the store holds with its rows. -/
def cellsF (names : List String) : Form := .comp (.prim "app:load") (.pair dbF (.const (.q (names.map .a))))

/-- ⟨cells, id⟩ to each fact type of the cells with its rows that name the id, those with none left out. -/
def namesIdF : Form :=
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (.comp (.alpha (.pair (.comp (.sel 1) (.sel 1))
        (.comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 2) (.sel 1))))
          (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))))
      (.comp (.prim "distr") (.pair (.sel 1) (.sel 2))))

/-- get [id]: each fact type with the rows of it that name the id, those with none left out. -/
def getF (names : List String) : Form := .comp namesIdF (.pair (cellsF names) (argF 1))

/-- Where an entity plays its roles: each name of an object type, its words run together or apart, with its top
type's name (tops), and each top type with the roles its object types play, ⟨top, fact type, position⟩, the position
counted from 1 (roles). An entity is its top type's: a subtype's instance is its supertype's under one identifier. -/
structure Plays where
  tops : List (String × String)
  roles : List (String × String × Nat)

/-- ⟨facts, ⟨collection, id⟩⟩ to the facts in which the id plays a role whose player is the collection, a subtype of
it or a supertype: the roles of the collection's top type found by key (Plays), and each fact's values at those of its
fact type's roles asked for the id. -/
def playsF (pl : Plays) : Form :=
  let topsK := (keyedP (.q [.n 1, .q (pl.tops.map fun (a, b) => .q [.a a, .a b])])).getD (.q [])
  let rolesK := (keyedP (.q [.n 1, .q (pl.roles.map fun (t, f, k) => .q [.a t, .a f, .n k])])).getD (.q [])
  -- the collection's roles, ⟨fact type, position⟩, keyed by fact type
  let mine := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.comp (.prim "concat")
    (.comp (.alpha (.comp (.alpha (.prim "tl")) (.comp (.prim "theta:at_key") (.pair (.sel 2) (.const rolesK)))))
      (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const topsK))))))
  -- over ⟨fact, ⟨id, the collection's roles⟩⟩: whether the fact's value at one of them is the id
  let plays := .comp (.prim "member") (.pair (.comp (.sel 1) (.sel 2))
    (.comp (.alpha (Ask.colF Ask.K)) (.comp (.prim "distr") (.pair
      (.comp (.alpha (.sel 2))
        (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 2)))))
      (.comp (.prim "tl") (.sel 1))))))
  .comp (.alpha (.sel 1)) (.comp (.filter plays) (.comp (.prim "distr")
    (.pair (.sel 1) (.pair (.comp (.sel 2) (.sel 2)) (.comp mine (.sel 2))))))

/-! ### An instance filed under each object type whose role it plays

The metamodel's `Object Type Instance is instance of Object Type` holds of an instance and each object type whose role
it plays in a fact, and each supertype of one: membership is population inclusion, so an entity is an instance of its
subtype and of every supertype (instances.md). The core files each player of an entity type's role so, over the facts
a store is built from and over those a change leaves, before their model is taken; a value type's player is not filed.
The filings are facts the store's facts imply, so a change files again what it leaves, and a filing whose player plays
no such role after it is gone with it. -/

/-- Each fact type with, for each role an entity type plays, its position counted from 1 and the names of that object
type and of each of its supertypes. -/
abbrev Filing := List (String × List (Nat × List String))

/-- The filing table keyed by fact type: a row ⟨fact type, position, names⟩ for each filed role. -/
def filingKeyed (fl : Filing) : Obj :=
  (keyedP (.q [.n 1, .q (fl.flatMap fun (k, rs) => rs.map fun (i, ns) => .q [.a k, .n i, .q (ns.map .a)])])).getD
    (.q [])

/-- The instance-of facts filing a list of facts answers, ik the instance-of fact type's name: for each fact and each
row of its fact type in the filing table, the value at the row's position beside each of its names. -/
def filed (ik : String) (fl : Filing) (P : List Fact) : List Fact :=
  P.flatMap fun f => ((fl.lookup f.1).getD []).flatMap fun (i, ns) =>
    match f.2[i - 1]? with
    | some v => ns.map fun n => (ik, [v, n])
    | none => []

/-- Facts to the instance-of facts filing them (filed, each fact type's together): each fact type among the facts once,
its rows of the filing table found by key once for all its facts (Sql.byTypeF), and each of its facts filed under
each row; a fact type with no row files none of its facts. -/
def filedF (ik : String) (fl : Filing) : Form :=
  -- over ⟨fact, row⟩: ⟨the value at the row's position, the row's names⟩
  let one : Form := .pair (.comp (Ask.colF Ask.K) (.pair (.comp (.sel 2) (.sel 2)) (.comp (.prim "tl") (.sel 1))))
    (.comp (.sel 3) (.sel 2))
  -- over ⟨value, names⟩: an instance-of fact for each name
  let facts : Form := .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a ik)) (.prim "id")))) (.prim "distl")
  -- over ⟨fact, its fact type's rows⟩: the instance-of facts filing it under each row
  let fileOne : Form := .comp (.prim "concat") (.comp (.alpha (.comp facts one)) (.prim "distl"))
  -- over ⟨⟨fact type, the keyed facts⟩, its rows⟩: each of the type's facts filed under the rows
  let fileType : Form := .comp (.prim "concat") (.comp (.alpha fileOne)
    (.comp (.prim "distr") (.pair (.comp Sql.typeFactsF (.sel 1)) (.sel 2))))
  .comp (.prim "concat") (.comp (.alpha (.comp (.cond (.comp (.prim "null") (.sel 2)) (.const (.q [])) fileType)
    (.pair (.prim "id") (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const (filingKeyed fl)))))))
    Sql.byTypeF)

/-- Facts with the instance-of facts filing them, each once. -/
def fileF (ik : String) (fl : Filing) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.pair (.prim "id") (filedF ik fl)))

/-! ### Where an instance stands in its machine

An instance of a machine's object type stands in the Status the machine's Transitions, folded over the facts that
trigger them, leave it in (instances.md: the move is a fold over the trigger facts, not an assertion). From the
machine's initial Status, each Transition in the machine's order, after every Transition into its source, is taken
where the instance stands at its source and a fact of its trigger's fact type names the instance in the role the
machine's object type plays. The fold contributes the steps taken and the Status they leave.
The ordinary readings supply leaf initials and the status of an explicitly bound machine. -/

/-- A Transition as the walk takes it: its name, its source and target Status, its trigger's fact type and the
position, counted from 1, of the role the machine's object type plays in that fact type. -/
structure Step where
  tr : String
  src : String
  dst : String
  k : String
  pos : Nat
deriving BEq, Repr

/-- A machine as the walk takes it: the object type it is for, the Status its instances start in, and its Transitions
in the machine's order. -/
structure Machine where
  ty : String
  start : String
  steps : List Step
deriving Repr

def eventKeys (ms : List Machine) := (ms.flatMap fun m => m.steps.map (·.k)).eraseDups

/-- Transitions in the machine's order: each after every Transition into its source, those on a cycle last. -/
def order (steps : List Step) : List Step := Id.run do
  let mut out : List Step := []
  let mut left := steps
  for _ in [0:steps.length] do
    let ready := left.filter fun s => !left.any (·.dst == s.src)
    if ready.isEmpty then break
    out := out ++ ready
    left := left.filter fun s => !ready.contains s
  return out ++ left

/-- Read the machines from their declarations. Resolve event names against the same
readings as the other bindings. A repeated player does not identify a trigger role. -/
def machines (pairs : String → List (String × String)) (fts : List (String × List Verbalization.Words))
    (resolve : String → Option String) : List Machine × Nat := Id.run do
  let trIn := pairs "TransitionIsDefinedInStateMachineDefinition"
  let src := pairs "TransitionIsFromStatus"
  let dst := pairs "TransitionIsToStatus"
  let events := pairs "TransitionIsTriggeredByEventType"
  let initial := pairs "StatusIsInitialInStateMachineDefinition"
  let parents := pairs Bootstrap.sub
  let mut unread := 0
  let mut ms := #[]
  for (smd, ty) in pairs "StateMachineDefinitionIsForObjectType" do
    let some (start, _) := initial.find? (·.2 == smd) | continue
    let mut types := [ty]
    for _ in [0:parents.length] do
      let next := (parents.filterMap fun (x, y) =>
        if types.contains x && !types.contains y then some y else none).eraseDups
      if next.isEmpty then break
      types := types ++ next
    let trigger (event : String) : Option (String × Nat) := do
      let k ← resolve event
      let ns ← fts.lookup k
      let pos ← triggerRole? ty types (ns.map (" ".intercalate ·))
      return (k, pos)
    let mut steps := #[]
    for (tr, _) in trIn.filter (·.2 == smd) do
      match src.lookup tr, dst.lookup tr, (events.lookup tr).bind trigger with
      | some a, some b, some (k, pos) => steps := steps.push (Step.mk tr a b k pos)
      | _, _, _ => unread := unread + 1
    ms := ms.push (Machine.mk ty start (order steps.toList))
  return (ms.toList, unread)

/-- Project the machine role only after all guards hold for one event.
The transition identifier addresses the live guard declarations. -/
def walkPlayers (P : List Fact) (st : Step) : List String :=
  P.filterMap fun f =>
    if f.1 == st.k && Guard.permits P st.tr f then f.2[st.pos - 1]? else none

/-- Separate current rows from passage rows as in walkF. Where the readings
declare passages, a subject with no passage gets its initial Status from the
ordinary rules. A loop back to the start still counts as a move. -/
def walkRows (cur passed x : String) (r : String × List String) : List Fact × List Fact :=
  let current := if passed.isEmpty || !r.2.isEmpty then [(cur, [x, r.1])] else []
  let history := if passed.isEmpty then [] else r.2.map fun t => (passed, [x, t])
  (current, history)

/-- For each machine, emit its instances' current rows followed by their
passages. Without a passage relation, emit every member's current Status. -/
def walk (ik cur : String) (ms : List Machine) (P : List Fact) (passed : String := "") : List Fact :=
  ms.flatMap fun m =>
    -- theta:dedup retains the last occurrence of a repeated membership.
    let xs := (P.filterMap fun f => if f.1 == ik && f.2[1]? == some m.ty then f.2[0]? else none).reverse.eraseDups.reverse
    let trig : List (Step × List String) := m.steps.map fun st =>
      (st, walkPlayers P st)
    let rows := xs.map fun x =>
      let r := trig.foldl (fun (s, ts) (st, ps) =>
        if s == st.src && ps.contains x then (st.dst, st.tr :: ts) else (s, ts)) (m.start, [])
      walkRows cur passed x r
    rows.flatMap Prod.fst ++ rows.flatMap Prod.snd

/-- The walk as a form: facts to the facts of cur the walk answers over them (walk), the facts keyed by fact type once
and each Transition's triggered players keyed once. -/
def walkF (ik cur : String) (ms : List Machine) (passed : String := "") : Form :=
  -- over the facts keyed by fact type: the facts of fact type k
  let of (k : String) : Form := .comp (.prim "theta:at_key") (.pair (.const (.a k)) (.prim "id"))
  let one (m : Machine) : Form :=
    -- over the keyed facts: each instance of the machine's object type beside its start
    let xs : Form := .comp (.alpha (listF [.prim "id", .const (.a m.start), .const (.q [])])) (.comp (.prim "dedup")
      (.comp (.alpha (.sel 2)) (.comp (.filter (.comp (.prim "eq") (.pair (.sel 3) (.const (.a m.ty))))) (of ik))))
    -- over ⟨keyed facts, ⟨instance, Status⟩ each⟩: each instance moved where it stands at the source and is named
    let step (st : Step) : Form :=
      let players : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1))
        (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.comp (.alpha (.sel (st.pos + 1))) (Guard.eventsF st.tr st.k))))
      .pair (.sel 1) (.comp (.alpha (.cond (.comp (.prim "and") (.pair
          (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 2)) (.const (.a st.src))))
          (.comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)))))
        (listF [.comp (.sel 1) (.sel 2), .const (.a st.dst),
          .comp (.prim "apndl") (.pair (.const (.a st.tr)) (.comp (.sel 3) (.sel 2)))]) (.sel 2)))
        (.comp (.prim "distl") (.pair (.comp players (.sel 1)) (.sel 2))))
    -- each instance where it stands, and each Transition it passed
    let states : Form := .alpha (listF [.const (.a cur), .sel 1, .sel 2])
    let stands := if passed.isEmpty then states else
      Form.comp states (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 3))))
    let steps : Form := .comp (.prim "concat") (.alpha (.comp (.alpha (listF [.const (.a passed), .sel 1, .sel 2]))
      (.comp (.prim "distl") (.pair (.sel 1) (.sel 3)))))
    .comp (if passed.isEmpty then stands else .comp (.prim "concat") (.pair stands steps)) (.comp (.sel 2)
      (m.steps.foldl (fun acc st => .comp (step st) acc) (.pair (.prim "id") xs)))
  .comp (.prim "concat") (.comp (listF (ms.map one)) (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))))

/-- What synthesize speaks and checks an entity by: each fact type's reading as it is said, ⟨fact type, the words
before its first role, the words between each role and the next, the words after its last role, the player of each
role⟩; the deontic schema and each of its constraints' names; and each noun with each obligation no constraint states
that names it, the sentence the readings say it in. -/
structure Says where
  rd : List (String × String × List String × String × List String) := []
  D : CSchema := { ucs := [], mcs := [], rules := [] }
  dns : List String := []
  ob : List (String × String) := []

abbrev Mandatory := List (String × Nat) × String × Nat

/-- A changed membership can affect every role of the instance type or
its subtypes. Compile the reverse lookups once, from the resolved primary
positions. Group by arity so every reply is an ordinary, tagged fact.
If even one role has no projection, keep the ordinary dependency reads. -/
def keyedQueries (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (roles : List (String × Nat)) : Option (List String) := do
  let terms ← roles.eraseDups.mapM fun (k, j) => do
    let ns ← fts.lookup k
    let p ← Sql.projectionIn mapping.top mapping.own mapping.group k ns
    let col ← p.columns[j]?
    let tag := "'" ++ k.replace "'" "''" ++ "'"
    return (ns.length, p.selectCols (tag :: p.columns) (some col))
  return (terms.map Prod.fst).eraseDups.flatMap fun n =>
    let group := (terms.filter (·.1 == n)).map Prod.snd
    -- Keep each statement to a size SQLite prepares.
    (List.range ((group.length + 399) / 400)).map fun i => Sql.unionAll ((group.drop (400 * i)).take 400)

def mandatoryLookups (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (S : CSchema) (ik : String) : List (Mandatory × List String) :=
  S.mcs.filterMap fun m => do
    guard (!ik.isEmpty && m.2 == (ik, 0))
    return (m, ← keyedQueries mapping fts (m.2 :: m.1))

/-- A participation test reads only its instance's filings and the facts
in which that instance plays one of the roles. Compile those lookups once,
each by the instance's position. Where a role has no projection, the test
keeps its ordinary reads. -/
def participationLookups (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (S : CSchema) (ik : String) : List (Join.JRule × List String) :=
  S.tests.filterMap fun q => do
    guard !ik.isEmpty
    let (_, cs, _) ← participationOf? ik q
    return (q, ← keyedQueries mapping fts ((ik, 0) :: cs.map fun c => (c.1, c.2.2)))

/-- What the served verbs are built over: the schema, the places, each constraint's name in the order a judged write
lists their violations, the fact types the store holds, where an entity plays its roles, the instance-of fact type's
name, the filing table, the name of the fact type of the Status an instance stands in, the machines walked, the map's
tables (each with its columns and its key's), and each fact type with the names of its players. -/
structure App where
  S : CSchema
  P : List (String × Nat)
  ns : List String
  names : List String
  pl : Plays
  ik : String
  fl : Filing
  cur : String
  ms : List Machine
  tabs : List (String × List String × List String) := []
  fts : List (String × List String) := []
  says : Says := {}
  /-- The object types stored through a Function: a value of one is sealed where the store takes it. -/
  sealed : List String := []
  /-- The fact type of the Transitions an instance has passed, where the readings declare it. -/
  passed : String := ""
  /-- An independent type's reference population survives its last optional role. -/
  independent : List String := []
  /-- Primitive entity names whose identifiers are filed by a row with no fields. -/
  references : List String := []
  /-- Mandatory checks with a complete set of indexed witness queries. -/
  mandatoryQueries : List (Mandatory × List String) := []
  /-- Participation tests with a complete set of queries by instance. -/
  participationQueries : List (Join.JRule × List String) := []
  /-- The fact types with a default: their rules fill one where nothing is entered in its place (dfltsOf). -/
  dflts : List Dflt := []

/-- Only the dependency loader uses this projection. The verdict retains
the full schema, including each indexed check in its declared position. -/
def App.repairSchema (A : App) : CSchema :=
  { A.S with
    mcs := A.S.mcs.filter fun m => (A.mandatoryQueries.lookup m).isNone
    tests := A.S.tests.filter fun q => (A.participationQueries.lookup q).isNone }

def App.mandatoryRoles (A : App) : List (String × Nat) :=
  (A.mandatoryQueries.flatMap fun (m, _) =>
    (m.2 :: m.1).map fun (k, j) => (k, j + 1)).eraseDups

/-- The relations read by the checks that the dependency loader leaves out. -/
def App.indexedReads (A : App) : List String :=
  (A.mandatoryRoles.map Prod.fst ++ A.participationQueries.flatMap fun (q, _) => joinReads q).eraseDups

/-- Facts with their filings, and with the Status each instance of a machine's object type stands in over them. -/
def fileWalkF (A : App) : Form :=
  -- The first closure supplies derived witnesses. Only moves enter the
  -- second closure, since a move can invalidate a forecast or a denial.
  let closed := if A.ms.isEmpty then Form.prim "id" else .comp (fileF A.ik A.fl) (.prim "app:model")
  let moves := Form.comp (walkF A.ik A.cur A.ms A.passed) closed
  .comp (.comp (.prim "dedup") (.comp (.prim "concat") (.pair (.prim "id") moves))) (fileF A.ik A.fl)

/-- Entered facts to their model: the facts with their filings and the Status each instance stands in (fileWalkF), the
model of those (app:model), and the filings of what the model derives, so an instance is filed under the object type
of each role it plays in a fact entered or derived. -/
def modelF (A : App) : Form :=
  .comp (fileF A.ik A.fl) (.comp (.prim "app:model") (fileWalkF A))

/-- A database to the facts it holds, each fact type's rows as facts of it. -/
def factsF (names : List String) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl")))
    (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q (names.map .a))))))

/-- Only dependent memberships can disappear with the last role that files them. -/
def inferredF (A : App) : Form :=
  if A.independent.isEmpty then filedF A.ik A.fl else
    .comp (.filter (.comp (.prim "not") (.comp (.prim "member")
      (.pair (.sel 3) (.const (.q (A.independent.map .a))))))) (filedF A.ik A.fl)

private def appendF (x y : Form) : Form := .comp (.prim "concat") (.pair x y)
private def minusF (x y : Form) : Form := .comp diffF (.pair x y)
private def deltaF (x y : Form) : Form := appendF (minusF x y) (minusF y x)

/-- A store's facts to the ones entered: each with a place, less the filings its roles imply, and less each that is its
fact type's default (app:asked, over all the facts, since the rule for a default can read one that has no place). An
independent object's identifier survives withdrawal of an optional role. A withdrawal of the reference itself still
goes through changeF. -/
def enteredF (A : App) : Form :=
  let own := Form.comp diffF (.pair (.filter (.comp (.prim "not") (unfitTF A.P))) (inferredF A))
  if A.dflts.isEmpty then own else
    appendF (.comp (othersF A.dflts) own)
      (.comp (.prim "app:asked") (.pair (.prim "id") (.const (atoms (A.dflts.map (·.ft))))))

/-! ### Signed writes

The change is calculated over the stored relations the affected heads and
constraints read. Keep the other heads as inputs, including supports for
derivations whose own legs did not change. Only the subjects named in
changed memberships or in the trigger's resolved role need a new walk. -/

/-- The trigger fact types and the roles that identify subjects. -/
def triggers (A : App) : List (String × Nat) :=
  (A.ms.flatMap fun m => m.steps.map fun s => (s.k, s.pos)).eraseDups

private def machineKeys (A : App) := [A.cur, A.passed].filter (· != "")

/-- Filed facts to the subjects of the changed memberships and triggers.
An identifier in another role does not make its namesake a subject. -/
def subjectsF (A : App) : Form :=
  let types := (A.ms.map (·.ty)).eraseDups
  let members := Form.comp (.alpha (.sel 2)) (.comp (.filter (.comp (.prim "member")
    (.pair (.sel 3) (.const (atoms types))))) (typeF A.ik))
  .comp (.prim "dedup") (catF (members :: (triggers A).map fun (k, pos) =>
    .comp (.alpha (.sel (pos + 1))) (typeF k)))

/-- Over ⟨closed facts, changed subjects, events with guard evidence⟩
renew only those subjects. Even if a membership is itself a witness,
its presence cannot make another subject a target of this change. -/
def renewF (A : App) : Form :=
  let selected (facts : Form) : Form := .comp (.alpha (.sel 1))
    (.comp (.filter (.comp (.prim "member") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
      (.comp (.prim "distr") (.pair facts (.sel 2))))
  let prior := selected (catF ((machineKeys A).map fun k => .comp (typeF k) (.sel 1)))
  let members := selected (.comp (typeF A.ik) (.sel 1))
  let walk := Form.comp (walkF A.ik A.cur A.ms A.passed) (appendF members (.sel 3))
  appendF (minusF (.sel 1) prior) (selected walk)

/-- ⟨database, actual withdrawals, outstanding memberships⟩ to their
remaining witnesses. A value in another role can keep the reference
alive, even on the reverse side of a grouped binary fact. -/
def filingSupportF (A : App) : Form :=
  let rows := A.fl.flatMap fun (k, rs) => rs.flatMap fun (i, ns) =>
    (ns.filter (!A.independent.contains ·)).map fun n => Obj.q [.a n, .q [.a k, .n i]]
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let roles := Form.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.sel 3) (.const ix)))
  let probes := Form.comp (.prim "dedup") (.comp (.prim "concat")
    (.comp (.alpha (.comp (.prim "distr") (.pair roles (.sel 2)))) (.sel 3)))
  minusF (.comp (.prim "app:roles") (.pair (.sel 1) probes)) (.sel 2)

/-- ⟨database, actual withdrawals, additions with their filings, old slice⟩.
Compare complete membership facts, including the type. An edit can
restore one endpoint or a shared supertype without restoring the other.
If every membership is restored there is no reverse lookup. A derived
fact of the slice is no witness, since what it rests on can go with the
same edit. The filings such a fact holds after all are put back once the
slice is repaired (GuardChange.settle). -/
def lostFilingsF (A : App) : Form :=
  let pending := minusF (.comp (inferredF A) (.sel 2)) (.sel 3)
  let derived := (ruleHeads A.S.lv).eraseDups.filter fun k => k != A.ik && !(machineKeys A).contains k
  let unsure := Form.comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (atoms derived))))) (.sel 4)
  let unsupported := minusF (.sel 3) (.comp (inferredF A) (minusF (filingSupportF A) unsure))
  .comp (.cond (.comp (.prim "null") (.sel 3)) (.sel 3) unsupported)
    (listF [.sel 1, .sel 2, pending, .sel 4])

/-- Rules, aggregates and checks that can require a different player
from the one bound by a uniqueness span. The mandatory checks removed
from repairSchema already query every affected witness independently. -/
def nonKeyReads (A : App) : List String :=
  allTypes A.S.lv ++ A.repairSchema.mcs.flatMap mcReads ++ A.S.tests.flatMap joinReads ++
    A.S.subs.flatMap subReads ++ A.S.xucs.flatMap joinReads

/-- An event used only by the walk and by uniqueness checks on its
subject can be read by the declared trigger role. Other roles of a
shared event, joins and checks on different keys may need more rows. -/
def isolatedEvents (A : App) : List (String × Nat) :=
  let events := triggers A
  let shared := nonKeyReads A
  events.filter fun (k, i) =>
    !shared.contains k && !events.any (fun (f, j) => f == k && j != i) &&
    A.S.ucs.all fun (f, span) => f != k || span.contains (i-1)

/-- An ordinary entered relation with no other readers needs the
changed tuples and every possible conflict on each unique span. A
single primary role suffices only when all spans contain it. With no
unique span, any role finds a duplicate of the complete tuple. -/
def isolatedInputs (A : App) : List (String × Nat) :=
  let shared := nonKeyReads A ++ eventKeys A.ms ++
    [A.ik, A.cur, A.passed, Guard.attaches, Guard.references]
  A.P.filterMap fun (k,n) =>
    if A.names.contains k && (A.fts.lookup k).any (·.length == n) && !shared.contains k then
      ((List.range n).find? fun i =>
        A.S.ucs.all fun (f, span) => f != k || span.contains i).map fun i => (k, i+1)
    else none

/-- A participation check is local to the subject of its positive
membership. An alternative can use that same index if all its uses in
tests bind that player, it has no other readers, and every unique span
includes the role. Resolve the variable in the actual leg, including a
reverse reading. Events must agree with the same binding. -/
def participationRoles (A : App) : List (String × Nat) :=
  let shared := allTypes A.S.lv ++ A.repairSchema.mcs.flatMap mcReads ++ A.S.subs.flatMap subReads ++
    A.S.xucs.flatMap joinReads ++ [A.ik, A.cur, A.passed]
  let consumers := A.S.tests.flatMap fun q =>
    let subject := match q.legs with
      | l :: ls => if l.ft == A.ik && !l.neg && ls.all (·.neg) then l.args.head? else none
      | [] => none
    q.legs.map fun l =>
      let role : Option Nat := do
        let some (Join.Arg.var x) := subject | none
        let i ← l.args.idxOf? (.var x)
        pure (i+1)
      (l.ft, role)
  let candidates := consumers.filterMap fun (k,i) => i.map (k, ·)
  candidates.eraseDups.filter fun (k, i) =>
    (!shared.contains k && !consumers.any (fun (f,j) => f == k && j != some i) &&
     !(triggers A).any (fun (f,j) => f == k && j != i)) &&
    A.S.ucs.all fun (f, span) => f != k || span.contains (i-1)

/-- Unary facts about a machine subject, including derived guard evidence.
The ordinary scope planner must still validate the role against every
producer, consumer, key and check. No event registration is required. -/
def subjectRoles (A : App) : List (String × Nat) :=
  let types := A.ms.map (·.ty)
  A.fts.filterMap fun (k,ns) => do
    let [n] := ns | none
    guard (types.contains n)
    return (k,1)

/-- The same role positions used by resource links. The first role
of membership identifies the generic instance. Derived fact types
carrying that player may put it in a different position. -/
def cellScope (A : App) : CellScope := Id.run do
  -- A default follows its rules, so its rows are read as a derived fact type's are.
  let places := (A.P.map Prod.fst).filter fun k => !hasDefault A.dflts k
  let build := fun roles => CellScope.plan A.repairSchema places roles (triggers A)
  let inputs := isolatedInputs A
  let some player := (A.fts.lookup A.ik).bind List.head? | return (build inputs).getD {}
  let heads := A.ik :: machineKeys A ++ ruleHeads A.S.lv
  let keys := A.fts.filterMap fun (k, ns) => do
    guard (heads.contains k)
    let [(_, i)] := ns.zipIdx.filter (·.1 == player) | none
    return (k, i + 1)
  let events := (isolatedEvents A).filter fun (k, _) => (keys.lookup k).isNone
  let base := keys ++ events ++ inputs
  let isolated := (participationRoles A).filter fun (k,_) => (base.lookup k).isNone
  let prior := base ++ isolated
  let subjects := (subjectRoles A).filter fun (k,_) => (prior.lookup k).isNone
  if !subjects.isEmpty then
    if let some p := build (prior ++ subjects) then return p
  return (((build prior).orElse fun _ => build base).orElse fun _ => build inputs).getD {}

/-- ⟨database, ⟨⟨fact type, role⟩, player⟩ each⟩ to facts
in primary role order. Values are always bound parameters. -/
def readRolesF (ix : Obj) : Form :=
  let role := Form.comp (.sel 1) (.sel 2)
  let query := Form.comp (.sel 2) (.comp (.sel 1)
    (.comp (.prim "theta:at_key") (.pair role (.const ix))))
  let rows := Form.comp (.prim "sqlite:query")
    (listF [.sel 1, query, listF [.comp (.sel 2) (.sel 2)]])
  let facts := Form.comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.comp (.sel 1) role) rows))
  .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha facts) (.prim "distl")))

/-- ⟨database, fact type names⟩ to facts of those relations. -/
def loadFactsF : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl"))) (.prim "app:load"))

def playersF (roles : List (String × Nat)) : Form :=
  catF (roles.map fun (k, i) => .comp (.alpha (.sel (i+1))) (typeF k))

/-- Over the requested names as type facts. Each fixed witness is
queried once if any producer that needs it is in this read plan. -/
def fixedProbesF (s : CellScope) (ls : List CellScope.Literal) : Form :=
  catF (ls.map fun l =>
    let (k, i, v) := l
    .cond (anyOfF (s.owners l)) (.const (.q [.q [.q [.a k, .n i], .a v]])) (.const (.q [])))

/-- Keep the factors of the logical role × identifier request separate.
A set reader can bind the identifiers once per role without constructing
the Cartesian product, even when a reverse dependency has many players. -/
def boundRowsF (ids : Form) : Form :=
  .comp (.prim "app:roleSets") (listF [.sel 1, .sel 2, ids])

/-- ⟨database, needed relations, changed rows with their filings, withdrawals⟩.
Bind both old and new endpoints. Reverse witnesses can require other
entities. An unbound dependency widens the read to all needed rows. -/
def loadCellsF (scope : CellScope) (plan : Repair) : Form :=
  let allRows := Form.comp loadFactsF (.pair (.sel 1) (.sel 2))
  if scope.bound.isEmpty then allRows else
  let broad := plan.impact.filterMap fun (k, hs) => if touch scope.wider hs then some k else none
  let rest := Form.comp loadFactsF (.pair (.sel 1)
    (minusF (.sel 2) (.const (atoms (scope.bound.map Prod.fst)))))
  let roles := scope.bound.map fun (k, j) => Obj.q [.a k, .n j]
  let selected := Form.comp (.filter (.comp (.prim "member")
    (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))
    (.comp (.prim "distr") (.pair (.const (.q roles)) (.sel 2)))
  -- ⟨database, roles, endpoints, other input facts, requested types⟩
  let prepare := listF [.sel 1, .comp (.alpha (.sel 1)) selected, .comp (playersF scope.endpoints) (.sel 3),
    rest, .comp typeFactsF (.sel 2)]
  let fixed := Form.comp (fixedProbesF scope scope.literals) (.sel 5)
  let fixedIds := Form.comp (playersF scope.bound)
    (.comp (.prim "app:roles") (.pair (.sel 1) fixed))
  let ids := Form.comp (.prim "dedup") (catF [.sel 3, .comp (playersF scope.supports) (.sel 4), fixedIds])
  let boundRows := boundRowsF ids
  .cond (.comp (anyOfF scope.onDrop) (.sel 4)) allRows
    (.cond (.comp (anyOfF broad) (.sel 3)) allRows (.comp (appendF (.sel 4) boundRows) prepare))

/-- The trigger roles paired with the affected subjects for replay.
Reads needed separately for constraints still cover their key. -/
def allHistoryProbesF (A : App) (filed : Form) : Form :=
  let roles := (triggers A).map fun (k, i) => Obj.q [.a k, .n i]
  .comp (.prim "concat") (.comp (.alpha (.prim "distl"))
    (.comp (.prim "distr") (.pair (.const (.q roles)) (.comp (subjectsF A) filed))))

/-- ⟨⟨trigger role, subject⟩, memberships⟩. The subject can be
governed by several machines with different trigger positions. -/
def historyMatchF (ik : String) : List Machine → Form
  | [] => .const F
  | m :: ms =>
    let roles := m.steps.map fun st => Obj.q [.a st.k, .n st.pos]
    let trigger := Form.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.const (.q roles)))
    let fact := listF [.const (.a ik), .comp (.sel 2) (.sel 1), .const (.a m.ty)]
    let member := Form.comp (.prim "member") (.pair fact (.sel 2))
    .cond (.cond trigger member (.const F)) (.const T) (historyMatchF ik ms)

/-- The complete old memberships of these subjects and the filings on
both sides determine which machines can consume their histories. Without
that evidence, or when closure can produce a membership, keep all roles. -/
def historyProbesF (A : App) (filed : Form) (old : Option Form := none) : Form :=
  let all := allHistoryProbesF A filed
  match old with
  | none => all
  | some prior =>
    if (ruleHeads A.S.lv).contains A.ik then all else
    let evidence := Form.comp (typeF A.ik) (appendF prior filed)
    .comp (.alpha (.sel 1)) (.comp (.filter (historyMatchF A.ik A.ms))
      (.comp (.prim "distr") (.pair all evidence)))

/-- ⟨database, membership fact⟩ to one subject lookup. Test the whole
tuple in the reply since the same subject can have several types. -/
def membershipProbeF (ik : String) : Form :=
  listF [.pair (.const (.q [.a ik, .n 1])) (.comp (.sel 2) (.sel 2))]

def missingMembershipF (rows : Form) : Form :=
  .comp (.prim "not") (.comp (.prim "member") (.pair (.sel 2) rows))

/-- ⟨database, candidate roots, filed facts, withdrawals, additions⟩.
A retained membership is evidence for the walk. An update can remove
support only when the additions do not restore the same complete filing.
Always recheck membership in the database, including inherited types. -/
def changeNamesF (A : App) (plan : Repair) (scope : CellScope)
    (checks : Option Form := none) (ordinary retainedRead : Form → Form := id) : Form :=
  let read := tblReadsF plan.reads
  let allRoots := ordinary <| match checks with
    | none => Form.comp read (.sel 2)
    | some extra => appendF (.comp read (.sel 2)) (.comp extra (.sel 3))
  if !(scope.bound.contains (A.ik, 1)) || !(A.P.any (·.1 == A.ik)) then allRoots else
  let rows := Form.comp (.prim "app:roles") (.pair (.sel 1) (membershipProbeF A.ik))
  let checks := Form.comp (.prim "distl") (.pair (.sel 1) (.comp (typeF A.ik) (.sel 3)))
  let known := Form.comp (.prim "null") (.comp (.filter (missingMembershipF rows)) checks)
  let others := Form.comp (.filter (.comp (.prim "not")
    (.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))))) (.sel 2)
  let retained := retainedRead (appendF (.const (atoms [A.ik])) (.comp read others))
  let memberships := fun f => Form.comp (typeF A.ik) f
  let restored := memberships (.comp (fileF A.ik A.fl) (.sel 5))
  -- editF withdraws only explicit references and unsupported dependent
  -- filings. An independent reference survives loss of its last role.
  let candidates := appendF (memberships (.sel 4)) (.comp (inferredF A) (.sel 4))
  let lost := minusF candidates restored
  let preserves := Form.cond (.comp (.prim "null") (.sel 4)) (.const T) (.comp (.prim "null") lost)
  .cond (.comp (anyOfF [A.ik]) (.sel 3))
    (.cond preserves (.cond known retained allRoots) allRoots) allRoots

/-- ⟨database, additions, withdrawals⟩ to the stored slice. Expand
dependencies after filing, so an identifier alone takes the same path. -/
def loadChangeF (A : App) (plan : Repair) (checks : Option Form := none)
    (focused : Option Form := none) : Form :=
  let writes := appendF (.sel 2) (.sel 3)
  let filed := Form.comp (fileF A.ik A.fl) writes
  let machine := Form.cond (.comp (.prim "null") (subjectsF A)) (.const (.q []))
    (.const (atoms (A.ik :: machineKeys A)))
  let roots := Form.comp (appendF (.prim "id") (.comp typeFactsF machine)) filed
  let scope := cellScope A
  let loadWith := fun (retained : Bool) f ns =>
    let rows := Form.comp f (listF [.sel 1, .comp (.prim "dedup") ns, .sel 3, .sel 4])
    -- Share the loaded slice with the history filter. A retained read
    -- requests instance-of for every endpoint, including event subjects.
    let prior := if retained then some (Form.sel 2) else none
    let history := Form.comp (.prim "app:roles") (.pair (.sel 1) (historyProbesF A (.sel 3) prior))
    Form.comp (appendF (.sel 2) history) (listF [.sel 1, rows, .sel 3])
  let cells := loadCellsF scope plan
  let load := Form.comp (changeNamesF A plan scope checks (loadWith false cells) (loadWith true (focused.getD cells)))
    (listF [.sel 1, roots, filed, .sel 3, .sel 2])
  .comp (.prim "dedup") load

/-- ⟨database, old slice, additions, withdrawals⟩ to the revised
entered facts beside all retained materializations. Withdrawing a role
can remove only its own filings and only after their last support. An
addition of a fact type with a default stands beside its mark, so the
repair keeps it in the place of what the rules give. -/
def editF (A : App) : Form :=
  let retained := minusF (.sel 2) (.sel 4)
  let removed := minusF (.sel 4) (minusF (.sel 4) (.sel 2))
  let lost := Form.comp (lostFilingsF A) (listF [.sel 1, removed, .sel 3, .sel 2])
  let kept := Form.cond (.comp (.prim "null") (.sel 4)) (.sel 2) (minusF retained lost)
  let filed := Form.comp (fileF A.ik A.fl) (.sel 3)
  let added := if A.dflts.isEmpty then filed else appendF filed (.comp (entersF A.dflts) (.sel 3))
  .comp (.prim "dedup") (.comp (appendF kept (.sel 3)) (listF [.sel 1, .sel 2, added, .sel 4]))

/-- ⟨old slice, edited slice⟩ to the new slice. Compute impact from
the actual difference, so a preexisting filing does not dirty its readers.
A fact type with a default is derived anew as any derived one is, beside
the marks of what was entered of it: each the edit adds, and each the old
slice holds that is no default there (app:asked) and the edit keeps. The
result carries the marks the edit added, for a second repair. -/
def rederiveF (A : App) (plan : Repair) : Form :=
  let D := A.dflts
  let plain (f : Form) := if D.isEmpty then f else .comp (plainF D) f
  let affected := Form.comp (.prim "dedup") (.comp (tblReadsF plan.impact) (deltaF (plain (.sel 1)) (plain (.sel 2))))
  let derived := (ruleHeads A.S.lv).eraseDups.filter fun k => !A.P.any (·.1 == k) || hasDefault D k
  let stale := Form.comp (.prim "and") (.pair
    (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.const (atoms derived))))
    (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))
  let clean := Form.comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") stale)) (.prim "distr"))
  -- The rule for the initial status is guarded by absence of steps.
  -- A status reached by a step is an input to the closure, even when
  -- the same relation also has seed and projection rules.
  let moved := Form.comp (.alpha (.sel 2)) (typeF A.passed)
  let advanced := Form.comp (.alpha (.sel 1))
    (.comp (.filter (.comp (.prim "member") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
      (.comp (.prim "distr") (.pair (typeF A.cur) moved)))
  let inputs := if A.passed.isEmpty then clean else
    Form.comp (.prim "dedup") (appendF clean (.comp advanced (.sel 1)))
  if D.isEmpty then
    .comp (.prim "dedup") (.comp (.prim "app:repair_model")
      (.comp (.pair inputs (.sel 2)) (.pair (.sel 2) affected)))
  else
  -- ⟨edited slice, affected types, old slice⟩
  let asks := Form.comp (.filter (.comp (.prim "member") (.pair (.prim "id") (.const (atoms (D.map (·.ft))))))) (.sel 2)
  let kept := Form.comp (entersF D) (.comp (minusF (.sel 1) (minusF (.sel 1) (.sel 2)))
    (.pair (.comp (.prim "app:asked") (.pair (.sel 3) (.sel 2))) (.sel 1)))
  let marks := Form.cond (.comp (.prim "null") asks) (.const (.q [])) kept
  let repaired := Form.comp (.prim "app:repair_model")
    (.pair (appendF (.comp inputs (.pair (.sel 1) (.sel 2))) marks) (.sel 2))
  .comp (.prim "dedup") (.comp (appendF (.comp (plainF D) repaired) (.comp (marksF D) (.sel 1)))
    (listF [.sel 2, affected, plain (.sel 1)]))

/-! Guard dependencies of signed changes. Bind both sides of an edit.
The first repair materializes guards. The second repairs only consequences
of a changed machine result. Both slices share one verdict and commit. -/
namespace GuardChange

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def bin (k : String) (x y : Form) := op k (.pair x y)
private def key (k : String) := Form.const (.a k)
private def uniq := op "dedup"
private def nilF := Form.const (.q [])
private def pick (p xs : Form) := Form.comp (.filter p) xs
private def each (f xs : Form) := Form.comp (.alpha f) xs
private def col (i : Nat) (xs : Form) := each (.sel i) xs
private def byKey (i : Nat) (xs ks : Form) :=
  col 1 (pick (bin "member" (.comp (.sel i) (.sel 1)) (.sel 2)) (bin "distr" xs ks))
private def kinds := [Guard.attaches, Guard.references]
private def rows (k : String) (p : Form) := Form.comp (typeF k) p

/-- ⟨db, filed changes⟩. Follow impact through derived predicates,
including both polarities, before deciding whether additive insertion
alone could leave a stale machine. -/
def depends (A : App) (plan : Repair) : Form :=
  if A.ms.isEmpty then .const F else
  let heads := uniq (.comp (tblReadsF plan.impact) (.sel 2))
  let direct := (triggers A).map Prod.fst ++ kinds
  let hit := bin "member" (.prim "id") (.const (atoms direct))
  let attached := if !A.names.contains Guard.references then Form.const F else
    let probes := bin "distl" (.const (.q [.a Guard.references, .n 2])) (.sel 2)
    op "not" (op "null" (bin "app:roles" (.sel 1) probes))
  .comp (.cond (op "null" (pick hit (.sel 2))) attached (.const T)) (.pair (.sel 1) heads)

/-- ⟨db, guard declarations, relevant changed facts, changed transitions⟩.
A declaration edit can change every event for *that* transition. A change
to a witness reaches only events naming its first player, in any role. -/
private def affected (A : App) : Form :=
  let byStep (st : Step) : Form :=
    let arity := ((A.fts.lookup st.k).getD []).length
    let roles := (List.range arity).map fun i => Obj.q [.a st.k, .n (i+1)]
    let refs := op "concat" (.comp Guard.groupsF (.pair (.sel 2) (key st.tr)))
    let players := uniq (col 2 (byKey 1 (.sel 3) refs))
    let probes := op "concat" (each (.prim "distl") (bin "distr" (.const (.q roles)) players))
    let all := Form.comp loadFactsF (.pair (.sel 1) (.const (atoms [st.k])))
    .cond (bin "member" (key st.tr) (.sel 4)) all (bin "app:roles" (.sel 1) probes)
  uniq (catF ((A.ms.flatMap (·.steps)).map byStep))

/-- ⟨db, delta of the first closure, live declarations⟩. A deleted
attachment also names the transition whose condition disappeared. -/
private def reverseEvents (A : App) : Form :=
  let ids := col 2 (rows Guard.references (.sel 2))
  let changed := uniq (col 3 (appendF (rows Guard.attaches (.sel 2))
    (byKey 2 (rows Guard.attaches (.sel 3)) ids)))
  let relevant := byKey 1 (.sel 2) (col 3 (rows Guard.references (.sel 3)))
  let extra := Form.comp (affected A) (listF [.sel 1, .sel 3, .sel 4, .sel 5])
  let none := bin "and" (op "null" (.sel 4)) (op "null" (.sel 5))
  let derived := (triggers A).map Prod.fst |>.filter fun k => (ruleHeads A.S.lv).contains k
  let events := catF (derived.eraseDups.map fun k => rows k (.sel 2))
  .comp (appendF events (.cond none nilF extra))
    (listF [.sel 1, .sel 2, .sel 3, relevant, changed])

/-- Overlay uncommitted changes on a role lookup. A deleted fact
cannot be recovered as evidence from the pre-write database. -/
private def overlay (stored before after : Form) :=
  uniq (appendF (minusF stored before) after)

/-- ⟨db, old, edited⟩. When the declarations change, include previously
unattached references and respect withdrawals in the same transaction. -/
private def withEdits (A : App) (unchanged : Form) : Form :=
  let decls (p : Form) := catF (kinds.map fun k => rows k p)
  let all := Form.comp loadFactsF (.pair (.sel 1) (.const (atoms (kinds.filter A.names.contains))))
  let before := decls (.sel 2)
  let after := decls (.sel 3)
  .cond (op "null" (deltaF before after)) unchanged (overlay all before after)

/-- ⟨db, old, edited, direct subjects, delta⟩. Discover reverse events
through the affected fact types, including derived heads. This slice is
only for discovery. It is never used to decide whether a guard holds. -/
private def discover (A : App) (plan : Repair) : Form :=
  if !A.names.contains Guard.attaches || !A.names.contains Guard.references then withEdits A nilF else
  let read (k : String) (i : Nat) (ids : Form) :=
    bin "app:roles" (.sel 1) (bin "distl" (.const (.q [.a k, .n i])) ids)
  let keys := uniq (.comp (tblReadsF plan.impact) (.sel 5))
  let refs := read Guard.references 2 keys
  let guards := read Guard.attaches 1 (uniq (col 2 (.sel 2)))
  withEdits A (.comp (appendF guards (.sel 2)) (.pair (.sel 1) refs))

/-- ⟨db, old, closed, discovery, subjects, repaired⟩. After extending the
slice to newly discovered event subjects, read the *complete* guard groups
for every transition of every applicable machine. A subject may be filed
under several types and a missing reference still blocks its guard. -/
private def live (A : App) : Form :=
  let types := uniq (col 3 (byKey 2 (rows A.ik (.sel 3)) (.sel 5)))
  let steps (m : Machine) : Form :=
    .cond (bin "member" (key m.ty) (.sel 2)) (.const (atoms (m.steps.map (·.tr)))) nilF
  let ts := uniq (catF (A.ms.map steps))
  let load := Form.comp (Guard.declarationsF A.names) (.pair (.sel 1) ts)
  withEdits A (.comp load (.pair (.sel 1) types))

/-- ⟨db, old, closed, declarations, subjects⟩. The extra witnesses
are inputs to the guard only. Never feed them to repair or persistence. -/
private def evidence (A : App) : Form :=
  let events := uniq (catF ((triggers A).map fun (k, pos) =>
    byKey (pos + 1) (rows k (.sel 3)) (.sel 5)))
  let keys := uniq (col 3 (rows Guard.references (.sel 4)))
  -- ⟨db, old, closed, declarations, events, keys⟩
  let players := op "concat" (each (.prim "tl") (.sel 5))
  let probes := Form.comp (Guard.probesF A.names) (.pair (.sel 6) players)
  let witnesses := overlay (bin "app:roles" (.sel 1) probes)
    (byKey 1 (.sel 2) (.sel 6)) (byKey 1 (.sel 3) (.sel 6))
  .comp (uniq (catF [.sel 4, .sel 5, witnesses])) (listF [.sel 1, .sel 2, .sel 3, .sel 4, events, keys])

/-- ⟨db, old, edited, declarations, subjects, already repaired⟩.
An ordinary step needs only one repair. When there was an earlier
repair, the second calculation starts from its result. -/
private def finish (A : App) (plan : Repair) : Form :=
  let same := op "null" (.sel 5)
  let support := Form.comp (evidence A) (listF [.sel 1, .sel 2, .sel 3, live A, .sel 5])
  let renewed := Form.comp (renewF A) (listF [.sel 3, .sel 5, support])
  let prior := Form.cond (.sel 6) (.sel 3) (.sel 2)
  let next := Form.comp (rederiveF A plan) (.pair prior (.cond same (.sel 3) renewed))
  listF [.sel 1, .sel 2, .cond (bin "and" same (.sel 6)) (.sel 3) next]

/-- ⟨db, old, edited, declarations, direct subjects, reverse events, already repaired⟩.
An event reached through another role can concern a subject absent
from both endpoints of the original change. Read its history and cells
with the same loader, and union only previously unseen rows. -/
private def extend (A : App) (plan : Repair) (focused : Option Form) : Form :=
  let other := minusF (.comp (subjectsF A) (.sel 6)) (.sel 5)
  let read := Form.comp (loadChangeF A plan none focused) (listF [.sel 1, .sel 6, nilF])
  let extra := Form.cond (op "null" other) nilF (minusF read (.sel 2))
  .comp (listF [.sel 1, appendF (.sel 2) (.sel 6), appendF (.sel 3) (.sel 6), .sel 4, .sel 5, .sel 7])
    (listF [.sel 1, .sel 2, .sel 3, .sel 4, appendF (.sel 5) other, extra, .sel 7])

/-- ⟨db, old, revised⟩ to the same without the marks of what the change
entered. A filing the edit took is put back where a fact of the repaired
slice files it, a default that stands again or a derived fact resting on
nothing that went, and what reads it is repaired. -/
private def settle (A : App) (plan : Repair) : Form :=
  let filings := typeF A.ik
  let taken := minusF (.comp filings (.sel 2)) (.sel 3)
  let held := minusF (.sel 4) (minusF (.sel 4) (.comp filings (.comp (fileF A.ik A.fl) (.sel 3))))
  let refiled := Form.comp (rederiveF A plan) (.pair (.sel 1) (appendF (.sel 1) (.sel 2)))
  let revised := Form.comp (.cond (op "null" (.sel 2)) (.sel 1) refiled)
    (.pair (.sel 3) (.cond (op "null" (.sel 4)) (.sel 4) held))
  .comp (listF [.sel 1, .sel 2, .comp (plainF A.dflts) revised]) (listF [.sel 1, .sel 2, .sel 3, taken])

/-- ⟨db, old, additions, withdrawals⟩ to ⟨db, old, revised⟩. -/
def model (A : App) (plan : Repair) (focused : Option Form := none) : Form :=
  let settled (f : Form) := Form.comp (settle A plan) f
  let direct := Form.comp (subjectsF A) (.comp (fileF A.ik A.fl) (appendF (.sel 3) (.sel 4)))
  let edit := listF [.sel 1, .sel 2, editF A, direct]
  let repair := Form.comp (rederiveF A plan) (.pair (.sel 2) (.sel 3))
  if A.ms.isEmpty then settled (.comp (listF [.sel 1, .sel 2, repair]) edit) else
  -- A pre-walk repair is needed only if an edit can change a derived
  -- trigger or a derived witness used by a live guard.
  let heads := ruleHeads A.S.lv
  let events := (eventKeys A.ms).filter heads.contains
  let refs := col 3 (rows Guard.references (.sel 4))
  let needed := appendF (.const (atoms events)) (pick (bin "member" (.prim "id") (.const (atoms heads))) refs)
  -- Keep the edit delta beside the direct subjects. Only a pre-walk
  -- repair can change the delta that selects reverse events.
  let delta := deltaF (.sel 2) (if A.dflts.isEmpty then .sel 3 else .comp (plainF A.dflts) (.sel 3))
  let changed := Form.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, delta]) edit
  let observed := Form.comp (listF [.sel 1, .sel 2, .sel 3, discover A plan, .sel 4, .sel 5]) changed
  let impact := Form.comp (tblReadsF plan.impact) (.sel 6)
  let hits := pick (.prim "member") (bin "distr" needed impact)
  let early := op "not" (op "null" hits)
  let classified := Form.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, early]) observed
  let prepared := listF [.sel 1, .sel 2, .cond (.sel 7) repair (.sel 3), .sel 4, .sel 5, .sel 6, .sel 7]
  let reverse := Form.comp (reverseEvents A) (listF [.sel 1, .cond (.sel 7) delta (.sel 6), .sel 4])
  let expand := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, reverse, .sel 7]
  settled (.comp (finish A plan) (.comp (extend A plan focused) (.comp expand (.comp prepared classified))))

end GuardChange

/-- Over ⟨model, old, delta, db, additions, withdrawals⟩. A new violation
must name either an added player or a withdrawn witness (JoinSlice.changed).
Any witness in the revised slice already discharges that player. For the
remaining identifiers, compare the complete indexed populations before and
after this edit. A returned fact can play several roles, so restrict the
verdict to the identifiers whose evidence we requested. -/
private def mandatoryDeltaF (m : Mandatory) (queries : List String) : Form :=
  let (ps, k, j) := m
  let witness := colF k j
  let players := catF (ps.map fun (f, i) => colF f i)
  let candidates := appendF (.comp players (.sel 5)) (.comp witness (.sel 6))
  let ids := Form.comp (.prim "dedup") (minusF candidates (.comp witness (.sel 1)))
  -- ⟨ids, db, additions, withdrawals⟩. All UNION branches use ?1.
  let ask := catF (queries.map fun sql => .comp (.prim "sqlite:query")
    (listF [.sel 1, .const (.a sql), listF [.sel 2]]))
  let old := Form.comp (.prim "dedup") (.comp (.prim "concat")
    (.comp (.alpha ask) (.comp (.prim "distl") (.pair (.sel 2) (.sel 1)))))
  -- ⟨ids, old, additions, withdrawals⟩
  let revised := Form.comp (.prim "dedup") (appendF (minusF (.sel 2) (.sel 4)) (.sel 3))
  let violations := Form.comp (newViolF (compileMC ps k j)) (.pair revised (.sel 2))
  let exact := Form.comp (.alpha (.sel 1)) (.comp (.filter (.prim "member"))
    (.comp (.prim "distr") (.pair violations (.sel 1))))
  let check := Form.comp exact (listF [.sel 1, old, .sel 3, .sel 4])
  .comp (.cond (.comp (.prim "null") (.sel 1)) (.const (.q [])) check)
    (listF [ids, .sel 4, .sel 5, .sel 6])

/-- Over ⟨model, old, delta, db, additions, withdrawals⟩. A new
participation violation names an instance newly filed under the type, or
one that lost a filing under a subtype or a fact of one of the roles
(MembershipImpact.indexedParticipation). Read each such instance's old
filings and role facts by that instance alone, and compare the test over
them before and after this edit. -/
private def participationDeltaF (S : CSchema) (q : Join.JRule) (ik noun : String)
    (cs : List (String × Nat × Nat)) (subs : List String) (queries : List String) : Form :=
  let players (l : Join.Leg) (i : Nat) (facts : Form) : Form :=
    .comp (.alpha (.sel (i + 2))) (.comp (.filter (Observe.observedF [l])) facts)
  let candidates := catF (players (participationLeg ik noun) 0 (.sel 5) ::
    (subs.map fun s => players (participationLeg ik s) 0 (.sel 6)) ++
      cs.map fun c => players (roleDenied c) c.2.2 (.sel 6))
  let ids := Form.comp (.prim "dedup") candidates
  -- ⟨ids, db, additions, withdrawals⟩. All UNION branches use ?1.
  let ask := catF (queries.map fun sql => .comp (.prim "sqlite:query")
    (listF [.sel 1, .const (.a sql), listF [.sel 2]]))
  let old := Form.comp (.prim "dedup") (.comp (.prim "concat")
    (.comp (.alpha ask) (.comp (.prim "distl") (.pair (.sel 2) (.sel 1)))))
  -- ⟨ids, old, additions, withdrawals⟩
  let revised := Form.comp (.prim "dedup") (appendF (minusF (.sel 2) (.sel 4)) (.sel 3))
  let violations := Form.comp (newViolF (overLits S q (JoinForm.compileJR q))) (.pair revised (.sel 2))
  let named := Form.comp (.prim "member") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))
  let exact := Form.comp (.alpha (.sel 1)) (.comp (.filter named)
    (.comp (.prim "distr") (.pair violations (.sel 1))))
  let check := Form.comp exact (listF [.sel 1, old, .sel 3, .sel 4])
  .comp (.cond (.comp (.prim "null") (.sel 1)) (.const (.q [])) check)
    (listF [ids, .sel 4, .sel 5, .sel 6])

/-- ⟨database, additions, withdrawals⟩ to the verdict on the change and
its guarded delta: ⟨"committed", the facts to put, the facts to drop⟩, or
⟨"refused", the violations⟩. It is only supposed: nothing is stored. -/
def changeF (A : App) (plan : Repair) (source : Option Form := none)
    (focused : Option Form := none) : Form :=
  let read := match source with
    | none => loadChangeF A plan none focused
    | some f => f
  let loaded := listF [.sel 1, read, .sel 2, .sel 3]
  let model := Form.comp (GuardChange.model A plan focused) loaded
  -- ⟨database, the facts to put, the facts to drop, the store's facts, the model⟩
  let delta := listF [.sel 1, .comp diffF (.pair (.sel 3) (.sel 2)), .comp diffF (.pair (.sel 2) (.sel 3)), .sel 2,
    .sel 3]
  -- ⟨that, each constraint's added violations over the model⟩. The delta is closed, so a test
  -- is rechecked only where one of its legs observes a changed fact (Observe.observedAddF_exact).
  let verdict := Observe.newCFWith A.S
    (fun m ordinary => match A.mandatoryQueries.lookup m with
      | none => ordinary
      | some queries => mandatoryDeltaF m queries)
    (fun q ordinary => match A.participationQueries.lookup q, participationOf? A.ik q with
      | some queries, some (noun, cs, subs) => participationDeltaF A.S q A.ik noun cs subs queries
      | _, _ => ordinary)
  let judged := .pair (.prim "id") (.comp verdict (listF [.sel 5, .sel 4,
    .comp (.prim "concat") (.pair (.sel 2) (.sel 3)), .sel 1, .sel 2, .sel 3]))
  let unfit := .comp (.filter (unfitTF A.P)) (.comp (.prim "concat") (.pair (.sel 2) (.sel 3)))
  .cond (.comp (.prim "null") unfit)
    (.comp (.cond (.comp allNullF (.sel 2))
        (listF [.const (.a "committed"), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1)])
        (listF [.const (.a "refused"), .comp (namedF A.ns) (.sel 2)]))
      (.comp judged (.comp delta model)))
    (listF [.const (.a "refused"), listF [listF [.const (.a "fits no fact type"), unfit]]])

/-- ⟨database, additions, withdrawals⟩ to the change made: it is supposed
(app:suppose), and where nothing refuses it its delta is one database
program. No program is run for a refused change. -/
def commitF (A : App) : Form :=
  -- Clear the optional columns before removing the reference. A
  -- compound scheme can declare its columns after instance-of.
  let isRef := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  let drops := if A.independent.isEmpty then Form.prim "app:drop_steps" else
    Form.comp (.prim "app:drop_steps") (.comp (.prim "concat")
      (.pair (.filter (.comp (.prim "not") isRef)) (.filter isRef)))
  let puts := Form.comp (.sel 2) (.sel 2)
  let gone := Form.comp (.sel 3) (.sel 2)
  .comp (.cond (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 2)) (.const (.a "committed"))))
      (listF [.const (.a "committed"), puts, gone, .comp (.prim "sqlite:program") (.pair (.sel 1)
        (.comp (.prim "concat") (.pair (.comp drops gone) (.comp (.prim "app:put_steps") puts))))])
      (.sel 2))
    (.pair (.sel 1) (.prim "app:suppose"))

/-- Route a possible withdrawal straight to the signed path. A denied
leg may be reached indirectly, including through a newly filed type. -/
def needsChangeF (A : App) (plan : Repair) : Form :=
  -- The additive loader uses complete relation reads. Route an insertion
  -- touching an indexed constraint or isolated input through the same
  -- scoped verdict as edits, even when no derivation can withdraw a row.
  let indexed := A.indexedReads
  let checked := plan.impact.filterMap fun (k, hs) => if touch indexed hs then some k else none
  let inputs := (isolatedInputs A).map Prod.fst
  let signed := Form.comp (.prim "or") (.pair (anyOfF (plan.nonmonotone ++ checked ++ inputs)) (.comp (.prim "not")
    (.comp (.prim "null") (subjectsF A))))
  .cond (.comp signed (.sel 2)) (.const T) (GuardChange.depends A plan)

/-- Over a judged write's added violations: whether two facts agree at a
key of a fact type with a default. One of them may be the default, which
yields to what is entered. -/
def heldTwiceF (A : App) : Form :=
  let keys := A.S.ucs.zipIdx.filterMap fun ((k, span), i) =>
    if A.dflts.any (fun d => d.ft == k && d.keys.contains span) then some (Form.sel (i + 1)) else none
  .comp (.prim "not") (.comp (.prim "null") (catF keys))

/-- Exact insertions use app:create_db. Only trust an additive refusal
when the same exactness checks hold. Neither a speculative verdict nor a
partial write escapes when support or an aggregate may have changed. An
insertion the uniqueness of a default refuses is judged as a change. -/
def writeF (A : App) : Form :=
  let filed := Form.comp (fileF A.ik A.fl) (.sel 2)
  let judged := Form.pair (.prim "id") (.comp (.prim "app:create_db") (.pair (.sel 1) filed))
  let signed := Form.comp (.prim "app:change") (listF [.sel 1, .sel 2, .const (.q [])])
  let answer := Form.comp (.sel 1) (.sel 2)
  let verdict := Form.comp (.sel 1) answer
  let unfit := Form.comp (.filter (unfitTF A.P)) (.sel 2)
  let refused := listF [.const (.a "refused"), .comp (namedF A.ns) (.comp (.sel 3) verdict)]
  .cond (.comp (.prim "null") unfit) (.cond (.comp (.prim "app:needs_change") (.pair (.sel 1) filed)) signed
    (.comp (.cond (.comp Sql.checksEmptyF answer)
      (.cond (.comp (.prim "eq") (.pair (.comp (.sel 2) verdict) (.const T)))
        (listF [.const (.a "committed"), .comp (.sel 1) verdict])
        (if A.dflts.isEmpty then refused else
          .cond (.comp (heldTwiceF A) (.comp (.sel 3) verdict)) (.comp signed (.sel 1)) refused))
      (.comp signed (.sel 1))) judged))
    (listF [.const (.a "refused"), listF [listF [.const (.a "fits no fact type"), unfit]]])

/-- assert [facts]: each fact a fact type's name and its values in role order, written in one judged step. -/
def assertF (A : App) : Form := .comp (writeF A) (.pair dbF (argF 1))

/-- A collection and identifier alone say that the instance exists. Use
the same typed fact as filing a role. The checks on that fact determine
whether an identifier alone suffices. -/
def referenceF (A : App) : Form :=
  let names := A.references.flatMap fun n =>
    [n, n.replace " " ""].eraseDups.map fun alias => Obj.q [.a alias, .a n]
  let ix := (keyedP (.q [.n 1, .q names])).getD (.q [])
  .comp (.alpha (listF [.const (.a A.ik), .sel 1, .comp (.sel 2) (.sel 2)]))
    (.comp (.prim "distl") (.pair (.sel 2)
      (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const ix)))))

/-- create [row]: the row's facts written in one judged step. -/
def createF (A : App) : Form :=
  let row := argF 1
  let ref := Form.comp (referenceF A) (.comp (.sel 1) row)
  let name := Form.comp (.sel 1) (.comp (.sel 1) row)
  .cond (.comp (.prim "null") (.comp (.prim "tl") row))
    (.cond (.comp (.prim "null") ref)
      (listF [.const (.a "refused"), listF [listF [.const (.a "no reference population"), name]]])
      (.comp (writeF A) (.pair dbF ref)))
    (.comp (writeF A) (.pair dbF (.comp (rowFactsF A.P) row)))

/-- retract [row]: the row's facts dropped (rowFactsF), or, where the row is its collection and id alone, every fact
of a fact type with a place in which the entity plays a role (playsF), in one step judged over the model the change
leaves; a collection that names no object type refused. -/
def retractF (A : App) : Form :=
  let key := Form.comp (.sel 1) (.sel 3)
  let tops := (keyedP (.q [.n 1, .q (A.pl.tops.map fun (n, t) => .q [.a n, .a t])])).getD (.q [])
  let rows := A.pl.roles.filterMap fun (t, k, i) =>
    if A.P.any (·.1 == k) then some (Obj.q [.a t, .q [.a k, .n i]]) else none
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let names := Form.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) key) (.const tops))
  let bindings := Form.comp (.prim "theta:at_key") (.pair (.sel 2) (.const ix))
  let look := Form.comp (.alpha (.sel 2)) (.comp (.prim "concat") (.comp (.alpha bindings) names))
  let roles := Form.comp (.prim "app:roles") (.pair (.sel 1)
    (.comp (.prim "distr") (.pair look (.comp (.sel 2) key))))
  let drop := if A.references.isEmpty then roles else
    Form.comp (.prim "concat") (.pair roles (.comp (referenceF A) key))
  let entity := .comp (.prim "app:change") (listF [.sel 1, .const (.q []),
    .comp (.filter (.comp (.prim "not") (unfitTF A.P))) drop])
  let noun := .comp (.prim "member") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3)))
    (.const (.q (A.pl.tops.map fun t => .a t.1))))
  .comp (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3)))
      (.cond noun entity (listF [.const (.a "refused"),
        listF [listF [.const (.a "no object type"), .comp (.sel 1) (.comp (.sel 1) (.sel 3))]]]))
      (.comp (.prim "app:change") (listF [.sel 1, .const (.q []), .comp (rowFactsF A.P) (.sel 3)])))
    (listF [dbF, .const (.q []), argF 1])

/-- replace [row]: each fact type the row names, its facts whose first value is the id dropped and the row's fact put
in their place, in one step judged over the model the change leaves. -/
def replaceF (A : App) : Form :=
  let row := Form.comp (rowFactsF A.P) (argF 1)
  let probes := Form.comp (.alpha (.pair (.pair (.sel 1) (.const (.n 1))) (.sel 2)))
    (.comp (.filter (.comp (.prim "not") (unfitTF A.P))) row)
  .comp (.prim "app:change") (listF [dbF, row, .comp (.prim "app:roles") (.pair dbF probes)])

/-! ### orient: what an agent reads first

orient [name] answers the context of an App or a Domain over each Domain in scope: the App's navigable Domains, or the
Domain named, with each Domain one of them reaches. First each instance that is required orientation and stands in no
terminal Status, in each Domain of the scope that one of its most specific types belongs to, as ⟨the Domain,
ObjectTypeInstanceIsRequiredOrientation, the instance, ⟨facts, what get answers of it but that fact⟩⟩; then each
Domain's Description, as ⟨the Domain, the fact type, the text⟩. On the empty name it answers the work: for each type a
machine walked governs, each Status an instance stands in and each a Transition from one of those leads to, in the
machine's order, with how many stand there, each with the events that trigger a Transition it may take; then the facts
the model lacks for that answer, and how many there are.
The forms read the store's cells once, as ⟨⟨the cells keyed by fact type, the cells⟩, x⟩. -/

/-- The fact types orient reads, by name. -/
structure OrientKeys where
  app : String := "AppHasNavigableDomain"
  reach : String := "DomainReachesDomain"
  desc : List String := ["FunctionHasDescription", "DomainHasDescription"]
  req : String := "ObjectTypeInstanceIsRequiredOrientation"
  inst : String := "ObjectTypeInstanceIsInstanceOfObjectType"
  sub : String := "ObjectTypeIsSubtypeOfObjectType"
  dom : String := "FunctionBelongsToDomain"
  cur : String := "ObjectTypeInstanceIsCurrentlyInStatus"
  term : String := "StatusIsTerminalInStateMachineDefinition"
  gov : String := "StateMachineDefinitionIsForObjectType"
  initial : String := "StatusIsInitialInStateMachineDefinition"
  trDef : String := "TransitionIsDefinedInStateMachineDefinition"
  label : String := "TransitionHasEventLabel"
  may : String := "ObjectTypeInstanceMayTakeTransition"
  trig : String := "TransitionIsTriggeredByEventType"

/-- Over ⟨⟨keyed cells, cells⟩, x⟩: the rows the store holds of a fact type, none where it holds no such fact type. -/
def rowsF (held : List String) (n : String) : Form :=
  if held.contains n then
    .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key") (.pair (.const (.a n)) (.comp (.sel 1) (.sel 1)))))
  else .const (.q [])

/-- Over ⟨T, v⟩: the rows of a fact type whose column j is v. -/
def whereF (held : List String) (n : String) (j : Nat) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "eq") (.pair (.comp (.sel j) (.sel 1)) (.sel 2))))
    (.comp (.prim "distr") (.pair (rowsF held n) (.sel 2))))

/-- Over ⟨T, vs⟩: the rows of a fact type whose column j is one of vs. -/
def amongF (held : List String) (n : String) (j : Nat) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.comp (.sel j) (.sel 1)) (.sel 2))))
    (.comp (.prim "distr") (.pair (rowsF held n) (.sel 2))))

/-- Over ⟨T, xs⟩: g over ⟨T, x⟩ for each x. -/
def eachF (g : Form) : Form := .comp (.alpha g) (.prim "distl")

/-- Over ⟨T, name⟩: an App's navigable Domains, or the name alone where it names no App. -/
def domainsF (held : List String) (k : OrientKeys) : Form :=
  .cond (.comp (.prim "member") (.pair (.sel 2) (.comp (.alpha (.sel 1)) (rowsF held k.app))))
    (.comp (.alpha (.sel 2)) (whereF held k.app 1)) (listF [.sel 2])

/-- Over ⟨T, name⟩: the scope, each Domain of the name and each Domain one of them reaches, each once. -/
def scopeF (held : List String) (k : OrientKeys) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.comp (eachF (.comp (.prim "apndl")
    (.pair (.sel 2) (.comp (.alpha (.sel 2)) (whereF held k.reach 1))))) (.pair (.sel 1) (domainsF held k))))

/-- Over ⟨T, scope⟩: each Domain's Description, ⟨the Domain, the fact type, the text⟩. -/
def descF (held : List String) (k : OrientKeys) : Form :=
  .comp (.prim "concat") (eachF (.comp (.prim "concat") (listF (k.desc.map fun d =>
    .comp (.alpha (listF [.sel 1, .const (.a d), .sel 2])) (whereF held d 1)))))

/-- Over ⟨T, x⟩: the instances that are required orientation, less those currently in a Status terminal in a
machine. -/
def liveF (held : List String) (k : OrientKeys) : Form :=
  .comp diffF (.pair (.comp (.alpha (.sel 1)) (rowsF held k.req))
    (.comp (.alpha (.sel 1)) (.comp (amongF held k.cur 2)
      (.pair (.sel 1) (.comp (.alpha (.sel 1)) (rowsF held k.term))))))

/-- Over ⟨T, instance⟩: the instance's most specific types, its types less each that another of them is a subtype
of. -/
def mostF (held : List String) (k : OrientKeys) : Form :=
  let types := .comp (.alpha (.sel 2)) (whereF held k.inst 1)
  let most := .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.comp (.prim "member")
    (.pair (.sel 1) (.sel 2))))) (.comp (.prim "distr")
      (.pair (.sel 2) (.comp (.alpha (.sel 2)) (amongF held k.sub 1)))))
  .comp most (.pair (.sel 1) types)

/-- Over ⟨T, instance, scope⟩: a row for each Domain of the scope one of the instance's most specific types belongs
to. -/
def reqRowF (held : List String) (k : OrientKeys) : Form :=
  let doms := .comp (.alpha (.sel 2)) (.comp (amongF held k.dom 1)
    (.pair (.sel 1) (.comp (mostF held k) (.pair (.sel 1) (.sel 2)))))
  let inScope := .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.sel 2))))
    (.comp (.prim "distr") (.pair doms (.sel 3))))
  let facts := .pair (.const (.a "facts")) (.comp (.filter (.comp (.prim "not") (.comp (.prim "eq")
    (.pair (.sel 1) (.const (.a k.req)))))) (.comp namesIdF (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
  .comp (.alpha (listF [.sel 1, .const (.a k.req), .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)]))
    (.comp (.prim "distr") (.pair inScope (.pair (.sel 2) facts)))

/-- Over ⟨T, scope⟩: the required orientation of the scope. -/
def reqRowsF (held : List String) (k : OrientKeys) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (reqRowF held k)
      (listF [.comp (.sel 1) (.sel 2), .sel 1, .comp (.sel 2) (.sel 2)])))
    (.comp (.prim "distr") (.pair (liveF held k) (.prim "id"))))

/-- The first n members of a list, or all of them where it has fewer. -/
def takeF (n : Nat) : Form :=
  .comp (.sel 1) (.comp (.iter n (.cond (.comp (.prim "null") (.sel 2)) (.prim "id")
    (.pair (.comp (.prim "concat") (.pair (.sel 1) (listF [.comp (.sel 1) (.sel 2)]))) (.comp (.prim "tl") (.sel 2)))))
    (.pair (.const (.q [])) (.prim "id")))

/-- A machine's Statuses in its own order: the initial Status, then each Status a Transition out of one placed leads
to, then any Status its Transitions name that those do not reach, the Statuses no Transition leaves last. -/
def statusOrder (m : Machine) : List String := Id.run do
  let all := ([m.start] ++ m.steps.flatMap fun s => [s.src, s.dst]).eraseDups
  let mut out := [m.start]
  for _ in [0:all.length] do
    let next := ((m.steps.filter fun s => out.contains s.src && !out.contains s.dst).map (·.dst)).eraseDups
    if next.isEmpty then break
    out := out ++ next
  let placed := out ++ all.filter (!out.contains ·)
  let leaves := placed.filter fun x => !m.steps.any (·.src == x)
  return placed.filter (!leaves.contains ·) ++ leaves

/-- The board's machines: for each machine walked, ⟨its type, each of its Statuses in its order with the Statuses a
Transition into it leaves⟩. -/
def boardTbl (ms : List Machine) : Obj :=
  .q (ms.map fun m => .q [.a m.ty, .q ((statusOrder m).map fun s =>
    .q [.a s, .q (((m.steps.filter (·.dst == s)).map (·.src)).eraseDups.map .a)])])

/-- Over ⟨T, x⟩: the machines of the types the store's Apps navigate, ⟨machine, type⟩ each: those of the types that
belong to a Domain an App navigates, or every machine where the store holds no App. -/
def governedF (held : List String) (k : OrientKeys) : Form :=
  let navs := .comp (.alpha (.sel 2)) (rowsF held k.app)
  let types := .comp (.alpha (.sel 1)) (.comp (amongF held k.dom 2) (.pair (.sel 1) navs))
  .cond (.comp (.prim "null") navs) (rowsF held k.gov)
    (.comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
      (.comp (.prim "distr") (.pair (rowsF held k.gov) types))))

/-- Over ⟨T, x⟩: the work, for each governed type a machine walked is for, a row for each Status an instance of it
stands in and each Status a Transition from one of those leads to, in the machine's order (statusOrder): the type, the
Status, how many stand there and fifty of them, each with the event types that trigger a Transition it may take, the
rows with such an instance first. Then what the model lacks for that answer, fifty of the facts and how many there
are: Status is initial in State Machine Definition, of each governed machine with none, and Transition has Event
Label, of each Transition defined in one with none. -/
def workF (A : App) (k : OrientKeys) : Form :=
  let held := A.names
  -- over ⟨T, x⟩: the governed types, those that belong to a Domain an App navigates, or each where the store holds
  -- no App; and the board's machines of those types, ⟨type, statuses⟩ each
  let navs := .comp (.alpha (.sel 2)) (rowsF held k.app)
  let types := .cond (.comp (.prim "null") navs) (.const (.q (A.ms.map fun m => .a m.ty)))
    (.comp (.alpha (.sel 1)) (.comp (amongF held k.dom 2) (.pair (.sel 1) navs)))
  let kept := .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member")
    (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))) (.comp (.prim "distr") (.pair (.const (boardTbl A.ms)) types)))
  -- over ⟨T, ⟨type, statuses⟩⟩: ⟨T, type, each instance of the type with the Status it stands in, the Statuses those
  -- stand in, statuses⟩
  let ofType := .comp (.alpha (.sel 1)) (.comp (whereF held k.inst 2) (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))
  let ctx := .comp (listF [.sel 1, .sel 2, .sel 3, .comp (.prim "dedup") (.comp (.alpha (.sel 2)) (.sel 3)), .sel 4])
    (listF [.sel 1, .comp (.sel 1) (.sel 2), .comp (amongF held k.cur 1) (.pair (.sel 1) ofType),
      .comp (.sel 2) (.sel 2)])
  -- over ⟨⟨status, sources⟩, Statuses stood in⟩: whether an instance stands in the Status or in a Status a Transition
  -- into it leaves
  let shown := .comp (.prim "not") (.comp (.prim "and") (.pair
    (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))
    (.comp (.prim "null") (.comp (.filter (.prim "member"))
      (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))))
  -- over ⟨T, instance⟩: the instance with the event types that trigger a Transition it may take
  let acts := listF [listF [.const (.a "id"), .sel 2], listF [.const (.a "actions"), .comp (.prim "dedup")
    (.comp (.alpha (.sel 2)) (.comp (amongF held k.trig 1) (.pair (.sel 1)
      (.comp (.alpha (.sel 2)) (whereF held k.may 1)))))]]
  -- over ⟨status, ctx⟩: the instances that stand in the Status, and its row
  let there := .comp (.alpha (.comp (.sel 1) (.sel 1))) (.comp (.filter (.comp (.prim "eq")
    (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))) (.comp (.prim "distr") (.pair (.comp (.sel 3) (.sel 2)) (.sel 1))))
  let row := listF [listF [.const (.a "type"), .comp (.sel 2) (.sel 2)], listF [.const (.a "status"), .sel 1],
    listF [.const (.a "count"), .comp (.prim "length") there],
    listF [.const (.a "instances"), .comp (eachF acts) (.pair (.comp (.sel 1) (.sel 2)) (.comp (takeF 50) there))]]
  let rows := .comp (.alpha row) (.comp (.prim "distr") (.pair (.comp (.alpha (.comp (.sel 1) (.sel 1)))
    (.comp (.filter shown) (.comp (.prim "distr") (.pair (.sel 5) (.sel 4))))) (.prim "id")))
  -- over a row: whether an instance of it may take a Transition; the rows with one first
  let acting := .comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.comp (.prim "not")
    (.comp (.prim "null") (.comp (.sel 2) (.sel 2))))) (.comp (.sel 2) (.sel 4))))
  let work := .comp (.prim "concat") (.comp (.pair (.filter acting) (.filter (.comp (.prim "not") acting)))
    (.comp (.prim "concat") (.comp (eachF (.comp rows ctx)) (.pair (.sel 1) kept))))
  -- over ⟨T, ⟨machine, type⟩⟩: the facts the model lacks for the machine's rows
  let gap (ft : String) (ty of : Form) : Form := listF [listF [.const (.a "type"), ty],
    listF [.const (.a "fact type"), .const (.a ft)], listF [.const (.a "of"), of]]
  let mT := .pair (.sel 1) (.comp (.sel 1) (.sel 2))
  let noStart := .cond (.comp (.prim "null") (.comp (whereF held k.initial 2) mT))
    (listF [gap "Status is initial in State Machine Definition" (.comp (.sel 2) (.sel 2)) (.comp (.sel 1) (.sel 2))])
    (.const (.q []))
  let unlabelled := .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "member")))
    (.comp (.prim "distr") (.pair (.comp (.alpha (.sel 1)) (.comp (whereF held k.trDef 2) mT))
      (.comp (.alpha (.sel 1)) (rowsF held k.label)))))
  let unlabelledRows := .comp (.alpha (gap "Transition has Event Label" (.comp (.sel 2) (.comp (.sel 2) (.sel 2)))
    (.sel 1))) (.comp (.prim "distr") (.pair unlabelled (.prim "id")))
  let missing := .comp (.prim "dedup") (.comp (.prim "concat") (.comp (eachF (.comp (.prim "concat")
    (.pair noStart unlabelledRows))) (.pair (.sel 1) (governedF held k))))
  listF [listF [.const (.a "work"), work], listF [.const (.a "missing"), .comp (takeF 50) missing],
    listF [.const (.a "missing count"), .comp (.prim "length") missing]]

/-- orient [name]: the required orientation and the Descriptions of the name's scope, or the work on the empty
name. -/
def orientF (A : App) (k : OrientKeys) : Form :=
  .comp (.cond (.comp (.prim "eq") (.pair (.sel 2) (.const (.a ""))))
      (workF A k)
      (.comp (.prim "concat") (.comp (.pair (reqRowsF A.names k) (descF A.names k))
        (.pair (.sel 1) (scopeF A.names k)))))
    (.pair (.comp (.pair Ask.keyedF (.prim "id")) (cellsF A.names)) (argF 1))

/-- Over ⟨database, subject⟩ ask the same bound role reader as a signed write.
The selected relations all have the subject in the first conceptual role. -/
def subjectProbesF (ks : List String) : Form :=
  listF (ks.map fun k => .pair (.const (.q [.a k, .n 1])) (.sel 2))

def subjectRowsF (ks : List String) : Form :=
  .comp (.prim "app:roles") (.pair (.sel 1) (subjectProbesF ks))

/-- Order just the offered controls by transition identifier. The menu is
independent of the storage index used to fetch them. The walk keeps its
machine order. -/
def orderActionsF : Form :=
  .comp (.alpha (.sel 2)) (.comp (.prim "rmap:msort")
    (.alpha (.pair (.comp (.sel 2) (.sel 1)) (.prim "id"))))

/-- actions [id]: each Transition the instance may take where it stands, with the fact type whose fact naming the
instance fires it, the position of the role the instance plays there, and the Status it leads to. -/
def actionsIn (names : List String) (ms : List Machine) (k : OrientKeys) : Form :=
  let tbl : Obj := (keyedP (.q [.n 1, .q (ms.flatMap fun m => m.steps.map fun st =>
    .q [.a st.tr, .a st.k, .n st.pos, .a st.dst])])).getD (.q [])
  let held := [k.may].filter names.contains
  let possible := Form.comp (.alpha (.sel 3)) (.comp (subjectRowsF held) (.pair dbF (argF 1)))
  -- Read-only recovery returns no submit addresses. Its candidates come
  -- from the structural forecast and use the same guard as a live menu.
  let routes := Form.comp (.prim "concat") (.comp (.alpha
    (.comp (.prim "theta:at_key") (.pair (.prim "id") (.const tbl)))) (.sel 3))
  let guardRows := Form.comp (Guard.declarationsF names) (.pair (.sel 1) (.sel 3))
  -- ⟨⟨database, subject, declarations⟩, route⟩
  let eligible := Form.comp (Guard.offeredF names) (listF [.comp (.sel 1) (.sel 1),
    .comp (.sel 3) (.sel 1), .comp (.sel 1) (.sel 2),
    .pair (.comp (.sel 2) (.sel 2)) (.comp (.sel 2) (.sel 1))])
  let button := Form.comp (listF [listF [.const (.a "transition"), .sel 1],
      listF [.const (.a "fact type"), .sel 2], listF [.const (.a "role"), .sel 3],
      listF [.const (.a "to"), .sel 4]]) (.sel 2)
  let candidates := Form.comp (.prim "distl") (.pair (listF [.sel 1, .sel 2, guardRows]) routes)
  .comp orderActionsF (.comp (.alpha button) (.comp (.filter eligible)
    (.comp candidates (listF [dbF, argF 1, possible]))))

def actionsF (A : App) (k : OrientKeys) : Form := actionsIn A.names A.ms k

/-- ⟨xs, ys⟩ to the xs whose key is no y's key: diffF with facts told apart by a key and not by themselves. -/
def diffByF (key : Form) : Form :=
  let keyed : Form := .alpha (.pair key (.prim "id"))
  .comp (.alpha (.comp (.sel 2) (.sel 1))) (.comp (.filter (.comp (.prim "not")
      (.comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))))
    (.comp (.prim "distr") (.pair (.comp keyed (.sel 1))
      (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.comp keyed (.sel 2)))))))

/-- A fact to its place: the fact with each value of a role whose player is stored through a Function replaced by one
mark, where some role's is. Such a value is sealed, and its ciphertext differs with the key and the iv it was sealed
under, so a fact is told apart from another by where the value stands and not by the value. -/
def placeF (A : App) : Option Form :=
  let places := A.fts.filterMap fun (k, ns) =>
    let ps := (ns.mapIdx fun i n => (i, n)).filterMap fun (i, n) => if A.sealed.contains n then some i else none
    if ps.isEmpty then none else some (k, ns.length, ps)
  if places.isEmpty then none else some (places.foldr (fun (k, n, ps) rest =>
    .cond (.comp (.prim "eq") (.pair (.sel 1) (.const (.a k))))
      (listF (.sel 1 :: (List.range n).map fun i => if ps.contains i then .const (.a "⟦sealed⟧") else .sel (i + 2)))
      rest) (.prim "id"))

/-- facts: the facts written to the store since it was built, its entered facts (enteredF) less the model of those
its readings say (app:said), each a fact type and one value for each of its roles, as assert takes them; what a
compile carries from a store into the store it builds. A fact with a sealed value is one the readings say where they
say one in its place (placeF), so a secret the .env changes, or a key the host changes, is not carried. -/
def factsVerbF (A : App) : Form :=
  let both : Form := .pair (.comp (enteredF A) (.comp (factsF A.names) dbF))
    (.comp (.prim "app:model") (.prim "app:said"))
  match placeF A with
  | some p => .comp (diffByF p) both
  | none => .comp diffF both

/-- ask [tests]: each population of the store, a fact type with its rows, that passes every test ⟨i, value⟩, its name
(i 1) or its rows (i 2) equal to the value. Where a test names populations by name, those are the ones read. -/
def askF (names : List String) : Form :=
  let tests := argF 1
  let byName : Form := .comp (.prim "eq") (.pair (.sel 1) (.const (.a "1")))
  let named : Form := .comp (.filter (.comp (.prim "member") (.pair (.prim "id") (.const (.q (names.map .a))))))
    (.comp (.alpha (.sel 2)) (.comp (.filter byName) tests))
  let pops : Form := .comp (.prim "app:load") (.pair dbF
    (.cond (.comp (.prim "null") named) (.const (.q (names.map .a))) named))
  -- over ⟨population, test⟩: whether the part of the population the test names equals its value
  let pass : Form := .cond (.comp byName (.sel 2))
    (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 2))))
    (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 2) (.sel 2))))
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "null")
      (.comp (.filter (.comp (.prim "not") pass)) (.prim "distl"))))
    (.comp (.prim "distr") (.pair pops tests)))

/-- validate: each violation of a constraint the store holds at rest, beside the constraint's name, as a write it
refuses lists them: the violations over the store's facts that hold over none (checkAllF), each violation once. ik is
the fact type the constraints read by the value of its second role. -/
def validateIn (s : CSchema) (ik : String) (names ns : List String) : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.prim "dedup") (.sel 2)))) (.comp (namedF ns) (.comp (checkAllF s ik)
    (.comp (heldF ik) (cellsF names))))

def validateF (A : App) : Form := validateIn A.S A.ik A.names A.ns

/-- verify: T where the store holds no violation (validateF) and is the model of its entered facts (modelF), no fact
of either missing from the other. -/
def verifyF (A : App) : Form :=
  -- over the call: ⟨the store's facts, the model of its entered facts⟩
  let both : Form := .comp (.pair (.prim "id") (.comp (modelF A) (enteredF A))) (.comp (factsF A.names) dbF)
  -- Reconstruct once for both directions of set equality.
  .comp (.prim "and") (.pair (.comp (.prim "null") (validateF A))
    (.comp (.comp (.prim "null") (deltaF (.sel 1) (.sel 2))) both))

/-- rmap: each table of the store's map with its columns and its key's columns: an object type's table with a column
for each fact type it absorbs, and each fact type's own table with a column for each role. -/
def rmapIn (tabs : Bootstrap.Tables) : Form :=
  .const (.q (tabs.map fun (n, cs, ks) => .q [.a n, .q (cs.map .a), .q (ks.map .a)]))

def rmapF (A : App) : Form := rmapIn A.tabs

/-- A collection and the successive roles its links fix. The same paths
drive both the advertised patterns and the executable resources. -/
def navPaths (n : String) (cs ks : List String) : List (List String × String) :=
  if cs.head? == some n && ks == [n] then [([], "collection"), ([n], "item")]
  else (List.range (cs.length + 1)).map fun i =>
    (cs.take i, if i == 0 then "collection" else if i == cs.length then "fact" else "prefix")

/-- nav: the navigation map the store's map generates, each pattern with its table and what it answers. -/
def navRows (tabs : List (String × List String × List String)) : List (List String) :=
  tabs.flatMap fun (n, cs, ks) =>
    (navPaths n cs ks).map fun (fixed, kind) =>
      ["/" ++ n ++ String.join (fixed.map fun c => s!"/\{{c}}"), n, kind]

def navIn (tabs : Bootstrap.Tables) : Form :=
  .const (.q ((navRows tabs).map fun row => .q (row.map .a)))

def navF (A : App) : Form := navIn A.tabs

/-- describe [name]: the stored declaration of one fact type, grouped by relation, with links
⟨verb, arguments⟩. Follow role identity to the player and spans, and reading identity to the
words and explicit positions. The empty name lists links to the declarations in the store. -/
def describeIn (names : List String) (canCheck : Bool) (targets : List String := []) : Form :=
  let text := Bootstrap.textOf
  let held := [hasRole, playedBy, hasReading, text, isPrimary, atPos, spans, classified, modality,
    Bootstrap.mode, Bootstrap.argLength, Bootstrap.sequenceNo, Bootstrap.spanPos, Bootstrap.negated,
    Bootstrap.hasRange, Bootstrap.independent, Bootstrap.impliesMandatory].filter names.contains
  let group (k : String) (rows : Form) : Form := .pair (.const (.a k)) rows
  let ids (j : Nat) (rows : Form) : Form := .comp (.prim "dedup") (.comp (.alpha (.sel j)) rows)
  let links (verb : String) (names : Form) : Form :=
    .comp (.alpha (group verb (listF [.prim "id"]))) names
  -- Over ⟨T, name⟩, load only the metamodel relations. Never enumerate the named fact type's population.
  let index := listF [group "links" (.comp (.prim "apndl")
    (.pair (.const (.q [.a "declarations", .q []])) (links "describe" (ids 1 (rowsF held hasRole)))))]
  let members := listF [.sel 1, whereF held hasRole 1, whereF held hasReading 1, .sel 2]
  -- Over ⟨T, roles, readings, name⟩, then ⟨T, roles, readings, spans, name⟩.
  let matching (ft : String) (j : Nat) (vs : Form) : Form := .comp (amongF held ft j) (.pair (.sel 1) vs)
  let roles := ids 2 (.sel 2)
  let readings := ids 2 (.sel 3)
  let constraints := ids 1 (.sel 4)
  -- "Constraint spans Role" is objectified by the two identities together.
  let spanIds := Form.comp (.alpha (.comp (.prim "implode") (.pair (.const (.a ".")) (.prim "id")))) (.sel 4)
  let ranges := matching Bootstrap.hasRange 1 spanIds
  let withSpans := listF [.sel 1, .sel 2, .sel 3, matching spans 2 roles, .sel 4]
  let preview := Form.cond (.comp (.prim "member") (.pair (.sel 5) (.const (.q (targets.map .a)))))
    (listF [group "consequences" (listF [.sel 5, .const (.q [])])]) (.const (.q []))
  let detail := listF [
    group hasRole (.sel 2), group playedBy (matching playedBy 2 roles),
    group Bootstrap.independent (matching Bootstrap.independent 1 (ids 1 (matching playedBy 2 roles))),
    group Bootstrap.impliesMandatory (matching Bootstrap.impliesMandatory 2 constraints),
    group hasReading (.sel 3), group text (matching text 1 readings),
    group isPrimary (matching isPrimary 1 readings), group atPos (matching atPos 3 readings),
    group spans (.sel 4), group classified (matching classified 1 constraints),
    group modality (matching modality 1 constraints),
    group Bootstrap.mode (matching Bootstrap.mode 1 (listF [.sel 5])),
    group Bootstrap.argLength (matching Bootstrap.argLength 1 constraints),
    group Bootstrap.sequenceNo (matching Bootstrap.sequenceNo 1 spanIds),
    group Bootstrap.spanPos (matching Bootstrap.spanPos 1 spanIds),
    group Bootstrap.negated (matching Bootstrap.negated 1 spanIds),
    group Bootstrap.hasRange ranges,
    group "links" (.comp (.prim "concat") (listF [preview,
      links (if canCheck then "synthesize" else "get") roles, links "get" readings,
      links "get" (ids 2 ranges),
      links (if canCheck then "synthesize" else "get") constraints]))]
  let one := Form.comp (.cond (.comp (.prim "null") (.sel 2)) (.const (.q [])) (.comp detail withSpans)) members
  .comp (.cond (.comp (.prim "eq") (.pair (.sel 2) (.const (.a "")))) index one)
    (.pair (.comp (.pair Ask.keyedF (.prim "id")) (cellsF held)) (argF 1))

def targetsOf (m : Bootstrap.Model) := (m.implications.map (·.rule.head)).eraseDups

/-- A single forward step for the comparisons targeting this fact type.
Use exactly the same missing facts in both cases. The caller supplies the
entire example population, so the preview reads and writes no store rows. -/
def consequencesF (m : Bootstrap.Model) : Form :=
  let steps := m.implications.map fun a =>
    let matchesHead := Form.comp (.prim "eq") (.pair (argF 1) (.const (.a a.rule.head)))
    let missing := Form.comp (Bootstrap.missingF a.rule) (argF 2)
    let action := if a.fills m.modes then "fill" else "check"
    Form.cond matchesHead (listF [listF [.const (.a a.name), .const (.a action), missing]]) (.const (.q []))
  .comp (.prim "concat") (listF steps)

/-- derive: the facts the store's model derives over its entered facts: the filings of each instance, the Status each
stands in and what the rules derive (modelF), each a fact type with one value for each of its roles. -/
def deriveF (A : App) : Form :=
  .comp (.comp diffF (.pair (modelF A) (.prim "id"))) (.comp (enteredF A) (.comp (factsF A.names) dbF))

/-- schema: each table of the store's map with its columns, its key's columns and its rows. -/
def schemaF (A : App) : Form :=
  listF (A.tabs.map fun (n, cs, ks) => listF [.const (.a n), .const (.q (cs.map .a)), .const (.q (ks.map .a)),
    .comp (.prim "sqlite:query") (listF [dbF, .const (.a s!"SELECT * FROM {Sql.quote n}"), .const (.q [])])])

/-- propose: each fact type's descriptor, by name in order: its name, its players, the roles of each uniqueness
constraint over it, the roles each object of a player must play there, each role counted from 1, and its rows: the
store's cells keyed by name (theta:keyed), each fact type's found by its key. -/
def proposeF (A : App) : Form :=
  let num (i : Nat) : Obj := .a (toString (i + 1))
  let rows (k : String) : Form :=
    if A.names.contains k then
      .comp (.cond (.comp (.prim "null") (.prim "id")) (.const (.q [])) (.comp (.sel 2) (.sel 1)))
        (.comp (.prim "theta:at_key") (.pair (.const (.a k)) (.prim "id")))
    else .const (.q [])
  .comp (listF ((A.fts.toArray.qsort (fun a b => decide (a.1 < b.1))).toList.map fun (k, ps) =>
    let ucs := (A.S.ucs.filter (·.1 == k)).map fun u => Obj.q (u.2.map num)
    let mand := ((A.S.mcs.filter (·.2.1 == k)).map (·.2.2)).eraseDups
    listF [.const (.a k), .const (.q (ps.map .a)), .const (.q ucs), .const (.q (mand.map num)), rows k]))
    (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (cellsF A.names)))

/-- Over ⟨the store's cells of some fact types, a name⟩, each of those fact types with its rows whose first value is
the name, those with none left out. -/
def firstIsF : Form :=
  let mine : Form := .pair (.comp (.sel 1) (.sel 1)) (.comp (.alpha (.sel 1))
    (.comp (.filter (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))
      (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2)))) (.comp (.alpha mine) (.prim "distr"))

/-- tutor [name]: the verbalization pattern of that name, each fact type of its family, form, example and note with
its row; a name that is no pattern's answers each pattern's name. -/
def tutorF (A : App) : Form :=
  let ks := ["VerbalizationPatternIsInPatternFamily", "VerbalizationPatternHasPatternForm",
    "VerbalizationPatternHasPatternExample", "VerbalizationPatternHasPatternNote"].filter A.names.contains
  let found : Form := .comp firstIsF (.pair (cellsF ks) (argF 1))
  let all : Form := .comp (.prim "dedup") (.comp (.alpha (.sel 1)) (.comp (.prim "concat") (.comp (.alpha (.sel 2))
    (cellsF (ks.filter (· == "VerbalizationPatternHasPatternForm"))))))
  .comp (.cond (.comp (.prim "null") (.sel 1)) (.sel 2) (.sel 1)) (.pair found all)

/-! ### The verbalization patterns as prompts and a skill

The FORML 2 patterns a reading is written in are facts of the metamodel (verbalization.md), so their texts are composed
once, when the readings are read, and served as constants: each pattern a prompt, and all of them one skill, readings,
a resource whose description says to load it before a reading is written, changed or reviewed. -/

/-- The verbalization patterns the facts state, each with its family, form, example and note, in the order their forms
are stated. -/
def patternsOf (P : List Fact) : List (String × String × String × String × String) :=
  let col (k n : String) : String := ((P.find? fun f => f.1 == k && f.2.head? == some n).bind (·.2[1]?)).getD ""
  let names := ((P.filter (·.1 == "VerbalizationPatternHasPatternForm")).filterMap (·.2.head?)).eraseDups
  names.map fun n => (n, col "VerbalizationPatternIsInPatternFamily" n, col "VerbalizationPatternHasPatternForm" n,
    col "VerbalizationPatternHasPatternExample" n, col "VerbalizationPatternHasPatternNote" n)

/-- A pattern as tutor teaches it in one sentence: its name and family, its form, an example and a note. -/
def patternText : String × String × String × String × String → String
  | (n, f, fm, ex, nt) => s!"PATTERN {n} [{f}]: {fm}" ++ (if ex.isEmpty then "" else s!" | EXAMPLE: {ex}") ++
    (if nt.isEmpty then "" else s!" | NOTE: {nt}")

/-- Each pattern as a prompt: its name, its description (its family and form) and its text. -/
def promptsOf (P : List Fact) : Obj :=
  .q ((patternsOf P).map fun p => .q [.a p.1, .a s!"{p.2.1}: {p.2.2.1}", .a (patternText p)])

/-- The readings skill: its uri, name, description and MIME type, and its text, a YAML header naming it and giving its
description, then a section for each family, its patterns one to a line. None where the facts state no pattern. -/
def skillsOf (P : List Fact) : Obj :=
  let ps := patternsOf P
  let fams := (ps.map (·.2.1)).eraseDups.toArray.qsort (· < ·) |>.toList
  let desc := "MUST load BEFORE writing, changing or reviewing any AREST reading, a FORML 2 sentence in a readings " ++
    "file or one sent through a verb. The FORML 2 verbalization patterns after Halpin and Curland, each with its " ++
    s!"form, an example and a note, in the families {", ".intercalate fams}."
  let text := s!"---\nname: readings\ndescription: {desc}\n---\n\n# AREST readings\n\n" ++
    "Say each reading in one of these forms, its object types and predicates those the readings declare, and a " ++
    "constraint in a reading of the fact type it constrains. A sentence in no form is not read. Each line is one " ++
    "pattern as the tutor verb and this server's prompts teach it: its name and family, its form, an example and a " ++
    "note. A, B and C stand for object types, R and S for predicates, N for a name.\n\n" ++
    "\n".intercalate (fams.map fun f => s!"## {f}\n\n" ++
      String.join ((ps.filter (·.2.1 == f)).map fun p => s!"- {patternText p}\n"))
  if ps.isEmpty then .q [] else .q [.q [.a "skill://readings/SKILL.md", .a "readings", .a desc, .a "text/markdown",
    .a text]]

/-! ### An entity spoken and checked -/

/-- Over ⟨a constraint's violations, an id⟩, those that name the id, by the shape its violations have: an object (0, a
mandatory's), a fact (1, a membership test's or a join subset's) or a pair of value lists (2, a uniqueness's). -/
def namingF (shape : Nat) : Form :=
  let names : Form := match shape with
    | 0 => .comp (.prim "eq") (.pair (.sel 1) (.sel 2))
    | 1 => .comp (.prim "member") (.pair (.sel 2) (.sel 1))
    | _ => .comp (.prim "member") (.pair (.sel 2) (.comp (.prim "concat") (.sel 1)))
  .comp (.alpha (.sel 1)) (.comp (.filter names) (.prim "distr"))

/-- Over ⟨each constraint's violations in the order checkAllF lists them, an id⟩, each constraint's that name the id. -/
def namingAllF (S : CSchema) : Form :=
  let shapes := S.ucs.map (fun _ => 2) ++ S.mcs.map (fun _ => 0) ++ S.tests.map (fun _ => 1) ++
    S.xucs.map (fun _ => 2) ++ S.subs.map fun _ => 1
  listF (shapes.mapIdx fun i k => .comp (namingF k) (.pair (.comp (.sel (i + 1)) (.sel 1)) (.sel 2)))

/-- Over ⟨a row, its fact type's reading as Says keeps it, …⟩, the row spoken in the reading: the words before its
first role, each value with the words after it, and the words after the last, those that are empty left out; a row of
more than n values answers none. -/
def sayRowF (n : Nat) : Form :=
  let tm (k : Nat) : Form := .comp (.sel k) (.sel 2)
  let one (m : Nat) : Form := listF ([tm 2] ++ (List.range m).flatMap (fun j => [.comp (.sel (j + 1)) (.sel 1)] ++
      (if j + 1 < m then [.comp (.sel (j + 1)) (tm 3)] else [])) ++ [tm 4])
  let pick := (List.range n).foldr (fun m rest => .cond (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 1))
      (.const (.n (m + 1))))) (one (m + 1)) rest) (.const (.q []))
  .comp (.filter (.comp (.prim "not") (.comp (.prim "eq") (.pair (.prim "id") (.const (.a "")))))) pick

/-- Over ⟨a row, its fact type's reading as Says keeps it, an id⟩, the player of each of the first n roles the id
fills. -/
def fillsF (n : Nat) : Form :=
  .comp (.prim "concat") (listF ((List.range n).map fun j =>
    .cond (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 1)) (.const (.n j))))
      (.cond (.comp (.prim "eq") (.pair (.comp (.sel (j + 1)) (.sel 1)) (.sel 3)))
        (listF [.comp (.sel (j + 1)) (.comp (.sel 5) (.sel 2))]) (.const (.q [])))
      (.const (.q []))))

/-- synthesize [id]: the entity spoken and checked, ⟨its facts each spoken in its fact type's reading, each constraint
of the schema and of the deontic schema that its facts touch with the violations that name it, each obligation no
constraint states that names the player of a role it fills, T where no constraint is violated and F where one is⟩.
Only the constraints the entity's facts touch are asked (checkTouchedF). -/
def synthesizeF (A : App) : Form :=
  let n := (A.says.rd.map (·.2.2.2.2.length)).foldl max 0
  let keyed (rows : List Obj) : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.const (.q rows)))
  let rds := keyed (A.says.rd.map fun (k, h, ms, t, ps) => .q [.a k, .a h, .q (ms.map .a), .a t, .q (ps.map .a)])
  -- over ⟨row, reading, id⟩: ⟨the row spoken, the players of the roles the id fills, the fact⟩
  let unit : Form := listF [sayRowF n, fillsF n, .comp (.prim "apndl") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))]
  let triple : Form := listF [.sel 1, .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)]
  -- over ⟨⟨fact type, rows⟩, readings, id⟩: each row's unit
  let pop : Form :=
    let rdOf : Form := .comp (.sel 1) (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))
    .comp (.alpha (.comp unit triple)) (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.pair rdOf (.sel 3))))
  let has : Form := .comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))
  -- over ⟨the store's cells, id⟩: every unit of the populations that name the id, whose fact type has a reading
  let units : Form := .comp (.prim "concat") (.comp (.alpha pop) (.comp (.filter has) (.comp (.alpha triple)
    (.comp (.prim "distr") (.pair namesIdF (.pair rds (.sel 2)))))))
  -- over ⟨units, the store's cells as heldF keys them, id⟩
  let facts : Form := .comp (.alpha (.sel 3)) (.sel 1)
  let checked (S : CSchema) (ns : List String) : Form := .comp (namedF ns) (.comp (namingAllF S)
    (.pair (.comp (checkTouchedF S A.ik) (.pair (.sel 2) facts)) (.sel 3)))
  let obs : Form := .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.sel 2))
      (.comp (.prim "theta:at_key") (.pair (.sel 2) (.sel 1)))))
    (.comp (.prim "distl") (.pair (keyed (A.says.ob.map fun (x, t) => .q [.a x, .a t]))
      (.comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.sel 2)) (.sel 1))))))))
  .comp (listF [.sel 1, .sel 2, .sel 3, .cond (.comp (.prim "null") (.sel 2)) (.const (.a "T")) (.const (.a "F"))])
    (.comp (listF [.comp (.alpha (.sel 1)) (.sel 1),
        .comp (.prim "concat") (.pair (checked A.S A.ns) (checked A.says.D A.says.dns)), obs])
      (.comp (listF [units, .comp (heldF A.ik) (.sel 1), .sel 2]) (.pair (cellsF A.names) (argF 1))))

/-- drive [{operation, subject}]: the question the store asks about the subject for the operation, ⟨the operation,
its facts (its description and the type expressions it accepts and yields), the subject as synthesize speaks and
checks it⟩, writing nothing; drive [{operation, subject, facts, completion, input, output, at}]: the answer's facts,
each a fact type with its values as assert takes them, asserted with the Completion that produced them (its input,
its output and when it occurred, where the store declares them), committed or refused as any write. The argument is
an object, the sequence of its ⟨name, value⟩ pairs. -/
def driveF (A : App) : Form :=
  let found (k : String) : Form := .comp (.filter (.comp (.prim "eq") (.pair (.sel 1) (.const (.a k))))) (argF 1)
  let val (k : String) : Form := .comp (.sel 2) (.comp (.sel 1) (found k))
  let ofOp := ["FunctionHasDescription", "FunctionAcceptsTypeExpression", "FunctionYieldsTypeExpression"].filter
    A.names.contains
  let asked (f : Form) (x : Form) : Form := .comp f (listF [dbF, .sel 2, listF [x]])
  let question : Form := listF [val "operation", .comp firstIsF (.pair (cellsF ofOp) (val "operation")),
    asked (synthesizeF A) (val "subject")]
  let byCompletion := [("CompletionHasInputText", "input"), ("CompletionHasOutputText", "output"),
    ("CompletionOccurredAtTimestamp", "at")].filter (A.names.contains ·.1)
  let completion : Form := .cond (.comp (.prim "null") (found "completion")) (.const (.q []))
    (.comp (.prim "concat") (listF (byCompletion.map fun (ft, k) => .cond (.comp (.prim "null") (found k))
      (.const (.q [])) (listF [listF [.const (.a ft), val "completion", val k]]))))
  .cond (.comp (.prim "null") (found "facts")) question
    (asked (.prim "verb:assert") (.comp (.prim "concat") (.pair (val "facts") completion)))

/-- say [fact type, row] visits the primary and alternate templates of the same
declaration. The caller supplies a row in primary order. The values follow role
identity into every reading, including readings with a repeated player. -/
def sayF (m : Bootstrap.Model) : Form :=
  let n := (m.speech.map (·.players.length)).foldl max 0
  let rows := (m.schema.fts.zip m.speech).flatMap fun (f, ft) =>
    ((f.primary :: f.alts.map Prod.fst).zip ft.readings).map fun (id, t) =>
      let u := Verbalization.render ft t
      let mids := u.mids.map fun (p, noun) => Obj.a (" ".intercalate (p ++ noun))
      let template := Obj.q [.a f.name, .a (" ".intercalate u.head), .q mids, .a (" ".intercalate u.tail)]
      Obj.q [.a f.name, .a id, .q (t.order.map fun i => .n (i+1)), template]
  let tbl := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  -- Over ⟨template row, argument values⟩
  let order : Form := .comp (.sel 3) (.sel 1)
  let arity := Form.comp (.prim "eq") (.pair (.comp (.prim "length") order) (.comp (.prim "length") (.sel 2)))
  let values := Form.comp (.alpha (Ask.colF n)) (.comp (.prim "distr") (.pair order (.sel 2)))
  let words := Form.comp (sayRowF n) (.pair values (.comp (.sel 4) (.sel 1)))
  .comp (.alpha (.pair (.comp (.sel 2) (.sel 1)) words)) (.comp (.filter arity)
    (.comp (.prim "distr") (.pair (.comp (.prim "theta:at_key") (.pair (argF 1) (.const tbl))) (argF 2))))

/-- The verbs the core serves, each with its form over ⟨database, caller, arguments⟩. -/
def verbs (A : App) (targets : List String := []) : List (String × Form) :=
  [("query", queryF), ("assert", assertF A), ("create", createF A), ("cells", cellsF A.names),
    ("get", getF A.names), ("retract", retractF A), ("replace", replaceF A), ("orient", orientF A {}),
    ("actions", actionsF A {}), ("facts", factsVerbF A), ("ask", askF A.names), ("validate", validateF A),
    ("verify", verifyF A), ("schema", schemaF A), ("rmap", rmapF A), ("nav", navF A), ("derive", deriveF A),
    ("propose", proposeF A), ("describe", describeIn A.names true targets), ("declarations", cellsF Bootstrap.exported),
    ("tutor", tutorF A), ("synthesize", synthesizeF A),
    ("drive", driveF A)]

/-- A database to the tools a host lists: the rows of Function has Description whose Function is one of the verbs
served. -/
def toolsF (served : List String) : Form :=
  .comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (.q (served.map .a))))))
    (.comp (.sel 2) (.comp (.sel 1)
      (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q [.a "FunctionHasDescription"]))))))

/-! ## The router's words

A router serves each App the registry names over one connection, each in its own process over its own store, and
answers four verbs itself, over the registry and the processes it starts. What it says, and what a host says of a call
it cannot answer, is what these forms answer over the parts it passes them as one sequence; the host writes an atom
answered as its text and any other answer as its JSON. -/

/-- The verbs a router answers itself: the apps it serves, and the check, compile and asked fact of one of them. -/
def routeVerbs : List String := ["apps", "apps_check", "apps_compile", "request_fact"]

/-- ⟨database⟩ to the apps a router serves: each App with a Package Directory and a Store Directory whose Serving
Status is not suspended, as ⟨name, package directory, store directory⟩. -/
def appsF : Form :=
  let load (k : String) : Form :=
    .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "app:load") (.pair (.sel 1) (.const (.q [.a k])))))
  let keyed (f : Form) : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) f)
  let suspended : Form := .comp (.filter (.comp (.prim "eq") (.pair (.sel 2) (.const (.a "suspended")))))
    (load "AppHasServingStatus")
  -- over each ⟨⟨app, package directory⟩, ⟨store directories keyed, suspended apps keyed⟩⟩
  let app : Form := .comp (.sel 1) (.sel 1)
  let stores : Form := .comp (.sel 1) (.sel 2)
  let keep : Form := .comp (.prim "and") (.pair (.comp (.prim "theta:has_key") (.pair app stores))
    (.comp (.prim "not") (.comp (.prim "theta:has_key") (.pair app (.comp (.sel 2) (.sel 2))))))
  .comp (.alpha (listF [app, .comp (.sel 2) (.sel 1),
      .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key") (.pair app stores)))]))
    (.comp (.filter keep) (.comp (.prim "distr") (.pair (load "AppHasPackageDirectory")
      (.pair (keyed (load "AppHasStoreDirectory")) (keyed suspended)))))

/-- The router's words, each a DEF's name with its form. -/
def routeDefs : List (String × Form) :=
  let w (t : String) : Form := .const (.a t)
  let is (i : Nat) (t : String) : Form := .comp (.prim "eq") (.pair (.sel i) (w t))
  -- ⟨busy, error, alive, stored, directory, note⟩: what an app is doing, else how it stands with its note
  let stands : Form := .cond (.comp (.prim "not") (is 2 "")) (listF [w "failed", .sel 2])
    (.cond (is 3 "T") (w "serving") (.cond (is 4 "T") (w "idle") (listF [w "no compiled app at", .sel 5])))
  [("route:instructions", listF [w "AREST serves each app the registry names, each over its own store; every verb",
      w "takes app, one of", .sel 1, w "and apps answers each app with how it stands and where its store is",
      w "load the skill readings (resource skill://readings/SKILL.md) before a reading is written, changed or reviewed",
      w "the FORML 2 patterns a reading is written in, each with an example and a note"]),
    ("route:app_param", w "the resident app this call is for"),
    ("route:args_param", w "the verb's arguments, in order; a verb that takes the store takes none"),
    ("route:fact_param", w "the fact: its fact type, then a value for each of its roles"),
    ("route:why_param", w "why the fact is asked, in one short line the person reads"),
    ("route:committed", .comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (w "committed"))),
    ("route:tools", .comp (toolsF routeVerbs) (.sel 1)),
    ("route:apps", appsF),
    ("route:status", .cond (is 1 "apps_check") (w "checking") (.cond (is 1 "apps_compile") (w "compiling")
      (.cond (is 6 "") stands (listF [stands, .sel 6])))),
    ("route:no_app", listF [w "no app is named", .sel 1, w "the apps are", .sel 2]),
    ("route:too_large", listF [w "the answer is longer than a call carries", listF [w "verb", .sel 1],
      listF [w "app", .sel 2], listF [w "characters", .sel 3], listF [w "most", .sel 4]]),
    ("route:busy", listF [.sel 1, w "is running", .sel 2, w "and takes no other check or compile until that ends"]),
    ("route:progress", listF [.sel 1, listF [w "seconds", .sel 2], listF [w "megabytes built", .sel 3]]),
    ("route:running", listF [.sel 1, w "is still running", .sel 4, w "over", .sel 2, w "into", .sel 3]),
    ("route:check_note", listF [.sel 3, listF [w "exit", .sel 1], .sel 2]),
    ("route:compiled", listF [.sel 1, w "is compiled and served from", .sel 2]),
    ("route:start_busy", listF [.sel 1, w "is running", .sel 2, w "and is not started until that ends"]),
    ("route:no_store", listF [.sel 1, w "has no compiled app at", .sel 2, w "until apps_compile builds one"]),
    ("route:exited", listF [w "its process ended", listF [w "exit", .sel 1], w "its log is in", .sel 2]),
    ("route:exited_call", listF [.sel 1, w "ended before it answered; its log is in", .sel 2]),
    ("route:not_found", w "404"),
    ("route:no_approver", w ("no person is set to be asked here (AREST_APPROVER, vouched for at " ++
      "AREST_LOGIN_URL), so nothing was asked or written")),
    ("route:cannot_ask", w ("this client cannot ask a person a question (MCP elicitation), so nothing was asked " ++
      "or written")),
    ("route:fact_shape", w "the fact is its fact type and a value for each of its roles"),
    ("route:ask", listF [w "add one fact to", .sel 1, w "as yourself", .sel 2, .sel 3]),
    ("route:approve_title", w "Add it"),
    ("route:approve_note", w "add only this fact, as you"),
    ("route:no_answer", listF [w "no answer came within", .sel 1, w "minutes; nothing was written"]),
    ("route:ask_ended", listF [w "the question ended without an answer", .sel 1, w "nothing was written"]),
    ("route:not_added", listF [w "the person did not add it", .sel 1, w "nothing was written"]),
    ("route:added", listF [w "the person added it", .sel 1]),
    ("route:unanswered", listF [w "the verb", .sel 1, w "does not answer these arguments", .sel 2]),
    ("route:unknown_method", listF [w "unknown method", .sel 1]),
    ("route:no_prompt", listF [w "no prompt is named", .sel 1]),
    ("route:no_resource", listF [w "no resource is at", .sel 1]),
    ("route:census_failed", listF [w "the census did not read the package", listF [w "exit", .sel 1], .sel 2]),
    ("route:not_carried", listF [w "the store at", .sel 1, w "is not one the core reads; it is kept as", .sel 2,
      w "and none of its facts are carried"]),
    ("route:carried", listF [listF [w "facts carried", .sel 1], .sel 2]),
    ("route:carry_refused", listF [w "the readings refuse the facts the store holds, so the store is kept as it was",
      .sel 1])]

/-- A trigger named by an unambiguous reading or by its fact type id. -/
def resolveEvent (names : List String) (aliases : List (String × String)) (event : String) :
    Option String := do
  if names.contains event then return event
  let [k] := ((aliases.filter (·.1 == event)).map Prod.snd).eraseDups | none
  return k

/-- Forms that can run over a reopened database with the structural declarations
alone. No program to initialize or change the database is produced. A transition
is offered only where the committed forecast says it is available. -/
def recoveredDefs (m : Bootstrap.Model) (mapping : Bootstrap.Mapping) (s : CSchema)
    (extra : List (String × Form) := []) : List (String × Form) :=
  let rows := mapping.plans.filterMap fun
    | .q [.a k, read, _, _] => some (Obj.q [.a k, read])
    | _ => none
  let names := rows.filterMap fun
    | .q (.a k :: _) => some k
    | _ => none
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let pairs := fun k => (ofType m.controls k).filterMap fun
    | [a, b] => some (a, b)
    | _ => none
  let (ms, _) := machines pairs m.fts (resolveEvent names m.aliases)
  let player := fun k j => " ".intercalate (((m.fts.lookup k).getD []).getD j [])
  let served := [("query", queryF), ("get", getF names), ("rmap", rmapIn mapping.tables),
    ("validate", validateIn s Bootstrap.instances names (vnames s player)),
    ("nav", navIn mapping.tables), ("actions", actionsIn names ms {}), ("say", sayF m),
    ("declarations", cellsF Bootstrap.exported), ("describe", describeIn names false (targetsOf m)),
    ("consequences", consequencesF m)] ++ extra
  [("app:load", Sql.loadF ix), ("app:roles", readRolesF
      (Sql.roleReads mapping.top mapping.own mapping.group m.fts)),
    ("app:query", Ask.queryF ix), ("app:tools", toolsF (served.map Prod.fst))] ++
    (served.map fun (n, f) => ("verb:" ++ n, f)) ++ routeDefs

end Core.Serve
