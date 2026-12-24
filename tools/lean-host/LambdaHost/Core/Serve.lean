import LambdaHost.Core.Ask
import LambdaHost.Core.Repair
import LambdaHost.Core.Controls
import LambdaHost.Core.Program
import LambdaHost.Core.GuardPlan
import LambdaHost.Core.Observe
import LambdaHost.Core.IndexedChecks
import LambdaHost.Core.Check
import LambdaHost.Core.DefaultForms
import LambdaHost.Core.Split
import LambdaHost.Core.Actor
import LambdaHost.Core.ReachModel
import LambdaHost.Core.Membership
/-
THE VERBS AN APP IS SERVED BY. A host serves an app by asking the DEFs its census writes, by name, and each verb the
core serves is one of them, verb:<name>, over ⟨database, caller, arguments⟩: the arguments as the call gives them, each
number as its numeral's text, since the store holds every value as text. What a verb answers the host writes as JSON,
a sequence as an array and an atom as a string; a verb that does not apply to its arguments answers nothing. The tools
a host lists are the served verbs the store describes (app:tools): the rows of Function has Description whose Function
is a served verb.

Every write goes through app:change: it loads what the change reaches (Core.Reach), repairs the model over that, checks
new violations and commits.
-/
namespace Core.Serve
open Core

/-- The database a verb is asked over. -/
def dbF : Form := .sel 1

/-- The verb's k-th argument, counted from 1. -/
def argF (k : Nat) : Form := .comp (.sel k) (.sel 3)

/-- Each constraint's name, in the order a judged write lists their violations (newDSpec): the uniqueness constraints,
the mandatory ones, each by the player of its role (player, by fact type and role), the membership tests (Join.testName),
the external uniqueness constraints and the join subsets. Roles count from 1. -/
def vnames (S : CSchema) (player : String → Nat → String := fun _ _ => "object") : List String :=
  S.ucs.map (fun u => s!"uniqueness of {u.1} over roles {u.2.map (· + 1)}") ++
    S.mcs.map (fun m => s!"mandatory: each {player m.2.1 m.2.2} plays role {m.2.2 + 1} of {m.2.1}") ++
      S.tests.map Join.testName ++
        S.xucs.map (fun x => s!"external uniqueness {x.head} over {x.legs.map (·.ft)}") ++
          S.subs.map fun s => s!"subset of {joinReads s.2} over {joinReads s.1}"

/-- Each constraint as a schema of its own, in vnames' order. -/
def singles (S : CSchema) : List CSchema :=
  let none : CSchema := { ucs := [], mcs := [], rules := [] }
  S.ucs.map (fun u => { none with ucs := [u] }) ++ S.mcs.map (fun m => { none with mcs := [m] }) ++
    S.tests.map (fun t => { none with tests := [t] }) ++ S.xucs.map (fun x => { none with xucs := [x] }) ++
      S.subs.map fun s => { none with subs := [s] }

/-- Whether a schema has each constraint of another. -/
def givesAll (S s : CSchema) : Bool :=
  s.ucs.all S.ucs.contains && s.mcs.all S.mcs.contains && s.tests.all S.tests.contains &&
    s.xucs.all S.xucs.contains && s.subs.all S.subs.contains

/-- Each constraint's name in vnames' order: the sentence that says it, since a violation is answered with the canonical
reading of its constraint (Definition 5), given what each sentence gives; the first where several say it, and where none
does its name by its roles (vnames) after a prefix. -/
def tnames (S : CSchema) (player : String → Nat → String) (sayings : List (CSchema × String)) (untold : String := "") :
    List String :=
  let ix : Std.HashMap String (List (CSchema × String)) := sayings.foldr (fun g m =>
    (vnames g.1 player).foldl (fun m n => m.insert n (g :: m.getD n [])) m) {}
  (singles S).flatMap fun s => (vnames s player).map fun n =>
    (((ix.getD n []).find? fun g => givesAll g.1 s).map (·.2)).getD (untold ++ n)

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

/-- Each of these fact types with its rows. -/
def cellsF (names : List String) : Form := .comp (.prim "app:load") (.pair dbF (.const (.q (names.map .a))))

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
subtype and of every supertype (instances.md). The core keeps a row for each player of an entity type's role under that
type, over the facts a store is built from and over those a change leaves, before their model is taken; a value type's
player is not filed. What holds of the supertypes follows from those rows (Core.Membership). The rows are facts the
store's facts imply, so a change files again what it leaves, and a row whose player plays no such role after it is gone
with it. -/

/-- Each fact type with, for each role an entity type plays, its position counted from 1 and the names of that object
type and of each of its supertypes. -/
abbrev Filing := List (String × List (Nat × List String))

/-- Each filed role with the type that plays it alone. -/
def Filing.heads (fl : Filing) : Filing := fl.map fun (k, rs) => (k, rs.map fun (i, ns) => (i, ns.take 1))

/-- The filed roles but those of the types out, each role under the type that plays it alone (heads). -/
def Filing.without (fl : Filing) (out : List String) : Filing :=
  fl.map fun (k, rs) => (k, rs.filter fun r => !r.2.all out.contains)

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

/-! ### What a subject's facts are

A subject is discussed by the facts in which it plays a role: each of them is read at the role and the subject's value,
so a question about one thing asks the store for that thing and not for all it holds (AREST, Theorem 2: nav(e) examines
each declared fact type in which e plays a role, and each projection is an equality restriction). What files a subject
says its object types, and an object type the roles its instances play. A rule files nothing: what it concludes of a
subject at a role of an object type is found so where a leg reads the subject at a role of that object type or of a
subtype, or as an instance of it. A role that a rule can fill otherwise is open, and asked of every subject. -/

/-- Each fact type's roles, found by hash. -/
def Filing.index (fl : Filing) : Std.HashMap String (List (Nat × List String)) :=
  fl.foldr (fun (k, rs) m => m.insert k rs) {}

/-- Each object type that plays a role with itself and its supertypes. -/
def Filing.supers (fl : Filing) : Std.HashMap String (List String) :=
  fl.foldl (fun m (_, rs) => rs.foldl (fun m (_, ns) => match ns with | n :: _ => m.insert n ns | [] => m) m) {}

/-- Whether a rule reads what it says at a head's role, one of these object types, as each of them. -/
def Filing.says (ix : Std.HashMap String (List (Nat × List String))) (up : Std.HashMap String (List String)) (ik : String)
    (opened : List (String × Nat)) (r : Join.JRule) (i : Nat) (ns : List String) : Bool :=
  match r.out[i - 1]? with
  | some (.var v) => r.legs.any fun l => !l.neg &&
      ((ix.getD l.ft []).any (fun (p, ms) => l.args[p - 1]? == some (.var v) && ns.all ms.contains &&
          !opened.contains (l.ft, p)) ||
        l.ft == ik && l.args.head? == some (.var v) && match l.args with
          | [_, .val t] => ns.all ((up.getD t []).contains)
          | _ => false)
  | _ => false

/-- The roles a rule can fill with what no leg reads as an instance of the role's object type. -/
def Filing.opens (ix : Std.HashMap String (List (Nat × List String))) (up : Std.HashMap String (List String)) (ik : String)
    (opened : List (String × Nat)) (r : Join.JRule) : List (String × Nat) :=
  (ix.getD r.head []).filterMap fun (i, ns) => if Filing.says ix up ik opened r i ns then none else some (r.head, i)

/-- The roles that are open, from those a machine fills on: a role read through an open one is open too. -/
def Filing.opened (fl : Filing) (ik : String) (rules : List Join.JRule) (first : List (String × Nat)) :
    List (String × Nat) := Id.run do
  let ix := fl.index
  let up := fl.supers
  let mut out := first
  for _ in [0:rules.length + 1] do
    let more := ((rules.flatMap (Filing.opens ix up ik out)).filter (!out.contains ·)).eraseDups
    if more.isEmpty then break
    out := out ++ more
  return out

/-- The rules of a schema with its defaults, over the fact types' own names. -/
def plainRules (S : CSchema) (D : List Dflt) : List Join.JRule :=
  ((marked S D).rules ++ S.aggs.map Reach.grouped).map fun r =>
    { Reach.unmarked D r with head := Reach.unmark D r.head }

/-- What says where a subject plays a role: the instance-of fact type; the roles an object type's instances play, each
by the type's name; the roles a value plays; and the open ones. -/
structure Roles where
  ik : String := ""
  played : List (String × String × Nat) := []
  values : List (String × Nat) := []
  opened : List (String × Nat) := []

/-- Each role the store holds, by the object type that plays it: fl is what files each of these fact types, an entity
type at each role it plays. -/
def rolesIn (ik : String) (fts : List (String × List String)) (fl : Filing) (names : List String)
    (opened : List (String × Nat)) : Roles where
  ik
  played := (fl.flatMap fun (k, rs) => rs.filterMap fun (i, ns) => ns.head?.map (·, k, i)) ++
    ((fts.lookup ik).bind (·[1]?)).toList.map (·, ik, 2)
  values :=
    let ix := fl.index
    let held := Std.HashSet.ofList names
    (fts.filter fun x => held.contains x.1 && x.1 != ik).flatMap fun (k, ns) =>
      ((List.range ns.length).map (· + 1)).filterMap fun i =>
        if (ix.getD k []).any (·.1 == i) then none else some (k, i)
  opened

/-- Whether every role a rule can fill otherwise is among the open ones. -/
def Filing.settled (fl : Filing) (ik : String) (rules : List Join.JRule) (opened : List (String × Nat)) : Bool :=
  let ix := fl.index
  let up := fl.supers
  rules.all fun r => (Filing.opens ix up ik opened r).all opened.contains

/-- ⟨database, id⟩ to the facts in which the id plays a role: those that file it, those at each role the types it is
filed under play, and those at each open role. An id filed under no type is a value, asked for at each role a value
plays. -/
def subjectF (R : Roles) : Form :=
  let ix := Sql.keyed (R.played.map fun (n, k, i) => .q [.a n, .q [.a k, .n i]])
  let these (rs : List (String × Nat)) : Form := .const (.q (rs.map fun (k, i) => .q [.a k, .n i]))
  let ask (roles : Form) : Form := .comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "distr") (.pair roles (.sel 2))))
  -- over ⟨database, id, the facts that file it⟩
  let mine := Form.comp (.alpha (.sel 2)) (.comp (.prim "concat")
    (.comp (.alpha (.comp (.prim "theta:at_key") (.pair (.sel 3) (.const ix)))) (.sel 3)))
  .comp (.cond (.comp (.prim "null") (.sel 3)) (ask (these (R.values ++ R.opened)))
      (.comp (.prim "dedup") (.comp (.prim "concat") (.pair (.sel 3)
        (ask (.comp (.prim "concat") (.pair mine (these R.opened))))))))
    (listF [.sel 1, .sel 2, ask (these [(R.ik, 1)])])

/-- Facts to each fact type among them with its rows. -/
def groupedF : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.alpha (.prim "tl")) Sql.typeFactsF))) Sql.byTypeF

/-- get [id]: each fact type in which the id plays a role with those rows of it. -/
def getF (R : Roles) : Form := .comp groupedF (.comp (subjectF R) (.pair dbF (argF 1)))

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

/-! ### The constraints asked about a subject

A violation is about a subject where its row holds the subject. So each constraint's join is asked for the rows that
hold the subject at a role, as a rule is asked for a conclusion (Reach.demand): it is joined from a mark, a fact that
says the subject stands at the role a leg reads that value at, and reads only what bears on those rows. -/

/-- The name of the mark at a role, counted from 1. -/
def markAt (k : String) (i : Nat) : String := s!"{k} at {i}"

/-- The role a said leg reads a value of a join's row at, but for the relations of literals, which no subject has facts
of. -/
def readAt (lit : Std.HashSet String) (r : Join.JRule) (q : Nat) : Option String :=
  match r.out[q]? with
  | some (.var v) => r.legs.findSome? fun l => if l.neg || lit.contains l.ft then none else
      (l.args.findIdx? (· == .var v)).map fun j => markAt l.ft (j + 1)
  | _ => none

/-- A join asked for its rows that hold a value at each role a leg reads: the role, the mark's name, the join. -/
def askedAt (lit : Std.HashSet String) (r : Join.JRule) : List (Nat × String × Join.JRule) :=
  (List.range r.out.length).filterMap fun q => (readAt lit r q).map fun h => (q, h, Reach.demand h (some q) r.out r)

/-- A join's rows beside those alike at some roles: what tells whether two of its rows are alike there. -/
def beside (r : Join.JRule) (among : List Nat) : Join.JRule :=
  let base := nextVar r
  let kept : List Nat := among.flatMap fun j => Join.vars (r.out[j]?).toList
  let other : Join.Arg → Join.Arg := fun a => match a with
    | .var v => .var (if kept.contains v then v else v + base)
    | .val c => .val c
  let twin : Join.Leg → Join.Leg := fun l => { l with args := l.args.map other }
  { r with legs := Join.saidFirst (r.legs ++ r.legs.map twin) }

/-- The constraints asked about a subject: the joins, a mandatory's first, and the join subsets, each with a mark's leg
before its own; the uniqueness constraints, over the rows of the subject and those alike; each beside its name; the
literal facts they read; and what is read for them, each join with the role its row holds the subject at. -/
structure About where
  mands : List (String × Join.JRule) := []
  tests : List (String × Join.JRule) := []
  subs : List (String × Join.JRule × Join.JRule) := []
  ucs : List (String × String × List Nat) := []
  xucs : List (String × Join.JRule) := []
  lits : List Fact := []
  loads : List (String × List Nat × List Join.JRule) := []

def About.and (a b : About) : About :=
  { mands := a.mands ++ b.mands, tests := a.tests ++ b.tests, subs := a.subs ++ b.subs, ucs := a.ucs ++ b.ucs
    xucs := a.xucs ++ b.xucs, lits := (a.lits ++ b.lits).eraseDups
    -- a join is read for under a name of its own, which changes none of its rows
    loads := (a.loads ++ b.loads).mapIdx fun i (_, among, rs) =>
      (s!"about {i}", among, rs.map ({ · with head := s!"about {i}" })) }

/-- The marks the constraints are asked from, each once. -/
def About.marks (a : About) : List String :=
  (Std.HashSet.ofList (a.loads.flatMap fun (_, _, rs) => rs.filterMap fun r => r.legs.head?.map (·.ft))).toList

/-- Whether each join lists its said legs first, which bind what it says and compares. -/
def About.shapes (a : About) : Bool := a.loads.all fun (_, _, rs) => rs.all fun r =>
  Join.saidFirst r.legs == r.legs && Join.safeB { r with legs := r.legs.filter (!·.neg) }

/-- The constraints of a schema, with their names in vnames' order, asked about a subject. -/
def aboutOf (ar : Std.HashMap String Nat) (S : CSchema) (ns : List String) : About :=
  let n := fun k => ar.getD k 0
  let named (skip : Nat) (α : Type) (xs : List α) : List (String × α) := (ns.drop skip).zip xs
  let ucs := named 0 _ S.ucs
  let u := S.ucs.length
  let mcs := (named u _ S.mcs).flatMap fun (x, ps, k, j) => ps.map fun (f, p) =>
    (x, Join.JRule.mk x [.var 0] [Reach.sharing f (n f) p 0 1, Reach.sharing k (n k) j 0 (n f + 1) true] [])
  let m := u + S.mcs.length
  let tests := named m _ S.tests
  let x := m + S.tests.length
  let xucs := named x _ S.xucs
  let subs := named (x + S.xucs.length) _ S.subs
  let lit := Std.HashSet.ofList (S.lits.map (·.1))
  let ask := fun (qs : List (String × Join.JRule)) => qs.flatMap fun (x, r) => (askedAt lit r).map fun (q, _, r) => (x, q, r)
  let (mands, tested) := (ask mcs, ask tests)
  let both := subs.flatMap fun (x, a, b) => (askedAt lit a).map fun (q, h, a) => (x, q, a, Reach.demand h (some q) b.out b)
  -- the rows alike a subject's under a uniqueness constraint, and under an external one
  let alike := (ask (S.ucs.map fun (k, span) =>
      let r : Join.JRule := { head := k, out := (List.range (n k)).map .var, legs := [{ ft := k, args := (List.range (n k)).map .var }] }
      (k, beside r span))) ++ ask (S.xucs.map fun x => (x.head, beside x (xucKs x)))
  { mands := mands.map fun (x, _, r) => (x, r), tests := tested.map fun (x, _, r) => (x, r)
    subs := both.map fun (x, _, a, b) => (x, a, b), ucs, xucs, lits := S.lits
    loads := ((mands ++ tested ++ alike).map fun (x, q, r) => (x, [q], [r])) ++ both.map fun (x, q, a, b) => (x, [q], [a, b]) }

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
    guard (!ik.isEmpty)
    return (m, ← keyedQueries mapping fts (m.2 :: m.1))

/-- The lookups of a test of a witness (IndexedChecks.witnessedOf?): the facts that can be the witness of an object, and
the facts of the leg that says the object. Where a role has no projection, the test keeps its ordinary reads. -/
def witnessLookups (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (S : CSchema) : List (Join.JRule × List String × List String) :=
  S.tests.filterMap fun q => do
    let w ← IndexedChecks.witnessedOf? q
    return (q, ← keyedQueries mapping fts w.first, ← keyedQueries mapping fts [(w.said.ft, w.pos)])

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
  /-- Each type with the supertypes above it: what follows from a kept membership. -/
  up : Membership.Links := []
  cur : String
  ms : List Machine
  tabs : List (String × List String × List String) := []
  fts : List (String × List String) := []
  says : Says := {}
  /-- The object types stored through a Function: a value of one is sealed where the store takes it. -/
  sealed : List String := []
  /-- The roles that only the writer fills, ⟨fact type, position from 0⟩ (Actor.rolesOf). -/
  signed : List (String × Nat) := []
  /-- The fact type of the Transitions an instance has passed, where the readings declare it. -/
  passed : String := ""
  /-- An independent type's reference population survives its last optional role. -/
  independent : List String := []
  /-- Primitive entity names whose identifiers are filed by a row with no fields. -/
  references : List String := []
  /-- Mandatory checks with a complete set of indexed witness queries, of the constraints that refuse a change and of
  those that warn. -/
  mandatoryQueries : List (Mandatory × List String) := []
  /-- Tests of a witness with a complete set of queries by object, of both: those that find a witness, and the rest. -/
  witnessQueries : List (Join.JRule × List String × List String) := []
  /-- The fact types with a default: their rules fill one where nothing is entered in its place (dfltsOf). -/
  dflts : List Dflt := []
  /-- What a change can reach, and whether that is checked to be all it can. -/
  reach : Reach.Plan := {}
  reachOk : Bool := false
  /-- The constraints asked about a subject, what they read of it, and whether that is checked to be all they do. -/
  about : About := {}
  aboutPlan : Reach.Plan := {}
  aboutOk : Bool := false
  /-- Where a subject plays a role, and whether that is checked to say every role a rule can fill. -/
  roles : Roles := {}
  rolesOk : Bool := false

/-- The constraints of a schema a change is loaded for: a mandatory role or a test of a witness the store is asked for
by the object needs no other facts. The verdict retains the full schema, each constraint in its declared position. -/
def App.loadedFor (A : App) (S : CSchema) : CSchema :=
  { S with
    mcs := S.mcs.filter fun m => (A.mandatoryQueries.lookup m).isNone
    tests := S.tests.filter fun q => (A.witnessQueries.lookup q).isNone }

def App.repairSchema (A : App) : CSchema := A.loadedFor A.S

/-- The name of the memberships the store keeps, beside those that follow from them. -/
def App.kept (A : App) : String := Membership.kept A.ik

/-- Whether the supertypes of each filed role are those that follow from its type. -/
def Filing.follows (fl : Filing) (up : Membership.Links) : Bool :=
  fl.all fun (_, rs) => rs.all fun
    | (_, t :: us) => us == Membership.above up t
    | _ => false

/-- Whether every membership follows from the ones kept: each type's list holds all its supertypes, and each role is
filed under them. -/
def App.follows (A : App) : Bool :=
  A.up.whole && decide (A.up.map Prod.fst).Nodup && A.fl.follows A.up

def App.arity (A : App) : List (String × Nat) := A.fts.map fun (k, ns) => (k, ns.length)

/-- The app with where its subjects play a role, fl what files every fact type the store holds: a machine's facts say
an instance's Status whatever its object type. -/
def App.withRoles (A : App) (fl : Filing) : App :=
  let rules := plainRules A.S A.dflts
  let ix := fl.index
  let first := [A.cur, A.passed].flatMap fun k => (ix.getD k []).map fun (i, _) => (k, i)
  let opened := fl.opened A.ik rules first
  { A with roles := rolesIn A.ik A.fts fl A.names opened
           rolesOk := fl.settled A.ik rules opened && A.up.whole && fl.follows A.up }

/-- What the plan of these constraints is made over: no rule, and the uniqueness constraints, which say the roles that
name one fact and so which leg is read first. -/
def App.aboutSchema (A : App) (about : About) : CSchema := { ucs := A.S.ucs, mcs := [], rules := [], lits := about.lits }

/-- What its check is over: its setting, its joins, and the role each is compared by. -/
def App.aboutCheck (A : App) (about : About) : Reach.Schema × List Join.JRule × List (String × List Nat) :=
  (Reach.setting (A.aboutSchema about) [] A.names about.marks "" "" "",
    about.loads.flatMap (·.2.2), about.loads.map fun (h, among, _) => (h, among))

/-- The app with the constraints asked about a subject and the plan of what they read of it. -/
def App.withAbout (A : App) : App :=
  let about := (aboutOf (Reach.widths A.arity) A.S A.ns).and (aboutOf (Reach.widths A.arity) A.says.D A.says.dns)
  let marks := about.marks
  let arity := A.arity ++ marks.map (·, 1)
  let p := Reach.plan (A.aboutSchema about) [] arity A.names marks "" "" "" [] [] about.loads
  let (e, rules, compared) := A.aboutCheck about
  let ok := p.ok e rules [] compared && p.runs arity
  let names := Std.HashSet.ofList A.names
  { A with about, aboutPlan := p, aboutOk := ok && about.shapes && marks.all fun k => !names.contains k }

/-- What the plan of a subject's constraints counts of each fact type's roles: those of a mark are one. -/
def App.aboutArity (A : App) : List (String × Nat) := A.arity ++ A.about.marks.map (·, 1)

/-- The deontic schema, over the literal values the schema says. -/
def App.duties (A : App) : CSchema := { A.says.D with lits := A.S.lits }

/-- The app with the plan of what its changes reach, for the constraints that refuse a change and those that warn. -/
def App.withReach (A : App) : App :=
  let ms : List Reach.Machine := A.ms.map fun m =>
    { ty := m.ty
      statuses := (m.start :: m.steps.map fun s => s.dst).eraseDups
      transitions := (m.steps.map fun s => s.tr).eraseDups
      triggers := (m.steps.map fun s => (s.k, s.pos - 1)).eraseDups }
  let entered : List String := A.P.map fun p => p.1
  let S := A.repairSchema
  let checks := Reach.checksOf (Reach.widths A.arity) S ++ Reach.dutiesOf (Reach.widths A.arity) (A.loadedFor A.duties)
  let p := Reach.plan S A.dflts A.arity A.names entered A.ik A.cur A.passed ms (A.mandatoryQueries.map fun q => q.1)
    checks
  let e := Reach.setting S A.dflts A.names entered A.ik A.cur A.passed
  let compared := checks.map fun (h, among, _) => (h, among)
  let ok := p.ok e (Reach.conclusions S A.dflts ++ checks.flatMap (·.2.2)) S.ucs compared && p.shapes (marked S A.dflts) A.dflts &&
    p.runs A.arity
  { A with reach := p, reachOk := ok }

/-- The roles the constraints are asked at by the object, counted from 1. -/
def App.mandatoryRoles (A : App) : List (String × Nat) :=
  let witnessed := A.witnessQueries.flatMap fun (q, _) => match IndexedChecks.witnessedOf? q with
    | some w => (w.said.ft, w.pos) :: w.first
    | none => []
  ((A.mandatoryQueries.flatMap fun (m, _) => m.2 :: m.1) ++ witnessed).eraseDups.map fun (k, j) => (k, j + 1)

private def appendF (x y : Form) : Form := .comp (.prim "concat") (.pair x y)
private def minusF (x y : Form) : Form := .comp diffF (.pair x y)
private def deltaF (x y : Form) : Form := appendF (minusF x y) (minusF y x)

/-- Facts to the memberships the store keeps for them: each player under the type of its role, and each membership a
sentence states. -/
def keptF (A : App) : Form :=
  .comp (.prim "dedup") (appendF (filedF A.kept A.fl.heads) (Membership.renamedF A.ik A.kept))

/-- Facts to the memberships that follow from the kept ones among them. -/
def followsF (A : App) : Form := Membership.followF A.ik A.kept A.up

/-- Entered facts with the memberships kept for them and all that follow, each once. -/
def fileF (A : App) : Form :=
  .comp (.prim "dedup") (.comp (catF [.sel 1, .sel 2, .comp (followsF A) (.sel 2)]) (.pair (.prim "id") (keptF A)))

/-- A model of filed facts with the memberships only its derived facts give. A player that is an instance of its role's
type already needs no row. -/
def fileModelF (A : App) : Form :=
  let played := minusF (filedF A.ik A.fl.heads) (.prim "id")
  let missing := if (ruleHeads A.S.lv).contains A.ik then
    appendF played (minusF (typeF A.ik) (followsF A)) else played
  let rows := Form.comp (.prim "dedup") (.comp (Membership.renamedF A.ik A.kept) missing)
  .comp (.prim "dedup") (.comp (catF [.sel 1, .sel 2, .comp (followsF A) (.sel 2)]) (.pair (.prim "id") rows))

/-- Whether a fact is one the store keeps to work memberships out from. -/
def isKeptF (A : App) : Form := .comp (.prim "eq") (.pair (.sel 1) (.const (.a A.kept)))

/-- Facts as they are answered: without the kept memberships, which all follow from themselves. -/
def shownF (A : App) : Form := .filter (.comp (.prim "not") (isKeptF A))

/-- Facts as they are stored: of the memberships the kept ones alone, by the fact type's name. -/
def storedF (A : App) : Form :=
  let isRef := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  .comp (.alpha (.cond (isKeptF A) (.comp (.prim "apndl") (.pair (.const (.a A.ik)) (.prim "tl"))) (.prim "id")))
    (.filter (.comp (.prim "not") isRef))

/-- Filed facts to their model, the kept memberships beside it: no rule reads or concludes one, so the closure goes over
the memberships that follow from them alone. -/
def closeF (A : App) : Form := appendF (.comp (.prim "app:model") (shownF A)) (typeF A.kept)

/-- Facts with their filings, and with the Status each instance of a machine's object type stands in over them. -/
def fileWalkF (A : App) : Form :=
  -- The first closure supplies derived witnesses. Only moves enter the
  -- second closure, since a move can invalidate a forecast or a denial.
  let closed := if A.ms.isEmpty then Form.prim "id" else .comp (fileModelF A) (closeF A)
  let moves := Form.comp (walkF A.ik A.cur A.ms A.passed) closed
  .comp (.comp (.prim "dedup") (.comp (.prim "concat") (.pair (.prim "id") moves))) (fileF A)

/-- Entered facts to their model: the facts with their filings and the Status each instance stands in (fileWalkF), the
model of those (app:model), and the filings of what the model derives, so an instance is filed under the object type
of each role it plays in a fact entered or derived. -/
def modelF (A : App) : Form :=
  .comp (fileModelF A) (.comp (closeF A) (fileWalkF A))

/-- A database to the facts it holds, each fact type's rows as facts of it. -/
def factsF (names : List String) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl")))
    (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q (names.map .a))))))

/-- A database to the facts it holds, the memberships by the rows it keeps. -/
def heldFactsF (A : App) : Form := factsF (A.names.map fun n => if n == A.ik then A.kept else n)

/-- Facts to the memberships kept for their players. Only these can disappear with the last role that files them:
an independent type's instance needs no role. The table leaves those types out, so no row is compared with them
(filed_without). -/
def inferredF (A : App) : Form := filedF A.kept (A.fl.heads.without A.independent)

/-- The facts a store holds (heldFactsF) to the ones entered: each with a place, less the filings its roles imply, and
less each that is its fact type's default (app:asked, over all the facts, since the rule for a default can read one
that has no place). An independent object's identifier survives withdrawal of an optional role. A withdrawal of the
reference itself still goes through changeF. -/
def enteredF (A : App) : Form :=
  let stated := Form.comp (Membership.renamedF A.kept A.ik) (minusF (typeF A.kept) (inferredF A))
  let own := appendF (.filter (.comp (.prim "not") (unfitTF A.P))) stated
  if A.dflts.isEmpty then own else
    appendF (.comp (othersF A.dflts) own)
      (.comp (.prim "app:asked") (.pair (appendF (shownF A) (followsF A)) (.const (atoms (A.dflts.map (·.ft))))))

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
remaining witnesses. A value in another role of the same type can keep the
row alive, even on the reverse side of a grouped binary fact. -/
def filingSupportF (A : App) : Form :=
  let rows := A.fl.heads.flatMap fun (k, rs) => rs.flatMap fun (i, ns) =>
    (ns.filter (!A.independent.contains ·)).map fun n => Obj.q [.a n, .q [.a k, .n i]]
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let roles := Form.comp (.alpha (.sel 2)) (.comp (.prim "theta:at_key") (.pair (.sel 3) (.const ix)))
  let probes := Form.comp (.prim "dedup") (.comp (.prim "concat")
    (.comp (.alpha (.comp (.prim "distr") (.pair roles (.sel 2)))) (.sel 3)))
  minusF (.comp (.prim "app:roles") (.pair (.sel 1) probes)) (.sel 2)

/-- ⟨database, actual withdrawals, memberships kept for the additions, old slice⟩.
Compare complete membership facts, including the type. An edit can
restore one endpoint without restoring the other.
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

/-- The same RMAP projection and presence condition as Sql.roleReads.
The values are one bound JSON array. No identifier becomes SQL text.
IN admits exactly the union of the scalar replies. -/
def roleSetRows (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words)) : List Obj :=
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

/-- ⟨database, fact type names⟩ to facts of those relations. -/
def loadFactsF : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl"))) (.prim "app:load"))

/-- Fact types with their rows to facts of them. -/
def factsOfF : Form := .comp (.prim "concat") (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl")))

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
both sides determine which machines can consume their histories. When
closure can produce a membership, keep all roles. -/
def historyProbesF (A : App) (filed old : Form) : Form :=
  let all := allHistoryProbesF A filed
  if (ruleHeads A.S.lv).contains A.ik then all else
  let evidence := Form.comp (typeF A.ik) (appendF old filed)
  .comp (.alpha (.sel 1)) (.comp (.filter (historyMatchF A.ik A.ms))
    (.comp (.prim "distr") (.pair all evidence)))

/-- ⟨database, additions, withdrawals⟩ to the facts the change reaches (Reach), with the values each conclusion is asked
for. The memberships kept of each player are read once, and what follows from them is worked out. A filing the store
holds already, or one the additions restore, is no change. The history of each subject is read beside them. -/
def loadReachedF (A : App) : Form :=
  let ids := Form.comp (.prim "dedup") (.comp (.alpha (.sel 2)) (appendF (.sel 4) (.sel 5)))
  let held := Form.comp (.prim "app:roleSets") (listF [.sel 1, .const (.q [.q [.a A.kept, .n 1]]), ids])
  let all_ := fun f => Form.comp (followsF A) f
  let changed := catF [.sel 2, .sel 3, minusF (.sel 4) (.sel 6), minusF (.sel 5) (.sel 4)]
  let rows := catF [.sel 7, .sel 6, .comp (.prim "app:reach") (.pair (.sel 1) changed)]
  let filed := catF [.sel 2, .sel 3, .sel 4, .sel 5]
  let history := Form.comp (.prim "app:roles") (.pair (.sel 1) (historyProbesF A (.sel 3) (.sel 2)))
  let all := Form.comp (appendF (.sel 2) history) (listF [.sel 1, rows, filed])
  let kept := fun f => Form.comp (keptF A) f
  .comp (.prim "dedup") (.comp all
    (.comp (listF [.sel 1, .sel 2, .sel 3, all_ (.sel 4), all_ (.sel 5), all_ (.sel 6), .sel 6])
      (.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, held])
        (listF [.sel 1, .sel 2, .sel 3, kept (.sel 2), kept (.sel 3)]))))

/-- ⟨database, old slice, additions, withdrawals⟩ to the revised
entered facts beside all retained materializations. Withdrawing a role
can remove only the row kept for it and only after its last support. A
membership that followed goes with the last row it follows from, but an
independent type's instance outlives the role of a subtype, and has a row
of its own from then on. An addition of a fact type with a default stands
beside its mark, so the repair keeps it in the place of what the rules give. -/
def editF (A : App) : Form :=
  let all := followsF A
  let isIk := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  let entered := if A.dflts.isEmpty then Form.sel 3 else appendF (.sel 3) (.comp (entersF A.dflts) (.sel 3))
  let plain := catF [.sel 2, entered, .sel 5, .comp all (.sel 5)]
  let removed := minusF (.sel 4) (minusF (.sel 4) (.sel 2))
  -- ⟨database, old slice, additions, withdrawals, rows for the additions, withdrawn rows, rows that lost their roles⟩
  let gone := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .comp (Membership.renamedF A.ik A.kept) removed,
    .comp (lostFilingsF A) (listF [.sel 1, removed, .sel 5, .sel 2])]
  -- the same and the rows left
  let left := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, appendF (.sel 6) (.sel 7), .sel 7,
    appendF (minusF (.comp (typeF A.kept) (.sel 2)) (appendF (.sel 6) (.sel 7))) (.sel 5)]
  let free := Form.comp (.filter (.comp (.prim "member") (.pair (.sel 3) (.const (atoms A.independent)))))
    (minusF (minusF (.comp all (.sel 7)) (.comp all (.sel 8))) (.sel 4))
  let lowest := Form.comp (Membership.renamedF A.ik A.kept)
    (.comp (minusF (.prim "id") (.comp (Membership.aboveF A.ik A.kept A.up) (Membership.renamedF A.ik A.kept))) free)
  let rows := if A.independent.isEmpty then .sel 8 else appendF (.sel 8) lowest
  let ended := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, rows, .comp all rows]
  let dropped := catF [.comp (.filter (.comp (.prim "not") isIk)) (.sel 4), .sel 6,
    minusF (.comp all (.sel 6)) (.sel 8)]
  let edited := catF [minusF (.sel 2) dropped, entered, .sel 7, .sel 8]
  .comp (.prim "dedup") (.comp
    (.cond (.comp (.prim "null") (.sel 4)) plain (.comp edited (.comp ended (.comp left gone))))
    (listF [.sel 1, .sel 2, .sel 3, .sel 4, .comp (keptF A) (.sel 3)]))

/-- ⟨old slice, edited slice⟩ to the new slice. The conclusions the slice asks for are derived anew.
A fact type with a default is derived anew as any derived one is, beside
the marks of what was entered of it: each the edit adds, and each the old
slice holds that is no default there (app:asked) and the edit keeps. The
result carries the marks the edit added, for a second repair. -/
def rederiveF (A : App) : Form :=
  let D := A.dflts
  let plain (f : Form) := if D.isEmpty then f else .comp (plainF D) f
  let affected := Form.comp A.reach.headsF (.sel 2)
  let derived := (ruleHeads A.S.lv).eraseDups.filter fun k => !A.P.any (·.1 == k) || hasDefault D k
  let clean := Form.comp (A.reach.askedF derived false) (.pair (.sel 1) (.sel 1))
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
  let both := Form.comp (minusF (.sel 1) (minusF (.sel 1) (.sel 2)))
    (.pair (.comp (.prim "app:asked_reached") (.pair (.sel 3) (.sel 2))) (.sel 1))
  let kept := Form.comp (entersF D) (.comp (A.reach.askedF (D.map (·.ft))) (.pair both (.sel 1)))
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
private def discover (A : App) (impact : Impact) : Form :=
  if !A.names.contains Guard.attaches || !A.names.contains Guard.references then withEdits A nilF else
  let read (k : String) (i : Nat) (ids : Form) :=
    bin "app:roles" (.sel 1) (bin "distl" (.const (.q [.a k, .n i])) ids)
  let keys := uniq (.comp (tblReadsF impact) (.sel 5))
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
private def finish (A : App) : Form :=
  let same := op "null" (.sel 5)
  let support := Form.comp (evidence A) (listF [.sel 1, .sel 2, .sel 3, live A, .sel 5])
  let renewed := Form.comp (renewF A) (listF [.sel 3, .sel 5, support])
  let prior := Form.cond (.sel 6) (.sel 3) (.sel 2)
  let next := Form.comp (rederiveF A) (.pair prior (.cond same (.sel 3) renewed))
  listF [.sel 1, .sel 2, .cond (bin "and" same (.sel 6)) (.sel 3) next]

/-- ⟨db, old, edited, declarations, direct subjects, reverse events, already repaired⟩.
An event reached through another role can concern a subject absent
from both endpoints of the original change. Read its history and cells
with the same loader, and union only previously unseen rows. -/
private def extend (A : App) : Form :=
  let other := minusF (.comp (subjectsF A) (.sel 6)) (.sel 5)
  let read := Form.comp (loadReachedF A) (listF [.sel 1, .sel 6, nilF])
  let extra := Form.cond (op "null" other) nilF (minusF read (.sel 2))
  .comp (listF [.sel 1, appendF (.sel 2) (.sel 6), appendF (.sel 3) (.sel 6), .sel 4, .sel 5, .sel 7])
    (listF [.sel 1, .sel 2, .sel 3, .sel 4, appendF (.sel 5) other, extra, .sel 7])

/-- ⟨db, old, revised⟩ to the same without the marks of what the change
entered. A membership the edit took is put back, with a row of its own and
all that follows, where a fact of the repaired slice files it, a default
that stands again or a derived fact resting on nothing that went, and what
reads it is repaired. -/
private def settle (A : App) : Form :=
  let taken := minusF (.comp (typeF A.ik) (.sel 2)) (.sel 3)
  let held := Form.comp (appendF (.prim "id") (followsF A)) (.comp (Membership.renamedF A.ik A.kept)
    (minusF (.sel 4) (minusF (.sel 4) (.comp (filedF A.ik A.fl.heads) (.sel 3)))))
  let refiled := Form.comp (rederiveF A) (.pair (.sel 1) (appendF (.sel 1) (.sel 2)))
  let revised := Form.comp (.cond (op "null" (.sel 2)) (.sel 1) refiled)
    (.pair (.sel 3) (.cond (op "null" (.sel 4)) (.sel 4) held))
  .comp (listF [.sel 1, .sel 2, .comp (plainF A.dflts) revised]) (listF [.sel 1, .sel 2, .sel 3, taken])

/-- ⟨db, old, additions, withdrawals⟩ to ⟨db, old, revised⟩. -/
def model (A : App) (impact : Impact) : Form :=
  let settled (f : Form) := Form.comp (settle A) f
  let direct := Form.comp (subjectsF A) (.comp (fileF A) (appendF (.sel 3) (.sel 4)))
  let edit := listF [.sel 1, .sel 2, editF A, direct]
  let repair := Form.comp (rederiveF A) (.pair (.sel 2) (.sel 3))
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
  let observed := Form.comp (listF [.sel 1, .sel 2, .sel 3, discover A impact, .sel 4, .sel 5]) changed
  let reached := Form.comp (tblReadsF impact) (.sel 6)
  let hits := pick (.prim "member") (bin "distr" needed reached)
  let early := op "not" (op "null" hits)
  let classified := Form.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, early]) observed
  let prepared := listF [.sel 1, .sel 2, .cond (.sel 7) repair (.sel 3), .sel 4, .sel 5, .sel 6, .sel 7]
  let reverse := Form.comp (reverseEvents A) (listF [.sel 1, .cond (.sel 7) delta (.sel 6), .sel 4])
  let expand := listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, reverse, .sel 7]
  settled (.comp (finish A) (.comp (extend A) (.comp expand (.comp prepared classified))))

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

/-- Over ⟨model, old, delta, db, additions, withdrawals⟩. A new violation of a test of a witness names an object that a
new fact of the said leg says, or that lost a fact of a denied one (IndexedChecks.indexedWitnessed). The facts that can
be its witness are read first, and those of the said leg for the objects left without one. -/
private def witnessedDeltaF (S : CSchema) (q : Join.JRule) (w : IndexedChecks.Witnessed) (first rest : List String) :
    Form :=
  let objects (l : Join.Leg) (i : Nat) (facts : Form) : Form :=
    .comp (.alpha (.sel (i + 2))) (.comp (.filter (Observe.observedF [l])) facts)
  let ids := Form.comp (.prim "dedup")
    (catF (objects w.said w.pos (.sel 5) :: w.denied.map fun d => objects d.1 d.2 (.sel 6)))
  -- over ⟨ids, db, additions, withdrawals⟩, the facts the statements answer for each. All UNION branches use ?1.
  let ask (queries : List String) := Form.comp (.prim "concat") (.comp (.alpha (catF (queries.map fun sql =>
    .comp (.prim "sqlite:query") (listF [.sel 1, .const (.a sql), listF [.sel 2]]))))
      (.comp (.prim "distl") (.pair (.sel 2) (.sel 1))))
  let changed (facts : Form) := Form.comp (.prim "dedup") (appendF (minusF facts (.sel 4)) (.sel 3))
  -- the objects none of the changed facts is a witness of
  let mark := "object asked"
  let none' : Join.JRule := { q with legs := { ft := mark, args := [.var 0] } :: w.denied.map Prod.fst }
  let marks := Form.comp (.alpha (listF [.const (.a mark), .prim "id"])) (.sel 1)
  let left := Form.comp (.alpha (.sel 2)) (.comp (overLits S none' (JoinForm.compileJR none')) (appendF marks
    (changed (.sel 5))))
  -- ⟨ids, db, additions, withdrawals, the facts that can be a witness⟩, the ids those left
  let asked := listF [.sel 1, .sel 2, .sel 3, .sel 4, ask first]
  let unwitnessed := listF [left, .sel 2, .sel 3, .sel 4, .sel 5]
  -- ⟨ids, the facts before the change, additions, withdrawals⟩
  let whole := listF [.sel 1, .comp (.prim "dedup") (appendF (.sel 5) (ask rest)), .sel 3, .sel 4]
  let violations := Form.comp (newViolF (overLits S q (JoinForm.compileJR q))) (.pair (changed (.sel 2)) (.sel 2))
  let named := Form.comp (.prim "member") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))
  let exact := Form.comp (.alpha (.sel 1)) (.comp (.filter named)
    (.comp (.prim "distr") (.pair violations (.sel 1))))
  let ifAny (f : Form) := Form.cond (.comp (.prim "null") (.sel 1)) (.const (.q [])) f
  .comp (ifAny (.comp (ifAny (.comp exact whole)) (.comp unwitnessed asked))) (listF [ids, .sel 4, .sel 5, .sel 6])

/-- Over ⟨⟨database, the facts to put, the facts to drop, the store's facts, the model⟩, ⟨database, additions,
withdrawals⟩⟩: what stands in the way of each withdrawn membership that still follows from a row kept under a subtype.
An instance of a type is an instance of its supertypes, so the row is what has to go. A row that the same change puts
in, or that it withdraws and a role gives back, stands in the way of nothing. -/
def stillFollowsF (A : App) : Form :=
  let change := fun i => Form.comp (.sel i) (.sel 2)
  let rows := Form.comp (typeF A.kept) (.comp (.sel 5) (.sel 1))
  let own := Membership.renamedF A.ik A.kept
  -- ⟨the memberships withdrawn that no row of their own keeps, the rows that others follow from⟩
  let asked := .pair (minusF (.comp (typeF A.ik) (change 3)) (.comp (Membership.renamedF A.kept A.ik) rows))
    (minusF (minusF rows (.comp (keptF A) (change 2))) (.comp own (change 3)))
  let follow := Form.comp (Membership.aboveF A.ik A.kept A.up) (listF [.prim "id"])
  -- each such row beside each of them: ⟨membership, row⟩
  let pairs := Form.comp (.prim "concat") (.comp (.alpha (.comp (.prim "distr") (.pair follow (.prim "id")))) (.sel 2))
  let hits := Form.comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))))
    (.comp (.prim "distr") (.pair pairs (.sel 1))))
  let reason := listF [.comp (.prim "implode") (.pair (.const (.a "")) (listF [.const (.a "subtype: each "),
    .comp (.sel 3) (.sel 2), .const (.a " is an instance of "), .comp (.sel 3) (.sel 1)])),
    listF [.comp (.sel 2) (.sel 1)]]
  .cond (.comp (.prim "null") (.comp (typeF A.ik) (change 3))) (.const (.q []))
    (.comp (.alpha reason) (.comp hits asked))

/-- ⟨database, additions, withdrawals⟩ to the verdict on the change and
its guarded delta: ⟨"committed", the facts to put, the facts to drop, the
same two as the store takes them, the withdrawn memberships that still
follow, the violations of deontic constraints that the change adds⟩, or
⟨"refused", the violations⟩. It is only weighed: nothing is stored. A change can be of any fact type the store holds, as where its
rules changed. -/
def weighF (A : App) (impact : Impact) : Form :=
  let loaded := listF [.sel 1, loadReachedF A, .sel 2, .sel 3]
  let model := Form.comp (GuardChange.model A impact) loaded
  -- ⟨database, the facts to put, the facts to drop, the store's facts, the model⟩
  let delta := listF [.sel 1, .comp diffF (.pair (.sel 3) (.sel 2)), .comp diffF (.pair (.sel 2) (.sel 3)), .sel 2,
    .sel 3]
  -- Where a rule concludes a membership, the store keeps a row for the one
  -- that nothing else gives.
  let concluded := (ruleHeads A.S.lv).contains A.ik
  let puts := if concluded then appendF (.comp (storedF A) (.sel 2))
    (minusF (.comp (typeF A.ik) (.sel 2)) (.comp (followsF A) (.sel 5))) else .comp (storedF A) (.sel 2)
  let drops := if concluded then .comp (.prim "dedup") (appendF (.comp (storedF A) (.sel 3)) (.comp (typeF A.ik) (.sel 3)))
    else .comp (storedF A) (.sel 3)
  -- ⟨that, each constraint's added violations over the model⟩. The delta is closed, so a test
  -- is rechecked only where one of its legs observes a changed fact (Observe.observedAddF_exact).
  let verdict := fun (S : CSchema) => Observe.newCFWith S
    (fun m ordinary => match A.mandatoryQueries.lookup m with
      | none => ordinary
      | some queries => mandatoryDeltaF m queries)
    (fun q ordinary => match A.witnessQueries.lookup q, IndexedChecks.witnessedOf? q with
      | some (first, rest), some w => witnessedDeltaF S q w first rest
      | _, _ => ordinary)
  let edit := listF [.sel 5, .sel 4, .comp (.prim "concat") (.pair (.sel 2) (.sel 3)), .sel 1, .sel 2, .sel 3]
  let judged := .pair (.prim "id") (.comp (verdict A.S) edit)
  -- a deontic constraint warns and the change stands, so it is asked only where nothing refuses the change
  let D := A.duties
  let warned := if (D.ucs.length + D.mcs.length + D.tests.length + D.xucs.length + D.subs.length) == 0 then
    Form.const (.q []) else .comp (namedF A.says.dns) (.comp (verdict D) edit)
  -- ⟨⟨the delta, each constraint's added violations⟩, ⟨the delta, the change⟩⟩
  let given := Form.comp (.sel 1) (.sel 1)
  .comp (.cond (.comp allNullF (.comp (.sel 2) (.sel 1)))
      (listF [.const (.a "committed"), .comp (shownF A) (.comp (.sel 2) given), .comp (shownF A) (.comp (.sel 3) given),
        .comp (.pair puts drops) given, .comp (stillFollowsF A) (.sel 2), .comp warned given])
      (listF [.const (.a "refused"), .comp (namedF A.ns) (.comp (.sel 2) (.sel 1))]))
    (.comp (.pair (.comp judged (.sel 1)) (.prim "id")) (.pair (.comp delta model) (.prim "id")))

/-- What a user, a call or a page supposes: a change of facts that can be entered, weighed (weighF). It is refused
where a membership it withdraws would still follow, each named with the subtype it follows from. -/
def changeF (A : App) : Form :=
  let unfit := .comp (.filter (unfitTF A.P)) (.comp (.prim "concat") (.pair (.sel 2) (.sel 3)))
  let stands := .cond (.comp (.prim "eq") (.pair (.sel 1) (.const (.a "committed"))))
    (.comp (.prim "not") (.comp (.prim "null") (.sel 5))) (.const F)
  .cond (.comp (.prim "null") unfit)
    (.comp (.cond stands (listF [.const (.a "refused"), .sel 5]) (.prim "id")) (.prim "app:weigh"))
    (listF [.const (.a "refused"), listF [listF [.const (.a "fits no fact type"), unfit]]])

/-- ⟨database, additions, withdrawals⟩ to the change made: it is supposed
(app:suppose), and where nothing refuses it its delta is one database
program, of the rows the store keeps. No program is run for a refused change. The answer to one made is ⟨"committed",
the facts put, the facts dropped, what the store answered⟩, and ⟨"warnings", the violations of deontic constraints
that the change adds⟩ after them where it adds any. -/
def commitF (A : App) (suppose : String := "app:suppose") : Form :=
  -- Clear the optional columns before removing the reference. A
  -- compound scheme can declare its columns after instance-of.
  let isRef := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  let drops := if A.independent.isEmpty then Form.prim "app:drop_steps" else
    Form.comp (.prim "app:drop_steps") (.comp (.prim "concat")
      (.pair (.filter (.comp (.prim "not") isRef)) (.filter isRef)))
  let puts := Form.comp (.sel 2) (.sel 2)
  let gone := Form.comp (.sel 3) (.sel 2)
  let rows := fun i => Form.comp (.sel i) (.comp (.sel 4) (.sel 2))
  let warned := Form.comp (.sel 6) (.sel 2)
  let made := listF [.const (.a "committed"), puts, gone, .comp (.prim "sqlite:program") (.pair (.sel 1)
    (.comp (.prim "concat") (.pair (.comp drops (rows 2)) (.comp (.prim "app:put_steps") (rows 1)))))]
  .comp (.cond (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 2)) (.const (.a "committed"))))
      (.cond (.comp (.prim "null") warned) made (.comp (.prim "concat")
        (listF [made, listF [listF [.const (.a "warnings"), warned]]])))
      (.sel 2))
    (.pair (.sel 1) (.prim suppose))

/-- Facts to enter, written in one judged step (app:change) where each fits a fact type with a place. -/
def writeF (A : App) : Form :=
  let unfit := Form.comp (.filter (unfitTF A.P)) (.sel 2)
  .cond (.comp (.prim "null") unfit) (.comp (.prim "app:change") (listF [.sel 1, .sel 2, .const (.q [])]))
    (listF [.const (.a "refused"), listF [listF [.const (.a "fits no fact type"), unfit]]])

/-- Facts entered for the store and no caller, as what a call answers or a compile carries is. -/
def enterF (A : App) : Form := .comp (writeF A) (.pair dbF (argF 1))

/-- assert [facts]: each fact a fact type's name and its values in role order, written in one judged step. As create,
replace and retract, it is refused where one of the facts it names holds another than the caller in a role that only
the writer fills (Actor.signedF). -/
def assertF (A : App) : Form := Actor.signedF A.signed (.sel 2) (argF 1) (enterF A)

/-- A write asked for as a row, behind the check of the facts the row names. -/
private def signedRowF (A : App) (write : Form) : Form :=
  Actor.signedF A.signed (.sel 2) (.comp (rowFactsF A.P) (argF 1)) write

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
  signedRowF A <| .cond (.comp (.prim "null") (.comp (.prim "tl") row))
    (.cond (.comp (.prim "null") ref)
      (listF [.const (.a "refused"), listF [listF [.const (.a "no reference population"), name]]])
      (.comp (writeF A) (.pair dbF ref)))
    (.comp (writeF A) (.pair dbF (.comp (rowFactsF A.P) row)))

/-- retract [row]: the row's facts dropped (rowFactsF), or, where the row is its collection and id alone, every fact
of a fact type with a place in which the entity plays a role (playsF), in one step judged over the model the change
leaves; a collection that names no object type refused. An entity withdrawn takes with it what others say of it: the
row names the entity, and none of them. -/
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
  signedRowF A <| .comp (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3)))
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
  signedRowF A <| .comp (.prim "app:change") (listF [dbF, row, .comp (.prim "app:roles") (.pair dbF probes)])

/-! ### orient: what an agent reads first

orient [name] answers the context of an App or a Domain over each Domain in scope: the App's navigable Domains, or the
Domain named, with each Domain one of them reaches. First each instance that is required orientation and stands in no
terminal Status, in each Domain of the scope that one of its most specific types belongs to, as ⟨the Domain,
ObjectTypeInstanceIsRequiredOrientation, the instance, ⟨facts, what get answers of it but that fact⟩⟩; then each
Domain's Description, as ⟨the Domain, the fact type, the text⟩. On the empty name it answers the work: for each type a
machine walked governs, each Status an instance stands in and each a Transition from one of those leads to, in the
machine's order, with how many stand there, each with the events that trigger a Transition it may take; then the facts
the model lacks for that answer, and how many there are.
The forms run over ⟨T, x⟩, T the database, and ask it for the rows about x alone. -/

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

/-- Over ⟨T, x⟩: the rows the store holds of a fact type, none where it holds no such fact type. -/
def rowsF (held : List String) (n : String) : Form :=
  if held.contains n then
    .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "app:load") (.pair (.sel 1) (.const (.q [.a n])))))
  else .const (.q [])

/-- Over ⟨T, v⟩: the rows of a fact type whose column j is v. -/
def whereF (held : List String) (n : String) (j : Nat) : Form :=
  if held.contains n then
    .comp (.alpha (.prim "tl")) (.comp (.prim "app:roles") (.pair (.sel 1)
      (listF [.pair (.const (.q [.a n, .n j])) (.sel 2)])))
  else .const (.q [])

/-- Over ⟨T, vs⟩: the rows of a fact type whose column j is one of vs. -/
def amongF (held : List String) (n : String) (j : Nat) : Form :=
  if held.contains n then
    .comp (.alpha (.prim "tl")) (.comp (.prim "app:roleSets") (listF [.sel 1, .const (.q [.q [.a n, .n j]]),
      .comp (.prim "dedup") (.sel 2)]))
  else .const (.q [])

/-- Over ⟨T, xs⟩: g over ⟨T, x⟩ for each x. -/
def eachF (g : Form) : Form := .comp (.alpha g) (.prim "distl")

/-- Over ⟨T, name⟩: an App's navigable Domains, or the name alone where it names no App. -/
def domainsF (held : List String) (k : OrientKeys) : Form :=
  .comp (.cond (.comp (.prim "null") (.sel 1)) (listF [.sel 2]) (.sel 1))
    (.pair (.comp (.alpha (.sel 2)) (whereF held k.app 1)) (.sel 2))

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
  -- over ⟨T, instances, where each stands⟩, then ⟨instances, where each stands, the terminal ones of those Statuses⟩
  let ends := Form.comp (.alpha (.sel 1)) (.comp (amongF held k.term 1) (.pair (.sel 1) (.comp (.alpha (.sel 2)) (.sel 3))))
  let done := Form.comp (.alpha (.comp (.sel 1) (.sel 1))) (.comp (.filter (.comp (.prim "member")
    (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))) (.comp (.prim "distr") (.pair (.sel 2) (.sel 3))))
  .comp (.comp diffF (.pair (.sel 1) done)) (.comp (listF [.sel 2, .sel 3, ends])
    (.comp (listF [.sel 1, .sel 2, amongF held k.cur 1]) (.pair (.sel 1) (.comp (.alpha (.sel 1)) (rowsF held k.req)))))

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
def reqRowF (held : List String) (k : OrientKeys) (R : Roles) : Form :=
  let doms := .comp (.alpha (.sel 2)) (.comp (amongF held k.dom 1)
    (.pair (.sel 1) (.comp (mostF held k) (.pair (.sel 1) (.sel 2)))))
  let inScope := .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.sel 2))))
    (.comp (.prim "distr") (.pair doms (.sel 3))))
  let facts := .pair (.const (.a "facts")) (.comp (.filter (.comp (.prim "not") (.comp (.prim "eq")
    (.pair (.sel 1) (.const (.a k.req)))))) (.comp groupedF (.comp (subjectF R) (.pair (.sel 1) (.sel 2)))))
  .comp (.alpha (listF [.sel 1, .const (.a k.req), .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)]))
    (.comp (.prim "distr") (.pair inScope (.pair (.sel 2) facts)))

/-- Over ⟨T, scope⟩: the required orientation of the scope. -/
def reqRowsF (held : List String) (k : OrientKeys) (R : Roles) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (reqRowF held k R)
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
    (.comp (amongF held k.gov 2) (.pair (.sel 1) types))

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
  let unlabelled := .comp (.comp diffF (.pair (.sel 2) (.comp (.alpha (.sel 1)) (amongF held k.label 1))))
    (.pair (.sel 1) (.comp (.alpha (.sel 1)) (.comp (whereF held k.trDef 2) mT)))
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
      (.comp (.prim "concat") (.comp (.pair (reqRowsF A.names k A.roles) (descF A.names k))
        (.pair (.sel 1) (scopeF A.names k)))))
    (.pair dbF (argF 1))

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

/-- The fact types that can be entered, that rules or aggregates give too, and that have no default: a store does not
tell what was entered of them, so all it holds of them counts as entered (enteredF). -/
def App.untold (A : App) : List String :=
  let given := Std.HashSet.ofList (A.S.rules.map (·.head) ++ A.S.aggs.map (·.head))
  (A.P.map (·.1)).filter fun k => given.contains k && !hasDefault A.dflts k

/-- What gives those: their rules, with all they are derived from. -/
def App.givers (A : App) : List String := (closeOver (upward A.S) A.untold).toList

/-- The facts the readings say, as app:told answers them, to what the rules give over them and their memberships of the
fact types whose entered facts are not told (App.untold). Those that no such fact type is derived from are not asked. -/
def givenF (A : App) : Form :=
  let walked := A.givers.contains A.cur || A.givers.contains A.passed
  .comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (atoms A.untold)))))
    (.comp (.prim "app:told_model") (.comp (shownF A) (if walked then fileWalkF A else fileF A)))

/-- facts: the facts written to the store since it was built, its entered facts (enteredF) less those its readings say
(app:told) and what their rules give where a store does not tell (givenF), each a fact type and one value for each of
its roles, as assert takes them; what a compile carries from a store into the store it builds. A fact with a sealed
value is one the readings say where they say one in its place (placeF), so a secret the .env changes, or a key the host
changes, is not carried. So no value is needed there, and app:told leaves each closed: the .env may have changed since
it was read. -/
def factsVerbF (A : App) : Form :=
  let said := Form.comp (storedF A) (fileF A)
  let told := if A.untold.isEmpty then .comp said (.prim "app:told") else
    .comp (.prim "concat") (.comp (.pair said (givenF A)) (.prim "app:told"))
  let both : Form := .pair (.comp (enteredF A) (.comp (heldFactsF A) dbF)) told
  match placeF A with
  | some p => .comp (diffByF p) both
  | none => .comp diffF both

/-- cells: each fact type the store holds with the link to its rows, ⟨verb, arguments⟩. The store is its collections, and
a collection's rows are asked for by its name (AREST, Corollary 3). -/
def cellLinksF (names : List String) : Form :=
  .const (.q (names.map fun n => .q [.a n, .q [.a "ask", .q [.q [.q [.a "1", .a n]]]]]))

/-- ask [tests]: each population a test ⟨1, name⟩ names, a fact type with its rows, that passes every test ⟨i, value⟩,
its name (i 1) or its rows (i 2) equal to the value. Tests that name none are answered the store's cells, each with the
link to its rows. -/
def askF (names : List String) : Form :=
  let tests := argF 1
  let byName : Form := .comp (.prim "eq") (.pair (.sel 1) (.const (.a "1")))
  let named : Form := .comp (.filter (.comp (.prim "member") (.pair (.prim "id") (.const (.q (names.map .a))))))
    (.comp (.alpha (.sel 2)) (.comp (.filter byName) tests))
  let pops : Form := .comp (.prim "app:load") (.pair dbF named)
  -- over ⟨population, test⟩: whether the part of the population the test names equals its value
  let pass : Form := .cond (.comp byName (.sel 2))
    (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 2))))
    (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 1)) (.comp (.sel 2) (.sel 2))))
  .cond (.comp (.prim "null") (.comp (.filter byName) tests)) (cellLinksF names)
    (.comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "null")
        (.comp (.filter (.comp (.prim "not") pass)) (.prim "distl"))))
      (.comp (.prim "distr") (.pair pops tests))))

/-- validate: each violation of a constraint the store holds at rest, beside the constraint's name, as a write it
refuses lists them: the violations over the store's facts that hold over none (checkAllF), each violation once. ik is
the fact type the constraints read by the value of its second role. -/
def validateIn (s : CSchema) (ik : String) (names ns : List String) : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.prim "dedup") (.sel 2)))) (.comp (namedF ns) (.comp (checkAllF s ik)
    (.comp (heldF ik) (cellsF names))))

def validateF (A : App) : Form := validateIn A.S A.ik A.names A.ns

/-- verify: T where the store holds no violation (validateF) and is the model of its entered facts (modelF), no fact
of either missing from the other. The memberships compared are all that follow from the rows of each. -/
def verifyF (A : App) : Form :=
  -- over the call: ⟨the store's facts, the model of its entered facts⟩
  let both : Form := .comp (.pair (.comp (shownF A) (appendF (.prim "id") (followsF A)))
    (.comp (shownF A) (.comp (modelF A) (enteredF A)))) (.comp (heldFactsF A) dbF)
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
    (.pair dbF (argF 1))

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
  .comp (.comp diffF (.pair (.comp (shownF A) (modelF A)) (.prim "id")))
    (.comp (enteredF A) (.comp (heldFactsF A) dbF))

/-- schema: each table of the store's map with its columns and its key's columns. -/
def schemaF (A : App) : Form :=
  .const (.q (A.tabs.map fun (n, cs, ks) => .q [.a n, .q (cs.map .a), .q (ks.map .a)]))

/-- propose: each fact type's descriptor, by name in order: its name, its players, the roles of each uniqueness
constraint over it and the roles each object of a player must play there, each role counted from 1. -/
def proposeF (A : App) : Form :=
  let num (i : Nat) : Obj := .a (toString (i + 1))
  .const (.q ((A.fts.toArray.qsort (fun a b => decide (a.1 < b.1))).toList.map fun (k, ps) =>
    let ucs := (A.S.ucs.filter (·.1 == k)).map fun u => Obj.q (u.2.map num)
    let mand := ((A.S.mcs.filter (·.2.1 == k)).map (·.2.2)).eraseDups
    .q [.a k, .q (ps.map .a), .q ucs, .q (mand.map num)]))

/-- Over ⟨database, name⟩, each of these fact types with its rows whose first value is the name, those with none left
out. -/
def firstIsF (ks : List String) : Form := .comp groupedF (subjectRowsF ks)

/-- tutor [name]: the verbalization pattern of that name, each fact type of its family, form, example and note with
its row; a name that is no pattern's answers each pattern's name. -/
def tutorF (A : App) : Form :=
  let ks := ["VerbalizationPatternIsInPatternFamily", "VerbalizationPatternHasPatternForm",
    "VerbalizationPatternHasPatternExample", "VerbalizationPatternHasPatternNote"].filter A.names.contains
  let found : Form := .comp (firstIsF ks) (.pair dbF (argF 1))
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

/-- Over ⟨id, fact⟩ to the marks of the roles the id stands at in the fact, of at most n roles. -/
def marksF (n : Nat) : Form :=
  .comp (.prim "concat") (listF ((List.range n).map fun j =>
    .cond (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 2)) (.const (.n (j + 1)))))
      (.cond (.comp (.prim "eq") (.pair (.comp (.sel (j + 2)) (.sel 2)) (.sel 1)))
        (listF [listF [.comp (.prim "implode") (.pair (.const (.a "")) (listF [.const (.a (Reach.asked "")),
          .comp (.sel 1) (.sel 2), .const (.a s!" at {j + 1}")])), .sel 1]]) (.const (.q [])))
      (.const (.q []))))

/-- Over ⟨two rows alike under a uniqueness constraint each, an id⟩, those of which one holds the id. -/
def namingF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 2) (.comp (.prim "concat") (.sel 1)))))
    (.prim "distr"))

/-- Over ⟨what the constraints about an id read, as heldF keys it, its marks, its facts, the id⟩: each constraint's
name with its violations about the id, those with none left out. -/
def About.checkF (a : About) (ik : String) : Form :=
  let joins : CSchema := {
    ucs := [], mcs := [], rules := [], tests := (a.mands ++ a.tests).map (·.2), subs := a.subs.map (·.2), lits := a.lits }
  let rows : CSchema := { ucs := a.ucs.map (·.2), mcs := [], rules := [], xucs := a.xucs.map (·.2), lits := a.lits }
  let m := a.mands.length
  -- a mandatory's violation is the object, the one value of its join's row
  let plain (i : Nat) (f : Form) : Form := if i < m then .comp (.alpha (.sel 2)) f else f
  let asked := .comp (listF ((List.range (m + a.tests.length + a.subs.length)).map fun i => plain i (.sel (i + 1))))
    (.comp (checkTouchedF joins ik) (.pair (.sel 1) (.sel 2)))
  let alike := .comp (listF ((List.range (a.ucs.length + a.xucs.length)).map fun i =>
    .comp namingF (.pair (.comp (.sel (i + 1)) (.sel 1)) (.sel 2))))
    (.pair (.comp (checkTouchedF rows ik) (.pair (.sel 1) (.sel 3))) (.sel 4))
  -- a constraint asked at several roles is said once, with each of its violations once
  let once := .comp (.alpha (.pair (.sel 1) (.comp (.alpha (.sel 2)) Sql.typeFactsF))) (.comp Sql.byTypeF
    (.comp (.prim "dedup") (.comp (.prim "concat") (.alpha (.prim "distl")))))
  .comp once (.comp (.prim "concat") (.pair
    (.comp (namedF ((a.mands ++ a.tests).map (·.1) ++ a.subs.map (·.1))) asked)
    (.comp (namedF (a.ucs.map (·.1) ++ a.xucs.map (·.1))) alike)))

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
The constraints are asked for the rows that hold the entity, over what they read for those (About). -/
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
  -- over ⟨database, id, the id's facts⟩: each fact whose fact type has a reading, as a unit
  let units : Form := .comp (.prim "concat") (.comp (.alpha pop) (.comp (.filter has) (.comp (.alpha triple)
    (.comp (.prim "distr") (.pair (.comp groupedF (.sel 3)) (.pair rds (.sel 2)))))))
  let marks : Form := .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (marksF ((A.fts.map (·.2.length)).foldl max 0)))
    (.comp (.prim "distl") (.pair (.sel 2) (.sel 3)))))
  -- over ⟨database, id, the id's facts, its marks⟩: the facts, the marks and what the constraints read from them
  let bearing : Form := .comp (heldF A.ik) (.comp groupedF (.comp (.prim "dedup") (.comp (.prim "concat")
    (listF [.sel 3, .sel 4, .comp (.prim "app:reach_about") (.pair (.sel 1) (.sel 4))]))))
  let obs : Form := .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.sel 2))
      (.comp (.prim "theta:at_key") (.pair (.sel 2) (.sel 1)))))
    (.comp (.prim "distl") (.pair (keyed (A.says.ob.map fun (x, t) => .q [.a x, .a t]))
      (.comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.sel 2)) (.sel 1))))))))
  .comp (listF [.sel 1, .sel 2, .sel 3, .cond (.comp (.prim "null") (.sel 2)) (.const (.a "T")) (.const (.a "F"))])
    (.comp (listF [.comp (.alpha (.sel 1)) (.sel 1), .sel 2, obs])
      (.comp (listF [units, .comp (A.about.checkF A.ik) (listF [bearing, .sel 4, .sel 3, .sel 2])])
        (.comp (listF [.sel 1, .sel 2, .sel 3, marks]) (.comp (listF [.sel 1, .sel 2, subjectF A.roles])
          (.pair dbF (argF 1))))))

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
  let question : Form := listF [val "operation", .comp (firstIsF ofOp) (.pair dbF (val "operation")),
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
  [("query", queryF), ("assert", assertF A), ("create", createF A), ("cells", cellLinksF A.names),
    ("get", getF A.roles), ("retract", retractF A), ("replace", replaceF A), ("orient", orientF A {}),
    ("actions", actionsF A {}), ("facts", factsVerbF A), ("ask", askF A.names), ("validate", validateF A),
    ("verify", verifyF A), ("schema", schemaF A), ("rmap", rmapF A), ("nav", navF A), ("derive", deriveF A),
    ("propose", proposeF A), ("describe", describeIn A.names true targets), ("declarations", cellsF Bootstrap.exported),
    ("tutor", tutorF A), ("synthesize", synthesizeF A),
    ("drive", driveF A)]

/-- A database to the tools a host lists: the rows of Function has Description whose Function is one of the verbs
served. -/
def toolsF (served : List String) : Form :=
  .comp (.alpha (.prim "tl")) (.comp (.prim "app:roleSets")
    (listF [.prim "id", .const (.q [.q [.a "FunctionHasDescription", .n 1]]), .const (.q (served.map .a))]))

/-- The verbs that judge each call by its caller's grants: resource and actions answer what the caller may read and
take, and submit commits an offer made to that caller. Every other verb takes its caller for the store's own, so a host
that answers over a network lists and applies these alone (app:checked). -/
def checkedVerbs : List String := ["resource", "navigate", "panes", "actions", "submit"]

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
    ("route:is_installed", .comp (.prim "eq") (.pair (.sel 1) (w "installed"))),
    ("route:installed", .sel 1),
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
def recoveredDefs (m : Bootstrap.Model) (mapping : Bootstrap.Mapping) (s : CSchema) (R : Roles)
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
  let served := [("query", queryF), ("get", getF R), ("rmap", rmapIn mapping.tables),
    ("validate", validateIn s Bootstrap.instances names (vnames s player)),
    ("nav", navIn mapping.tables), ("actions", actionsIn names ms {}), ("say", sayF m),
    ("declarations", cellsF Bootstrap.exported), ("describe", describeIn names false (targetsOf m)),
    ("consequences", consequencesF m)] ++ extra
  [("app:load", Sql.loadF ix), ("app:roles", readRolesF
      (Sql.roleReads mapping.top mapping.own mapping.group m.fts)),
    ("app:roleSets", readRoleSetsF (Sql.keyed (roleSetRows mapping m.fts))), ("app:query", Ask.queryF ix), ("app:tools", toolsF (served.map Prod.fst))] ++
    (served.map fun (n, f) => ("verb:" ++ n, f)) ++ routeDefs

end Core.Serve
