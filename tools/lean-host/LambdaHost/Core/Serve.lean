import LambdaHost.Core.Ask
import LambdaHost.Core.ChangeItems
import LambdaHost.Core.Parts
import LambdaHost.Core.Impact
import LambdaHost.Core.Controls
import LambdaHost.Core.Program
import LambdaHost.Core.GuardPlan
import LambdaHost.Core.Observe
import LambdaHost.Core.Woken
import LambdaHost.Core.IndexedChecks
import LambdaHost.Core.Check
import LambdaHost.Core.DefaultForms
import LambdaHost.Core.Entering
import LambdaHost.Core.Split
import LambdaHost.Core.Actor
import LambdaHost.Core.ReachCorrect
import LambdaHost.Core.Membership
import LambdaHost.Core.Moves
import LambdaHost.Core.Pages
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

/-- Each constraint's name in vnames' order with the sentence that says it, by what each sentence gives: the first where
several say it. -/
def saidBy (S : CSchema) (player : String → Nat → String) (sentences : List (CSchema × String)) :
    List (String × Option String) :=
  let ix : Std.HashMap String (List (CSchema × String)) := sentences.foldr (fun g m =>
    (vnames g.1 player).foldl (fun m n => m.insert n (g :: m.getD n [])) m) {}
  (singles S).flatMap fun s => (vnames s player).map fun n =>
    (n, ((ix.getD n []).find? fun g => givesAll g.1 s).map (·.2))

/-- What a violation of each constraint is answered with, in vnames' order: the sentence that says it, the canonical
reading of its constraint (Definition 5), and where none does its name by its roles (vnames) after a prefix. -/
def tnames (S : CSchema) (player : String → Nat → String) (sentences : List (CSchema × String))
    (untold : String := "") : List String :=
  (saidBy S player sentences).map fun (n, s) => s.getD (untold ++ n)

/-- The Text of each constraint of the deontic schema D, the sentence that says it. The judge of a draft reads it, and a
constraint that no Predicate decides is judged by its Text (Constraint is semantic, metamodel/core.md). -/
def dutyTexts (D : CSchema) (player : String → Nat → String) (sentences : List (CSchema × String)) : List Fact :=
  ((Bootstrap.dutyNames D).zip (saidBy D player sentences)).filterMap fun (c, _, s) =>
    s.map fun t => ("ConstraintHasText", [c, t])

/-- What each constraint of a schema finds, in vnames' order, as it is told: the violations of a uniqueness constraint
are pairs of rows, each pair both ways round, and it is told by the rows, each once. -/
def tellings (S : CSchema) : List (Form → Form) :=
  let rows := fun (f : Form) => .comp (.comp (.prim "dedup") (.prim "concat")) f
  S.ucs.map (fun _ => rows) ++ S.mcs.map (fun _ => id) ++ S.tests.map (fun _ => id) ++ S.xucs.map (fun _ => rows) ++
    S.subs.map fun _ => id

/-- A list of each constraint's added violations, in the order of the names ns, to each list that holds one beside its
constraint's name, as it is told. -/
def namedF (ns : List String) (tell : List (Form → Form) := []) : Form :=
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (listF (ns.mapIdx fun i n => .pair (.const (.a n)) (tell.getD i id (.sel (i + 1)))))

/-- Over ⟨id, a fact without its first value⟩, the fact with the id for it. -/
def rowFactF : Form :=
  .comp (.prim "apndl") (.pair (.comp (.sel 1) (.sel 2)) (.comp (.prim "apndl")
    (.pair (.sel 1) (.comp (.prim "tl") (.sel 2)))))

/-- A row, ⟨⟨collection, id⟩, ⟨fact type, value, …⟩, …⟩, to its facts: each fact type with the id and what is said beside
it, or with the id alone where the fact type has a place of one role and none of so many. -/
def rowFactsF (P : List (String × Nat)) : Form :=
  .comp (.alpha (.cond (.comp (unfitTF P) rowFactF) (listF [.comp (.sel 1) (.sel 2), .sel 1]) rowFactF))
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

/-- The instance-of facts filing a list of facts answers, ik the instance-of fact type's name: for each fact and each
row of its fact type in the filing table, the value at the row's position beside each of its names. -/
def filed (ik : String) (fl : Filing) (P : List Fact) : List Fact :=
  P.flatMap fun f => ((fl.lookup f.1).getD []).flatMap fun (i, ns) =>
    match f.2[i - 1]? with
    | some v => ns.map fun n => (ik, [v, n])
    | none => []

/-- What is defined of a fact's fact type under this name, over the fact. -/
def ofTypeF (p : String) : Form := .comp (.prim "apply") (.pair (Sql.nameF p [.sel 1]) (.prim "id"))

/-- Facts to the instance-of facts filing them (filed), but for those of the types out. What a fact files is a
definition of its fact type. -/
def filedF (ik : String) (out : List String := []) : Form :=
  let pairs := Form.comp (.prim "concat") (.alpha (ofTypeF "files "))
  let kept := if out.isEmpty then pairs else .comp (.filter (.comp (.prim "not") (.comp (.prim "member")
    (.pair (.sel 2) (.const (atoms out)))))) pairs
  .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a ik)) (.prim "id")))) kept

/-- Over a fact of a fact type with these filed roles: its value at each beside the role's object type. -/
def filesF (rs : List (Nat × List String)) : Form :=
  listF (rs.flatMap fun (i, ns) => ns.head?.toList.map fun n => listF [.sel (i + 1), .const (.a n)])

/-- Whether rules conclude the facts of a fact's type, whether the type triggers a Transition, and whether both. -/
def derivedF : Form := .comp (.sel 1) (ofTypeF "kind ")
def triggerF : Form := .comp (.sel 2) (ofTypeF "kind ")
def givenF : Form := .comp (.sel 3) (ofTypeF "kind ")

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
type at each role it plays. An open role is asked of every subject, so it stands under no type. -/
def rolesIn (ik : String) (fts : List (String × List String)) (fl : Filing) (names : List String)
    (opened : List (String × Nat)) : Roles where
  ik
  played :=
    let typed : List (String × String × Nat) :=
      (fl.flatMap fun (k, rs) => rs.filterMap fun (i, ns) => ns.head?.map (·, k, i)) ++
        ((fts.lookup ik).bind (·[1]?)).toList.map (·, ik, 2)
    typed.filter fun r => !opened.contains r.2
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

/-- A mandatory constraint as a write asks it. Who plays a role that files them is an instance (Subject.narrow_same), so
whether one is an instance is asked of the other roles alone: the open ones, and those that file no one. -/
def Filing.narrow (fl : Filing) (ik : String) (opened : List (String × Nat)) (m : List (String × Nat) × String × Nat) :
    List (String × Nat) × String × Nat :=
  if m.2 = (ik, 0) then
    let ix := fl.index
    (m.1.filter fun r => r != (ik, 0) &&
      (opened.contains (r.1, r.2 + 1) || !(ix.getD r.1 []).any fun x => x.1 == r.2 + 1 && !x.2.isEmpty), m.2)
  else m

/-- Facts to each fact type among them with its rows. -/
def groupedF : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.alpha (.prim "tl")) Sql.typeFactsF))) Sql.byTypeF

/-- Rows as roles answered them, ⟨fact type, rows⟩ each, to each fact type once with its rows. A fact is read twice only
where it names the subject at two roles, so the rows of a fact type that one role answered are left as they are. -/
def joinedF : Form :=
  let rows := Form.cond (.comp (.prim "null") (.prim "tl")) (.comp (.sel 2) (.sel 1))
    (.comp (.prim "dedup") (.comp (.prim "concat") (.alpha (.sel 2))))
  .comp (.alpha (.pair (.sel 1) (.comp rows (.prim "theta:at_key"))))
    (.comp (.prim "distr") (.pair (.comp (.prim "dedup") (.alpha (.sel 1)))
      (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id")))))

/-- ⟨database, id⟩ to each fact type in which the id plays a role with those rows of it: what files it, what is held at
each role the types it is filed under play, and at each open role. An id filed under no type is a value, asked for at
each role a value plays. -/
def playedF (R : Roles) : Form :=
  let ix := Sql.keyed (R.played.map fun (n, k, i) => .q [.a n, .q [.a k, .n i]])
  let these (rs : List (String × Nat)) : Form := .const (.q (rs.map fun (k, i) => .q [.a k, .n i]))
  let ask (roles : Form) : Form := .comp (.prim "app:rows") (.pair (.sel 1) (.comp (.prim "distr") (.pair roles (.sel 2))))
  -- over ⟨database, id, the rows that file it⟩
  let mine := Form.comp (.alpha (.sel 2)) (.comp (.prim "concat")
    (.comp (.alpha (.comp (.prim "theta:at_key") (.pair (.sel 2) (.const ix)))) (.comp (.sel 2) (.comp (.sel 1) (.sel 3)))))
  .comp joinedF (.comp (.cond (.comp (.prim "null") (.sel 3)) (ask (these (R.values ++ R.opened)))
      (.comp (.prim "concat") (.pair (.sel 3) (ask (.comp (.prim "concat") (.pair mine (these R.opened)))))))
    (listF [.sel 1, .sel 2, ask (these [(R.ik, 1)])]))

/-- Fact types with their rows to facts of them. -/
def factsOfF : Form := .comp (.prim "concat") (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl")))

/-- ⟨database, id⟩ to the facts in which the id plays a role. -/
def subjectF (R : Roles) : Form := .comp factsOfF (playedF R)

/-- get [id]: each fact type in which the id plays a role with those rows of it. -/
def getF (R : Roles) : Form := .comp (playedF R) (.pair dbF (argF 1))

/-! ### Where an instance stands in its machine

An instance of a machine's object type stands in the Status the store holds of it, and in the machine's initial one
until a trigger moves it. A fact of a trigger's fact type that names the instance in the role the machine's object type
plays takes one Transition when a write states it (Moves).
The ordinary readings supply leaf initials and the status of an explicitly bound machine. -/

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

/-- What the rules conclude of these fact types over facts said. -/
def concluded (R : List Join.JRule) (ks : List String) (said : List Fact) : List Fact :=
  let need := closeOver (along (R.flatMap fun r => r.legs.map fun l => (r.head, l.ft))) ks
  stratSpec (R.filter (need.contains ·.head)) (said.filter (need.contains ·.1))

/-- Read the machines from what is said of them and what the metamodel concludes of that (state.md). An instance starts
at the leaf initial Status of its machine and takes the Transitions that exit the Status it stands in: the machine's
own, those of a machine nested in it, and those that leave the composite Status around it, the innermost machine's
first. A Transition into a composite Status enters its machine at the leaf initial one. Event names resolve against
the same readings as the other bindings, and a repeated player does not identify a trigger role. Beside the machines
stand the Transitions of which the source, the target or the trigger is not read. -/
def machines (facts : String → List (List String)) (fts : List (String × List Verbalization.Words))
    (resolve : String → Option String) : List Machine × List String := Id.run do
  let pairs := fun k => (facts k).filterMap fun | [a, b] => some (a, b) | _ => none
  let owner := pairs "TransitionIsDefinedInStateMachineDefinition"
  let dst := pairs "TransitionIsToStatus"
  let events := pairs "TransitionIsTriggeredByEventType"
  let nested := pairs "StatusHasSubMachineStateMachineDefinition"
  let within := pairs "StatusIsDefinedInStateMachineDefinition"
  let leaf := pairs "StatusIsLeafInitialInStateMachineDefinition"
  let ended := pairs "StatusEndsStateMachineDefinition"
  let exits := facts "TransitionExitsStatusInStateMachineDefinition"
  let parents := pairs Bootstrap.sub
  let start := fun d => match leaf.filter (·.2 == d) with | [(s, _)] => some s | _ => none
  let enter := fun s => match nested.lookup s with | some d => start d | none => some s
  -- the definitions around a nested one: the deeper it stands, the more
  let around := fun d => ((nested.filter (·.2 == d)).flatMap fun (s, _) =>
    (within.filter (·.1 == s)).map (·.2)).eraseDups
  let inward := ((owner.map fun (tr, d) => (tr, (around d).length)).mergeSort fun a b => a.2 ≥ b.2).map (·.1)
  let mut read : List String := []
  let mut unread : List String := []
  let mut ms := #[]
  for (smd, ty) in pairs "StateMachineDefinitionIsForObjectType" do
    let some first := start smd | continue
    let mut types := [ty]
    for _ in [0:parents.length] do
      let next := (parents.filterMap fun (x, y) =>
        if types.contains x && !types.contains y then some y else none).eraseDups
      if next.isEmpty then break
      types := types ++ next
    let trigger (event : String) : Option (String × Nat) := do
      let k ← resolve event
      let ns := (← fts.lookup k).map (" ".intercalate ·)
      -- every instance is an Object Type Instance, the type above all others
      let pos ← (triggerRole? ty types ns).or (triggerRole? ty ["Object Type Instance"] ns)
      return (k, pos)
    let mine := exits.filterMap fun
      | [tr, s, d] => if d == smd && (nested.lookup s).isNone then some (tr, s) else none
      | _ => none
    let mut steps := #[]
    for tr in inward do
      let sources := (mine.filter (·.1 == tr)).map (·.2)
      if sources.isEmpty && !owner.contains (tr, smd) then continue
      match sources, (dst.lookup tr).bind enter, (events.lookup tr).bind trigger with
      | _ :: _, some b, some (k, pos) =>
        read := tr :: read
        for a in sources do steps := steps.push (Step.mk tr a b k pos)
      | _, _, _ => unread := unread ++ [tr]
    let ends := (ended.filter fun (_, d) => (around d).contains smd).map (·.1)
    ms := ms.push (Machine.mk ty first (order steps.toList) ends)
  return (ms.toList, unread.eraseDups.filter (!read.contains ·))

/-- The fact types of them that the metamodel's rules conclude. -/
def machineHeads : List String := ["TransitionIsDefinedInStateMachineDefinition",
  "StatusIsDefinedInStateMachineDefinition", "StatusIsLeafInitialInStateMachineDefinition",
  "StatusEndsStateMachineDefinition", "TransitionExitsStatusInStateMachineDefinition"]

/-- The machine that a Transition states is its own, and the rules give one only to a Transition that states none. -/
def statedMachine : Dflt where
  ft := "TransitionIsDefinedInStateMachineDefinition"
  mark := "entered TransitionIsDefinedInStateMachineDefinition"
  n := 2
  keys := [[0]]

/-- What the rules conclude of the machines from the facts said. -/
def machineFacts (R : List Join.JRule) (said : List Fact) : List Fact :=
  let D := [statedMachine]
  concluded (R.map (yield D) ++ D.map standRule) machineHeads (said.map (mark D))

/-- Each Transition with its machine, those that state it first. -/
def ownedBy (concluded : List Fact) (said : List (List String)) : List (List String) :=
  said ++ (ofType concluded statedMachine.ft).filter (!said.contains ·)

/-- The machines that the facts said and the rules give. -/
def machinesOf (R : List Join.JRule) (said : List Fact) (fts : List (String × List Verbalization.Words))
    (resolve : String → Option String) : List Machine × List String :=
  let all := machineFacts R said
  machines (fun k => if k == statedMachine.ft then ownedBy all (ofType said k)
    else ofType (if machineHeads.contains k then all else said) k) fts resolve

/-- What synthesize speaks and checks an entity by: each fact type's reading as it is said, ⟨fact type, the words
before its first role, the words between each role and the next, the words after its last role, the player of each
role⟩; the deontic schema and each of its constraints' names; and each noun with each obligation no constraint states
that names it, the sentence the readings say it in. -/
structure Says where
  rd : List (String × String × List String × String × List String) := []
  D : CSchema := { ucs := [], mcs := [], rules := [] }
  dns : List String := []
  ob : List (String × String) := []

/-- What the served verbs are built over: the schema, the places, each constraint's name in the order a judged write
lists their violations, the fact types the store holds, where an entity plays its roles, the instance-of fact type's
name, the filing table, the name of the fact type of the Status an instance stands in, the machines walked, the map's
tables (each with its columns and its key's), and each fact type with the names of its players. -/
structure App where
  S : CSchema
  P : List (String × Nat)
  /-- The places that only what another system answers fills, and no caller (readPlaces). -/
  reads : List (String × Nat) := []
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
  /-- The tables the app is browsed by: its own, and each fact type read from its other roles (Mapping.pages). -/
  pages : List (String × List String × List String) := []
  /-- The collections whose ids the store gives, each with the statement that answers the next (numberedF). -/
  counted : List (String × String) := []
  /-- Each constraint the readings give by its name, with the sentence that gives it (givenIn). -/
  told : List (String × String) := []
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
  /-- The fact types that rules derive and that take input, each with the name what is entered of it is kept under. -/
  enters : List Dflt := []
  /-- Where a subject plays a role, and whether that is checked to say every role a rule can fill. -/
  roles : Roles := {}
  rolesOk : Bool := false
  /-- What files every fact type the store holds, those that only rules give among them. -/
  filing : Filing := []
  /-- What a fact calls, ⟨fact type, position from 0, Predicate⟩: the Predicate the fact type is activated by, for the
  player of that role (Calls.activations). -/
  calls : List (String × Nat × String) := []
  /-- The fact types that are for a call alone (metamodel/federation.md): what a write or get answers leaves them out. -/
  briefs : List String := []
  /-- The tests that are asked of a change and of no state: what may become of a value (Until). -/
  updates : List Join.JRule := []

/-- The calls that are to be made and those that were made (instances.md). -/
def owed := "PredicateIsOwedForObjectTypeInstance"
def performed := "PredicateIsPerformedForObjectTypeInstance"

/-- Every place of a fact the store is given, by a caller or by another system. -/
def App.places (A : App) : List (String × Nat) := A.P ++ A.reads

/-- The schema with what is entered of a derived fact type as a fact type of its own (EnteredKept). -/
def App.whole (A : App) : CSchema := marked A.S A.enters

/-- The names a caller sees: each fact type's, and not those what is entered is kept under. -/
def App.shown (A : App) : List String := A.names.filter fun k => !isMark A.enters k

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

def App.arity (A : App) : List (String × Nat) :=
  A.fts.map (fun (k, ns) => (k, ns.length)) ++ A.enters.map fun d => (d.mark, d.n)

/-- The app with where its subjects play a role, fl what files every fact type the store holds: a machine's facts say
an instance's Status whatever its object type. -/
def App.withRoles (A : App) (fl : Filing) : App :=
  let rules := plainRules A.S A.enters
  let ix := fl.index
  let first := [A.cur, A.passed].flatMap fun k => (ix.getD k []).map fun (i, _) => (k, i)
  let opened := fl.opened A.ik rules first
  { A with roles := rolesIn A.ik A.fts fl A.names opened, filing := fl
           rolesOk := fl.settled A.ik rules opened && A.up.whole && fl.follows A.up }

/-- The deontic schema, over the literal values the schema says. -/
def App.duties (A : App) : CSchema := { A.says.D with lits := A.S.lits }

private def appendF (x y : Form) : Form := .comp (.prim "concat") (.pair x y)
private def minusF (x y : Form) : Form := .comp diffF (.pair x y)
private def deltaF (x y : Form) : Form := appendF (minusF x y) (minusF y x)

/-- Facts to the memberships the store keeps for them: each player under the type of its role, and each membership a
sentence states. -/
def keptF (A : App) : Form :=
  .comp (.prim "dedup") (appendF (filedF A.kept) (Membership.renamedF A.ik A.kept))

/-- Facts to the memberships that follow from the kept ones among them. -/
def followsF (A : App) : Form := Membership.followF A.ik A.kept A.up

/-- Entered facts with the memberships kept for them and all that follow, each once. -/
def fileF (A : App) : Form :=
  .comp (.prim "dedup") (.comp (catF [.sel 1, .sel 2, .comp (followsF A) (.sel 2)]) (.pair (.prim "id") (keptF A)))

/-- A model of filed facts with the memberships only its derived facts give. A player that is an instance of its role's
type already needs no row. -/
def fileModelF (A : App) : Form :=
  let played := minusF (filedF A.ik) (.prim "id")
  let missing := if (ruleHeads A.S.lv).contains A.ik then
    appendF played (minusF (typeF A.ik) (followsF A)) else played
  let rows := Form.comp (.prim "dedup") (.comp (Membership.renamedF A.ik A.kept) missing)
  .comp (.prim "dedup") (.comp (catF [.sel 1, .sel 2, .comp (followsF A) (.sel 2)]) (.pair (.prim "id") rows))

/-- Whether a fact is one the store keeps to work memberships out from. -/
def isKeptF (A : App) : Form := .comp (.prim "eq") (.pair (.sel 1) (.const (.a A.kept)))

/-- Facts without the kept memberships, which all follow from themselves. -/
def shownF (A : App) : Form := .filter (.comp (.prim "not") (isKeptF A))

/-- Facts as they are answered: those shown, without the names what is entered is kept under. -/
def toldF (A : App) : Form := if A.enters.isEmpty then shownF A else .comp (plainF A.enters) (shownF A)

/-- Facts, or fact types with their rows, without those that are for a call alone. -/
def briefedF (A : App) (f : Form) : Form :=
  if A.briefs.isEmpty then f else
    .comp (.filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1) (.const (.q (A.briefs.map .a))))))) f

/-- Facts as they are stored: of the memberships the kept ones alone, by the fact type's name. -/
def storedF (A : App) : Form :=
  let isRef := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  .comp (.alpha (.cond (isKeptF A) (.comp (.prim "apndl") (.pair (.const (.a A.ik)) (.prim "tl"))) (.prim "id")))
    (.filter (.comp (.prim "not") isRef))

/-- Filed facts to their model, the kept memberships beside it: no rule reads or concludes one, so the closure goes over
the memberships that follow from them alone. A fact entered of a derived fact type is entered under the name it is kept
under. -/
def closeF (A : App) : Form :=
  let given := if A.enters.isEmpty then shownF A else .comp (markF A.enters) (shownF A)
  appendF (.comp (.prim "app:model") given) (typeF A.kept)

namespace Motion

private def op (k : String) (f : Form) := Form.comp (.prim k) f
private def bin (k : String) (x y : Form) := op k (.pair x y)
private def uniq := op "dedup"
private def nilF := Form.const (.q [])
private def pick (p xs : Form) := Form.comp (.filter p) xs
private def each (f xs : Form) := Form.comp (.alpha f) xs
private def col (i : Nat) (xs : Form) := each (.sel i) xs
private def byKey (i : Nat) (xs ks : Form) :=
  col 1 (pick (bin "member" (.comp (.sel i) (.sel 1)) (.sel 2)) (bin "distr" xs ks))
private def rows (k : String) (p : Form) := Form.comp (typeF k) p
private def keyed (xs : Form) := bin "theta:keyed" (.const (.n 1)) xs

/-- The fact types that trigger a Transition and that rules give. -/
def given (A : App) : List String := (eventKeys A.ms).filter (ruleHeads A.S.lv).contains

/-- How often a write's triggers are applied at most: those it states once, those that rules give once, and once more
for each step whose trigger rules derive from a Status or a passage. -/
def rounds (A : App) : Nat :=
  let moving := (given A).filter fun k =>
    let from' := closeOver (upward A.S) [k]
    from'.contains A.cur || from'.contains A.passed
  (if (given A).isEmpty then 1 else 2) + ((A.ms.flatMap (·.steps)).filter (moving.contains ·.k)).length

/-- ⟨the facts by fact type, triggers⟩ to the instances they move, each with the Status it held, the one it stands in
now and the Transitions it passed (Moves.moved). -/
private def movedF (A : App) : Form := catF (A.ms.map (Moves.moveF A.ik A.cur))

/-- ⟨facts, moves⟩ to the facts with the moves made: the Status each instance held gives way to the one it stands in,
and each Transition it passed is a fact. -/
private def makeF (A : App) : Form :=
  let row (i : Nat) := each (listF [.const (.a A.cur), .sel 1, .sel i]) (.sel 2)
  let steps := op "concat" (each (.comp (.alpha (listF [.const (.a A.passed), .sel 1, .sel 2]))
    (bin "distl" (.sel 1) (.sel 4))) (.sel 2))
  uniq (catF [minusF (.sel 1) (row 2), row 3, steps])

/-- Filed facts to them with the moves of all their triggers, as facts said together are the first write of a store:
the triggers said are judged first, and those that rules give once they have moved the instances (model). -/
def arriveF (A : App) : Form :=
  let closed := Form.comp (.comp (fileModelF A) (closeF A)) (.sel 1)
  let said := minusF (pick triggerF (.sel 1)) (.sel 2)
  -- ⟨facts, triggers judged, whether more may follow⟩, with ⟨triggers to judge, the facts' model, the triggers said⟩
  -- after them
  let asked := Form.comp (listF [.sel 1, .sel 2,
      .cond (op "null" (.sel 4)) (minusF (pick triggerF (.sel 3)) (.sel 2)) (.sel 4), .sel 3, .sel 4])
    (listF [.sel 1, .sel 2, closed, said])
  let moves := Form.comp (listF [.sel 1, appendF (.sel 2) (.sel 3),
    .comp (movedF A) (.pair (keyed (.sel 4)) (.sel 3)), .sel 5]) asked
  let judge := Form.comp (listF [.comp (makeF A) (.pair (.sel 1) (.sel 3)), .sel 2,
    op "not" (bin "and" (op "null" (.sel 3)) (op "null" (.sel 4)))]) moves
  let first := Form.comp judge (listF [.prim "id", nilF, .const T])
  let run := Form.comp (.sel 1) (.comp (.iter (rounds A - 1) (.cond (.sel 3) judge (.prim "id"))) first)
  if A.ms.isEmpty then .prim "id" else
  if !(given A).isEmpty then run else .cond (op "null" (pick triggerF (.prim "id"))) (.prim "id") run

/-- ⟨facts, instances⟩ to the Status the facts say each of the instances stands in. -/
private def standF (A : App) : Form :=
  col 1 (pick (bin "theta:has_key" (.comp (.sel 2) (.sel 1)) (.sel 2))
    (bin "distr" (rows A.cur (.sel 1)) (keyed (each (.pair (.prim "id") (.prim "id")) (.sel 2)))))

/-- The Status, among facts, of each instance that has passed a Transition by them. A move states it, as it states the
passage, so both are entered facts, though no caller can enter one. -/
def standingF (A : App) : Form :=
  if A.ms.isEmpty then nilF else .comp (standF A) (.pair (.prim "id") (col 2 (typeF A.passed)))

/-- ⟨database, facts⟩ to the facts with the Status in which each instance stands that a passage or a trigger among them
names. An instance that stands where it started is told apart by it from one whose trigger has yet to arrive. -/
def namedF (A : App) : Form :=
  if A.ms.isEmpty then .sel 2 else
  let places := (A.passed, 1) :: (A.ms.flatMap fun m => m.steps.map fun s => (s.k, s.pos)).eraseDups
  let names := uniq (catF (places.map fun (k, i) => col (i + 1) (rows k (.sel 2))))
  appendF (.sel 2) (op "app:roleSets" (listF [.sel 1, .const (.q [.q [.a A.cur, .n 1]]), names]))

end Motion

/-- Facts said together with their filings, and with the moves of the triggers among them made. -/
def saidF (A : App) : Form := .comp (Motion.arriveF A) (fileF A)

/-- Entered facts to their model: the facts with their filings, the model of those (app:model), and the filings of what
the model derives, so an instance is filed under the object type of each role it plays in a fact entered or derived.
Where an instance has moved, the Status it stands in is among the facts entered (Motion.standingF). -/
def modelF (A : App) : Form := .comp (fileModelF A) (.comp (closeF A) (fileF A))

/-- A database to the facts it holds, each fact type's rows as facts of it. -/
def factsF (names : List String) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl")))
    (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q (names.map .a))))))

/-- A database to the facts it holds, the memberships by the rows it keeps. -/
def heldFactsF (A : App) : Form := factsF (A.names.map fun n => if n == A.ik then A.kept else n)

/-- Facts to the memberships kept for their players. Only these can disappear with the last role that files them:
an independent type's instance needs no role. The table leaves those types out, so no row is compared with them
(filed_without). -/
def inferredF (A : App) : Form := filedF A.kept A.independent

/-- Facts to those of them that were entered, with the memberships stated: each other fact with a place, the
Transitions passed, and of a derived fact type what is kept as entered of it. -/
def enteredOfF (A : App) (stated : Form) : Form :=
  let isRef := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  let own := catF [.filter (.comp (.prim "not") (.cond isRef (.const T) (unfitTF A.places))), stated, typeF A.passed]
  if A.enters.isEmpty then own else appendF (.comp (othersF A.enters) own) (standF A.enters)

/-- The facts a store holds (heldFactsF) to the ones entered (enteredOfF): the memberships are those that no role
implies, and with the Transitions passed goes the Status they led to (Motion.standingF). An independent object's
identifier survives withdrawal of an optional role. A withdrawal of the reference itself still goes through changeF. -/
def enteredF (A : App) : Form :=
  let stated := Form.comp (Membership.renamedF A.kept A.ik) (minusF (typeF A.kept) (inferredF A))
  appendF (enteredOfF A stated) (Motion.standingF A)

/-! ### Signed writes

The change is calculated over the stored relations the affected heads and
constraints read. Keep the other heads as inputs, including supports for
derivations whose own legs did not change. Only the instances that the
triggers it brings name can move. -/

/-- The trigger fact types and the roles that identify subjects. -/
def triggers (A : App) : List (String × Nat) :=
  (A.ms.flatMap fun m => m.steps.map fun s => (s.k, s.pos)).eraseDups

/-- ⟨database, actual withdrawals, outstanding memberships⟩ to their
remaining witnesses, but for those of the types out. A value in another role of the same type can keep the
row alive, even on the reverse side of a grouped binary fact. -/
def filingSupportF (A : App) (out : List String := A.independent) : Form :=
  let rows := A.fl.heads.flatMap fun (k, rs) => rs.flatMap fun (i, ns) =>
    (ns.filter (!out.contains ·)).map fun n => Obj.q [.a n, .q [.a k, .n i]]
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
slice is repaired (Motion.settleF). -/
def lostFilingsF (A : App) : Form :=
  let pending := minusF (.comp (inferredF A) (.sel 2)) (.sel 3)
  let unsure := Form.comp (.filter derivedF) (.sel 4)
  let unsupported := minusF (.sel 3) (.comp (inferredF A) (minusF (filingSupportF A) unsure))
  .comp (.cond (.comp (.prim "null") (.sel 3)) (.sel 3) unsupported)
    (listF [.sel 1, .sel 2, pending, .sel 4])

/-- ⟨database, ⟨⟨fact type, role⟩, player⟩ each⟩ to facts
in primary role order, by the statement so named. Values are always bound parameters. -/
def readRolesF (p : String) : Form :=
  let role := Form.comp (.sel 1) (.sel 2)
  let query := Sql.statementF p [.comp (.sel 1) role, .const (.a " "), .comp (.sel 2) role]
  let rows := Form.comp (.prim "sqlite:query")
    (listF [.sel 1, query, listF [.comp (.sel 2) (.sel 2)]])
  let facts := Form.comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.comp (.sel 1) role) rows))
  .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha facts) (.prim "distl")))

/-- ⟨database, ⟨⟨fact type, role⟩, player⟩ each⟩ to each of those fact types with the rows its role answers, but for a
role that answers none. -/
def roleRowsF (p : String) : Form :=
  let role := Form.comp (.sel 1) (.sel 2)
  let rows := Form.comp (.prim "sqlite:query") (listF [.sel 1,
    Sql.statementF p [.comp (.sel 1) role, .const (.a " "), .comp (.sel 2) role], listF [.comp (.sel 2) (.sel 2)]])
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (.comp (.alpha (.pair (.comp (.sel 1) role) rows)) (.prim "distl"))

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
def readRoleSetsF : Form :=
  let empty := Form.const (.q [])
  let nil := fun x => Form.comp (.prim "null") x
  let singleton := Form.comp (.prim "app:roles") (.pair (.sel 1)
    (.comp (.prim "distr") (.pair (.sel 2) (.comp (.sel 1) (.sel 3)))))
  let packed := Form.comp (.prim "distr") (.pair (.sel 2) (Sql.listTextF (.sel 3)))
  let batch := Form.comp (readRolesF Sql.manyAt) (.pair (.sel 1) packed)
  .cond (nil (.sel 2)) empty (.cond (nil (.sel 3)) empty
    (.cond (nil (.comp (.prim "tl") (.sel 3))) singleton batch))

/-- ⟨database, fact type names⟩ to facts of those relations. -/
def loadFactsF : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl"))) (.prim "app:load"))

/-- The fact types whose definitions are told apart by a fact's second value. -/
def App.apart (A : App) : List String := if A.ik.isEmpty then [] else [A.ik]

/-- ⟨database, additions, withdrawals⟩ to the facts of the store that the edit itself is made over, and no more: the
memberships kept of each player, read once, with what follows from them, those of the facts it adds or withdraws that
are held, and where each player stands, as each instance does whose Status an addition states. Of a player that a withdrawn fact files, the derived facts that file it too
are read as well, since one of them can go with the same edit. A filing the store holds already, or one the additions
restore, is no change. -/
def loadedF (A : App) : Form :=
  let ids := Form.comp (.prim "dedup") (.comp (.alpha (.sel 2)) (appendF (.sel 4) (.sel 5)))
  let held := Form.comp (.prim "app:roleSets") (listF [.sel 1, .const (.q [.q [.a A.kept, .n 1]]), ids])
  let all_ := fun f => Form.comp (followsF A) f
  let changed := catF [.sel 2, .sel 3, minusF (.sel 4) (.sel 6), minusF (.sel 5) (.sel 4)]
  let state := Change.stateF (.sel 1) (.const (.q [])) (.const (.q []))
  let players := Form.comp (.prim "dedup") (.comp (.alpha (.sel 2)) (appendF (.sel 7) (.comp (typeF A.cur) (.sel 2))))
  let standing := [A.cur, A.passed].filter (· != "")
  let stands := if standing.isEmpty then Form.const (.q []) else
    .comp (.prim "app:roleSets") (listF [.sel 1, .const (.q (standing.map fun k => .q [.a k, .n 1])), players])
  let filing := Form.comp (.filter derivedF)
    (.comp (filingSupportF A) (listF [.sel 1, .sel 3, .comp (inferredF A) (.sel 3)]))
  let rows := catF [.sel 7, .sel 6, .comp (Change.callF A.apart "held ") (.pair changed state), stands,
    .cond (.comp (.prim "null") (.sel 3)) (.sel 3) filing]
  let kept := fun f => Form.comp (keptF A) f
  .comp (.prim "dedup") (.comp rows
    (.comp (listF [.sel 1, .sel 2, .sel 3, all_ (.sel 4), all_ (.sel 5), all_ (.sel 6), .sel 6])
      (.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, held])
        (listF [.sel 1, .sel 2, .sel 3, kept (.sel 2), kept (.sel 3)]))))

/-- ⟨database, old slice, additions, withdrawals⟩ to the revised
entered facts beside all retained materializations. Withdrawing a role
can remove only the row kept for it and only after its last support. A
membership that followed goes with the last row it follows from, but an
independent type's instance outlives the role of a subtype, and has a row
of its own from then on. -/
def editF (A : App) : Form :=
  let all := followsF A
  let isIk := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  let plain := catF [.sel 2, .sel 3, .sel 5, .comp all (.sel 5)]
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
  let edited := catF [minusF (.sel 2) dropped, .sel 3, .sel 7, .sel 8]
  .comp (.prim "dedup") (.comp
    (.cond (.comp (.prim "null") (.sel 4)) plain (.comp edited (.comp ended (.comp left gone))))
    (listF [.sel 1, .sel 2, .sel 3, .sel 4, .comp (keptF A) (.sel 3)]))

/-- ⟨database, old, now, edited⟩ to ⟨database, old, now⟩ with all that follows from the edit. The store less the old
facts, with those that hold now, is a state (Change): the edit is a change of it, followed from the facts it adds and
takes, and what that loses of the store joins the old. -/
def followedF : Form :=
  let out := Form.comp (.prim "change:follow")
    (listF [Change.stateF (.sel 1) (.sel 2) (.sel 3), minusF (.sel 3) (.sel 4), minusF (.sel 4) (.sel 3)])
  let (lost, gained) := (Form.comp (.sel 1) (.sel 4), Form.comp (.sel 2) (.sel 4))
  .comp (listF [.sel 1, appendF (.sel 2) (minusF lost (.sel 3)), appendF (minusF (.sel 3) lost) gained])
    (listF [.sel 1, .sel 2, .sel 3, out])

/-! ### The triggers a write brings

A trigger is applied when a write states its fact (Moves): the event is the input, whether or not the store holds the
fact already. So a trigger that found no Transition is stated again to take one. A write's triggers are the facts of
the fact types that trigger a Transition among its additions, but for those it withdraws too, as a replaced row does
with what it leaves alone; after them come the ones its rules newly derive. Each moves its instance from the Status it
holds, a stored fact. A guard is asked when its event arrives, over the facts that the event finds: those of the store
and those said with it, and not what rules conclude from the event. So a Transition that a page offers is taken. An
event that rules derive finds the facts that the write leaves. Triggers a rule derives from a Status can
move an instance again. Withdrawing the trigger of the step an instance took last takes the step back, so what is owed
for it is owed no more. -/
namespace Motion

/-- A deleted fact cannot be recovered as evidence from the database before the write. -/
private def overlay (stored before after : Form) := uniq (appendF (minusF stored before) after)

/-- ⟨database, old, base, triggers⟩ to the guards of the Transitions those trigger, each with every fact type it
references, as the write leaves them. A missing reference still blocks its guard. -/
private def guardsF (A : App) : Form :=
  let steps := A.ms.flatMap (·.steps)
  let ix := keyedIx ((eventKeys A.ms).map fun k =>
    .q [.a k, .q (((steps.filter (·.k == k)).map (·.tr)).eraseDups.map .a)])
  let ts := uniq (op "concat" (col 2 (op "concat" (each (bin "theta:at_key" (.prim "id") (.const ix))
    (uniq (col 1 (.sel 4)))))))
  let load := Form.comp (Guard.declarationsF A.names) (.pair (.sel 1) ts)
  let kinds := [Guard.attaches, Guard.references]
  let decls (p : Form) := catF (kinds.map fun k => rows k p)
  let all := Form.comp loadFactsF (.pair (.sel 1) (.const (atoms (kinds.filter A.names.contains))))
  .cond (op "null" (deltaF (decls (.sel 2)) (decls (.sel 3)))) load (overlay all (decls (.sel 2)) (decls (.sel 3)))

/-- ⟨database, old, base, guards, triggers, stated, ⟨old, base⟩ as the triggers find them⟩ to the facts the guards ask
for: those of the fact types they reference that name a player of a trigger first. They tell a guard alone and are never
stored. -/
private def witnessesF (A : App) : Form :=
  let keys := uniq (col 3 (rows Guard.references (.sel 4)))
  let players := op "concat" (each (.prim "tl") (.sel 5))
  .comp (overlay (bin "app:roles" (.sel 1) (.comp (Guard.probesF A.names) (.pair (.sel 4) (.sel 5))))
      (byKey 1 (.sel 2) (.sel 4)) (byKey 1 (.sel 3) (.sel 4)))
    (listF [.sel 1, .comp (.sel 1) (.sel 7), .comp (.sel 2) (.sel 7), keys, players])

/-- ⟨database, old, base, guards, triggers, instances whose Status the write states, ⟨old, base⟩ as the triggers find
them⟩ to the instances they move, over the facts by fact type. An instance whose Status is stated stands there and does
not move. -/
private def movesF (A : App) : Form :=
  let over := catF [rows A.ik (.sel 3), rows A.cur (.sel 3), .sel 4, witnessesF A]
  let moves := Form.comp (movedF A) (.pair (keyed over) (.sel 5))
  .cond (op "null" (.sel 6)) moves (col 1 (pick (op "not" (bin "member" (.comp (.sel 1) (.sel 1)) (.sel 2)))
    (bin "distr" moves (.sel 6))))

/-- ⟨database, base, withdrawals⟩ with a step taken back for each instance a withdrawn trigger moved by it: the instance
stands at the step's target, has passed it, and no other fact of the trigger's fact type names it. A Transition out of a
composite Status is a step from each Status inside it, and the instance left the one it had entered and by no other
step has left. -/
private def undoF (A : App) (m : Machine) (st : Step) : Form :=
  let taken := rows st.k (.sel 3)
  -- ⟨database, base, withdrawals, instances⟩ to the ones no fact names in that role
  let stored := bin "app:roles" (.sel 1) (bin "distl" (.const (.q [.a st.k, .n st.pos])) (.sel 4))
  let free := minusF (.sel 4) (col (st.pos + 1) (appendF (rows st.k (.sel 2)) (minusF stored (.sel 3))))
  let has (k v : String) := bin "member" (listF [.const (.a k), .sel 1, .const (.a v)]) (.sel 2)
  let some_ (ts : List Step) : Form :=
    (ts.map (·.tr)).eraseDups.foldr (fun t rest => .cond (has A.passed t) (.const T) rest) (.const F)
  let left : Form := if (m.steps.filter (·.tr == st.tr)).length == 1 then .const T else
    .cond (some_ (m.steps.filter fun t => t.src == st.src && t.tr != st.tr)) (.const F)
      (if st.src == m.start then .const T else some_ (m.steps.filter (·.dst == st.src)))
  let back := col 1 (pick (.cond (bin "and" (has A.cur st.dst) (has A.passed st.tr)) left (.const F))
    (bin "distr" free (.sel 2)))
  -- ⟨base, instances to take back⟩
  let row (k v : String) := each (listF [.const (.a k), .prim "id", .const (.a v)]) (.sel 2)
  let undone := appendF (minusF (.sel 1) (appendF (row A.cur st.dst) (row A.passed st.tr))) (row A.cur st.src)
  .cond (op "null" taken) (.prim "id") (listF [.sel 1, .comp undone (.pair (.sel 2)
    (.comp back (listF [.sel 1, .sel 2, .sel 3, uniq (col (st.pos + 1) taken)]))), .sel 3])

/-- ⟨database, old, now⟩ to the same without the Statuses and passages of the instances that are a machine's no more, and
without what followed from those. It is asked once the edit is settled (settleF): an instance that a derived fact still
files has left nothing, and stands where it stood. -/
private def leaveF (A : App) : Form :=
  let one (m : Machine) : Form :=
    let members (p : Form) := col 2 (pick (bin "eq" (.sel 3) (.const (.a m.ty))) (rows A.ik p))
    let own (k : String) (vs : List String) := pick (bin "member" (.sel 3) (.const (atoms vs))) (rows k (.sel 2))
    -- ⟨the instances that left, base⟩
    .comp (.cond (op "null" (.sel 1)) nilF
        (byKey 2 (appendF (own A.cur (Moves.statuses m)) (own A.passed (m.steps.map (·.tr)))) (.sel 1)))
      (.pair (minusF (members (.sel 1)) (members (.sel 2))) (.sel 2))
  let gone := Form.comp (catF (A.ms.map one)) (.pair (.sel 2) (.sel 3))
  .comp (.cond (op "null" (.sel 4)) (listF [.sel 1, .sel 2, .sel 3])
      (.comp followedF (listF [.sel 1, .sel 2, .sel 3, minusF (.sel 3) (.sel 4)])))
    (listF [.sel 1, .sel 2, .sel 3, gone])

/-- ⟨database, old, now⟩ to the same with each membership the edit took that still stands. One is put back, with a
row of its own and all that follows, where a fact that holds now files it, a default that stands again or a derived
fact resting on nothing that went, and what reads it follows. -/
private def settleF (A : App) : Form :=
  let taken := minusF (.comp (typeF A.ik) (.sel 2)) (.sel 3)
  let held := Form.comp (appendF (.prim "id") (followsF A)) (.comp (Membership.renamedF A.ik A.kept)
    (minusF (.sel 4) (minusF (.sel 4) (.comp (filedF A.ik) (.sel 3)))))
  .comp (.cond (op "null" (.sel 4)) (listF [.sel 1, .sel 2, .sel 3])
      (.comp followedF (listF [.sel 1, .sel 2, .sel 3, uniq (appendF (.sel 3) held)])))
    (listF [.sel 1, .sel 2, .sel 3, taken])

/-- ⟨database, old, now⟩ and ids to the same with where the ids stand among the facts read. -/
private def standingAtF (A : App) (ids : Form) : Form :=
  let kinds := [A.ik, A.cur, A.passed].filter (· != "")
  let read := .comp (.prim "app:roleSets") (listF [.sel 1, .const (.q (kinds.map fun k => .q [.a k, .n 1])), ids])
  .comp (listF [.sel 1, appendF (.sel 2) (.sel 4), appendF (.sel 3) (.sel 4)])
    (listF [.sel 1, .sel 2, .sel 3, minusF read (.sel 2)])

/-- ⟨database, old, now⟩ to the same with the players filed that the write's facts of the kinds newly name, and what
follows from that. The kinds are those with a role that a rule can fill with what no leg files (Filing.opened): an object
that a rule's conclusion names is an instance of the role's object type, as it is in a build (fileModelF). -/
private def bringF (A : App) (kinds : List String := (A.roles.opened.map Prod.fst).eraseDups) : Form :=
  if kinds.isEmpty then .prim "id" else
  let fresh := pick (bin "member" (.sel 1) (.const (atoms kinds))) (minusF (.sel 3) (.sel 2))
  let asked := listF [.sel 1, .sel 2, .sel 3, minusF (.comp (filedF A.ik) fresh) (.sel 3)]
  -- ⟨⟨database, old, now⟩, the memberships that are not among the facts read⟩
  let read := listF [standingAtF A (uniq (col 2 (.sel 4))), .sel 4]
  let rows := Form.comp (appendF (.prim "id") (followsF A)) (.comp (Membership.renamedF A.ik A.kept) (.sel 4))
  .comp (.cond (op "null" (.sel 4)) (listF [.sel 1, .sel 2, .sel 3]) (.comp
      (.cond (op "null" (.sel 4)) (listF [.sel 1, .sel 2, .sel 3])
        (.comp followedF (listF [.sel 1, .sel 2, .sel 3, uniq (appendF (.sel 3) rows)])))
      (.comp (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1),
        minusF (.sel 2) (.comp (.sel 3) (.sel 1))]) read)))
    asked

/-- Over ⟨⟨database, old, now⟩, triggers, instances whose Status the write states, triggers to judge after them, ⟨old,
now⟩ as the triggers find them⟩, where there is a trigger: the same with the moves made and what follows from them, and
with the triggers to judge next: those newly derived, and the later ones that still hold. They find what there is then. -/
private def applyF (A : App) : Form :=
  let ids := Form.comp (Change.callF A.apart "subject ") (.pair (.sel 4) nilF)
  let flat := listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1), .sel 2, .sel 3, .sel 4,
    .sel 5]
  -- ⟨database, old, now, triggers, stated, later, found⟩
  let read := Form.comp flat (listF [.comp (standingAtF A ids) flat, .sel 2, .sel 3, .sel 4, .sel 5])
  let moves := Form.comp (movesF A) (listF [.sel 1, .sel 2, .sel 3,
    .comp (guardsF A) (listF [.sel 1, .sel 2, .sel 3, .sel 4]), .sel 4, .sel 5, .sel 7])
  let next := Form.comp followedF (listF [.sel 1, .sel 2, .sel 3, .comp (makeF A) (.pair (.sel 3) (.sel 8))])
  let after := Form.comp (.sel 3) (.sel 9)
  let judge := if (given A).isEmpty then nilF else
    appendF (minusF (pick givenF after) (.sel 3)) (minusF (.sel 6) (minusF (.sel 6) after))
  .comp (.cond (op "null" (.sel 8)) (listF [listF [.sel 1, .sel 2, .sel 3], .sel 6, .sel 5, nilF, .pair (.sel 2) (.sel 3)])
      (.comp (listF [.sel 9, judge, .sel 5, nilF, .pair (.comp (.sel 2) (.sel 9)) after])
        (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, .sel 7, .sel 8, next])))
    (.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, .sel 7, moves]) read)

/-- ⟨database, old, additions, withdrawals⟩ to ⟨database, old, now⟩. A write that brings no trigger follows its edit
once and reads nothing of a machine. The triggers that it states are judged first: what rules conclude from an event
comes after it, so a trigger they give is judged where the event has left the instance, if it still holds. Where the
additions state the Status of an instance, as those carried from another store do, it takes the place of the one held,
and no trigger among them arrives anew. -/
def model (A : App) : Form :=
  let follow (base : Form) := Form.comp followedF (listF [.sel 1, .sel 2, .sel 2, base])
  let filed := Form.comp (bringF A)
  if A.ms.isEmpty then filed (.comp (settleF A) (follow (editF A))) else
  let undone := (A.ms.flatMap fun m => m.steps.map (m, ·)).foldr (fun (m, st) later => .comp (undoF A m st) later)
    (listF [.sel 1, editF A, minusF (.sel 4) (.sel 3)])
  let base := Form.cond (op "null" (.sel 4)) (editF A) (.comp (.sel 2) undone)
  let entering := minusF (pick triggerF (.sel 3)) (.sel 4)
  let stated := uniq (col 2 (rows A.cur (.sel 3)))
  -- ⟨database, old, base, triggers, instances whose Status is stated, additions, withdrawals⟩
  let held := minusF (byKey 2 (rows A.cur (.sel 2)) (.sel 5)) (.sel 6)
  let placed := Form.cond (op "null" (.sel 5)) (.sel 3) (minusF (.sel 3) held)
  let brought := listF [.sel 1, .sel 2, base, entering, stated, .sel 3, .sel 4]
  -- ⟨the state that the stated triggers find, triggers, stated, old⟩, and the state with them in its place and what
  -- they found last
  let edited := filed (follow (minusF placed (.sel 4)))
  let settled := Form.cond (op "null" (.sel 7)) edited (.comp (leaveF A) (.comp (settleF A) edited))
  let found := Form.comp (listF [settled, .sel 4, .sel 5, .sel 2]) brought
  let of := fun i => Form.comp (.sel i) (.sel 1)
  let there := appendF (of 3) (.sel 2)
  let arrived := Form.cond (op "null" (.sel 2)) (.sel 1) (filed (.comp followedF (listF [of 1, of 2, of 3, uniq there])))
  let started := Form.comp (listF [arrived, .sel 2, .sel 3, .sel 4, .pair (of 2) there]) found
  let derived := if (given A).isEmpty then nilF else
    minusF (pick givenF (of 3)) (appendF (.sel 4) (.sel 2))
  let first := Form.comp (.cond (op "null" (.sel 2)) (listF [.sel 1, .sel 4, .sel 3, nilF, .sel 5]) (.prim "id"))
    (.comp (listF [.sel 1, .sel 2, .sel 3, derived, .sel 5]) started)
  let applied := Form.iter (rounds A) (.cond (op "null" (.sel 2)) (.prim "id") (applyF A))
  filed (.comp (settleF A) (.comp (.sel 1) (.comp applied first)))

/-- The name that a call entered as owed is kept under, beside those that a rule concludes. -/
private def askedAs (A : App) : String := ((A.enters.find? (·.ft == owed)).map (·.mark)).getD owed

/-- The facts whose fact type a Predicate is activated by. -/
private def activatingF (A : App) (p : Form) : Form :=
  pick (bin "member" (.sel 1) (.const (atoms (A.calls.map (·.1)).eraseDups))) p

/-- The calls that such facts ask for: the Predicate is owed for the player of each role that is a parameter. -/
private def askedF (A : App) (p : Form) : Form := catF (A.calls.map fun (k, i, v) =>
  each (listF [.const (.a (askedAs A)), .const (.a v), .sel (i + 2)]) (rows k p))

/-- ⟨database, old, now⟩ to the same with the calls that the write's facts ask for, and what follows from them. A fact
that the store did not hold asks for its call. The call is entered as owed, beside those that a rule concludes. -/
def callsF (A : App) : Form :=
  let fresh := minusF (activatingF A (.sel 3)) (.sel 2)
  let asks := Form.comp (bringF A [owed]) (.comp followedF
    (listF [.sel 1, .sel 2, .sel 3, uniq (appendF (.sel 3) (askedF A (.sel 4)))]))
  .comp (.cond (op "null" (.sel 4)) (listF [.sel 1, .sel 2, .sel 3]) asks) (listF [.sel 1, .sel 2, .sel 3, fresh])

/-- ⟨database, old, now⟩ to the same without the calls that only withdrawn facts asked for. Nobody asks for such a call
any more, and what it sends may be gone with the fact. One that was made is owed no more in any case. -/
def uncalledF (A : App) : Form :=
  let places := (A.calls.map fun (k, i, _) => Obj.q [.a k, .n (i + 1)]).eraseDups ++ [.q [.a (askedAs A), .n 2]]
  let gone := minusF (activatingF A (.sel 2)) (.sel 3)
  -- ⟨database, old, now, the facts that went, the calls they asked for⟩, and what the store holds of the instances
  let stored := Form.comp (.prim "app:roleSets") (listF [.sel 1, .const (.q places), uniq (col 3 (.sel 5))])
  let still := askedF A (appendF (minusF (.sel 6) (.sel 4)) (.sel 3))
  let owing := minusF (minusF (.sel 5) (minusF (.sel 5) (appendF (.sel 6) (.sel 3)))) (minusF (.sel 2) (.sel 3))
  let taken := listF [.sel 1, .sel 2, .sel 3, minusF owing still]
  let ends := Form.comp followedF (listF [.sel 1, uniq (appendF (.sel 2) (.sel 4)), uniq (appendF (.sel 3) (.sel 4)),
    minusF (.sel 3) (.sel 4)])
  let same := listF [.sel 1, .sel 2, .sel 3]
  .comp (.cond (op "null" (.sel 5)) same (.comp (.cond (op "null" (.sel 4)) same ends)
      (.comp taken (listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, stored]))))
    (.comp (listF [.sel 1, .sel 2, .sel 3, .sel 4, uniq (askedF A (.sel 4))]) (listF [.sel 1, .sel 2, .sel 3, gone]))

end Motion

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
  .comp (.alpha reason) (.comp hits asked)

/-- Over the same: each withdrawn membership that a fact which stays gives, with those facts. Whoever plays a role of a
type is an instance of it, so the facts are what has to go. -/
def stillFiledF (A : App) : Form :=
  let given := fun i => Form.comp (.sel i) (.sel 1)
  let rows := Form.comp (Membership.renamedF A.ik A.kept) (.comp (typeF A.ik) (.comp (.sel 3) (.sel 2)))
  let gone := minusF rows (minusF rows (given 3))
  -- ⟨a row that goes, ⟨database, the facts that go⟩⟩ to it beside the facts that stay and file it
  let left := .pair (.sel 1) (.comp (filingSupportF A [])
    (listF [.comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2), listF [.sel 1]]))
  let type := Form.comp (.sel 3) (.sel 1)
  let reason := listF [.comp (.prim "implode") (.pair (.const (.a ""))
    (listF [.const (.a "role: each object that plays a role of "), type, .const (.a " is an instance of "), type])),
    .comp (.prim "dedup") (.comp (toldF A) (.sel 2))]
  .comp (.alpha reason) (.comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (.comp (.alpha left) (.comp (.prim "distr") (.pair gone (.pair (given 1) (given 3))))))

/-- What stands in the way of the memberships a change withdraws, where it withdraws any. -/
def standsF (A : App) : Form :=
  .cond (.comp (.prim "null") (.comp (typeF A.ik) (.comp (.sel 3) (.sel 2)))) (.const (.q []))
    (appendF (stillFiledF A) (stillFollowsF A))

/-- ⟨database, additions, withdrawals⟩, and a mark after them where the change is a write that calls what its facts
activate (changeF), to the verdict on the change and
its guarded delta: ⟨"committed", the facts to put, the facts to drop, the
same two as the store takes them, what stands in the way of the withdrawn
memberships, the violations of deontic constraints that the change adds⟩, or
⟨"refused", the violations⟩. It is only weighed: nothing is stored. A change can be of any fact type the store holds, as where its
rules changed. A compile weighs one of its own with nothing asked of it (judge). -/
def weighF (A : App) (judge : Bool := true) : Form :=
  let loaded := listF [.sel 1, loadedF A, .sel 2, .sel 3]
  let moved := Form.comp (Motion.model A) loaded
  let marked := Form.comp (.prim "gt") (.pair (.comp (.prim "length") (.prim "id")) (.const (.n 3)))
  let model := if A.calls.isEmpty then moved else
    .comp (.cond (.sel 2) (.comp (Motion.callsF A) (.comp (Motion.uncalledF A) (.sel 1))) (.sel 1)) (.pair moved marked)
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
  -- ⟨that, the violations the change adds to each constraint that reads a changed fact, beside its name⟩
  let edit := listF [Change.stateF (.sel 1) (.const (.q [])) (.const (.q [])), Change.stateF (.sel 1) (.sel 4) (.sel 5),
    .sel 3, .sel 2]
  let asked := fun (f : Form) => if judge then f else .const (.q [])
  let judged := .pair (.prim "id") (asked (.comp (.prim "change:breaks") edit))
  -- a deontic constraint warns and the change stands, so it is asked only where nothing refuses the change
  let warned := asked (.comp (.prim "change:warns") edit)
  -- ⟨⟨the delta, the added violations by constraint⟩, ⟨the delta, the change⟩⟩
  let given := Form.comp (.sel 1) (.sel 1)
  .comp (.cond (.comp (.prim "null") (.comp (.sel 2) (.sel 1)))
      (listF [.const (.a "committed"), briefedF A (.comp (toldF A) (.comp (.sel 2) given)),
        briefedF A (.comp (toldF A) (.comp (.sel 3) given)),
        .comp (.pair puts drops) given, asked (.comp (standsF A) (.sel 2)), .comp warned given])
      (listF [.const (.a "refused"), .comp (.sel 2) (.sel 1)]))
    (.comp (.pair (.comp judged (.sel 1)) (.prim "id")) (.pair (.comp delta model) (.prim "id")))

/-- The facts a form gives of what is entered, each of a derived fact type under the name it is kept under too. -/
def bothF (A : App) (f : Form) : Form := if A.enters.isEmpty then f else appendF f (.comp (entersF A.enters) f)

/-- Facts to enter that fit no place, as the answer to them: those of a fact type that is derived, and those of none. -/
def unplacedF (A : App) : Form :=
  let unknown := unfitTF (A.fts.map fun (k, ns) => (k, ns.length))
  listF [.const (.a "refused"), .comp (namedF ["is derived, and not entered", "fits no fact type"])
    (.pair (.filter (.comp (.prim "not") unknown)) (.filter unknown))]

/-- ⟨database, additions, withdrawals⟩ with each value of an object type stored through a Function as that Function
makes it (hook:seal), so that it is weighed, kept and answered so and never as it was given. A value that the store
holds in that role stays as it is. -/
def sealF (A : App) : Form :=
  let places := A.fts.filterMap fun (k, ns) =>
    let ps := (ns.mapIdx fun i n => (i, n)).filter fun x => A.sealed.contains x.2
    if ps.isEmpty then none else some (k, ns.length, ps)
  -- on ⟨fact, database⟩
  let value := fun (k : String) (ps : List (Nat × String)) (i : Nat) =>
    let v := Form.comp (.sel (i + 2)) (.sel 1)
    match ps.lookup i with
    | none => v
    | some n =>
      let held := Form.comp (.prim "app:roles") (.pair (.sel 2) (listF [.pair (.const (.q [.a k, .n (i + 1)])) v]))
      .cond (.comp (.prim "null") held) (.comp (.prim "hook:seal") (listF [.const (.a n), v, .sel 2])) v
  let fact := places.foldr (fun (k, n, ps) rest =>
    .cond (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.const (.a k))))
      (listF (.const (.a k) :: (List.range n).map (value k ps))) rest) (.sel 1)
  let facts := fun i => Form.comp (.alpha fact) (.comp (.prim "distr") (.pair (.sel i) (.sel 1)))
  if places.isEmpty then .prim "id" else listF [.sel 1, facts 2, facts 3]

/-- ⟨key, object type, value, store⟩ to the value as the Function its object type is stored through makes it under the
key, or as it is where the object type is stored through none. The host applies it under its key (hook:seal). -/
def throughF (rows : List Fact) : Form :=
  rows.foldr (fun f rest => match f.2 with
    | [n, g] => .cond (.comp (.prim "eq") (.pair (.sel 2) (.const (.a n)))) (.comp (.prim g) (.pair (.sel 1) (.sel 3))) rest
    | _ => rest) (.sel 3)

/-- What a user, a call or a page supposes: a change of facts that can be entered, weighed (weighF). It is refused
where a membership it withdraws would still follow, each with the facts or the subtype it follows from (standsF). -/
def changeF (A : App) : Form :=
  let unfit := .comp (.filter (unfitTF A.places)) (.comp (.prim "concat") (.pair (.sel 2) (.sel 3)))
  let stands := .cond (.comp (.prim "eq") (.pair (.sel 1) (.const (.a "committed"))))
    (.comp (.prim "not") (.comp (.prim "null") (.sel 5))) (.const F)
  -- a call that the change says was made is owed no more
  let called := Form.comp (.alpha (listF [.const (.a owed), .sel 2, .sel 3])) (.comp (typeF performed) (.sel 2))
  let change := if A.calls.isEmpty then listF [.sel 1, bothF A (.sel 2), bothF A (.sel 3)] else
    listF [.sel 1, bothF A (.sel 2), bothF A (appendF (.sel 3) called), .const T]
  .cond (.comp (.prim "null") unfit)
    (.comp (.cond stands (listF [.const (.a "refused"), .sel 5]) (.prim "id"))
      (.comp (.prim "app:weigh") (.comp change (sealF A))))
    (.comp (.prim "app:unplaced") unfit)

/-- ⟨database, additions, withdrawals⟩ to the change made: it is supposed
(app:suppose), and where nothing refuses it its delta is one database
program, of the rows the store keeps. The program keeps what was entered of them in a table of its own as well
(Sql.since), but where the change is a compile's (since). No program is run for a refused change. The answer to one made
is ⟨"committed", the facts put, the facts dropped, what the store answered⟩, and ⟨"warnings", the violations of deontic
constraints that the change adds⟩ after them where it adds any. Where first is given, the program begins with the steps
it makes of the additions as they were given, and a step of theirs can refuse it. -/
def commitAfterF (A : App) (first : Option Form) (suppose : String := "app:suppose") (since : Bool := true) : Form :=
  -- Clear the optional columns before removing the reference. A
  -- compound scheme can declare its columns after instance-of.
  let isRef := Form.comp (.prim "eq") (.pair (.sel 1) (.const (.a A.ik)))
  let drops := if A.independent.isEmpty then Form.prim "app:drop_steps" else
    Form.comp (.prim "app:drop_steps") (.comp (.prim "concat")
      (.pair (.filter (.comp (.prim "not") isRef)) (.filter isRef)))
  let puts := Form.comp (.sel 2) (.sel 2)
  let gone := Form.comp (.sel 3) (.sel 2)
  let rows := fun i => Form.comp (.sel i) (.comp (.sel 4) (.sel 2))
  let kept := fun (stated : Form) => if since then appendF (.prim "id") (.comp Sql.sinceF (enteredOfF A stated)) else .prim "id"
  let putting := Form.comp (.prim "app:put_steps") (kept (minusF (typeF A.ik) (filedF A.ik A.independent)))
  let dropping := Form.comp drops (kept (typeF A.ik))
  let warned := Form.comp (.sel 6) (.sel 2)
  let made := listF [.const (.a "committed"), puts, gone, .comp (.prim "sqlite:program") (.pair (.sel 1)
    (.comp (.prim "concat") (listF ((first.toList.map (.comp · (.sel 3))) ++ [.comp dropping (rows 2), .comp putting (rows 1)]))))]
  .comp (.cond (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 2)) (.const (.a "committed"))))
      (.cond (.comp (.prim "null") warned) made (.comp (.prim "concat")
        (listF [made, listF [listF [.const (.a "warnings"), warned]]])))
      (.sel 2))
    (if first.isNone then .pair (.sel 1) (.prim suppose) else listF [.sel 1, .prim suppose, .sel 2])

/-- The change made, with nothing asked of the store before it. -/
def commitF (A : App) (suppose : String := "app:suppose") (since : Bool := true) : Form := commitAfterF A none suppose since

/-- ⟨database, the facts that a call was performed, no withdrawals⟩ to the change made, where the calls are owed still.
Its program withdraws first that each is owed, which takes the store for this writer, and stops where the store said it
of none: another host serves the same store, and has made the call or is making it. So of two hosts one has the receipt.
The answer's fourth member says which: what the program answered, committed or refused. -/
def claimF (A : App) : Form :=
  let owes := Form.comp (.prim "app:drop_steps") (listF [listF [.const (.a owed), .sel 2, .sel 3]])
  let gone : Form := .const (.q [.a "refuse", .a "SELECT 1 WHERE changes() = 0"])
  commitAfterF A (some (.comp (.prim "concat") (.alpha (appendF owes (listF [gone])))))

/-- Facts to enter, written in one judged step (app:change) where each fits one of these places, a caller's. -/
def writeF (A : App) (places : List (String × Nat) := A.P) : Form :=
  let unfit := Form.comp (.filter (unfitTF places)) (.sel 2)
  .cond (.comp (.prim "null") unfit) (.comp (.prim "app:change") (listF [.sel 1, .sel 2, .const (.q [])]))
    (.comp (.prim "app:unplaced") unfit)

/-- ⟨database, facts to enter, facts to withdraw⟩ in one judged step (app:change), where each to enter has a caller's
place. -/
def writeBothF (A : App) : Form :=
  let unfit := Form.comp (.filter (unfitTF A.P)) (.sel 2)
  .cond (.comp (.prim "null") unfit) (.comp (.prim "app:change") (.prim "id")) (.comp (.prim "app:unplaced") unfit)

/-- Facts entered for the store and no caller, as what a call answers is. -/
def enterF (A : App) : Form := .comp (writeF A A.places) (.pair dbF (argF 1))

/-! ### What is entered about a rule

A constraint is declared by the readings, and a fact that is entered can name one, as a verdict of a judge does. Such a
fact is about the rule, so it goes with the rule: once the readings declare the constraint no longer, nothing they say
would tell what the fact was about. Which those are is what a compile says of the one before (Install.unruled). -/

def unruledName : String := "app:install_unruled"

/-- The fact types whose facts only a read gave before and that rules give now (Install.rederived). -/
def rederivedName : String := "app:install_rederived"

/-- The roles of the fact types that are entered in which a constraint plays, counted from 0. -/
def rulePlaces (P : List (String × Nat)) (fts : List (String × List String)) (up : Membership.Links) : List (String × Nat) :=
  let players := Std.HashMap.ofList fts
  P.flatMap fun (k, _) => ((players.getD k []).mapIdx fun i n => (i, n)).filterMap fun (i, n) =>
    if n == "Constraint" || (Membership.above up n).contains "Constraint" then some (k, i) else none

/-- Names of constraints, each a row of its own, by their texts. -/
def rulesF (rows : Form) : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) rows)

/-- Whether ⟨fact, constraints by their names (rulesF)⟩ names in one of these roles a constraint that is among them, or,
where among is false, one that is not. -/
def namesRuleF (roles : List (String × Nat)) (among : Bool) : Form :=
  let named := (roles.map (·.1)).eraseDups.foldr (fun k (rest : Form) =>
    .cond (.comp (.prim "eq") (.pair (.sel 1) (.const (.a k)))) (listF ((roles.filter (·.1 == k)).map fun x => .sel (x.2 + 2))) rest) (.const (.q []))
  let has := Form.prim "theta:has_key"
  .comp (.prim "not") (.comp (.prim "null") (.comp (.filter (if among then has else .comp (.prim "not") has))
    (.comp (.prim "distr") (.pair (.comp named (.sel 1)) (.sel 2)))))

/-- Facts carried from the store a compile replaces, written in one judged step (factsVerbF). They say the Status of
the instances their triggers moved there, so none is moved again (Motion.model). One about a constraint that neither the
readings nor these facts declare, or that is another now (Install.unruled), is left behind, and so is one that a read
left of a fact type that rules give now (Install.rederived). -/
def carryF (A : App) : Form :=
  let unfit := Form.comp (.filter (unfitTF (A.places ++ ([A.cur, A.passed].filter (· != "")).map (·, 2)))) (.sel 2)
  let roles := rulePlaces A.places A.fts A.up
  let declared := rulesF (.comp (.alpha (.prim "tl")) (appendF
    (.comp loadFactsF (.pair dbF (.const (.q [.a classified])))) (.comp (typeF classified) (argF 1))))
  let facts := if roles.isEmpty || !(A.fts.any (·.1 == classified)) then argF 1 else
    let but := fun (among : Bool) (rules facts : Form) => Form.comp (.alpha (.sel 1))
      (.comp (.filter (.comp (.prim "not") (namesRuleF roles among))) (.comp (.prim "distr") (.pair facts rules)))
    but true (rulesF (.prim unruledName)) (but false declared (argF 1))
  let facts := Form.comp (.alpha (.sel 1)) (.comp
    (.filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))))
    (.comp (.prim "distr") (.pair facts (.prim rederivedName))))
  .comp (.cond (.comp (.prim "null") unfit) (.comp (commitF A "app:weigh") (listF [.sel 1, bothF A (.sel 2), .sel 3]))
    (.comp (.prim "app:unplaced") unfit))
    (listF [dbF, facts, .const (.q [])])

/-- Whether a verb is given one argument alone. -/
def aloneF : Form := .comp (.prim "null") (.comp (.prim "tl") (.sel 3))

/-- The facts to take back that an assert is given after those to add, or none. -/
def withdrawnF : Form := .cond aloneF (.const (.q [])) (argF 2)

/-- assert [facts] or [facts, facts to take back]: each fact a fact type's name and its values in role order, all in one
judged step, so facts of several things can change places at once. As create, replace and retract, it is refused where
one of the facts it names holds another than the caller in a role that only the writer fills (Actor.signedF). -/
def assertF (A : App) : Form := Actor.signedF A.signed (.sel 2) (.comp (.prim "concat") (.pair (argF 1) withdrawnF))
  (.comp (writeBothF A) (listF [dbF, argF 1, withdrawnF]))

/-- What a verb that takes one row answers where it is given more, of which it would read none. -/
def manyO : Obj := .q [.a "refused", .q [.q [.a
  "one row at a time; assert takes the facts to add, and after them the facts to take back, all in one step"]]]

/-- A write asked for as one row. -/
def oneRowF (write : Form) : Form := .cond aloneF write (.const manyO)

/-- A write asked for as a row, behind the check of the facts the row names. -/
private def signedRowF (A : App) (write : Form) (places : List (String × Nat) := A.P) : Form :=
  Actor.signedF A.signed (.sel 2) (.comp (rowFactsF places) (argF 1)) write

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

/-- The next number over the statements that read the ids there are, each as a column n: one above the greatest, and 1
where there is none. -/
def nextSql (ids : List String) : String :=
  "SELECT CAST(COALESCE(MAX(CAST(n AS INTEGER)), 0) + 1 AS TEXT) FROM (" ++ " UNION ALL ".intercalate ids ++ ")"

/-- Over ⟨database, caller, ⟨row, …⟩⟩: the same, the row with the next number for its id where it has none and its
collection is counted, each ⟨collection, statement⟩. -/
def numberedF (counted : List (String × String)) : Form :=
  if counted.isEmpty then .prim "id" else
  let key := Form.comp (.sel 1) (argF 1)
  let found := Form.cond (.comp (.prim "eq") (.pair (.comp (.sel 2) key) (.const (.a ""))))
    (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) key)
      (.const (Sql.keyed (counted.map fun (c, sql) => .q [.a c, .a sql]))))) (.const (.q []))
  let next := Form.comp (.sel 1) (.comp (.sel 1) (.comp (.prim "sqlite:query")
    (listF [.comp dbF (.sel 1), .comp (.sel 2) (.comp (.sel 1) (.sel 2)), .const (.q [])])))
  let row := Form.comp (.prim "apndl") (.pair (.pair (.comp (.sel 1) (.comp key (.sel 1))) next)
    (.comp (.prim "tl") (.comp (argF 1) (.sel 1))))
  .comp (.cond (.comp (.prim "null") (.sel 2)) (.sel 1)
    (listF [.comp dbF (.sel 1), .comp (.sel 2) (.sel 1), .comp (.prim "apndl") (.pair row
      (.comp (.prim "tl") (.comp (.sel 3) (.sel 1))))]))
    (.pair (.prim "id") found)

/-- The row's facts written in one judged step. -/
def createRowF (A : App) : Form :=
  let row := argF 1
  let ref := Form.comp (referenceF A) (.comp (.sel 1) row)
  let name := Form.comp (.sel 1) (.comp (.sel 1) row)
  signedRowF A <| .cond (.comp (.prim "null") (.comp (.prim "tl") row))
    (.cond (.comp (.prim "null") ref)
      (listF [.const (.a "refused"), listF [listF [.const (.a "no reference population"), name]]])
      (.comp (writeF A) (.pair dbF ref)))
    (.comp (writeF A) (.pair dbF (.comp (rowFactsF A.P) row)))

/-- create [row]: the row's facts written in one judged step, under the id it is given or the next number. -/
def createF (A : App) : Form := .comp (oneRowF (createRowF A)) (numberedF A.counted)

/-- Over ⟨T, x, ⟨⟨collection, id⟩, …⟩⟩: the roles the collection's top types play, ⟨fact type, position⟩, of the fact
types that have a place. -/
def withdrawnRolesF (A : App) : Form :=
  let tops := (keyedP (.q [.n 1, .q (A.pl.tops.map fun (n, t) => .q [.a n, .a t])])).getD (.q [])
  let rows := A.pl.roles.filterMap fun (t, k, i) =>
    if A.places.any (·.1 == k) then some (Obj.q [.a t, .q [.a k, .n i]]) else none
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let names := Form.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3))) (.const tops))
  let bindings := Form.comp (.prim "theta:at_key") (.pair (.sel 2) (.const ix))
  .comp (.alpha (.sel 2)) (.comp (.prim "concat") (.comp (.alpha bindings) names))

/-- withdrawnRolesF, the fact types with a place asked as a set. -/
def withdrawnRolesFast (A : App) : Form :=
  let tops := (keyedP (.q [.n 1, .q (A.pl.tops.map fun (n, t) => .q [.a n, .a t])])).getD (.q [])
  let placed := Std.HashSet.ofList (A.places.map (·.1))
  let rows := A.pl.roles.filterMap fun (t, k, i) =>
    if placed.contains k then some (Obj.q [.a t, .q [.a k, .n i]]) else none
  let ix := (keyedP (.q [.n 1, .q rows])).getD (.q [])
  let names := Form.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3))) (.const tops))
  let bindings := Form.comp (.prim "theta:at_key") (.pair (.sel 2) (.const ix))
  .comp (.alpha (.sel 2)) (.comp (.prim "concat") (.comp (.alpha bindings) names))

@[csimp] theorem withdrawnRolesF_eq_withdrawnRolesFast : @withdrawnRolesF = @withdrawnRolesFast := by
  funext A
  simp only [withdrawnRolesF, withdrawnRolesFast, Std.HashSet.contains_ofList, contains_map]

/-- Over ⟨T, x, ⟨⟨collection, id⟩, …⟩⟩: whether the collection names an object type, and what is answered where not. -/
def nounF (A : App) (whole : Form) : Form :=
  .cond (.comp (.prim "member") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3)))
      (.const (.q (A.pl.tops.map fun t => .a t.1)))))
    whole (listF [.const (.a "refused"),
      listF [listF [.const (.a "no object type"), .comp (.sel 1) (.comp (.sel 1) (.sel 3))]]])

/-- retract [row] of one thing: the row's facts dropped (rowFactsF), or, where the row is its collection and id alone, every fact
of a fact type with a place in which the entity plays a role (playsF), in one step judged over the model the change
leaves; a collection that names no object type refused. An entity withdrawn takes with it what others say of it: the
row names the entity, and none of them. A fact that another system gave is dropped as any other (App.places). -/
def retractRowF (A : App) : Form :=
  let key := Form.comp (.sel 1) (.sel 3)
  let roles := Form.comp (.prim "app:roles") (.pair (.sel 1)
    (.comp (.prim "distr") (.pair (withdrawnRolesF A) (.comp (.sel 2) key))))
  let drop := if A.references.isEmpty then roles else
    Form.comp (.prim "concat") (.pair roles (.comp (referenceF A) key))
  let entity := .comp (.prim "app:change") (listF [.sel 1, .const (.q []),
    .comp (.filter (.comp (.prim "not") (unfitTF A.places))) drop])
  signedRowF A (places := A.places) <| .comp (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3)))
      (nounF A entity)
      (.comp (.prim "app:change") (listF [.sel 1, .const (.q []), .comp (rowFactsF A.places) (.sel 3)])))
    (listF [dbF, .const (.q []), argF 1])

/-- retract [⟨⟨collection, recipe⟩⟩]: every entity the recipe answers, the first value of each row, withdrawn whole as
retractRowF withdraws one, all in one judged step. -/
def retractAllF (A : App) : Form :=
  let key := Form.comp (.sel 1) (.sel 3)
  let roles := Form.comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "concat")
    (.comp (.alpha (.prim "distr")) (.comp (.prim "distl") (.pair (withdrawnRolesF A) (.sel 2))))))
  let named := Form.comp (.prim "concat") (.comp (.alpha (referenceF A))
    (.comp (.prim "distl") (.pair (.comp (.sel 1) key) (.sel 2))))
  let drop := if A.references.isEmpty then roles else Form.comp (.prim "concat") (.pair roles named)
  let whole := .comp (.prim "app:change") (listF [.sel 1, .const (.q []),
    .comp (.filter (.comp (.prim "not") (unfitTF A.places))) drop])
  let ids := Form.comp (.alpha (.sel 1)) (.comp (.prim "app:query") (.pair dbF (.comp (.sel 2) (.comp (.sel 1) (argF 1)))))
  .comp (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3))) (nounF A whole)
      (listF [.const (.a "refused"), listF [listF [.const (.a "a recipe names what is withdrawn whole, and no fact beside it"),
        .comp (.prim "tl") (.sel 3)]]]))
    (listF [dbF, ids, argF 1])

/-- retract [row]: of the one thing the row names (retractRowF), or, where a recipe stands in the place of its id, of
every one the recipe answers (retractAllF). -/
def retractF (A : App) : Form := oneRowF <|
  .cond (.comp (.prim "atom") (.comp (.sel 2) (.comp (.sel 1) (argF 1)))) (retractRowF A) (retractAllF A)

/-- Each fact type the row names, its facts whose first value is the id dropped and the row's fact put in their place,
in one step judged over the model the change leaves. -/
def replaceRowF (A : App) : Form :=
  let row := Form.comp (rowFactsF A.P) (argF 1)
  let probes := Form.comp (.alpha (.pair (.pair (.sel 1) (.const (.n 1))) (.sel 2)))
    (.comp (.filter (.comp (.prim "not") (unfitTF A.P))) row)
  signedRowF A <| .comp (.prim "app:change") (listF [dbF, row, .comp (.prim "app:roles") (.pair dbF probes)])

/-- replace [row]: the row's facts put in the place of those the id has in the fact types the row names (replaceRowF). -/
def replaceF (A : App) : Form := oneRowF (replaceRowF A)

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

/-- Over ⟨T, name⟩: the name, which may be a Domain's, and the navigable Domains where it is an App's. -/
def domainsF (held : List String) (k : OrientKeys) : Form :=
  .comp (.prim "apndl") (.pair (.sel 2) (.comp (.alpha (.sel 2)) (whereF held k.app 1)))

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

/-- Over ⟨T, instance, scope⟩: a row for each Domain of the scope that the instance, or one of its most specific types,
belongs to. -/
def reqRowF (held : List String) (k : OrientKeys) (R : Roles) : Form :=
  let doms := .comp (.prim "dedup") (.comp (.alpha (.sel 2)) (.comp (amongF held k.dom 1)
    (.pair (.sel 1) (.comp (.prim "apndl") (.pair (.sel 2) (.comp (mostF held k) (.pair (.sel 1) (.sel 2))))))))
  let inScope := .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.sel 2))))
    (.comp (.prim "distr") (.pair doms (.sel 3))))
  let facts := .pair (.const (.a "facts")) (.comp (.filter (.comp (.prim "not") (.comp (.prim "eq")
    (.pair (.sel 1) (.const (.a k.req)))))) (.comp (playedF R) (.pair (.sel 1) (.sel 2))))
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
independent of the storage index used to fetch them. The triggers of one
write keep the machine's order. -/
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

/-- facts: the facts entered since the store was built, as each change kept them (Sql.since), each a fact type and one
value for each of its roles; what a compile carries from a store into the store it builds (carryF). With them go the
passages of the instances they moved and the Status of each instance a passage or a trigger among them names, which say
that it has arrived. All others can be asserted. A fact with a sealed value is one the readings say where they say one
in its place (placeF), so a secret that the .env has too is not carried: app:sealed holds those they say, each value
closed. -/
def factsVerbF (A : App) : Form :=
  let entered := match placeF A with
    | some p => Form.comp (diffByF p) (.pair Sql.sinceFactsF (.prim "app:sealed"))
    | none => Sql.sinceFactsF
  .comp (Motion.namedF A) (.comp (.pair (.prim "id") entered) dbF)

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

/-- Fact types with their rows to each constraint they violate, its name beside its violations, each of them once: checks
is what answers each constraint's violations in turn. ik is the fact type the constraints read by the value of its second
role. -/
def judgedBy (checks : Form) (s : CSchema) (ik : String) (ns : List String) : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.prim "dedup") (.sel 2))))
    (.comp (namedF ns (tellings s)) (.comp checks (heldF ik)))

/-- The constraints' violations, by the checks themselves (checkAllF). -/
def judgedF (s : CSchema) (ik : String) (ns : List String) : Form := judgedBy (checkAllF s ik) s ik ns

/-- validate: the constraints the store violates at rest, as a write it refuses lists them. -/
def validateIn (s : CSchema) (ik : String) (names ns : List String) : Form := .comp (judgedF s ik ns) (cellsF names)

/-- What judges a store by the constraints that refuse a write, and by those that warn: each a definition that every
check of a store calls, and that calls each constraint's by its name (Parts.checksCalled). -/
def judges (A : App) : List (String × (Unit → V)) :=
  [("app:judged", fun _ => (judgedBy (Parts.checksCalled A.S A.ik) A.S A.ik A.ns).toV),
    ("app:owing", fun _ => (judgedBy (Parts.checksCalled A.says.D A.ik) A.says.D A.ik A.says.dns).toV)]

/-- The constraints' checks that these call. -/
def judgeParts (A : App) : List Parts.Part := Parts.ofChecks A.S A.ik ++ Parts.ofChecks A.says.D A.ik

/-- The constraints that the store violates at rest, those that one sentence says and that are violated alike once. -/
def validateF (A : App) : Form := .comp (.prim "dedup") (.comp (.prim "app:judged") (cellsF A.names))

/-- The fact types that the obligations read, among those the app holds, with that of the instances (newLSpec_restrict). -/
def App.owedReads (A : App) : List String :=
  let read := Std.HashSet.ofList (A.ik :: A.says.D.readLists.flatten)
  A.names.filter read.contains

/-- The obligations the store does not meet, each with its violations. An obligation can be violated, so this refuses
nothing and is told. The facts that they read are loaded, and no others. -/
def unmetF (A : App) : Form :=
  if A.says.dns.isEmpty then .const (.q []) else .comp (.prim "dedup") (.comp (.prim "app:owing") (cellsF A.owedReads))

/-- validate as a verb: the constraints the store violates, and, as a write tells them, the obligations it does not
meet. -/
def validateVerbF (A : App) : Form :=
  if A.says.dns.isEmpty then validateF A else
  .comp (.cond (.comp (.prim "null") (.sel 2)) (.sel 1)
    (.comp (.prim "concat") (listF [.sel 1, listF [listF [.const (.a "warnings"), .sel 2]]])))
    (.pair (validateF A) (unmetF A))

/-- ⟨database, the constraints the readings' facts alone violate⟩ to the constraints the store violates with the facts
carried into it. A fact that was entered can fill a mandatory role of an instance the readings name. None cures two
values of a role that has at most one, of which a row holds one, so those stand as they were found. -/
def brokenF (A : App) : Form :=
  let lost := Form.filter (.comp (.prim "member")
    (.pair (.sel 1) (.const (atoms (A.ns.take A.S.ucs.length)))))
  .cond (.comp (.prim "null") (.sel 2)) (.sel 2)
    (.comp (.prim "dedup") (appendF (.comp lost (.sel 2)) (validateF A)))

/-- A database to the store the readings' facts are the first write of (said), beside the constraints those facts
violate. They are judged as they are said, since a row holds one value of a role that is to have at most one. -/
def initF (A : App) (said : Form) : Form :=
  .comp (.pair (.comp (.prim "app:init_db") (.pair (.sel 1) (.comp (storedF A) (.sel 2))))
      (.comp (.prim "app:judged") (.comp groupedF (.comp (shownF A) (.sel 2)))))
    (.pair (.prim "id") (.comp (fileModelF A) (.comp (closeF A) said)))

/-- verify: T where the store holds no violation (validateF) and is the model of its entered facts (modelF), no fact
of either missing from the other. The memberships compared are all that follow from the rows of each. -/
def verifyF (A : App) : Form :=
  -- over the call: ⟨the store's facts, the model of its entered facts⟩
  let both : Form := .comp (.pair (.comp (shownF A) (appendF (.prim "id") (followsF A)))
    (.comp (shownF A) (.comp (modelF A) (enteredF A)))) (.comp (heldFactsF A) dbF)
  -- Reconstruct once for both directions of set equality.
  .comp (.prim "and") (.pair (.comp (.prim "null") (validateF A))
    (.comp (.comp (.prim "null") (deltaF (.sel 1) (.sel 2))) both))

/-- schema and rmap: each table of the store's map with its columns and its key's columns: an object type's table with a column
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

def navF (A : App) : Form := navIn A.pages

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
  .comp (.comp diffF (.pair (.comp (toldF A) (modelF A)) (.prim "id")))
    (.comp (enteredF A) (.comp (heldFactsF A) dbF))

/-- Over ⟨database, an object type⟩: its name with its instances. -/
def instancesF (ik : String) : Form :=
  .pair (.sel 2) (.comp (.alpha (.sel 2)) (.comp (.prim "app:roles") (.pair (.sel 1) (listF [.pair (.const (.q [.a ik, .n 2])) (.sel 2)]))))

/-- Over ⟨database, a fact type, its players⟩: the fact type with the facts held of it, and its players with their instances, as the design procedure takes them. -/
def examplesF (ik : String) : Form :=
  .pair (listF [listF [.sel 2, .sel 3, .const (.q []), .const (.q []), .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "app:load") (.pair (.sel 1) (listF [.sel 2]))))]])
    (.comp (.alpha (instancesF ik)) (.comp (.prim "distl") (.pair (.sel 1) (.comp (.prim "dedup") (.sel 3)))))

/-- Over the same: the fact type, its players, the smallest sets of roles on which its facts are unique, the roles that every instance of their player plays, and the
number of those facts. Where there are none they show nothing. -/
def evidenceF (ik : String) : Form :=
  let texts : Form := .alpha (.prim "ntoa")
  let design : Form := .comp (.sel 1) (.comp (.sel 1) (.comp (.prim "csdp:s5") (.comp (.prim "csdp:s4") (examplesF ik))))
  .comp (.cond (.comp (.prim "null") (.sel 5)) (listF [.sel 1, .sel 2, .const (.q []), .const (.q []), .const (.a "0")])
    (listF [.sel 1, .sel 2, .comp (.alpha texts) (.sel 3), .comp texts (.sel 4), .comp (.prim "ntoa") (.comp (.prim "length") (.sel 5))])) design

/-- What the readings say of each fact type, by name in order: its name, its players, the roles of each uniqueness constraint over it and the roles that each
object of a player must play there, each role counted from 1. -/
def proposals (A : App) : List (String × List String × Obj × Obj) :=
  let num (i : Nat) : Obj := .a (toString (i + 1))
  (A.fts.toArray.qsort (fun a b => decide (a.1 < b.1))).toList.map fun (k, ps) =>
    (k, ps, .q ((A.S.ucs.filter (·.1 == k)).map fun u => .q (u.2.map num)),
      .q ((((A.S.mcs.filter (·.2.1 == k)).map (·.2.2)).eraseDups).map num))

def proposalO (p : String × List String × Obj × Obj) : Obj := .q [.a p.1, row p.2.1, p.2.2.1, p.2.2.2]

/-- propose: what the readings say of each fact type (proposals). propose [fact type]: the same of that one as its facts show it (evidenceF), and a refusal where
there is none of that name. -/
def proposeF (A : App) : Form :=
  let all : Form := .const (.q ((proposals A).map proposalO))
  let found : Form := .comp (.alpha (.sel 2)) (.comp (.filter (.comp (.prim "eq") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))) (.comp (.prim "distl") (.pair (argF 1) all)))
  .cond (.comp (.prim "null") (.sel 3)) all
    (.comp (.cond (.comp (.prim "null") (.sel 3)) (.comp Ask.strangeF (listF [.sel 2]))
      (.comp (evidenceF A.ik) (listF [.sel 1, .sel 2, .comp (.sel 2) (.comp (.sel 1) (.sel 3))]))) (listF [dbF, argF 1, found]))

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

/-- Over ⟨a violation, an id⟩, whether it names the id: it is an instance, a row, or rows that can't stand together. -/
def namesF : Form :=
  let v := Form.sel 1
  .cond (.comp (.prim "atom") v) (.prim "eq") (.cond (.comp (.prim "null") v) (.const (.a "F"))
    (.comp (.prim "member") (.pair (.sel 2)
      (.comp (.cond (.comp (.prim "atom") (.sel 1)) (.prim "id") (.prim "concat")) v))))

/-- Over ⟨database, an id, its facts⟩: each constraint those facts break, refused or warned of, with its violations that
name the id. They are what the facts add to the store without them, so a subject is checked as a write is. -/
def aboutF : Form :=
  let state := fun lost => Change.stateF (.sel 1) lost (.const (.q []))
  let change := listF [state (.sel 3), state (.const (.q [])), .const (.q []), .sel 3]
  let own := Form.comp (.alpha (.sel 1)) (.comp (.filter namesF) (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))))
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (.comp (.alpha (.pair (.comp (.sel 1) (.sel 1)) own)) (.comp (.prim "distr") (.pair
      (.comp (.prim "concat") (.comp (.pair (.prim "change:breaks") (.prim "change:warns")) change)) (.sel 2))))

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
The constraints are those its facts break (aboutF). -/
def synthesizeF (A : App) : Form :=
  let n := (A.says.rd.map (·.2.2.2.2.length)).foldl max 0
  let keyed (rows : List Obj) : Form := .const (Sql.keyed rows)
  let rds := keyed (A.says.rd.map fun (k, h, ms, t, ps) => .q [.a k, .a h, .q (ms.map .a), .a t, .q (ps.map .a)])
  -- over ⟨row, reading, id⟩: ⟨the row spoken, the players of the roles the id fills, the fact⟩
  let unit : Form := listF [sayRowF n, fillsF n, .comp (.prim "apndl") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1))]
  let triple : Form := listF [.sel 1, .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)]
  -- over ⟨⟨fact type, rows⟩, readings, id⟩: each row's unit
  let pop : Form :=
    let rdOf : Form := .comp (.sel 1) (.comp (.prim "theta:at_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))
    .comp (.alpha (.comp unit triple)) (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.pair rdOf (.sel 3))))
  let has : Form := .comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2))
  -- over ⟨database, id, the id's facts, those by fact type⟩: each fact whose fact type has a reading, as a unit
  let units : Form := .comp (.prim "concat") (.comp (.alpha pop) (.comp (.filter has) (.comp (.alpha triple)
    (.comp (.prim "distr") (.pair (.sel 4) (.pair rds (.sel 2)))))))
  let obs : Form := .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.sel 2))
      (.comp (.prim "theta:at_key") (.pair (.sel 2) (.sel 1)))))
    (.comp (.prim "distl") (.pair (keyed (A.says.ob.map fun (x, t) => .q [.a x, .a t]))
      (.comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.sel 2)) (.sel 1))))))))
  .comp (listF [.sel 1, .sel 2, .sel 3, .cond (.comp (.prim "null") (.sel 2)) (.const (.a "T")) (.const (.a "F"))])
    (.comp (listF [.comp (.alpha (.sel 1)) (.sel 1), .sel 2, obs])
      (.comp (listF [units, aboutF]) (.comp (listF [.sel 1, .sel 2, .comp factsOfF (.sel 3), .sel 3])
        (.comp (listF [.sel 1, .sel 2, playedF A.roles]) (.pair dbF (argF 1))))))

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

/-- The words of a reading between two values, with the noun of the second. A hyphen binds a word to a noun in the declaration,
and is not said (Halpin 2001, section 3.3). -/
def between (m : Verbalization.Words × Verbalization.Words) : String := " ".intercalate ((m.1 ++ m.2).filter (· != "-"))

/-- The readings of each fact type, by its name: how each is called, its roles in its order and its words. -/
def sayTable (m : Bootstrap.Model) : Obj :=
  let rows := (m.schema.fts.zip m.speech).flatMap fun (f, ft) =>
    ((f.primary :: f.alts.map Prod.fst).zip ft.readings).map fun (id, t) =>
      let u := Verbalization.render ft t
      let mids := u.mids.map fun m => Obj.a (between m)
      let template := Obj.q [.a f.name, .a (" ".intercalate u.head), .q mids, .a (" ".intercalate u.tail)]
      Obj.q [.a f.name, .a id, .q (t.order.map fun i => .n (i+1)), template]
  (keyedP (.q [.n 1, .q rows])).getD (.q [])

/-- say, by a form that gives the readings (sayTable), over fact types of at most n roles. -/
def sayOver (n : Nat) (tbl : Form) : Form :=
  -- Over ⟨template row, argument values⟩
  let order : Form := .comp (.sel 3) (.sel 1)
  let arity := Form.comp (.prim "eq") (.pair (.comp (.prim "length") order) (.comp (.prim "length") (.sel 2)))
  let values := Form.comp (.alpha (Ask.colF n)) (.comp (.prim "distr") (.pair order (.sel 2)))
  let words := Form.comp (sayRowF n) (.pair values (.comp (.sel 4) (.sel 1)))
  .comp (.alpha (.pair (.comp (.sel 2) (.sel 1)) words)) (.comp (.filter arity)
    (.comp (.prim "distr") (.pair (.comp (.prim "theta:at_key") (.pair (argF 1) tbl)) (argF 2))))

/-- say [fact type, row] visits the primary and alternate templates of the same
declaration. The caller supplies a row in primary order. The values follow role
identity into every reading, including readings with a repeated player. -/
def sayF (m : Bootstrap.Model) : Form :=
  sayOver ((m.speech.map (·.players.length)).foldl max 0) (.const (sayTable m))

/-- A place in which a trigger names an instance: the fact type, the role from 1 on, and the Transitions it triggers. -/
structure Trigger where
  k : String
  i : Nat
  trs : List String

/-- The triggers that are entered. What a rule concludes is judged when it comes to hold, and nobody states it. -/
def App.triggers (A : App) : List Trigger :=
  let steps := (A.ms.flatMap (·.steps)).filter fun s =>
    0 < s.pos && A.places.any (·.1 == s.k) && !(ruleHeads A.S.lv).contains s.k
  (steps.map fun s => (s.k, s.pos)).eraseDups.map fun (k, i) =>
    ⟨k, i, (steps.filter fun s => s.k == k && s.pos == i).map (·.tr)⟩

/-- ⟨database, instances⟩ to the facts the store holds that name one of them in a role. -/
def namingF (k : String) (i : Nat) : Form :=
  .comp (.prim "app:roles") (.pair (.sel 1) (.comp (.prim "distl") (.pair (.pair (.const (.a k)) (.const (.n i))) (.sel 2))))

/-- ⟨database, instances, the passages of them⟩ to those among them that have passed one of these Transitions. -/
def goneF (trs : List String) : Form :=
  .comp (.alpha (.sel 2)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 3) (.const (atoms trs))))) (.sel 3))

/-- The same to the facts of a trigger that have moved none of them. -/
def waitingAtF (t : Trigger) : Form :=
  .comp (.alpha (.sel 1)) (.comp
    (.filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.sel (t.i + 1)) (.sel 1)) (.sel 2)))))
    (.comp (.prim "distr") (.pair (namingF t.k t.i) (goneF t.trs))))

/-- ⟨database, instances⟩ to the triggers the store holds of them that have yet to move them. -/
def waitingF (passed : String) (ts : List Trigger) : Form :=
  .comp (.prim "dedup") (.comp (catF (ts.map waitingAtF)) (listF [.sel 1, .sel 2, namingF passed 1]))

/-- replay [instance] or [[instance, …]]: the triggers that have yet to move them are stated again, in one judged step. -/
def replayF (A : App) : Form :=
  .comp (.prim "app:change") (.comp (listF [.sel 1, waitingF A.passed A.triggers, .const (.q [])])
    (.pair dbF (.cond (.comp (.prim "atom") (argF 1)) (listF [argF 1]) (argF 1))))

/-- The sentence that gives each of these constraints, by its name: the first where several say it. -/
def givenIn (player : String → Nat → String) (sentences : List (CSchema × String)) (named : List (String × CSchema)) :
    List (String × String) :=
  let ix : Std.HashMap String (List (CSchema × String)) := sentences.foldr (fun g m =>
    (vnames g.1 player).foldl (fun m n => m.insert n (g :: m.getD n [])) m) {}
  named.filterMap fun (c, s) => do
    let n ← (vnames s player).head?
    let g ← (ix.getD n []).find? fun g => givesAll g.1 s
    return (c, g.2)

/-- verbalize [constraint]: the sentence that gives it. -/
def verbalizeF (told : List (String × String)) : Form :=
  .comp (.cond (.comp (.prim "null") (.sel 2))
      (listF [.const (.a "refused"), listF [listF [.const (.a "no sentence says a constraint of this name"), .sel 1]]])
      (.comp (.sel 2) (.comp (.sel 1) (.sel 2))))
    (.pair (argF 1) (.comp (.prim "theta:at_key") (.pair (argF 1)
      (.const (Sql.keyed (told.map fun (c, t) => .q [.a c, .a t]))))))

/-- The verbs the core serves, each with its form over ⟨database, caller, arguments⟩, formed where it is asked for. -/
def verbs (A : App) (targets : List String := []) : List (String × (Unit → Form)) :=
  [("query", fun _ => queryF), ("assert", fun _ => assertF A), ("create", fun _ => createF A),
    ("cells", fun _ => cellLinksF A.shown), ("get", fun _ => briefedF A (getF A.roles)), ("retract", fun _ => retractF A),
    ("replace", fun _ => replaceF A), ("orient", fun _ => orientF A {}), ("actions", fun _ => actionsF A {}),
    ("facts", fun _ => factsVerbF A), ("ask", fun _ => askF A.shown), ("validate", fun _ => validateVerbF A),
    ("verify", fun _ => verifyF A), ("schema", fun _ => rmapF A), ("rmap", fun _ => rmapF A), ("nav", fun _ => navF A),
    ("derive", fun _ => deriveF A), ("propose", fun _ => proposeF A),
    ("describe", fun _ => describeIn A.names true targets), ("declarations", fun _ => cellsF Bootstrap.exported),
    ("tutor", fun _ => tutorF A), ("synthesize", fun _ => synthesizeF A), ("drive", fun _ => driveF A),
    ("replay", fun _ => replayF A), ("verbalize", fun _ => verbalizeF A.told)]

/-- A database to the tools a host lists: the rows of Function has Description whose Function is one of the verbs
served. -/
def toolsF (served : List String) : Form :=
  .comp (.alpha (.prim "tl")) (.comp (.prim "app:roleSets")
    (listF [.prim "id", .const (.q [.q [.a "FunctionHasDescription", .n 1]]), .const (.q (served.map .a))]))

/-- The verbs that judge each call by its caller's grants: resource and actions answer what the caller may read and
take, and submit commits an offer made to that caller. Every other verb takes its caller for the store's own, so a host
that answers over a network lists and applies these alone (app:checked). -/
def checkedVerbs : List String := ["resource", "navigate", "panes", "actions", "submit"]

/-- A database to the tools a router lists for the apps it serves: the verbs every app serves, and those that one serves
only where its readings call for them, so a client can name each verb of the app a call is for. -/
def anyAppF (served : List String) : Form := toolsF (served ++ ["sync"]).eraseDups

/-! ## The router's words

A router serves each App the registry names over one connection, each in its own process over its own store, and
answers four verbs itself, over the registry and the processes it starts. What it says, and what a host says of a call
it cannot answer, is what these forms answer over the parts it passes them as one sequence; the host writes an atom
answered as its text and any other answer as its JSON. -/

/-- The verbs a router answers itself: the apps it serves, and the check, compile and asked fact of one of them. -/
def routeVerbs : List String := ["apps", "apps_check", "apps_compile", "request_fact"]

/-- ⟨database⟩ to the rows of one of the registry's fact types. -/
def ofRegistry (k : String) : Form :=
  .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "app:load") (.pair (.sel 1) (.const (.q [.a k])))))

/-- ⟨database⟩ to the rows of the Apps whose Serving Status is suspended. -/
def suspendedF : Form :=
  .comp (.filter (.comp (.prim "eq") (.pair (.sel 2) (.const (.a "suspended"))))) (ofRegistry "AppHasServingStatus")

/-- ⟨database⟩ to the apps a router serves: each App with a Package Directory and a Store Directory whose Serving
Status is not suspended, as ⟨name, package directory, store directory⟩. -/
def appsF : Form :=
  let load := ofRegistry
  let keyed (f : Form) : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1)) f)
  -- over each ⟨⟨app, package directory⟩, ⟨store directories keyed, suspended apps keyed⟩⟩
  let app : Form := .comp (.sel 1) (.sel 1)
  let stores : Form := .comp (.sel 1) (.sel 2)
  let keep : Form := .comp (.prim "and") (.pair (.comp (.prim "theta:has_key") (.pair app stores))
    (.comp (.prim "not") (.comp (.prim "theta:has_key") (.pair app (.comp (.sel 2) (.sel 2))))))
  .comp (.alpha (listF [app, .comp (.sel 2) (.sel 1),
      .comp (.sel 2) (.comp (.sel 1) (.comp (.prim "theta:at_key") (.pair app stores)))]))
    (.comp (.filter keep) (.comp (.prim "distr") (.pair (load "AppHasPackageDirectory")
      (.pair (keyed (load "AppHasStoreDirectory")) (keyed suspendedF)))))

/-- ⟨database⟩ to the apps another server serves, which a router passes each call on to: each App served at a URL whose
Serving Status is not suspended, as ⟨name, address⟩. -/
def remotesF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not")
      (.comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 1)) (.sel 2)))))
    (.comp (.prim "distr") (.pair (ofRegistry "AppIsServedAtURL")
      (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) suspendedF)))))

/-- The router's words, each a DEF's name with its form. -/
def routeDefs : List (String × Form) :=
  let w (t : String) : Form := .const (.a t)
  let is (i : Nat) (t : String) : Form := .comp (.prim "eq") (.pair (.sel i) (w t))
  -- ⟨busy, error, alive, stored, directory, note⟩: what an app is doing, else how it stands with its note
  let tooLong := listF [w "the answer is longer than a call carries", listF [w "verb", .sel 1],
    listF [w "app", .sel 2], listF [w "characters", .sel 3], listF [w "most", .sel 4]]
  let count (what : String) (k : Nat) : Form := listF [w what, .comp (.prim "length") (.comp (.sel k) (.sel 5))]
  let stands : Form := .cond (.comp (.prim "not") (is 2 "")) (listF [w "failed", .sel 2])
    (.cond (is 3 "T") (w "serving") (.cond (is 4 "T") (w "idle") (listF [w "no compiled app at", .sel 5])))
  [("route:instructions", listF [w "AREST serves each app the registry names, each over its own store; every verb",
      w "takes app, one of", .sel 1, w "and apps answers each app with how it stands and where its store is or which server serves it",
      w "load the skill readings (resource skill://readings/SKILL.md) before a reading is written, changed or reviewed",
      w "the FORML 2 patterns a reading is written in, each with an example and a note"]),
    ("route:app_param", w "the resident app this call is for"),
    ("route:cell_param", w ("the cell of the app's store that this call is for, and a cell of that one after a slash, " ++
      "where the store has cells that hold a store of their own (Domain is contained in Domain)")),
    ("route:args_param", w "the verb's arguments, in order; a verb that takes the store takes none"),
    ("route:fact_param", w "the fact: its fact type, then a value for each of its roles"),
    ("route:why_param", w "why the fact is asked, in one short line the person reads"),
    ("route:committed", .comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (w "committed"))),
    ("route:tools", .comp (toolsF routeVerbs) (.sel 1)),
    ("route:apps", appsF),
    ("route:remotes", remotesF),
    ("route:remote", w "remote"),
    ("route:remote_build", listF [.sel 1, w "is checked and compiled on the server that serves it", .sel 2]),
    ("route:remote_address", listF [w "an app of another server is asked over https, or on this machine, so nothing was sent for",
      .sel 1, .sel 2]),
    ("route:remote_login", listF [.sel 1, w "is asked at", .sel 2, w "and that server did not take the caller's credential"]),
    ("route:remote_failed", listF [.sel 1, w "is asked at", .sel 2, w "and no answer came that can be read", .sel 3]),
    ("route:status", .cond (is 1 "apps_check") (w "checking") (.cond (is 1 "apps_compile") (w "compiling")
      (.cond (is 6 "") stands (listF [stands, .sel 6])))),
    ("route:no_app", listF [w "no app is named", .sel 1, w "the apps are", .sel 2]),
    ("route:no_cell", listF [w "no cell is named", .sel 1]),
    ("route:cell_compile", listF [.sel 1, w "is changed with the app it is in",
      w "readings of its own are compiled into its directory by Compile"]),
    ("route:known", w "a number here counts what is known, so there are at least that many"),
    ("route:too_large", tooLong),
    -- of a write the outcome stands, so it is said, with how many facts it added and took back
    ("route:too_large_write", .cond (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 5)) (w "committed")))
      (listF [w "committed", count "facts added" 2, count "facts taken back" 3, tooLong])
      (listF [.comp (.sel 1) (.sel 5), tooLong])),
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
    -- how many facts were carried, and the write's answer
    ("route:carried", listF [listF [w "facts carried", .sel 1], .sel 2]),
    -- ⟨database, the identity provider's address, what it answered⟩ while it vouches for no User by the server's login:
    -- what the readings say of Function 'login', with the two
    ("route:anonymous", listF [.comp (.sel 2) (.comp (.sel 1) (.comp (toolsF ["login"]) (.sel 1))),
      listF [w "asked", .sel 2], listF [w "answered", .sel 3]]),
    ("route:none", .prim "null"),
    ("route:broken", listF [w "the readings' facts break their own constraints, so what was served is kept as it was",
      .sel 1]),
    ("route:unmet", listF [w "obligations the store does not meet", .sel 1]),
    ("route:unmet_since", listF [w "obligations the change does not meet, where validate names all of them", .sel 1]),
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
  let (ms, _) := machinesOf s.rules m.controls m.fts (resolveEvent names m.aliases)
  let player := fun k j => " ".intercalate (((m.fts.lookup k).getD []).getD j [])
  let served := [("query", queryF), ("get", getF R), ("rmap", rmapIn mapping.tables),
    ("validate", validateIn s Bootstrap.instances names (vnames s player)),
    ("nav", navIn (mapping.pages m.fts)), ("actions", actionsIn names ms {}), ("say", sayF m),
    ("declarations", cellsF Bootstrap.exported), ("describe", describeIn names false (targetsOf m)),
    ("consequences", consequencesF m)] ++ extra
  Sql.roleDefs Sql.oneAt (Sql.roleRows mapping.top mapping.own mapping.group m.fts) ++
  Sql.roleDefs Sql.manyAt (roleSetRows mapping m.fts) ++
  [("app:load", Sql.loadF ix), ("app:roles", readRolesF Sql.oneAt), ("app:rows", roleRowsF Sql.oneAt),
    ("app:roleSets", readRoleSetsF), ("app:query", Ask.queryF ix), ("app:tools", toolsF (served.map Prod.fst))] ++
    (served.map fun (n, f) => ("verb:" ++ n, f)) ++ routeDefs

end Core.Serve
