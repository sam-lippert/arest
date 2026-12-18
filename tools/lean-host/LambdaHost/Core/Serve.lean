import LambdaHost.Core.Ask
import LambdaHost.Core.Exact
/-
THE VERBS AN APP IS SERVED BY. A host serves an app by asking the DEFs its census writes, by name, and each verb the
core serves is one of them, verb:<name>, over ⟨database, caller, arguments⟩: the arguments as the call gives them, each
number as its numeral's text, since the store holds every value as text. What a verb answers the host writes as JSON,
a sequence as an array and an atom as a string; a verb that does not apply to its arguments answers nothing. The tools
a host lists are the served verbs the store describes (app:tools): the rows of Function has Description whose Function
is a served verb.

A write is judged and committed by app:create_db (Core.Sql.createF), and its verb answers what it did: a fact that fits
no place, being of a fact type no reading declares or one declared derived only, or having too few or too many values,
is refused before anything reads it; a write the guarded constraints refuse is refused with each one's added
violations beside its name; a write that commits exactly answers the facts it adds; and one the closing over the store
does not judge exactly, since it derives a fact, stops a derivation or changes what an aggregate counts, is judged over
the store's model again, as a retract or a replace is.
-/
namespace Core.Serve
open Core

/-- The database a verb is asked over. -/
def dbF : Form := .sel 1

/-- The verb's k-th argument, counted from 1. -/
def argF (k : Nat) : Form := .comp (.sel k) (.sel 3)

/-- Each constraint's name, in the order a judged write lists their violations (newDSpec): the uniqueness constraints,
the mandatory ones, the membership tests, the external uniqueness constraints and the join subsets. -/
def vnames (S : CSchema) : List String :=
  S.ucs.map (fun u => s!"uniqueness of {u.1} over roles {u.2}") ++
    S.mcs.map (fun m => s!"mandatory: each object at role {m.2.2} of {m.2.1} plays one of " ++
      ", ".intercalate (m.1.map fun kj => s!"role {kj.2} of {kj.1}")) ++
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

/-- Facts to the instance-of facts filing them answers (filed), each fact's rows of the filing table found by key. -/
def filedF (ik : String) (fl : Filing) : Form :=
  -- over ⟨fact, row⟩: ⟨the value at the row's position, the row's names⟩
  let one : Form := .pair (.comp (Ask.colF Ask.K) (.pair (.comp (.sel 2) (.sel 2)) (.comp (.prim "tl") (.sel 1))))
    (.comp (.sel 3) (.sel 2))
  -- over ⟨value, names⟩: an instance-of fact for each name
  let facts : Form := .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a ik)) (.prim "id")))) (.prim "distl")
  .comp (.prim "concat") (.alpha (.comp (.prim "concat") (.comp (.alpha (.comp facts one))
    (.comp (.prim "distl") (.pair (.prim "id")
      (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const (filingKeyed fl)))))))))

/-- Facts with the instance-of facts filing them, each once. -/
def fileF (ik : String) (fl : Filing) : Form :=
  .comp (.prim "dedup") (.comp (.prim "concat") (.pair (.prim "id") (filedF ik fl)))

/-! ### Where an instance stands in its machine

An instance of a machine's object type stands in the Status the machine's Transitions, folded over the facts that
trigger them, leave it in (instances.md: the move is a fold over the trigger facts, not an assertion). From the
machine's initial Status, each Transition in the machine's order, after every Transition into its source, is taken
where the instance stands at its source and a fact of its trigger's fact type names the instance in the role the
machine's object type plays. The core walks the facts a store is built from and those a change leaves, after their
filings and before their model is taken, so the Status is a function of the entered facts, taken again with them; the
rules the metamodel says it by are not run for it. -/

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

/-- The walk over facts P, ik the instance-of fact type's name and cur that of the Status an instance stands in: for
each machine and each instance of its object type, the Status the machine's Transitions leave it in. -/
def walk (ik cur : String) (ms : List Machine) (P : List Fact) : List Fact :=
  ms.flatMap fun m =>
    let xs := (P.filterMap fun f => if f.1 == ik && f.2[1]? == some m.ty then f.2[0]? else none).eraseDups
    let trig : List (Step × List String) := m.steps.map fun st =>
      (st, P.filterMap fun f => if f.1 == st.k then f.2[st.pos - 1]? else none)
    xs.map fun x =>
      (cur, [x, trig.foldl (fun s (st, ps) => if s == st.src && ps.contains x then st.dst else s) m.start])

/-- The walk as a form: facts to the facts of cur the walk answers over them (walk), the facts keyed by fact type once
and each Transition's triggered players keyed once. -/
def walkF (ik cur : String) (ms : List Machine) : Form :=
  -- over the facts keyed by fact type: the facts of fact type k
  let of (k : String) : Form := .comp (.prim "theta:at_key") (.pair (.const (.a k)) (.prim "id"))
  let one (m : Machine) : Form :=
    -- over the keyed facts: each instance of the machine's object type beside its start
    let xs : Form := .comp (.alpha (.pair (.prim "id") (.const (.a m.start)))) (.comp (.prim "dedup")
      (.comp (.alpha (.sel 2)) (.comp (.filter (.comp (.prim "eq") (.pair (.sel 3) (.const (.a m.ty))))) (of ik))))
    -- over ⟨keyed facts, ⟨instance, Status⟩ each⟩: each instance moved where it stands at the source and is named
    let step (st : Step) : Form :=
      let players : Form := .comp (.prim "theta:keyed") (.pair (.const (.n 1))
        (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.comp (.alpha (.sel (st.pos + 1))) (of st.k))))
      .pair (.sel 1) (.comp (.alpha (.cond (.comp (.prim "and") (.pair
          (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 2)) (.const (.a st.src))))
          (.comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)))))
        (.pair (.comp (.sel 1) (.sel 2)) (.const (.a st.dst))) (.sel 2)))
        (.comp (.prim "distl") (.pair (.comp players (.sel 1)) (.sel 2))))
    .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a cur)) (.prim "id")))) (.comp (.sel 2)
      (m.steps.foldl (fun acc st => .comp (step st) acc) (.pair (.prim "id") xs)))
  .comp (.prim "concat") (.comp (listF (ms.map one)) (.comp (.prim "theta:keyed") (.pair (.const (.n 1)) (.prim "id"))))

/-- What the served verbs are built over: the schema, the places, each constraint's name in the order a judged write
lists their violations, the fact types the store holds, where an entity plays its roles, the instance-of fact type's
name, the filing table, the name of the fact type of the Status an instance stands in, and the machines walked. -/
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

/-- Facts with their filings, and with the Status each instance of a machine's object type stands in over them. -/
def fileWalkF (A : App) : Form :=
  .comp (.comp (.prim "dedup") (.comp (.prim "concat") (.pair (.prim "id") (walkF A.ik A.cur A.ms))))
    (fileF A.ik A.fl)

/-- Entered facts to their model: the facts with their filings and the Status each instance stands in (fileWalkF), the
model of those (app:model), and the filings of what the model derives, so an instance is filed under the object type
of each role it plays in a fact entered or derived. -/
def modelF (A : App) : Form :=
  .comp (fileF A.ik A.fl) (.comp (.prim "app:model") (fileWalkF A))

/-- The fact types whose facts may move where an instance stands: each Transition's trigger, and each fact type with a
role whose player is filed under a machine's object type. -/
def walkKeys (A : App) : List String :=
  ((A.ms.flatMap fun m => m.steps.map (·.k)) ++ A.fl.filterMap fun (k, rs) =>
    if rs.any (fun (_, ns) => A.ms.any fun m => ns.contains m.ty) then some k else none).eraseDups

/-! ### A change the closing does not judge: the store's model again

A retract, a replace, or a write that stops a derivation or changes what an aggregate counts, is judged over the
store's model again. The facts the store holds of the fact types a fact may be written to are its entered facts (a
fact type declared derived only has no place, and its facts are what the rules derive), the change is made to them, and
the model of what it leaves (app:model) is the store the change leaves. Each guarded constraint's violations over that
model that the store does not hold (Core.newLF, its guard the facts the change adds or drops) refuse it, beside their
constraints' names; where there are none, the facts the store holds and the model lacks are dropped and those the
model holds and the store lacks are put, in one program. -/

/-- ⟨A, B⟩, two lists, to the members of A that are not members of B, each found among B's by key (theta:keyed). -/
def diffF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "theta:has_key")))
    (.comp (.prim "distr") (.pair (.sel 1) (.comp (.prim "theta:keyed")
      (.pair (.const (.n 1)) (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.sel 2)))))))

/-- A database to the facts it holds, each fact type's rows as facts of it. -/
def factsF (names : List String) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.prim "apndl")) (.prim "distl")))
    (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q (names.map .a))))))

/-- ⟨database, the store's facts, facts to add, facts to drop⟩ to the change's answer: facts to add or drop that fit no
place refused beside the words saying so; else ⟨committed, the facts it puts, the facts it drops, what the database
answered⟩, or ⟨refused, each violated constraint's name with its added violations⟩. The entered facts are the store's
facts with a place, less the filings they answer, which the model of the facts the change leaves answers again
(modelF). -/
def changeF (A : App) : Form :=
  -- ⟨database, the store's facts, the model of the entered facts the change leaves⟩
  let model := listF [.sel 1, .sel 2, .comp (modelF A) (.comp (.prim "concat")
    (.pair (.comp diffF (.pair (.comp diffF (.pair (.comp (.filter (.comp (.prim "not") (unfitTF A.P))) (.sel 2))
      (.sel 4))) (.comp (filedF A.ik A.fl) (.sel 2)))) (.sel 3)))]
  -- ⟨database, the facts to put, the facts to drop, the store's facts, the model⟩
  let delta := listF [.sel 1, .comp diffF (.pair (.sel 3) (.sel 2)), .comp diffF (.pair (.sel 2) (.sel 3)), .sel 2,
    .sel 3]
  -- ⟨that, each constraint's added violations over the model⟩
  let judged := .pair (.prim "id") (.comp (newLF A.S) (listF [.sel 5, .sel 4,
    .comp (.prim "concat") (.pair (.sel 2) (.sel 3))]))
  let unfit := .comp (.filter (unfitTF A.P)) (.comp (.prim "concat") (.pair (.sel 3) (.sel 4)))
  .cond (.comp (.prim "null") unfit)
    (.comp (.cond (.comp allNullF (.sel 2))
        (listF [.const (.a "committed"), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1),
          .comp (.prim "sqlite:program") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.prim "concat")
            (.pair (.comp (.prim "app:drop_steps") (.comp (.sel 3) (.sel 1)))
              (.comp (.prim "app:put_steps") (.comp (.sel 2) (.sel 1))))))])
        (listF [.const (.a "refused"), .comp (namedF A.ns) (.sel 2)]))
      (.comp judged (.comp delta model)))
    (listF [.const (.a "refused"), listF [listF [.const (.a "fits no fact type"), unfit]]])

/-- ⟨database, facts⟩ to a write's answer: the facts that fit no place of P refused beside the words saying so; the
facts with their filings (fileF) judged by app:create_db, answering ⟨committed, the facts it adds⟩ where it commits
exactly and ⟨refused, each violated constraint's name with its added violations⟩ where the constraints refuse it; and a
write it commits but not exactly, or one with a fact that may move where an instance stands (walkKeys), judged over
the store's model again (changeF). -/
def writeF (A : App) : Form :=
  -- ⟨⟨database, facts⟩, ⟨judged write, what the database answered⟩⟩
  let judged := .pair (.prim "id") (.comp (.prim "app:create_db") (.pair (.sel 1) (.comp (fileF A.ik A.fl) (.sel 2))))
  let walks := .comp (.prim "not") (.comp (.prim "null") (.comp (.filter (.comp (.prim "member")
    (.pair (.sel 1) (.const (.q ((walkKeys A).map .a)))))) (.sel 2)))
  let again := .comp (changeF A) (listF [.sel 1, .comp (factsF A.names) (.sel 1), .sel 2, .const (.q [])])
  .cond (.comp (.prim "null") (.comp (.filter (unfitTF A.P)) (.sel 2))) (.cond walks again
    (.comp (.cond (.comp Sql.exactF (.comp (.sel 1) (.sel 2)))
        (listF [.const (.a "committed"), .comp (.sel 1) (.comp (.sel 1) (.comp (.sel 1) (.sel 2)))])
        (.cond (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 1) (.comp (.sel 1) (.sel 2)))) (.const F)))
          (listF [.const (.a "refused"),
            .comp (namedF A.ns) (.comp (.sel 3) (.comp (.sel 1) (.comp (.sel 1) (.sel 2))))])
          (.comp (changeF A) (listF [.comp (.sel 1) (.sel 1), .comp (factsF A.names) (.comp (.sel 1) (.sel 1)),
            .comp (.sel 2) (.sel 1), .const (.q [])]))))
      judged))
    (listF [.const (.a "refused"),
      listF [listF [.const (.a "fits no fact type"), .comp (.filter (unfitTF A.P)) (.sel 2)]]])

/-- assert [facts]: each fact a fact type's name and its values in role order, written in one judged step. -/
def assertF (A : App) : Form := .comp (writeF A) (.pair dbF (argF 1))

/-- create [row]: the row's facts (rowFactsF) written in one judged step. -/
def createF (A : App) : Form := .comp (writeF A) (.pair dbF (.comp (rowFactsF A.P) (argF 1)))

/-- retract [row]: the row's facts dropped (rowFactsF), or, where the row is its collection and id alone, every fact
of a fact type with a place in which the entity plays a role (playsF), in one step judged over the model the change
leaves; a collection that names no object type refused. -/
def retractF (A : App) : Form :=
  let entity := .comp (changeF A) (listF [.sel 1, .sel 2, .const (.q []), .comp (.filter (.comp (.prim "not")
    (unfitTF A.P))) (.comp (playsF A.pl) (.pair (.sel 2) (.comp (.sel 1) (.sel 3))))])
  let noun := .comp (.prim "member") (.pair (.comp (.sel 1) (.comp (.sel 1) (.sel 3)))
    (.const (.q (A.pl.tops.map fun t => .a t.1))))
  .comp (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3)))
      (.cond noun entity (listF [.const (.a "refused"),
        listF [listF [.const (.a "no object type"), .comp (.sel 1) (.comp (.sel 1) (.sel 3))]]]))
      (.comp (changeF A) (listF [.sel 1, .sel 2, .const (.q []), .comp (rowFactsF A.P) (.sel 3)])))
    (listF [dbF, .comp (factsF A.names) dbF, argF 1])

/-- replace [row]: each fact type the row names, its facts whose first value is the id dropped and the row's fact put
in their place, in one step judged over the model the change leaves. -/
def replaceF (A : App) : Form :=
  -- ⟨database, the store's facts, the row's facts⟩
  let read := listF [dbF, .comp (factsF A.names) dbF, .comp (rowFactsF A.P) (argF 1)]
  .comp (changeF A) (.comp (listF [.sel 1, .sel 2, .sel 3,
      .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member")
        (.pair (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 1))) (.sel 2))))
        (.comp (.prim "distr") (.pair (.sel 2) (.comp (.alpha (.pair (.sel 1) (.sel 2))) (.sel 3)))))])
    read)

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

/-- actions [id]: each Transition the instance may take where it stands, with the fact type whose fact naming the
instance fires it, the position of the role the instance plays there, and the Status it leads to. -/
def actionsF (A : App) (k : OrientKeys) : Form :=
  let tbl : Obj := (keyedP (.q [.n 1, .q (A.ms.flatMap fun m => m.steps.map fun st =>
    .q [.a st.tr, .a st.k, .n st.pos, .a st.dst])])).getD (.q [])
  -- over a Transition's name: its button, none where no machine walked has it
  let button : Form := .comp (.alpha (listF [listF [.const (.a "transition"), .sel 1],
      listF [.const (.a "fact type"), .sel 2], listF [.const (.a "role"), .sel 3], listF [.const (.a "to"), .sel 4]]))
    (.comp (.prim "theta:at_key") (.pair (.prim "id") (.const tbl)))
  .comp (.comp (.prim "concat") (.alpha button)) (.comp (.alpha (.sel 2)) (.comp (whereF A.names k.may 1)
    (.pair (.comp (.pair Ask.keyedF (.prim "id")) (cellsF A.names)) (argF 1))))

/-- The verbs the core serves, each with its form over ⟨database, caller, arguments⟩. -/
def verbs (A : App) : List (String × Form) :=
  [("query", queryF), ("assert", assertF A), ("create", createF A), ("cells", cellsF A.names),
    ("get", getF A.names), ("retract", retractF A), ("replace", replaceF A), ("orient", orientF A {}),
    ("actions", actionsF A {})]

/-- A database to the tools a host lists: the rows of Function has Description whose Function is one of the verbs
served. -/
def toolsF (served : List String) : Form :=
  .comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (.q (served.map .a))))))
    (.comp (.sel 2) (.comp (.sel 1)
      (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q [.a "FunctionHasDescription"]))))))

end Core.Serve
