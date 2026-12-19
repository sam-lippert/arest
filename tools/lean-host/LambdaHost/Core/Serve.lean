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
def walk (ik cur : String) (ms : List Machine) (P : List Fact) (passed : String := "") : List Fact :=
  ms.flatMap fun m =>
    let xs := (P.filterMap fun f => if f.1 == ik && f.2[1]? == some m.ty then f.2[0]? else none).eraseDups
    let trig : List (Step × List String) := m.steps.map fun st =>
      (st, P.filterMap fun f => if f.1 == st.k then f.2[st.pos - 1]? else none)
    xs.flatMap fun x =>
      let (s, ts) := trig.foldl (fun (s, ts) (st, ps) =>
        if s == st.src && ps.contains x then (st.dst, st.tr :: ts) else (s, ts)) (m.start, [])
      (cur, [x, s]) :: if passed.isEmpty then [] else ts.map fun t => (passed, [x, t])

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
        (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.comp (.alpha (.sel (st.pos + 1))) (of st.k))))
      .pair (.sel 1) (.comp (.alpha (.cond (.comp (.prim "and") (.pair
          (.comp (.prim "eq") (.pair (.comp (.sel 2) (.sel 2)) (.const (.a st.src))))
          (.comp (.prim "theta:has_key") (.pair (.comp (.sel 1) (.sel 2)) (.sel 1)))))
        (listF [.comp (.sel 1) (.sel 2), .const (.a st.dst),
          .comp (.prim "apndl") (.pair (.const (.a st.tr)) (.comp (.sel 3) (.sel 2)))]) (.sel 2)))
        (.comp (.prim "distl") (.pair (.comp players (.sel 1)) (.sel 2))))
    -- each instance where it stands, and each Transition it passed
    let stands : Form := .alpha (listF [.const (.a cur), .sel 1, .sel 2])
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

/-- Facts with their filings, and with the Status each instance of a machine's object type stands in over them. -/
def fileWalkF (A : App) : Form :=
  .comp (.comp (.prim "dedup") (.comp (.prim "concat") (.pair (.prim "id") (walkF A.ik A.cur A.ms A.passed))))
    (fileF A.ik A.fl)

/-- Entered facts to their model: the facts with their filings and the Status each instance stands in (fileWalkF), the
model of those (app:model), and the filings of what the model derives, so an instance is filed under the object type
of each role it plays in a fact entered or derived. -/
def modelF (A : App) : Form :=
  .comp (fileF A.ik A.fl) (.comp (.prim "app:model") (fileWalkF A))

/-- The fact types whose facts may move where an instance stands: each Transition's trigger, and each fact type with a
role whose player is filed under a machine's object type. -/
def walkKeys (A : App) : List String :=
  ((A.ms.flatMap fun m => m.steps.map (·.k)) ++ (A.fl.filterMap fun (k, rs) =>
    if rs.any (fun (_, ns) => A.ms.any fun m => ns.contains m.ty) then some k else none) ++
    -- and each fact type a rule denies: a fact of one may stop what the rule derived
    A.S.rules.flatMap fun r => (r.legs.filter (·.neg)).map (·.ft)).eraseDups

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

/-- The store's facts to its entered facts: those with a place, less the filings they answer. -/
def enteredF (A : App) : Form :=
  .comp diffF (.pair (.filter (.comp (.prim "not") (unfitTF A.P))) (filedF A.ik A.fl))

/-- ⟨database, the store's facts, facts to add, facts to drop⟩ to the change's answer: facts to add or drop that fit no
place refused beside the words saying so; else ⟨committed, the facts it puts, the facts it drops, what the database
answered⟩, or ⟨refused, each violated constraint's name with its added violations⟩. The facts the change leaves are
the store's entered facts (enteredF) less those it drops, with those it adds; the model of those (modelF) answers the
filings again. -/
def changeF (A : App) : Form :=
  -- ⟨database, the store's facts, the model of the entered facts the change leaves⟩
  let model := listF [.sel 1, .sel 2, .comp (modelF A) (.comp (.prim "concat")
    (.pair (.comp diffF (.pair (.comp (enteredF A) (.sel 2)) (.sel 4))) (.sel 3)))]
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
refuses lists them: the violations over the store's facts that hold over none (newLF), every fact type touched, each
violation once. -/
def validateF (A : App) : Form :=
  .comp (.alpha (.pair (.sel 1) (.comp (.prim "dedup") (.sel 2)))) (.comp (namedF A.ns) (.comp (newLF A.S)
    (.comp (listF [.prim "id", .const (.q []), .prim "id"]) (.comp (factsF A.names) dbF))))

/-- verify: T where the store holds no violation (validateF) and is the model of its entered facts (modelF), no fact
of either missing from the other. -/
def verifyF (A : App) : Form :=
  -- over the call: ⟨the store's facts, the model of its entered facts⟩
  let both : Form := .comp (.pair (.prim "id") (.comp (modelF A) (enteredF A))) (.comp (factsF A.names) dbF)
  .comp (.prim "and") (.pair (.comp (.prim "null") (validateF A))
    (.comp (.prim "and") (.pair (.comp (.prim "null") (.comp diffF both))
      (.comp (.prim "null") (.comp diffF (.comp (.pair (.sel 2) (.sel 1)) both))))))

/-- rmap: each table of the store's map with its columns and its key's columns: an object type's table with a column
for each fact type it absorbs, and each fact type's own table with a column for each role. -/
def rmapF (A : App) : Form :=
  .const (.q (A.tabs.map fun (n, cs, ks) => .q [.a n, .q (cs.map .a), .q (ks.map .a)]))

/-- nav: the navigation map the store's map generates, each pattern with its table and what it answers: an object
type's table its collection and each of its items, and each fact type's own table one pattern for each prefix of its
roles, each fixed in turn (AREST.tex thm:hateoas). -/
def navF (A : App) : Form :=
  let row (p t k : String) : Obj := .q [.a p, .a t, .a k]
  .const (.q (A.tabs.flatMap fun (n, cs, ks) =>
    if cs.head? == some n && ks == [n] then [row s!"/{n}" n "collection", row s!"/{n}/\{{n}}" n "item"]
    else (List.range (cs.length + 1)).map fun i =>
      row ("/" ++ n ++ String.join ((cs.take i).map fun c => s!"/\{{c}}")) n
        (if i == 0 then "collection" else if i == cs.length then "fact" else "prefix")))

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

/-- Over ⟨each constraint's violations in the order newLF lists them, an id⟩, each constraint's that name the id. -/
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
Only the constraints the entity's facts touch are asked (newLF's guard). -/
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
  -- over the call: every unit of the populations that name the id, whose fact type has a reading
  let units : Form := .comp (.prim "concat") (.comp (.alpha pop) (.comp (.filter has) (.comp (.alpha triple)
    (.comp (.prim "distr") (.pair (getF A.names) (.pair rds (argF 1)))))))
  -- over ⟨units, the store's facts, id⟩
  let facts : Form := .comp (.alpha (.sel 3)) (.sel 1)
  let checked (S : CSchema) (ns : List String) : Form := .comp (namedF ns) (.comp (namingAllF S)
    (.pair (.comp (newLF S) (listF [.sel 2, .const (.q []), facts])) (.sel 3)))
  let obs : Form := .comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.comp (.alpha (.sel 2))
      (.comp (.prim "theta:at_key") (.pair (.sel 2) (.sel 1)))))
    (.comp (.prim "distl") (.pair (keyed (A.says.ob.map fun (x, t) => .q [.a x, .a t]))
      (.comp (.prim "dedup") (.comp (.prim "concat") (.comp (.alpha (.sel 2)) (.sel 1))))))))
  .comp (listF [.sel 1, .sel 2, .sel 3, .cond (.comp (.prim "null") (.sel 2)) (.const (.a "T")) (.const (.a "F"))])
    (.comp (listF [.comp (.alpha (.sel 1)) (.sel 1),
        .comp (.prim "concat") (.pair (checked A.S A.ns) (checked A.says.D A.says.dns)), obs])
      (listF [units, .comp (factsF A.names) dbF, argF 1]))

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
    (asked (assertF A) (.comp (.prim "concat") (.pair (val "facts") completion)))

/-- The verbs the core serves, each with its form over ⟨database, caller, arguments⟩. -/
def verbs (A : App) : List (String × Form) :=
  [("query", queryF), ("assert", assertF A), ("create", createF A), ("cells", cellsF A.names),
    ("get", getF A.names), ("retract", retractF A), ("replace", replaceF A), ("orient", orientF A {}),
    ("actions", actionsF A {}), ("facts", factsVerbF A), ("ask", askF A.names), ("validate", validateF A),
    ("verify", verifyF A), ("schema", schemaF A), ("rmap", rmapF A), ("nav", navF A), ("derive", deriveF A),
    ("propose", proposeF A), ("tutor", tutorF A), ("synthesize", synthesizeF A),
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

end Core.Serve
