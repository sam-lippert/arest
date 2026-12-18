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
does not judge exactly, since it stops a derivation or changes what an aggregate counts, is not written, and answers
the facts that make it so.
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

/-- ⟨judged write, what the database answered⟩ (Sql.createF) to the verb's answer: ⟨committed, the facts it adds⟩ where
it commits exactly; ⟨refused, each violated constraint's name with its added violations⟩ where the constraints refuse
it; and ⟨not written, ⟨the facts of the store it would stop deriving, the facts it adds of a fact type an aggregate
reads⟩⟩ where it commits but not exactly. -/
def verdictF (ns : List String) : Form :=
  .cond (.comp Sql.exactF (.sel 1))
    (listF [.const (.a "committed"), .comp (.sel 1) (.comp (.sel 1) (.sel 1))])
    (.cond (.comp (.prim "eq") (.pair (.comp (.sel 2) (.comp (.sel 1) (.sel 1))) (.const F)))
      (listF [.const (.a "refused"), .comp (namedF ns) (.comp (.sel 3) (.comp (.sel 1) (.sel 1)))])
      (listF [.const (.a "not written"), .comp (.sel 2) (.sel 1)]))

/-- ⟨database, facts⟩ to a write's answer: the facts that fit no place of P refused beside the words saying so, and any
other write judged and committed by app:create_db (verdictF). -/
def writeF (P : List (String × Nat)) (ns : List String) : Form :=
  .cond (.comp (.prim "null") (.comp (.filter (unfitTF P)) (.sel 2)))
    (.comp (verdictF ns) (.prim "app:create_db"))
    (listF [.const (.a "refused"),
      listF [listF [.const (.a "fits no fact type"), .comp (.filter (unfitTF P)) (.sel 2)]]])

/-- A row, ⟨⟨collection, id⟩, ⟨fact type, value⟩, …⟩, to its facts: each fact type with the id and the value, or with
the id alone where the fact type has a place of one role and none of two. -/
def rowFactsF (P : List (String × Nat)) : Form :=
  .comp (.alpha (.cond (.comp (unfitTF P) (listF [.comp (.sel 1) (.sel 2), .sel 1, .comp (.sel 2) (.sel 2)]))
      (listF [.comp (.sel 1) (.sel 2), .sel 1]) (listF [.comp (.sel 1) (.sel 2), .sel 1, .comp (.sel 2) (.sel 2)])))
    (.comp (.prim "distl") (.pair (.comp (.sel 2) (.sel 1)) (.prim "tl")))

/-- query [recipe]: the rows the recipe answers over the store (Core.Ask, app:query). -/
def queryF : Form := .comp (.prim "app:query") (.pair dbF (argF 1))

/-- assert [facts]: each fact a fact type's name and its values in role order, written in one judged step. -/
def assertF (P : List (String × Nat)) (ns : List String) : Form := .comp (writeF P ns) (.pair dbF (argF 1))

/-- create [row]: the row's facts (rowFactsF) written in one judged step. -/
def createF (P : List (String × Nat)) (ns : List String) : Form :=
  .comp (writeF P ns) (.pair dbF (.comp (rowFactsF P) (argF 1)))

/-- cells: each fact type the store holds with its rows. -/
def cellsF (names : List String) : Form := .comp (.prim "app:load") (.pair dbF (.const (.q (names.map .a))))

/-- get [id]: each fact type with the rows of it that name the id, those with none left out. -/
def getF (names : List String) : Form :=
  .comp (.filter (.comp (.prim "not") (.comp (.prim "null") (.sel 2))))
    (.comp (.alpha (.pair (.comp (.sel 1) (.sel 1))
        (.comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 2) (.sel 1))))
          (.comp (.prim "distr") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))))))
      (.comp (.prim "distr") (.pair (cellsF names) (argF 1))))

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
answered⟩, or ⟨refused, each violated constraint's name with its added violations⟩. -/
def changeF (S : CSchema) (P : List (String × Nat)) (ns : List String) : Form :=
  -- ⟨database, the store's facts, the model of the entered facts the change leaves⟩
  let model := listF [.sel 1, .sel 2, .comp (.prim "app:model") (.comp (.prim "dedup") (.comp (.prim "concat")
    (.pair (.comp diffF (.pair (.comp (.filter (.comp (.prim "not") (unfitTF P))) (.sel 2)) (.sel 4))) (.sel 3))))]
  -- ⟨database, the facts to put, the facts to drop, the store's facts, the model⟩
  let delta := listF [.sel 1, .comp diffF (.pair (.sel 3) (.sel 2)), .comp diffF (.pair (.sel 2) (.sel 3)), .sel 2,
    .sel 3]
  -- ⟨that, each constraint's added violations over the model⟩
  let judged := .pair (.prim "id") (.comp (newLF S) (listF [.sel 5, .sel 4,
    .comp (.prim "concat") (.pair (.sel 2) (.sel 3))]))
  let unfit := .comp (.filter (unfitTF P)) (.comp (.prim "concat") (.pair (.sel 3) (.sel 4)))
  .cond (.comp (.prim "null") unfit)
    (.comp (.cond (.comp allNullF (.sel 2))
        (listF [.const (.a "committed"), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1),
          .comp (.prim "sqlite:program") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.prim "concat")
            (.pair (.comp (.prim "app:drop_steps") (.comp (.sel 3) (.sel 1)))
              (.comp (.prim "app:put_steps") (.comp (.sel 2) (.sel 1))))))])
        (listF [.const (.a "refused"), .comp (namedF ns) (.sel 2)]))
      (.comp judged (.comp delta model)))
    (listF [.const (.a "refused"), listF [listF [.const (.a "fits no fact type"), unfit]]])

/-- ⟨facts, id⟩ to the facts that name the id in some role. -/
def namingF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member") (.pair (.sel 2) (.comp (.prim "tl") (.sel 1)))))
    (.prim "distr"))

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

/-- retract [row]: the row's facts dropped (rowFactsF), or, where the row is its collection and id alone, every fact
of a fact type with a place in which the entity plays a role (playsF), in one step judged over the model the change
leaves. -/
def retractF (S : CSchema) (P : List (String × Nat)) (pl : Plays) (ns names : List String) : Form :=
  .comp (changeF S P ns) (.comp (.cond (.comp (.prim "null") (.comp (.prim "tl") (.sel 3)))
      (listF [.sel 1, .sel 2, .const (.q []), .comp (.filter (.comp (.prim "not") (unfitTF P)))
        (.comp (playsF pl) (.pair (.sel 2) (.comp (.sel 1) (.sel 3))))])
      (listF [.sel 1, .sel 2, .const (.q []), .comp (rowFactsF P) (.sel 3)]))
    (listF [dbF, .comp (factsF names) dbF, argF 1]))

/-- replace [row]: each fact type the row names, its facts whose first value is the id dropped and the row's fact put
in their place, in one step judged over the model the change leaves. -/
def replaceF (S : CSchema) (P : List (String × Nat)) (ns names : List String) : Form :=
  -- ⟨database, the store's facts, the row's facts⟩
  let read := listF [dbF, .comp (factsF names) dbF, .comp (rowFactsF P) (argF 1)]
  .comp (changeF S P ns) (.comp (listF [.sel 1, .sel 2, .sel 3,
      .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "member")
        (.pair (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 1))) (.sel 2))))
        (.comp (.prim "distr") (.pair (.sel 2) (.comp (.alpha (.pair (.sel 1) (.sel 2))) (.sel 3)))))])
    read)

/-- The verbs the core serves, each with its form over ⟨database, caller, arguments⟩. -/
def verbs (S : CSchema) (P : List (String × Nat)) (pl : Plays) (ns names : List String) :
    List (String × Form) :=
  [("query", queryF), ("assert", assertF P ns), ("create", createF P ns), ("cells", cellsF names),
    ("get", getF names), ("retract", retractF S P pl ns names), ("replace", replaceF S P ns names)]

/-- A database to the tools a host lists: the rows of Function has Description whose Function is one of the verbs
served. -/
def toolsF (served : List String) : Form :=
  .comp (.filter (.comp (.prim "member") (.pair (.sel 1) (.const (.q (served.map .a))))))
    (.comp (.sel 2) (.comp (.sel 1)
      (.comp (.prim "app:load") (.pair (.prim "id") (.const (.q [.a "FunctionHasDescription"]))))))

end Core.Serve
