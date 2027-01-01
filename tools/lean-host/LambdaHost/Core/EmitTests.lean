import LambdaHost.Core.Cycles
import LambdaHost.Core.Emit
import LambdaHost.Core.UCInc
import LambdaHost.Core.Local
import LambdaHost.Core.Judge
import LambdaHost.Core.Readings
import LambdaHost.Core.InFull
import LambdaHost.Core.Represent
/-
Writes lambda tests holding each host to evF on the core's compiled forms, over every population of two binary fact
types p and q drawn from a small candidate set: each compiled uniqueness constraint, its verdict over the population and
over its fact type's relation, the check of one write (a fact new to the relation, and one already in it, each over a
relation that satisfies the constraint, as incUC_correct asks), each mandatory constraint, each join rule (two said
legs; three legs, the last denied; a leg that selects a value; a leg and two comparisons; and the first three over
populations past keyedMin facts, whose legs look their facts up by key, core_keyed), the create command of a
schema with all three (two rounds, an iteration the host runs as a counted WHILE), the order of two values and each
comparison operator over every pair from a list of numerals and texts (core_cmp), and create closing by WHILE
(Core.Close.createWV) over that schema, over one whose rules close p transitively, so the loop runs as many rounds as
the closure needs, over one with a value constraint, its input holding facts of the literal relation's fact type, which
do not add to the relation (core_createv), over one with an external uniqueness over p and q joined on their first
roles, which refuses a population where two values hold one pair through them (core_createxuc), over one with the tests
of a ring constraint of each kind a join tests (core_ringirreflexive, core_ringasymmetric, core_ringsymmetric,
core_ringintransitive, core_ringtransitive, core_ringreflexive), over one with the tests of a choice of each kind over
two unary fact types, the role p's first value plays giving its noun's population, its input each fact of q as a fact of
one of them (core_choiceexcl, core_choiceincl, core_choicexor), over one with the tests of a disjunctive mandatory over
q's second role and a unary fact type, the role p's first value plays giving its noun's population, its input each fact
of q as itself or a unary fact (disjOf), so a denied leg reads a variable of its own (core_disj), over one with the test
of a mandatory on the middle role of a ternary fact type, said as one clause, its input each fact of q as a ternary fact
(mandOf) (core_mand3), over one whose rule says the subtype Dog where the declared reading says Animal, the population
each fact of q as an instance's type and the input each fact of p as an Animal's Name, so the rule derives a Name only
where its Animal is a Dog (core_narrow), over one with a join subset, each Person who lives in a City working for a
Company located in that City, and over one with the join equality, its converse too, the population each fact of q as
a fact of both of the consequent's fact types and the input each fact of p as the antecedent's (core_jsub, core_jeq),
over one whose rule denies a fact of q, the population the closure of its facts
of p, as create commits it, holding the facts the rule derived, and the input its facts of q, which falsify some of
them, so create closes the entered facts and keeps no derived fact the input falsifies (core_createstale), over one
whose rules are two strata, a rule deriving s from q and one deriving r from p where s does not hold the converse, so
create closes s before the rule that denies it reads it (core_createstrat), over one with an aggregate, the count of q's
second values for each first value, at most one count each, and a rule that reads the count and one that denies it, so
the count is folded before either reads it (core_aggcount), over the closure with the count of the values each value
reaches, folded once the closure is closed (core_aggclose), over sums of integers, decimals and signed numerals, the sum
before the key or after it and a value summed once for each row that holds it (core_aggsum), over the closure with an
irreflexive ring constraint over the fact type it derives (core_closex_cycle, core_closex_chain3irr), over the tests of
a transitive and of an intransitive ring constraint on chains of three values (core_closex_transchain,
core_closex_transclosed, core_closex_intranschain, core_closex_intransopen), and over chains and populations where a
round derives a fact in more than one way (core_closex), so the round keeps once each fact the population lacks; those
cases expect createWSpec, the specification itself. The warnings of a deontic schema with a uniqueness, a mandatory, an
external uniqueness and a ring constraint's test (core_warn) expect what evF answers, which the emitter checks is
warnSpec over each population (warn_correct). The local create (Core.createLV) over the facts of the fact types readsF
names and the input, for the first two of those schemas and the external uniqueness one (core_localw, core_localclose,
core_localxuc), expects createLGSpec; the judged create over a closed store's loaded facts (Core.createDV), over those
facts of the population closed under the rules and the input, for the same three schemas (core_judgedw,
core_judgedclose, core_judgedxuc), expects createNSpec; and readsF over each input of the closure schema (core_reads)
expects rdU. Run with the output path as AREST_CORE_TESTS:

  AREST_CORE_TESTS=<file> lake env lean LambdaHost/Core/EmitTests.lean

A host serves the file as it serves an app: under the name app.lam, beside a store.db that may be empty. The verb
core_kinds answers the kinds, and core_<kind> and core_all answer "T" where every case holds. tests/evaluator.py asks
each host for each of them.
-/
open Core

def cands : List Fact :=
  [("p", ["a", "a"]), ("p", ["a", "b"]), ("p", ["b", "a"]), ("q", ["a", "b"]), ("q", ["b", "b"]), ("q", ["b", "a"])]

/-- Every subset of the candidates. -/
def subsets : List Fact → List (List Fact)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

def schema : CSchema where
  ucs := [("p", [0]), ("q", [1])]
  mcs := [([("p", 0)], "q", 0)]
  rules := [Join.chainJ "p" "q" "r"]

/-- A r C if A p B and B q C and it is not true that C p A. -/
def joinNeg : Join.JRule :=
  { head := "r", out := [.var 0, .var 2],
    legs := [⟨"p", [.var 0, .var 1], false⟩, ⟨"q", [.var 1, .var 2], false⟩, ⟨"p", [.var 2, .var 0], true⟩] }

/-- A r B if A p 'b' and B q A: a selected value and a variable bound before it is read. -/
def joinVal : Join.JRule :=
  { head := "r", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .val "b"], false⟩, ⟨"q", [.var 1, .var 0], false⟩] }

/-- A r B if A p B and A < B and B is at least 'b': two comparisons, one with a value. -/
def joinCmp : Join.JRule :=
  { head := "r", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩],
    cmps := [⟨.lt, .var 0, .var 1⟩, ⟨.ge, .var 1, .val "b"⟩] }

/-- Values a comparison reads: numerals with signs, zeros, fractions and the eighteen-digit bound, and texts that are
not numerals. -/
def cmpVals : List String :=
  ["-1.5", "-1", "-0", "0", "0.0", "0.50", "0.5", "1", "1.25", "10", "9", "09", "-10", "abc", "1e3", "1.", ".5", "-",
    "", "123456789012345678", "123456789012345679", "1234567890123456789", "0.123456789012345678",
    "12345678901234567.8"]

def cmpPairs : Obj := .q (cmpVals.flatMap fun x => cmpVals.map fun y => .q [.a x, .a y])

/-- A r B if A p B; A r C if A p B and B r C: r is p's transitive closure. -/
def closure : CSchema where
  ucs := []
  mcs := []
  rules := [{ head := "r", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩] }, Join.chainJ "p" "r" "r"]

/-- A r B if A p B; A r C if A r B and B r C: r is p's transitive closure, a path derived once for each point that
splits it. -/
def closure2 : CSchema where
  ucs := []
  mcs := []
  rules := [{ head := "r", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩] }, Join.chainJ "r" "r" "r"]

/-- A value constraint on q's second role, its one possible value 'a': its literal relation, the fact type v, and its
test, each fact of q of two values whose second is no fact of v (Core.valTest). -/
def valued : CSchema where
  ucs := []
  mcs := []
  rules := []
  tests := [{ head := "q", out := [.var 0, .var 1], legs := [⟨"q", [.var 0, .var 1], false⟩, ⟨"v", [.var 1], true⟩] }]
  lits := [("v", ["a"])]

/-- The join of p and q on their first roles: each row a value and what it holds through p and through q. -/
def joinPQ : Join.JRule :=
  { head := "x", out := [.var 0, .var 1, .var 2],
    legs := [⟨"p", [.var 0, .var 1], false⟩, ⟨"q", [.var 0, .var 2], false⟩] }

/-- For each B and C, at most one A p that B and q that C: an external uniqueness over p and q joined on their first
roles. -/
def xuced : CSchema where
  ucs := []
  mcs := []
  rules := []
  xucs := [joinPQ]

/-- A deontic schema, its constraints obligations whose violations warn (Core.warnF): a uniqueness on each of p and q, a
mandatory, the external uniqueness over p and q joined on their first roles, and an irreflexive ring constraint's test
over p. -/
def deontic : CSchema where
  ucs := [("p", [0]), ("q", [1])]
  mcs := [([("p", 0)], "q", 0)]
  rules := []
  tests := ringTests "p" .irreflexive
  xucs := [joinPQ]

/-- The tests of a ring constraint of kind rk over p (Core.ringTests). -/
def ringed (rk : Verbalization.Ring) : CSchema where
  ucs := []
  mcs := []
  rules := []
  tests := ringTests "p" rk

/-- The tests of a choice of kind h over the unary fact types u and w, the noun's population the objects at p's first
role (Core.choiceTests). -/
def choiced (h : Verbalization.Holds) : CSchema where
  ucs := []
  mcs := []
  rules := []
  tests := choiceTests h [⟨"u", []⟩, ⟨"w", []⟩] [("p", 0)]

/-- A fact of q as a unary fact of its first value: of u where its second value is a, else of w. -/
def unaryOf (f : Fact) : Fact := (if f.2.getD 1 "" == "a" then "u" else "w", [f.2.getD 0 ""])

/-- The tests of a disjunctive mandatory whose clauses are q's second role and the unary fact type u, the noun's
population the objects at p's first role (Core.disjTest). -/
def disjed : CSchema where
  ucs := []
  mcs := []
  rules := []
  tests := [("p", 0)].map (disjTest [("q", 2, 1), ("u", 1, 0)])

/-- A fact of q as a disjunctive mandatory's input: itself where its first value is a, else a unary fact of its second
value, of u where its first value is b and of w otherwise. -/
def disjOf (f : Fact) : Fact :=
  if f.2.getD 0 "" == "a" then f else (if f.2.getD 1 "" == "a" then "u" else "w", [f.2.getD 1 ""])

/-- A mandatory on t's second role, of three, said as one clause (`Each A r1 some B r2 some C`), over the role p's
first value plays. -/
def manded : CSchema where
  ucs := []
  mcs := []
  rules := []
  tests := [("p", 0)].map (disjTest [("t", 3, 1)])

/-- A fact of q as a mandatory's input: a fact of t with q's first value at t's second role. -/
def mandOf (f : Fact) : Fact := ("t", [f.2.getD 1 "", f.2.getD 0 "", f.2.getD 1 ""])

/-- A r B if A p B and it is not true that B q A: a fact of q entered later falsifies a fact of r derived before it. -/
def deniedRule : Join.JRule :=
  { head := "r", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩, ⟨"q", [.var 1, .var 0], true⟩] }

def denied : CSchema where
  ucs := []
  mcs := []
  rules := [deniedRule]

/-- A s B if A q B. -/
def stratLow : Join.JRule :=
  { head := "s", out := [.var 0, .var 1], legs := [⟨"q", [.var 0, .var 1], false⟩] }

/-- A r B if A p B and it is not true that B s A: a rule denying a fact type a rule of a lower stratum derives. -/
def stratHigh : Join.JRule :=
  { head := "r", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩, ⟨"s", [.var 1, .var 0], true⟩] }

/-- Two strata: s from q, then r from p and the denial of s. -/
def stratified : CSchema where
  ucs := []
  mcs := []
  rules := [stratHigh, stratLow]

/-- c, for each first value of q, the number of its second values. -/
def countQ : Agg.ARule :=
  { head := "c", jr := { head := "c", out := [.var 0, .var 1], legs := [⟨"q", [.var 0, .var 1], false⟩] },
    nkey := 1, pos := 1, op := .count }

/-- An aggregate and the rules above it: c counts q's second values for each first value, at most one count each; A d
if A c '2'; A e B if A p B and it is not true that A c '1'. -/
def counted : CSchema where
  ucs := [("c", [0])]
  mcs := []
  rules := [{ head := "d", out := [.var 0], legs := [⟨"c", [.var 0, .val "2"], false⟩] },
    { head := "e", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩, ⟨"c", [.var 0, .val "1"], true⟩] }]
  aggs := [countQ]

/-- c, for each first value of r, the number of its second values. -/
def countR : Agg.ARule :=
  { head := "c", jr := { head := "c", out := [.var 0, .var 1], legs := [⟨"r", [.var 0, .var 1], false⟩] },
    nkey := 1, pos := 1, op := .count }

/-- s, for each first value of p, the sum of its second values, the sum at pos. -/
def sumP (pos : Nat) : Agg.ARule :=
  { head := "s", jr := { head := "s", out := [.var 0, .var 1], legs := [⟨"p", [.var 0, .var 1], false⟩] },
    nkey := 1, pos := pos, op := .sum }

/-- p's transitive closure r, and c, for each first value of r, the number of values it reaches: an aggregate over a
fact type the rules derive, which folds r once its stratum is closed. -/
def closureCount : CSchema :=
  { closure with aggs := [countR] }

/-- s, for each first value of p, the sum of its second values, the sum first or after the key. -/
def summed (pos : Nat) : CSchema where
  ucs := []
  mcs := []
  rules := []
  aggs := [sumP pos]

/-- O s V if L p O and L q V: each row an order, an amount and a line. -/
def linesJ : Join.JRule :=
  { head := "s", out := [.var 1, .var 2, .var 0],
    legs := [⟨"p", [.var 0, .var 1], false⟩, ⟨"q", [.var 0, .var 2], false⟩] }

/-- s, for each order, the sum of the amounts of its lines, each row a line, so two lines of the same amount are both
summed. -/
def summedLines : CSchema where
  ucs := []
  mcs := []
  rules := []
  aggs := [{ head := "s", jr := linesJ, nkey := 1, pos := 1, op := .sum }]

/-- `Team fields Player`, `Team has Player Count` declared derived, and the count of the Players a Team fields, as the
parser reads these sentences, the last one this:
`* Team has Player Count iff Player Count is the count of Player where that Team fields that Player` -/
def countSents : List Verbalization.Obj :=
  let team := ["Team"]; let pl := ["Player"]; let pc := ["Player", "Count"]
  let fields : Verbalization.BReading := ⟨team, [(["fields"], [], pl)], []⟩
  let has : Verbalization.BReading := ⟨team, [(["has"], [], pc)], []⟩
  [.entityType team "", .entityType pl "", .valueType pc, .factType fields false, .factType has true,
    .agg true ⟨has, [{}, {}]⟩ (pc, none) .count (pl, none) [(false, ⟨fields, [{ q := .that }, { q := .that }]⟩)]]

/-- The join countSents' count folds: a Team and each Player it fields. -/
def countSentsJ : Join.JRule :=
  { head := "TeamHasPlayerCount", out := [.var 0, .var 2], legs := [⟨"TeamFieldsPlayer", [.var 0, .var 2], false⟩] }

/-! The reader gives countSents' count, countQ's shape over the fact type it names: a Team's Players. -/
#guard (schemaOf countSents).aggs ==
  [{ head := "TeamHasPlayerCount", jr := countSentsJ, nkey := 1, pos := 1, op := .count }]

/-- A sum whose value's noun is the summed one's, `total- Amount` beside `Amount`, grouped by two roles: the consequent
`Order has total- Amount for Day`, its value `the sum of Amount`, and the antecedents `Line is of that Order`,
`Line has that Amount` and `Line is on that Day`, as the parser reads them. -/
def sumSents : List Verbalization.Obj :=
  let ord := ["Order"]; let ln := ["Line"]; let amt := ["Amount"]; let day := ["Day"]
  let total : Verbalization.BReading := ⟨ord, [(["has"], ["total"], amt), (["for"], [], day)], []⟩
  let isOf : Verbalization.BReading := ⟨ln, [(["is", "of"], [], ord)], []⟩
  let hasA : Verbalization.BReading := ⟨ln, [(["has"], [], amt)], []⟩
  let isOn : Verbalization.BReading := ⟨ln, [(["is", "on"], [], day)], []⟩
  [.entityType ord "", .entityType ln "", .valueType amt, .valueType day, .factType isOf false, .factType hasA false,
    .factType isOn false, .factType total true,
    .agg true ⟨total, [{}, {}, {}]⟩ (["total", "-"] ++ amt, none) .sum (amt, none)
      [(false, ⟨isOf, [{}, { q := .that }]⟩), (false, ⟨hasA, [{}, { q := .that }]⟩),
        (false, ⟨isOn, [{}, { q := .that }]⟩)]]

/-- The join sumSents' sum folds: each row an Order, a Day, a Line's Amount and the Line, so one Amount two Lines hold
is summed twice. -/
def sumSentsJ : Join.JRule :=
  { head := "OrderHasTotalAmountForDay", out := [.var 0, .var 2, .var 4, .var 3],
    legs := [⟨"LineIsOfOrder", [.var 3, .var 0], false⟩, ⟨"LineHasAmount", [.var 3, .var 4], false⟩,
      ⟨"LineIsOnDay", [.var 3, .var 2], false⟩] }

/-! The reader gives sumSents' sum: the total its own variable, not the Amount it sums, grouped by the Order and the
Day. -/
#guard (schemaOf sumSents).aggs ==
  [{ head := "OrderHasTotalAmountForDay", jr := sumSentsJ, nkey := 2, pos := 1, op := .sum }]

/-- Sentences with each clause read in full, as the reader reads them (InFull.raise). -/
def inFull (os : List Verbalization.Obj) : List Verbalization.Obj :=
  os.map (InFull.raise (Join.subPairs os) (InFull.refsOf os) (Join.resolve os))

/-- `Dog is a subtype of Animal`, `Animal has Name`, instance-of and `Dog answers to Name` declared derived, and the
rule `* Dog answers to Name iff Dog has Name`, as the parser reads these sentences, each clause then read in full
(inFull): its antecedent says Dog where the declared reading says Animal. -/
def narrowSents : List Verbalization.Obj := inFull <|
  let an := ["Animal"]; let dog := ["Dog"]; let nm := ["Name"]
  let oti := ["Object", "Type", "Instance"]; let ot := ["Object", "Type"]
  let has : Verbalization.BReading := ⟨an, [(["has"], [], nm)], []⟩
  let instOf : Verbalization.BReading := ⟨oti, [(["is", "instance", "of"], [], ot)], []⟩
  let answers : Verbalization.BReading := ⟨dog, [(["answers", "to"], [], nm)], []⟩
  let dogHas : Verbalization.BReading := ⟨dog, [(["has"], [], nm)], []⟩
  [.entityType an "", .entityType dog "", .valueType nm, .entityType oti "", .entityType ot "", .subtype dog an,
    .factType has false, .factType instOf false, .factType answers true,
    .drule true ⟨answers, [{}, {}]⟩ [(false, ⟨dogHas, [{}, {}]⟩)]]

/-- The join narrowSents' rule compiles to: an Animal's Name, the Animal an instance of Dog. -/
def narrowJ : Join.JRule :=
  { head := "DogAnswersToName", out := [.var 0, .var 1],
    legs := [⟨"AnimalHasName", [.var 0, .var 1], false⟩,
      ⟨"ObjectTypeInstanceIsInstanceOfObjectType", [.var 0, .val "Dog"], false⟩] }

/-! The reader gives narrowSents' rule as the supertype's fact type joined to instance-of at the subtype. -/
#guard (schemaOf narrowSents).rules == [narrowJ]

/-! ### A ring without cycles

`Domain is contained in Domain is acyclic` gives the rules the theorem is of (Cycles.traversalRules), and the irreflexive
constraint over what they derive. -/

def contained : Verbalization.BReading := ⟨["Domain"], [(["is", "contained", "in"], [], ["Domain"])], []⟩

def cycleSents : List Verbalization.Obj :=
  [.entityType ["Domain"] ".Slug", .factType contained false, .ring .acyclic contained]

def cycleSchema : CSchema :=
  let res := resolveIn (namedOf cycleSents) (altsOf cycleSents)
  schemaOf (cycleSents.flatMap (Cycles.restated res) ++ Cycles.traversals res cycleSents)

#guard cycleSchema.rules == Cycles.traversalRules "DomainIsContainedInDomain" "DomainIsContainedInDomainViaTraversals"
#guard cycleSchema.tests == ringTests "DomainIsContainedInDomainViaTraversals" .irreflexive

/-! ### Subtypes whose members the readings say

`Message(.Message Id)`, `Request` and `Case` below it, `Mail` below it too, a `Thread(.Thread Id)` of its own and the
declared identity `Message is Thread`. The definitions: `+ Each Case is a Message that is a first mail`. -/

def caseTypes : List Verbalization.Obj :=
  [.entityType ["Message"] ".Message Id", .valueType ["Message", "Id"], .entityType ["Request"] "",
    .entityType ["Case"] "", .entityType ["Mail"] "", .entityType ["Thread"] ".Thread Id",
    .entityType Join.instanceNoun "", .entityType ["Object", "Type"] "", .valueType ["Subject"], .valueType ["Text"],
    .subtype ["Request"] ["Message"], .subtype ["Case"] ["Request"], .subtype ["Mail"] ["Message"],
    .factType Join.instOfReading false, .factType ⟨["Message"], [], ["is", "a", "first", "mail"]⟩ false,
    .factType ⟨["Request"], [(["has"], [], ["Subject"])], []⟩ true,
    .factType ⟨["Message"], [(["quotes"], [], ["Text"])], []⟩ true,
    .factType ⟨["Message"], [(["is"], [], ["Thread"])], []⟩ true]

/-- The rules of caseTypes and what the definition of a Case by the rule `Message is Case if that Message is a first
mail` adds, with the rule o, each clause read in full. -/
def caseRules (o : Verbalization.Obj) : List Join.JRule :=
  let first : Verbalization.BReading := ⟨["Message"], [], ["is", "a", "first", "mail"]⟩
  (schemaOf (inFull (caseTypes ++ [.drule false ⟨Join.isReading ["Message"] ["Case"], [{}, {}]⟩
      [(false, ⟨first, [{ q := .that }]⟩)]] ++
    InFull.memberObjs (Join.subPairs caseTypes) [⟨["Case"], ["Message"], true⟩] ++ [o]))).rules

/-- Instance-of's fact type. -/
def instKey : String := "ObjectTypeInstanceIsInstanceOfObjectType"

/-- What the definition gives, whatever else is said: a first mail is a Case, as is each instance filed as one; and so
is each a Request, a type between the two. -/
def caseGiven : List Join.JRule :=
  [{ head := "MessageIsCase", out := [.var 0, .var 0], legs := [⟨"MessageIsAFirstMail", [.var 0], false⟩] },
    { head := "MessageIsCase", out := [.var 0, .var 0],
      legs := [⟨instKey, [.var 0, .val "Message"], false⟩, ⟨instKey, [.var 0, .val "Case"], false⟩] },
    { head := "MessageIsRequest", out := [.var 0, .var 0],
      legs := [⟨instKey, [.var 0, .val "Message"], false⟩, ⟨instKey, [.var 0, .val "Request"], false⟩] },
    { head := "MessageIsRequest", out := [.var 0, .var 0], legs := [⟨"MessageIsCase", [.var 0, .var 0], false⟩] }]

/-- What a further rule gives, each clause read in full, beside what the definition does. -/
def caseGives (o : Verbalization.Obj) (r : Join.JRule) : Bool := caseRules o == caseGiven ++ [r]

/-! `Case has Subject 'new' if some Message is that Case and that Message is a first mail`: a consequent said of a
subtype derives the supertype's fact, of the instances the definition says are Cases. -/
#guard caseGives (.drule false ⟨⟨["Case"], [(["has"], [], ["Subject"])], []⟩, [{}, { val := some "new" }]⟩
    [(false, ⟨Join.isReading ["Message"] ["Case"], [{ q := .some }, { q := .that }]⟩),
      (false, ⟨⟨["Message"], [], ["is", "a", "first", "mail"]⟩, [{ q := .that }]⟩)])
  { head := "RequestHasSubject", out := [.var 0, .val "new"],
    legs := [⟨"MessageIsCase", [.var 0, .var 0], false⟩, ⟨"MessageIsAFirstMail", [.var 0], false⟩] }

/-! `Message is Thread if that Message is a first mail`: declared of two types neither above the other, it says the
thread is the message, so the rule names the thread its message opens. -/
#guard caseGives (.drule false ⟨⟨["Message"], [(["is"], [], ["Thread"])], []⟩, [{}, {}]⟩
    [(false, ⟨⟨["Message"], [], ["is", "a", "first", "mail"]⟩, [{ q := .that }]⟩)])
  { head := "MessageIsThread", out := [.var 0, .var 0], legs := [⟨"MessageIsAFirstMail", [.var 0], false⟩] }

/-! `Message quotes Text if that Message has Message Id and that Text is equal to that Message Id`: a clause that says
a reference mode says what identifies its instance. -/
#guard caseGives (.drule false ⟨⟨["Message"], [(["quotes"], [], ["Text"])], []⟩, [{}, {}]⟩
    [(false, ⟨⟨["Message"], [(["has"], [], ["Message", "Id"])], []⟩, [{ q := .that }, { q := .some }]⟩),
      (false, ⟨⟨["Text"], [(["is", "equal", "to"], [], ["Message", "Id"])], []⟩, [{ q := .that }, { q := .that }]⟩)])
  { head := "MessageQuotesText", out := [.var 0, .var 0], legs := [⟨instKey, [.var 0, .val "Message"], false⟩] }

/-! `Message quotes Text 'both' if that Message is some Mail and that Mail is some Case`: of two types neither above
the other, being one is being both. -/
#guard caseGives (.drule false ⟨⟨["Message"], [(["quotes"], [], ["Text"])], []⟩, [{}, { val := some "both" }]⟩
    [(false, ⟨Join.isReading ["Message"] ["Mail"], [{ q := .that }, { q := .some }]⟩),
      (false, ⟨Join.isReading ["Mail"] ["Case"], [{ q := .that }, { q := .some }]⟩)])
  { head := "MessageQuotesText", out := [.var 0, .val "both"],
    legs := [⟨instKey, [.var 0, .val "Mail"], false⟩, ⟨"MessageIsCase", [.var 0, .var 0], false⟩] }

/-- The narrowing case's split: the population each fact of q as an instance's type, Dog where its second value is b
and else Animal, and the input each fact of p as an Animal's Name. -/
def narrowSplit (P : List Fact) : List Fact × List Fact :=
  ((P.filter (·.1 == "q")).map fun f =>
      ("ObjectTypeInstanceIsInstanceOfObjectType", [f.2.getD 0 "", if f.2.getD 1 "" == "b" then "Dog" else "Animal"]),
    (P.filter (·.1 == "p")).map fun f => ("AnimalHasName", f.2))

/-- `Person lives in City`, `Person works for Company` and `Company is located in City`, all asserted, and the join
subset `Person works for some Company and that Company is located in that City if Person lives in some City`, as the
parser reads these sentences, or the join equality, said with "if and only if". -/
def jsubSents (iff : Bool) : List Verbalization.Obj :=
  let pe := ["Person"]; let co := ["Company"]; let ci := ["City"]
  let lives : Verbalization.BReading := ⟨pe, [(["lives", "in"], [], ci)], []⟩
  let works : Verbalization.BReading := ⟨pe, [(["works", "for"], [], co)], []⟩
  let located : Verbalization.BReading := ⟨co, [(["is", "located", "in"], [], ci)], []⟩
  [.entityType pe "", .entityType co "", .entityType ci "", .factType lives false, .factType works false,
    .factType located false,
    .jrule iff [⟨works, [{}, { q := .some }]⟩, ⟨located, [{ q := .that }, { q := .that }]⟩]
      [(false, ⟨lives, [{}, { q := .some }]⟩)]]

/-- The joins the join subset compiles to: each Person and the City the Person lives in, and those joined with the
Company the Person works for, located in that City, both reporting the Person and the City. -/
def jsubJ : Join.JRule × Join.JRule :=
  ({ head := "PersonWorksForCompany", out := [.var 0, .var 2],
      legs := [⟨"PersonLivesInCity", [.var 0, .var 2], false⟩] },
    { head := "PersonWorksForCompany", out := [.var 0, .var 2],
      legs := [⟨"PersonLivesInCity", [.var 0, .var 2], false⟩, ⟨"PersonWorksForCompany", [.var 0, .var 1], false⟩,
        ⟨"CompanyIsLocatedInCity", [.var 1, .var 2], false⟩] })

/-- The join equality's converse: each Person, the Company the Person works for and the City it is located in, and
those joined with the City the Person lives in, both reporting all three. -/
def jeqJ : Join.JRule × Join.JRule :=
  ({ head := "PersonWorksForCompany", out := [.var 0, .var 1, .var 2],
      legs := [⟨"PersonWorksForCompany", [.var 0, .var 1], false⟩,
        ⟨"CompanyIsLocatedInCity", [.var 1, .var 2], false⟩] },
    { head := "PersonWorksForCompany", out := [.var 0, .var 1, .var 2],
      legs := [⟨"PersonWorksForCompany", [.var 0, .var 1], false⟩, ⟨"CompanyIsLocatedInCity", [.var 1, .var 2], false⟩,
        ⟨"PersonLivesInCity", [.var 0, .var 2], false⟩] })

/-! The reader gives the join subset its pair of joins, one variable for each noun the sentence says, and the join
equality that pair and its converse. -/
#guard (schemaOf (jsubSents false)).subs == [jsubJ]
#guard (schemaOf (jsubSents true)).subs == [jsubJ, jeqJ]

/-- `Failure occurred right after Violation`, `Violation occurred at Timestamp` and `Failure occurred at Timestamp`,
and the value comparison `If some Failure occurred right after some Violation then that Violation occurred at some
Timestamp1 and that Failure occurred at some Timestamp2 where that Timestamp1 is before that Timestamp2`, as the
parser reads these sentences. -/
def vcSents : List Verbalization.Obj :=
  let fa := ["Failure"]; let vi := ["Violation"]; let ts := ["Timestamp"]
  let after : Verbalization.BReading := ⟨fa, [(["occurred", "right", "after"], [], vi)], []⟩
  let vAt : Verbalization.BReading := ⟨vi, [(["occurred", "at"], [], ts)], []⟩
  let fAt : Verbalization.BReading := ⟨fa, [(["occurred", "at"], [], ts)], []⟩
  let before : Verbalization.BReading := ⟨ts, [(["is", "before"], [], ts)], []⟩
  [.entityType fa "", .entityType vi "", .valueType ts, .factType after false, .factType vAt false,
    .factType fAt false,
    .jrule false [⟨vAt, [{ q := .that }, { q := .some, sub := some 1 }]⟩,
        ⟨fAt, [{ q := .that }, { q := .some, sub := some 2 }]⟩,
        ⟨before, [{ q := .that, sub := some 1 }, { q := .that, sub := some 2 }]⟩]
      [(false, ⟨after, [{ q := .some }, { q := .some }]⟩)]]

/-- The test the value comparison compiles to: each Failure right after a Violation, with the Timestamps each occurred
at, whose Timestamps do not compare, named by the constraint in NORMA's wording. -/
def vcJ : Join.JRule :=
  { head := "For each Failure, if that Failure occurred right after some Violation and that Violation occurred at " ++
      "some Timestamp1 and that Failure occurred at some Timestamp2 then that Timestamp1 is before that Timestamp2.",
    out := [.var 2, .var 3, .var 0, .var 1],
    legs := [⟨"FailureOccurredRightAfterViolation", [.var 2, .var 3], false⟩,
      ⟨"ViolationOccurredAtTimestamp", [.var 3, .var 0], false⟩, ⟨"FailureOccurredAtTimestamp", [.var 2, .var 1], false⟩],
    cmps := [{ op := .ge, a := .var 0, b := .var 1 }] }

/-! The reader gives the value comparison its one test and no subset: a Timestamp the path lacks breaks nothing. -/
#guard (schemaOf vcSents).tests == [vcJ] && (schemaOf vcSents).subs.isEmpty

/-- The value comparison's sentence as the lexer gives it: "then that" one keyword, and "and" and "where" the
conjunction, as everywhere in a rule. -/
def vcToks : List Verbalization.Tok :=
  let w := Verbalization.Tok.word
  [.kw .ifSome, w "Failure", w "occurred", w "right", w "after", .kw .someKw, w "Violation", .kw .thenThat,
    w "Violation", w "occurred", w "at", .kw .someKw, w "Timestamp", .sub 1, .kw .andKw, .kw .that, w "Failure",
    w "occurred", w "at", .kw .someKw, w "Timestamp", .sub 2, .kw .andKw, .kw .that, w "Timestamp", .sub 1, w "is",
    w "before", .kw .that, w "Timestamp", .sub 2]

/-! The parser reads the sentence, over the nouns it says, as the value comparison. -/
#guard Verbalization.parse (Verbalization.vocabulary [["Failure"], ["Violation"], ["Timestamp"]]) vcToks ==
  vcSents.getLast?

/-- The join subset's split: the population each fact of q as a fact of both of the consequent's fact types, a Person
working for a Company and a Company located in a City, and the input each fact of p as a Person living in a City. -/
def jsubSplit (P : List Fact) : List Fact × List Fact :=
  ((P.filter (·.1 == "q")).flatMap fun f => [("PersonWorksForCompany", f.2), ("CompanyIsLocatedInCity", f.2)],
    (P.filter (·.1 == "p")).map fun f => ("PersonLivesInCity", f.2))

/-- The stale case's split: the closure of the population's facts of p, as create commits it, and its facts of q. -/
def staleSplit (P : List Fact) : List Fact × List Fact :=
  (closeSpec denied.rules (P.filter (·.1 == "p")), P.filter (·.1 == "q"))

/-- p's transitive closure r, irreflexive: a ring constraint over a fact type the rules derive. -/
def closureIrr : CSchema := { closure with tests := ringTests "r" .irreflexive }

/-- A chain of n edges of p. -/
def chainPop (n : Nat) : List Fact := (List.range n).map fun i => ("p", [toString i, toString (i + 1)])

/-- Two paths from a to d: a round derives r(a, d) through b and through c. -/
def diamond : List Fact := [("p", ["a", "b"]), ("p", ["a", "c"]), ("p", ["b", "d"]), ("p", ["c", "d"])]

/-- Closing cases no population of the candidates reaches: chains, closed by a rule that extends a path by one edge a
round (as many rounds as the chain has edges) and by one that joins two paths; populations where a round derives a fact
the population lacks in more than one way; and chains under a ring constraint, the closure's irreflexive one and a
transitive and an intransitive one over p. -/
def xcases : List (String × CSchema × List Fact) :=
  [("diamond", closure, diamond), ("diamond2", closure2, diamond)] ++
    [1, 2, 3, 5, 8].map (fun n => (s!"chain{n}", closure, chainPop n)) ++
    [2, 4, 8].map (fun n => (s!"chain{n}r", closure2, chainPop n)) ++
    [("cycle", closureIrr, chainPop 2 ++ [("p", ["2", "0"])]), ("chain3irr", closureIrr, chainPop 3)] ++
    [("transchain", ringed .transitive, chainPop 2),
      ("transclosed", ringed .transitive, chainPop 2 ++ [("p", ["0", "2"])]),
      ("intranschain", ringed .intransitive, chainPop 2 ++ [("p", ["0", "2"])]),
      ("intransopen", ringed .intransitive, chainPop 2)]

/-- Sums over numerals: integers, decimals, signs, a value summed once for each row that holds it, and a group of
one. -/
def acases : List (String × CSchema × List Fact) :=
  [("ints", summed 1, [("p", ["a", "1"]), ("p", ["a", "2"]), ("p", ["b", "5"])]),
    ("decs", summed 1, [("p", ["a", "1.5"]), ("p", ["a", "2.25"]), ("p", ["b", "-1"]), ("p", ["b", "0.5"])]),
    ("first", summed 0, [("p", ["a", "10"]), ("p", ["a", "-3"]), ("p", ["b", "0"])]),
    ("lines", summedLines, [("p", ["l1", "o1"]), ("p", ["l2", "o1"]), ("p", ["l3", "o2"]), ("q", ["l1", "2"]),
      ("q", ["l2", "2"]), ("q", ["l3", "7.5"])]),
    ("reach", closureCount, chainPop 3)]

/-- A lambda test that the host answers createWV over ⟨P, I⟩ as createWSpec says. -/
def emitCreateW (name : String) (S : CSchema) (P I : List Fact) : String :=
  s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {createWLambda S}, " ++
    s!"K({(Obj.q [popObj P, popObj I]).lambda})), K({(createWSpec S P I).lambda}))));"

/-- A lambda test that the host answers createLV over the facts of P of the fact types readsF names and I as
createLGSpec says. -/
def emitCreateL (name : String) (S : CSchema) (P I : List Fact) : String :=
  let P' := restrict (rdU S (I.map (·.1))) P
  s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {createLVLambda S}, " ++
    s!"K({(Obj.q [popObj P', popObj I]).lambda})), K({(createLGSpec S P' I).lambda}))));"

/-- A lambda test that the host answers createDV over the facts of P closed under the rules, of the fact types readsF
names, and I as createNSpec says. -/
def emitCreateD (name : String) (S : CSchema) (P I : List Fact) : String :=
  let P' := restrict (rdU S (I.map (·.1))) (stratSpec S.rules P)
  s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {createDVLambda S}, " ++
    s!"K({(Obj.q [popObj P', popObj I]).lambda})), K({(createNSpec S P' I).lambda}))));"

/-- A lambda test that the host answers readsF over I as rdU says. -/
def emitReads (name : String) (S : CSchema) (I : List Fact) : String :=
  s!"DEF(\"{name}\",\n    S(A(\"COMP\"), A(\"eq\"), S(A(\"CONS\"), S(A(\"COMP\"), {readsLambda S}, " ++
    s!"K({(popObj I).lambda})), K({(atoms (rdU S (I.map (·.1)))).lambda}))));"

/-- Whether a relation satisfies a uniqueness constraint: its keys number as many as its facts, without repeats. -/
def ucHolds (ks : List Nat) (R : List (List String)) : Bool := (ddS ((ddS R).map (key ks))).length == (ddS R).length

/-- A population of p and q past keyedMin facts each, so a join's legs look their facts up by key (JoinForm.byKeyF):
a chain of p from 0 to n, each value's fact of p with b, a loop of p at each fifth value, and q the chain reversed. -/
def keyedPop (n : Nat) : List Fact :=
  (List.range n).flatMap (fun i => [("p", [toString i, toString (i + 1)]), ("p", [toString i, "b"]),
    ("q", [toString (i + 1), toString i])]) ++
  ((List.range n).filter (· % 5 == 0)).map fun i => ("p", [toString i, toString i])

/-- The keyed cases' populations: past keyedMin facts of each fact type, and past twice as many. -/
def keyedPops : List (List Fact) := [keyedPop (JoinForm.keyedMin + 4), keyedPop (2 * JoinForm.keyedMin + 3)]

def kinds : List (String × (List Fact → Option (Form × Obj))) := [
  ("uc0", fun P => some (compileUC "p" [0], popObj P)),
  ("uc01", fun P => some (compileUC "q" [0, 1], popObj P)),
  ("ucv0", fun P => some (compileUCv "p" [0], popObj P)),
  ("ucv01", fun P => some (compileUCv "q" [0, 1], popObj P)),
  ("ucr0", fun P => some (compileUCr [0], relObj (ofType P "p"))),
  ("ucr01", fun P => some (compileUCr [0, 1], relObj (ofType P "q"))),
  ("incnew", fun P => let R := ofType P "p"; if ucHolds [0] R then some (incUC [0], incObj [0] ["b", "b"] R) else none),
  ("incold", fun P => match ofType P "p" with
    | x :: R => if ucHolds [0] (x :: R) then some (incUC [0], incObj [0] x (x :: R)) else none
    | [] => none),
  ("mc", fun P => some (compileMC [("p", 0), ("q", 1)] "q" 0, popObj P)),
  ("join", fun P => some (JoinForm.compileJR (Join.chainJ "p" "q" "r"), popObj P)),
  ("joinneg", fun P => some (JoinForm.compileJR joinNeg, popObj P)),
  ("joinval", fun P => some (JoinForm.compileJR joinVal, popObj P)),
  ("joincmp", fun P => some (JoinForm.compileJR joinCmp, popObj P)),
  ("create", fun P => some (createF schema 2, .q [popObj (P.filter (·.1 == "p")), popObj (P.filter (·.1 == "q"))])),
  ("warn", fun P => some (warnF deontic, popObj P))]

/-- The ring cases: the tests of each kind a join tests over p, the input each fact of q as a fact of p. -/
def ringKinds : List (String × CSchema × (List Fact → List Fact × List Fact)) :=
  ([("irreflexive", .irreflexive), ("asymmetric", .asymmetric), ("symmetric", .symmetric),
    ("intransitive", .intransitive), ("transitive", .transitive), ("reflexive", .reflexive)] :
      List (String × Verbalization.Ring)).map fun (nm, rk) =>
      (s!"ring{nm}", ringed rk, fun P => (P.filter (·.1 == "p"), (P.filter (·.1 == "q")).map fun f => ("p", f.2)))

/-- The choice cases: the tests of each kind over u and w, the input each fact of q as a unary fact (unaryOf). -/
def choiceKinds : List (String × CSchema × (List Fact → List Fact × List Fact)) :=
  ([("excl", .atMostOne), ("incl", .atLeastOne), ("xor", .exactlyOne)] : List (String × Verbalization.Holds)).map
    fun (nm, h) => (s!"choice{nm}", choiced h, fun P => (P.filter (·.1 == "p"), (P.filter (·.1 == "q")).map unaryOf))

/-- The closing cases: a schema and the population and input a population is split into. -/
def wkinds : List (String × CSchema × (List Fact → List Fact × List Fact)) := [
  ("createw", schema, fun P => (P.filter (·.1 == "p"), P.filter (·.1 == "q"))),
  ("closew", closure, fun P => (P.filter (·.1 == "q"), P.filter (·.1 == "p"))),
  ("createv", valued, fun P => (P.filter (·.1 == "q"), (P.filter (·.1 == "p")).map fun f => ("v", [f.2.getD 1 ""]))),
  ("createxuc", xuced, fun P => (P.filter (·.1 == "p"), P.filter (·.1 == "q"))),
  ("disj", disjed, fun P => (P.filter (·.1 == "p"), (P.filter (·.1 == "q")).map disjOf)),
  ("mand3", manded, fun P => (P.filter (·.1 == "p"), (P.filter (·.1 == "q")).map mandOf)),
  ("createstale", denied, staleSplit),
  ("createstrat", stratified, fun P => (P.filter (·.1 == "p"), P.filter (·.1 == "q"))),
  ("aggcount", counted, fun P => (P.filter (·.1 == "p"), P.filter (·.1 == "q"))),
  ("aggclose", closureCount, fun P => (P.filter (·.1 == "q"), P.filter (·.1 == "p"))),
  ("narrow", schemaOf narrowSents, narrowSplit),
  ("jsub", schemaOf (jsubSents false), jsubSplit),
  ("jeq", schemaOf (jsubSents true), jsubSplit)] ++ ringKinds ++ choiceKinds

def render : IO Unit := do
  let path ← IO.getEnv "AREST_CORE_TESTS"
  let some path := path | throw (IO.userError "AREST_CORE_TESTS names no file")
  let pops := subsets cands
  for P in pops do
    if !((evF (warnF deontic) (popObj P)).map (Obj.beq · (warnSpec deontic P)) == some true) then
      throw (IO.userError s!"core_warn: evF answers other than warnSpec over {P}")
  let stale := pops.filter fun P =>
    let (Pp, I) := staleSplit P
    let C := closeSpec denied.rules (entered denied.rules (Pp ++ I))
    (closeSpec denied.rules (Pp ++ I)).any fun f => !C.contains f
  if stale.isEmpty then throw (IO.userError "core_createstale: no population holds a derived fact the input falsifies")
  if stratB stratified.rules != true || (strata stratified.rules).length != 2 then
    throw (IO.userError "core_createstrat: the schema's rules are not two strata")
  -- the populations where closing every rule at once keeps a fact of r the strata closed in order do not
  let strat := pops.filter fun P =>
    let E := entered stratified.rules P
    (closeSpec stratified.rules E).any fun f => !(stratSpec stratified.rules E).contains f
  if strat.isEmpty then
    throw (IO.userError "core_createstrat: no population tells the strata closed in order from one closing")
  for (kind, S, split) in wkinds do
    for P in pops do
      let (Pp, I) := split P
      if answersSpec S (entered S.lv (Pp ++ I)) != true then
        throw (IO.userError s!"core_{kind}: an aggregate's fold answers no text over {P}")
  for (nm, S, I) in acases do
    if answersSpec S (entered S.lv I) != true then
      throw (IO.userError s!"core_aggsum_{nm}: an aggregate's fold answers no text")
  if stratB counted.lv != true || (strataA counted).length != 2 then
    throw (IO.userError "core_aggcount: the count and the rule that denies it are not two strata")
  -- the populations where a rule reads the count, and where a rule's denial of it holds a fact back
  let aggd := pops.filter fun P =>
    let C := modelSpec counted (entered counted.lv P)
    (C.any (·.1 == "d")) && (ofType C "e").length < (ofType C "p").length
  if aggd.isEmpty then
    throw (IO.userError "core_aggcount: no population where a rule reads the count and a denial of it holds")
  let mut out := "DOC(\"Generated by tools/lean-host/LambdaHost/Core/EmitTests.lean: each case holds the host " ++
    "to what the core's evF answers for a compiled form over one population, or for a comparison over one " ++
    "pair of values, and each closing case (core_createw, core_closew, core_createv, core_createxuc, core_disj, " ++
    "core_mand3, core_narrow, core_jsub, core_jeq, core_createstale, core_createstrat, core_aggcount, " ++
    "core_aggclose, " ++
    "core_ring*, core_choice*, core_closex, core_aggsum) to " ++
    "createWSpec, each local case (core_local*) to createLGSpec, each judged case (core_judged*) to createNSpec " ++
    "and each core_reads case to rdU.\");\n"
  let mut kindTests : List String := []
  let mut total := 0
  for (kind, mk) in kinds do
    let mut names : List String := []
    let mut i := 0
    for P in pops do
      match mk P with
      | some (f, x) =>
        let name := s!"test:core_{kind}_{i}"
        match emitTest name f x with
        | some t => out := out ++ t ++ "\n"; names := names ++ [name]; total := total + 1
        | none => pure ()
      | none => pure ()
      i := i + 1
    let all := s!"test:core_{kind}"
    let body := names.foldr (fun n acc => s!"S(A(\"CONS\"), A(\"{n}\"), {acc})") "K(PHI())"
    -- fp:and_all over the list of verdicts: the cases chained as a sequence
    let seqBody := "S(A(\"CONS\"), " ++ ", ".intercalate (names.map fun n => s!"A(\"{n}\")") ++ ")"
    let _ := body
    out := out ++ s!"DEF(\"{all}\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), {seqBody}));\n"
    kindTests := kindTests ++ [all]
  let mut knames : List String := []
  for (nm, f) in [("join", JoinForm.compileJR (Join.chainJ "p" "q" "r")), ("joinneg", JoinForm.compileJR joinNeg),
      ("joinval", JoinForm.compileJR joinVal)] do
    let mut j := 0
    for P in keyedPops do
      let name := s!"test:core_keyed_{nm}_{j}"
      match emitTest name f (popObj P) with
      | some t => out := out ++ t ++ "\n"; knames := knames ++ [name]; total := total + 1
      | none => throw (IO.userError s!"{name}: evF answers nothing")
      j := j + 1
  out := out ++ "DEF(\"test:core_keyed\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), S(A(\"CONS\"), " ++
    ", ".intercalate (knames.map fun n => s!"A(\"{n}\")") ++ ")));\n"
  kindTests := kindTests ++ ["test:core_keyed"]
  let cmpCases : List (String × Form) := ("test:core_cmp_ord", .alpha Compare.ordF) ::
    [Join.Op.lt, .le, .gt, .ge, .eq, .ne, .same, .other, .typed, .untyped].zipIdx.map fun (op, i) => (s!"test:core_cmp_{i}", .alpha (Compare.holdsF op))
  let mut cmpNames : List String := []
  for (name, f) in cmpCases do
    match emitTest name f cmpPairs with
    | some t => out := out ++ t ++ "\n"; cmpNames := cmpNames ++ [name]; total := total + 1
    | none => throw (IO.userError s!"{name}: evF answers nothing")
  out := out ++ "DEF(\"test:core_cmp\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), S(A(\"CONS\"), " ++
    ", ".intercalate (cmpNames.map fun n => s!"A(\"{n}\")") ++ ")));\n"
  kindTests := kindTests ++ ["test:core_cmp"]
  for (kind, S, split) in wkinds do
    let mut names : List String := []
    let mut i := 0
    for P in pops do
      let (Pp, I) := split P
      let name := s!"test:core_{kind}_{i}"
      out := out ++ emitCreateW name S Pp I ++ "\n"; names := names ++ [name]; total := total + 1
      i := i + 1
    let all := s!"test:core_{kind}"
    let seqBody := "S(A(\"CONS\"), " ++ ", ".intercalate (names.map fun n => s!"A(\"{n}\")") ++ ")"
    out := out ++ s!"DEF(\"{all}\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), {seqBody}));\n"
    kindTests := kindTests ++ [all]
  let mut xnames : List String := []
  for (nm, S, I) in xcases do
    let name := s!"test:core_closex_{nm}"
    out := out ++ emitCreateW name S [] I ++ "\n"; xnames := xnames ++ [name]; total := total + 1
  out := out ++ "DEF(\"test:core_closex\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), S(A(\"CONS\"), " ++
    ", ".intercalate (xnames.map fun n => s!"A(\"{n}\")") ++ ")));\n"
  kindTests := kindTests ++ ["test:core_closex"]
  let mut anames : List String := []
  for (nm, S, I) in acases do
    let name := s!"test:core_aggsum_{nm}"
    out := out ++ emitCreateW name S [] I ++ "\n"; anames := anames ++ [name]; total := total + 1
  out := out ++ "DEF(\"test:core_aggsum\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), S(A(\"CONS\"), " ++
    ", ".intercalate (anames.map fun n => s!"A(\"{n}\")") ++ ")));\n"
  kindTests := kindTests ++ ["test:core_aggsum"]
  let lkinds := [("localw", schema, fun P : List Fact => (P.filter (·.1 == "p"), P.filter (·.1 == "q"))),
    ("localclose", closure, fun P : List Fact => (P.filter (·.1 == "q"), P.filter (·.1 == "p"))),
    ("localxuc", xuced, fun P : List Fact => (P.filter (·.1 == "p"), P.filter (·.1 == "q")))]
  for (kind, S, split) in lkinds do
    let mut names : List String := []
    let mut i := 0
    for P in pops do
      let (Pp, I) := split P
      let name := s!"test:core_{kind}_{i}"
      out := out ++ emitCreateL name S Pp I ++ "\n"; names := names ++ [name]; total := total + 1
      i := i + 1
    let all := s!"test:core_{kind}"
    let seqBody := "S(A(\"CONS\"), " ++ ", ".intercalate (names.map fun n => s!"A(\"{n}\")") ++ ")"
    out := out ++ s!"DEF(\"{all}\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), {seqBody}));\n"
    kindTests := kindTests ++ [all]
  let jkinds := lkinds.map fun (kind, S, split) => (kind.replace "local" "judged", S, split)
  for (kind, S, split) in jkinds do
    let mut names : List String := []
    let mut i := 0
    for P in pops do
      let (Pp, I) := split P
      let name := s!"test:core_{kind}_{i}"
      out := out ++ emitCreateD name S Pp I ++ "\n"; names := names ++ [name]; total := total + 1
      i := i + 1
    let all := s!"test:core_{kind}"
    let seqBody := "S(A(\"CONS\"), " ++ ", ".intercalate (names.map fun n => s!"A(\"{n}\")") ++ ")"
    out := out ++ s!"DEF(\"{all}\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), {seqBody}));\n"
    kindTests := kindTests ++ [all]
  let mut rnames : List String := []
  let mut ri := 0
  for P in pops do
    let name := s!"test:core_reads_{ri}"
    out := out ++ emitReads name closure (P.filter (·.1 == "p")) ++ "\n"; rnames := rnames ++ [name]
    total := total + 1
    ri := ri + 1
  out := out ++ "DEF(\"test:core_reads\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), S(A(\"CONS\"), " ++
    ", ".intercalate (rnames.map fun n => s!"A(\"{n}\")") ++ ")));\n"
  kindTests := kindTests ++ ["test:core_reads"]
  out := out ++ "DEF(\"test:core_all\",\n    S(A(\"COMP\"), A(\"fp:and_all\"), S(A(\"CONS\"), " ++
    ", ".intercalate (kindTests.map fun n => s!"A(\"{n}\")") ++ ")));\n"
  for k in kindTests ++ ["test:core_all"] do
    out := out ++ s!"DEF(\"{k.replace "test:" "verb:"}\",\n    S(A(\"COMP\"), A(\"{k}\"), A(\"id\")));\n"
  out := out ++ "DEF(\"verb:core_kinds\",\n    S(A(\"CONST\"), S(" ++
    ", ".intercalate (kindTests.map fun n => s!"A(\"{n.replace "test:" ""}\")") ++ ")));\n"
  IO.FS.writeFile path out
  let nk := kinds.length + wkinds.length + 4 + 2 * lkinds.length + 1
  IO.println (s!"{total} cases over {pops.length} populations, {nk} kinds, written to {path}; " ++
    s!"{stale.length} stale cases hold a derived fact the input falsifies; in {strat.length} cases one closing " ++
    s!"keeps a fact the strata closed in order do not; in {aggd.length} a rule reads the count and a denial of " ++
    "it holds")

#eval render
