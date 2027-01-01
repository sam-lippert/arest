import LambdaHost.Core.Root
import LambdaHost.Core.Join
import LambdaHost.Core.Families
import LambdaHost.Core.Comparison
import LambdaHost.Core.Nested
import LambdaHost.Core.Indexed
import Std.Data.HashMap
import Std.Data.HashSet
/-
AN APP IS DERIVED FROM READINGS. The results the central theorem gathers (Core.app_from_facts) are stated of the schema
an accepted schema population reads; this module is the step before, from sentences. A sentence is parsed by Proposition
1's parser (Verbalization.parse, over any segmentation that splits a well-formed reading back into it, a noun followed
by text back into the two, and text, if any, followed by words that open with a noun back into that text and those
words), the objects parsed are written as the metaschema's facts (describeC of schemaOf), and that population is
accepted as their schema, so the central theorem's results hold of the app it compiles to (Core.ReadingsCanonical states
this). The app depends on the objects parsed only, and each is what its own primary reading parses to (Proposition 1's
round trip), so a sentence and its primary reading give one app.

What a sentence contributes. A fact type is a declared reading (a fact-type sentence), named by where it is first
declared, so two declared readings never share a name and a reading has a name only where a sentence declares it
(ftKey_some); a reading a sentence declares names its fact type (resolve_declared), and a reading names a fact type only
as one a sentence declares or as an alternate a sentence lists that no sentence declares, placed from the reading listed
with it, so a reading neither declared nor listed names none (resolve_some). A fact type declared with alternate
readings (`A R B / B S A`) says its roles in each reading, each reading in its own order: a sentence said in an
alternate speaks of the fact type the alternate is declared with, each of its roles the declared reading's role of the
same noun (Join.resolve), so a role is one role whichever reading says it. An alternate whose nouns are the declared
reading's in some order has its roles placed in a fact type of at most two roles or of distinct nouns (permOf_complete):
by noun where the nouns are distinct, and in a ring, a binary fact type of one noun, as the inverse reading
(permOf_ring), so a ring's alternate is to be said as its inverse (`Person likes Person / Person is liked by Person`),
one said in the same order being read as the inverse too; where a noun repeats in a fact type of more roles, its nouns
do not say which of that noun's roles each of the alternate's is, and no placement is made (permOf_unsettled). A reading
that is two fact types', as no well-formed schema's is, speaks of the one it declares, or else of the first it is an
alternate of in which its roles are placed. Of the families Proposition 1 admits, the core compiles the alethic
sentences of six, each only where the readings it names are declared, as the reading a fact type is declared in or as an
alternate whose roles are placed, and the fact type a mandatory or a ring constraint constrains or a rule derives is
binary, while a uniqueness constrains one of any arity, or binary ones joined (an external uniqueness), and the rest
contribute nothing to the app here:
  - uniqueness: `Each A pred at most one B` and `Each A pred exactly one B`, B said after the adjective its role binds
    where the reading binds one, bare (`Each Value Range has at most one lower Bound` of
    `Value Range has lower- Bound`), and a frequency whose most is one (`at least 0 and at most 1`,
    `at least 1 and at most 1`), span the reading's first role: the fact type's first where the sentence is said in the
    reading the fact type is declared in, and where it is said in an alternate, the role the alternate places its first
    at (firstRole), whose noun is A (firstRole_nouns); `For each B, at most one A pred that B`, Halpin and Curland's
    wording for a role other than the reading's first, with any of those quantifiers, spans the role whose noun it says
    after "that": the fact type's role that role is (roleAt), whose noun is B (roleAt_nouns);
    `Each A, B combination occurs at most once in the population of` a binary reading whose nouns are A and B spans
    both, and over a reading of three roles or more spans all roles if its nouns are the reading's with multiplicity,
    otherwise all the roles of the nouns it names, each named as often as the reading has it (combOf);
    `For each A and B, that A p that B q at most one C`, over a reading of three roles or more, spans every role but
    the one it says with the quantifier (freeOf, butOne), Halpin's n - 1 roles; and
    `For each B and C, at most one A r that B and s that C`, Halpin and Curland's wording for an external uniqueness
    (`For each Domain and Local Name, at most one Function belongs to that Domain and has that Local Name`), with any of
    those quantifiers, where its reading names no fact type and each predicate after the first opens with "and", is
    split there into a binary reading of A for each predicate, or of C for a clause `and that C s that A` (`For each
    Status and Predicate, at most one Transition is from that Status and that Predicate is performed during that
    Transition`) (splitAnd), each naming a fact type, in the reading it is declared in or an alternate whose roles are
    placed (xucLegs); it joins those fact types on A's role, each row A's object and the value it holds through each
    (xucJoin), and holds exactly where no two rows that agree on every value differ in their object (xuc_holds);
  - mandatory: `Each A pred exactly one B`, `… at least one B`, `… some B`, B said as in a uniqueness, and a frequency
    whose least is one or more (`at least n` with n at least two, `at least n and at most m` with n at least one),
    oblige every A, an object that plays a role an asserted binary fact type gives A, declared in one reading or with
    alternates, to play the reading's first role, placed as a uniqueness's is, and
    `For each B, exactly one A pred that B`, `… at least one A …`, `… some A …` oblige every B, so placed, to play
    the role whose noun follows "that"; where the noun obliged, A or B, plays no such role the sentence adds nothing;
  - value: `The possible values of A are 'v1', 'v2'`, where it lists a value and every value sentence on A lists the
    same values (agreed_iff), as a value type has one value constraint, states a literal relation named by A (valKey),
    one fact of it for each value, and tests each role an asserted fact type gives A or a subtype of A, declared in one
    reading or with alternates, once each, for facts whose value at that role is no fact of the relation, each
    answered as itself (valTest, mem_valTest); the relation is the schema's, a population's facts of its fact type not
    read (withLits); where A plays no such role the sentence states the relation alone;
  - ring: `A R A is irreflexive`, `… is asymmetric`, `… is symmetric`, `… is intransitive`, `… is transitive` and `… is
    reflexive`, said in a binary reading whose two nouns are one noun and that names a fact type, asserted or derived,
    as a ring constraint may constrain either (Halpin), tests that fact type, each test a join over it answering the
    fact of it at issue (ringTests, mem_ringTests): a fact the constraint forbids, which holds (of irreflexive, one of a
    value with itself; of asymmetric, one whose inverse holds; of intransitive, x R z where x R y and y R z hold), or
    one it requires, which does not hold (of symmetric, the inverse of a fact; of transitive, x R z where x R y and y R
    z hold; of reflexive, x R x for each value x that plays either role, where x R x does not hold, reflexive read over
    the population as Halpin reads it); no fact is at issue exactly where the constraint holds as Halpin states it
    (ringHolds, ringHolds_iff); said in the inverse reading, whose placement reads a fact's two values swapped
    (inverseOf_alt), a ring constraint compiles to the same tests: each kind holds of a population exactly where it
    holds of the population read in the inverse order (ringViol_inverse);
  - an alethic rule whose consequent is a fact type declared derived, in full or in part (semiderived: declared asserted
    too, its facts those asserted and those its rules derive), compiled to a join (Join.jruleOf): each antecedent a leg,
    said or denied, its role terms the join's variables and its quoted values selections, or a comparison of two values
    (`Timestamp1 < Timestamp2`, `is at most`); a rule over bare nouns whose two said antecedents chain the consequent's
    nouns in either order (`A q C if A p B and B r C`, or `A q C if B r C and A p B`); and any other rule over bare
    nouns as the rule bound to its variables it says, each noun one variable (`A q B if A p B`). A reading of a rule
    said in an alternate has its terms placed in the declared reading's order. A variable of a bound rule's consequent
    or comparisons that no said antecedent binds is read from its noun's population, the objects that play a role its
    noun or one of its subtypes plays in a fact type declared asserted: a said leg over instance-of at that noun binds
    it where the readings declare instance-of, which holds those objects under the noun, and elsewhere, or for a value
    type, the rule compiles to a join for each such role, a said leg over it binding the variable (popOf, bindPop). The
    joins derive together what the rule says with each such variable ranging over that population (mem_bindPop_derive,
    popOf_roles). Of those rules, the
    ones kept are those with no leg over an object type's population and whose denied antecedents each read a fact type
    no sentence declares derived, one declared semi-derived that no sentence says a rule for, which holds what was
    entered, one some Function yields, which holds what its answers gave (unfixedIn, yieldedOf), or one the kept rules and aggregates derive in full: one with no rule sentence that is left
    out, whose every rule and aggregate reads only such fact types (shortOf, Short), where what is kept is stratified
    (keptOf); where it is not, those kept with each aggregate's fact type counted short (rulesOf). So what a rule
    denies is complete when its stratum runs (schemaOf_denied, mem_shortHeads), and the rules' stratified model is
    theirs. `if` and `if and only if` derive alike;
  - membership: an alethic rule bound to its variables whose consequent's fact type is declared asserted only, compiled
    to a join as a derived one's is, is a subset (`if`) or an equality (`if and only if`) constraint, which rejects
    rather than fills; a rule over bare nouns is read as the bound rule it says, each noun one variable (boundOf).
    Where neither its consequent nor any leg reads an object type's population (factLegs), its test
    is the join with its consequent denied, answering each binding of its said antecedents' variables under which its
    said antecedents hold, no denied one does and its consequent does not, a variable no said antecedent binds read
    inside the one denial that reads it (testOfJ, mem_testOfJ), kept where every variable of its comparisons occurs in a
    said antecedent and no two of the legs it denies, its consequent among them, share a variable no said antecedent
    binds (testable). An equality's converse is a test for each antecedent, the consequent said with that antecedent in
    the opposite polarity, and one for each comparison, the consequent said with its complement, where no two
    antecedents share a variable the consequent does not hold and every variable of its comparisons is the consequent's
    (converseTests);
  - an aggregate: an alethic rule whose consequent's fact type is declared derived only and whose first antecedent says
    its value V is the count, the sum, the max or the min of a noun X, as in this one:
    `* Team has Player Count iff Player Count is the count of Player where that Team fields that Player`
    Its other antecedents compile to a join as a bound rule's do, with V's role given a subscript of its own (foldAtom),
    so V names no variable they read whatever noun it shares with X; a row of the join is the consequent's other roles,
    its group's key, in the order the fact type is declared in, and X's value, and for a sum every other variable the
    said antecedents bind, so a value is summed once for each row that holds it (aggOfJ). V's value is the fold of each
    group's rows, kept where the key and X are bound by said antecedents, no antecedent reads V, the join reads no
    object type's population, the consequent has a value at each position a mandatory constraint reads of its fact
    type (aggKeep), it denies none that is derived short, and the rules and the aggregates are stratified as the
    levels see them (keptOf).
The schema holds the constraints, rules, aggregates, tests and literal facts these give and no others (mem_ucs,
mem_xucs, mem_mcs, mem_ruleOf, mem_rules, mem_aggs, mem_tests, mem_lits): the quantifiers that say a uniqueness and a
mandatory are those above (uniqQ_iff, mandQ_iff); a uniqueness or mandatory said in the reading a fact type is declared
in constrains its first role (resolve_declared); the roles a mandatory's noun plays are those of any arity the fact
types declared asserted give it or one of its subtypes (mem_playedAll), including the role an instance plays in
instance-of; a rule over bare nouns compiles to the chained rule where its readings name fact types, its consequent's
declared derived, and its nouns chain (chainRule_of, chain_iff), and else as the bound rule it says, each noun one
variable (mem_ruleOf); a bound rule compiles to the join its atoms say (Join.jruleOf_spec, Join.atomLeg_spec, Join.argsOf_var), kept where its consequent's fact type is
declared derived, in full or in part (derived_iff), and the join has no leg over an object type's population
(roundJoin_iff), each variable of its consequent and its comparisons that no said leg binds read by a said leg over its
noun's population (bindPop, popOf), so that its said legs bind every variable its consequent and its comparisons read
(bindPop_bound, popOf_binds), and the joins derive together its consequent under each assignment that makes its said
legs facts, puts each such variable in its noun's population, some fact matching such a leg with it there, passes its
comparisons and makes no denied leg a fact (mem_bindPop_derive, mem_freeVars), and, a rule over bare nouns read as the
bound rule it says (boundOf), to its test where its consequent's fact type is declared asserted only (assertedOnly_iff,
assertedOnlyIn_iff), neither its consequent nor any leg reads an object type's population (factLegs_iff) and the test is
one the core checks (testable_iff, mem_testOfJ), and an equality to its converse's tests where they are tests
(mem_converseTests); a ring sentence of a kind a join tests compiles to the kind's tests where its reading is binary,
has one noun at both roles, and names a fact type (mem_ringOf); a choice compiles to its tests where each clause, said
after its noun, is a unary reading of the noun naming a fact type, or names a subtype of the noun (clauseIn_some,
mem_choiceOf): an exclusion's test of each two of those clauses and an inclusive-or's test of each role an asserted
binary fact type gives the noun, an inclusive-or over a fact type the rules derive short testing no role (orRoles); a disjunctive mandatory, a simple
mandatory on a role of a reading of any arity being one of one clause, compiles to a test of each such role where each
clause names a role of its noun in a fact type, said once, before its first clause, or with "that" in each (disjRoles,
mem_choiceOf), which answers the objects playing the role and none of the clauses' roles (mem_disjTest), one over a fact
type the rules derive short testing no role (orRoles); a choice over the roles one noun plays, each clause a fact
said in its own reading with the noun said "that" and each other role "some", compiles, where each clause names a role
of its noun (disjRoles), to an exclusion's test of each two of those roles, which answers the objects that play both
(mem_roleExclTest), and an inclusive-or's test of each role the disjunctive mandatory of its clauses tests
(roleChoiceTests); a sentence of the rule's family whose consequent compares two values by an operator is a value
comparison constraint and no rule: each such comparison compiles to its test, the join of the path the sentence says
with the comparison denied, where both its nouns are value types and the path binds what it reads (comparisonsIn,
mem_comparisonsOf), which answers each row of the path whose two values do not compare (comparisonsOf_test), and a
sentence one of whose comparisons gives no test, and one that compares and gives no rule either, is named with the
reason (comparisonFaults), as is a comparison of two data types of different groups (mixedComparisons); facts said
together under "It is impossible that", each role said bare, "some" or "that", compile to the test of their join, read
as a bound rule's with the first fact its consequent (conjRule, mem_conjTestsOf), which answers each binding under which
the facts all hold, as the first fact (mem_conjTest), where the join reads no object type's population and a fact binds
each value a comparison reads; a fact type is declared derived where a sentence declaring it declares it derived
(derivedIn_iff), and derived only where, too, none declares it asserted (derivedOnlyIn_iff); a compiled rule whose
denied legs read no fact type a sentence declares derived, save semi-derived ones no sentence says a rule for
(mem_unfixed), is kept, the kept rules are stratified (schemaOf_strat) and so are they and the kept aggregates
(schemaOf_lv_strat), a kept rule derives a value at each position a mandatory constraint reads of its consequent's fact
type (posRules, mem_rules), and a rule over a consequent declared asserted only adds no fact.
A sentence under the obligatory modality gives the
schema nothing: its constraint is compiled as the sentence said alone is, over the same declarations, an obliged rule as
its test whatever its consequent's declaration (obligedTestsOf), into the deontic schema, as is a prohibition, facts
said together under "It is forbidden that", to the test the same facts compile to under "It is impossible that"
(conjTestsOf); the deontic schema holds what those sentences give and no others (deonticOf, mem_deonticUcs,
mem_deonticMcs, mem_deonticTests, mem_deonticXucs), no rule and no literal fact (deonticOf_rules_lits), and is well
formed as the schema is (deonticOf_WF, deonticOf_joins). Of a frequency only the uniqueness or mandatory it implies is
compiled (uniqQ_iff, mandQ_iff), not its counts, and one of at most zero, or whose least exceeds its most, implies no
uniqueness. A sentence in a reading no fact-type sentence declares, other than a bound rule's antecedent comparing two
values, as the reading a fact type is declared in or as an alternate whose roles are placed (a quantifier leaving out
the adjective a declared reading binds, or binding words it holds as text, among them), a constraint under the forbidden
modality, facts said together one of whose roles is said "more than one" or "the same", Halpin and Curland's negative
verbalization of a uniqueness, a statement that it is possible that a role is played more than once, which says no
constraint, a data type sentence, an obliged value sentence, an acyclic ring constraint, which no join
tests (ringTested, ringTests_untested), a ring constraint in a reading that is not binary or whose two nouns differ, a
subtype constraint, a choice one of whose clauses is no unary reading of its noun naming a fact type (a subtype's, a
role's said with "some", or that of a choice over two nouns), a choice over the roles two nouns play, the inclusive-or
of a choice over a fact type the rules derive short (shortHeads), a disjunctive mandatory one of whose clauses names no
role of its noun, says a value or says another role other than with "some", value sentences on one noun listing
different values, a value sentence listing no value, a value constraint's test of a role of a fact type that no sentence
declares asserted, a rule over bare nouns whose consequent is declared derived and whose nouns do not chain, a rule
whose consequent's fact type is declared both asserted and derived, as a semi-derived one is, the converse of an
equality two of whose antecedents share a variable its consequent does not hold or one of whose comparisons reads one, a
rule or test with a leg over an object type's population, a test comparing a variable no said antecedent binds or two of
whose denied legs, its consequent among them, share one, a rule denying a fact type the rules derive short, and a rule
or aggregate that derives no value at a position a mandatory constraint reads of the fact type it derives are not
compiled by the core: they give the schema nothing, so no result the central theorem gathers speaks of them. -/
namespace Core
open Mu Algebra
open Verbalization (BReading Words Quant Segmenter)

/-- The binary reading a quantified sentence quantifies: a pred b tail, b's role binding the adjective adj. -/
def qReading (a p adj b t : Words) : BReading := ⟨a, [(p, adj, b)], t⟩

/-- The quantifiers that are a uniqueness over the reading's first role, and those that are a mandatory one. -/
def uniqQ : Quant → Bool
  | .atMostOne | .exactlyOne | .atMost 1 | .between 0 1 | .between 1 1 => true
  | _ => false

def mandQ : Quant → Bool
  | .exactlyOne | .atLeastOne | .some => true
  | .atLeast n | .between n _ => decide (1 ≤ n)
  | _ => false

/-- The quantifiers that say a uniqueness: at most one, exactly one, and a frequency whose most is one (at most 1, at
least 0 and at most 1, at least 1 and at most 1). -/
theorem uniqQ_iff {q : Quant} :
    uniqQ q = true ↔ q = .atMostOne ∨ q = .exactlyOne ∨ q = .atMost 1 ∨ q = .between 0 1 ∨ q = .between 1 1 := by
  cases q with
  | atMost n => rcases n with _ | _ | n <;> simp [uniqQ]
  | between n m => rcases n with _ | _ | n <;> rcases m with _ | _ | m <;> simp [uniqQ]
  | _ => simp [uniqQ]

/-- The quantifiers that say a mandatory: exactly one, at least one, some, and a frequency whose least is one or more.
-/
theorem mandQ_iff {q : Quant} :
    mandQ q = true ↔ q = .exactlyOne ∨ q = .atLeastOne ∨ q = .some ∨ (∃ n, q = .atLeast n ∧ 1 ≤ n) ∨
      ∃ n m, q = .between n m ∧ 1 ≤ n := by
  cases q <;> simp [mandQ]

/-! ### A sentence said in an alternate reading

A fact type declared with alternate readings (`A R B / B S A`) says its roles in each reading, each reading in its own
order. Join.resolve names the fact type a reading says, the reading it is declared in or an alternate, with the
placement of an alternate's roles at the declared reading's roles of the same nouns (Join.permOf). An alternate whose
nouns are the declared reading's, in the same order or another, has its roles placed in a fact type of at most two roles
or of distinct nouns (permOf_complete): by noun where the nouns are distinct, and in a ring, a binary fact type of one
noun (`Person likes Person / Person is liked by Person`), whose nouns do not say which role is which, as the inverse
reading: each of the alternate's roles takes the declared reading's last untaken role of its noun (Join.assign), so that
the alternate places its first role at the declared reading's second (permOf_ring, firstRole_ring), and a ring's
alternate is to be said as its inverse, one said in the same order being read as the inverse too. Where a noun repeats
in a fact type of more roles, its nouns do not say which of that noun's roles each of the alternate's is, and no
placement is made (permOf_unsettled). An alternate declared in no sentence of its own, and an alternate of one declared
reading only, names that reading's fact type wherever its roles are placed (resolve_of_alt); a reading that is two fact
types' (a well-formed schema, Verbalization.wfSchema, has none) names the one it declares, or else the first it is an
alternate of in which its roles are placed. A uniqueness or mandatory said in a reading constrains the role of the fact
type the reading's first role is (firstRole), and a rule's reading places its terms in the declared reading's order
(Join.placed). An alternate says as many roles as the reading it is an alternate of (permOf_length), each with the noun
of the declared reading's role it is placed at (permOf_nouns): the role a binary reading's first role is lies among the
reading's roles (firstRole_lt), as many as the fact type's, and has the reading's first noun, the fact type's other role
its second (firstRole_nouns); the term a rule's reading places at each role is the one it says with that role's noun
(placed_nouns), and a placed reading keeps its arity (placed_length). A rule over bare nouns derives the join of the two
fact types it chains, each fact said in its reading's order and placed in its fact type's (chainRule_derive). -/

/-- The fact type a resolved reading names, with the role of it the reading's first role is: the first, where the
reading is the one the fact type is declared in, and where it is an alternate, the role the alternate places its first
at. -/
def firstRole : Option (String × Option (List Nat × List Nat)) → Option (String × Nat)
  | some (k, none) => some (k, 0)
  | some (k, some (p, _)) => p.head?.map fun j => (k, j)
  | none => none

/-- The fact type a resolved reading names, with the role of it the reading's i-th role is: the i-th, where the reading
is the one the fact type is declared in, and where it is an alternate, the role the alternate places its i-th at. -/
def roleAt (o : Option (String × Option (List Nat × List Nat))) (i : Nat) : Option (String × Nat) :=
  match o with
  | some (k, none) => some (k, i)
  | some (k, some (p, _)) => p[i]?.map fun j => (k, j)
  | none => none

/-- A For-each sentence over a binary reading (Verbalization.Obj.forEach): the role it spans, said "that", and the
binder of the other role, a quantifier or "some". -/
def spanOf (a : Verbalization.Atom) : Option (Nat × Verbalization.Q) :=
  match a.ts, a.r.mids with
  | [t0, t1], [_] => if t0.q = .that then some (0, t1.q) else if t1.q = .that then some (1, t0.q) else none
  | _, _ => none

/-- The binders that say a uniqueness over the role a For-each sentence spans: at most one, exactly one, and a
frequency whose most is one. -/
def uniqB : Verbalization.Q → Bool
  | .quant q => uniqQ q
  | _ => false

/-- The binders that say a mandatory over the role a For-each sentence spans: exactly one, at least one, "some". -/
def mandB : Verbalization.Q → Bool
  | .quant q => mandQ q
  | .some => true
  | _ => false

/-- The noun of a reading's i-th role. -/
def nounAt (r : BReading) (i : Nat) : Words := (Join.nounsOf r).getD i []

/-- A For-each sentence over a reading of three roles or more (Verbalization.Obj.forEach): its one role not said
"that", and that role's binder. -/
def freeOf (a : Verbalization.Atom) : Option (Nat × Verbalization.Q) :=
  if 2 ≤ a.r.mids.length then
    match (List.range a.ts.length).filter fun i => a.ts[i]?.map (·.q) != some .that with
    | [i] => a.ts[i]?.map fun t => (i, t.q)
    | _ => none
  else none

/-- The positions of a fact type of n roles but its j-th, in its order: the roles a For-each uniqueness spans where
its other role is the j-th, Halpin's n - 1 roles. -/
def butOne (n j : Nat) : List Nat := (List.range n).filter (· != j)

/-- A combination listing all the reading's nouns with their multiplicities spans every role, in any order.
No individual occurrence of a repeated noun needs to be assigned to a position. A proper subset names each of its
nouns as often as the reading has it, so it spans all the roles of those nouns, and no occurrence of a repeated noun
needs assigning there either: `Each Mark, Mark combination` of `Mark precedes Mark in Sentence` is its two roles of
Mark. Return the positions in the fact type's order. -/
def combOf (ns : List Words) (r : BReading) (o : Option (String × Option (List Nat × List Nat))) :
    Option (String × List Nat) :=
  if 2 ≤ ns.length && ns.isPerm (Join.nounsOf r) then
    o.map fun kp => (kp.1, List.range ns.length)
  else if ns.all fun n => (Join.nounsOf r).count n == ns.count n then
    (((List.range (Join.nounsOf r).length).filter fun i => ns.contains (nounAt r i)).mapM fun i =>
      roleAt o i).bind fun kjs => o.bind fun kp =>
      let ks := (List.range (Join.nounsOf r).length).filter fun j => kjs.any (·.2 == j)
      if 2 ≤ ns.length && ks.length == ns.length then some (kp.1, ks) else none
  else none

theorem assign_length (prim : List Words) : ∀ (ws : List Words) (acc res : List Nat),
    Join.assign prim ws acc = some res → res.length = ws.length + acc.length
  | [], acc, res, h => by
    simp only [Join.assign, Option.some.injEq] at h
    subst h
    simp
  | w :: ws, acc, res, h => by
    simp only [Join.assign] at h
    split at h
    · have := assign_length prim ws _ res h
      simp only [List.length_cons] at this ⊢
      omega
    · cases h

/-- An alternate says as many roles as the reading it is an alternate of, and its placement and the inverse have one
position for each. -/
theorem permOf_length {prim alt : BReading} {p q : List Nat} (h : Join.permOf prim alt = some (p, q)) :
    p.length = (Join.nounsOf alt).length ∧ q.length = (Join.nounsOf alt).length ∧
      (Join.nounsOf alt).length = (Join.nounsOf prim).length := by
  obtain ⟨hp, hq, -, -⟩ := Join.permB_spec (Join.permOf_permB h)
  unfold Join.permOf at h
  split at h
  · cases h
  · rename_i p' hp'
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have := assign_length _ _ [] _ hp'
      simp only [List.length_nil, Nat.add_zero] at this
      exact ⟨by omega, by omega, by omega⟩
    · cases h

/-- Each of an alternate's roles has the noun of the declared reading's role it is placed at. -/
theorem permOf_nouns {prim alt : BReading} {p q : List Nat} (h : Join.permOf prim alt = some (p, q)) :
    ∀ i < (Join.nounsOf prim).length, (Join.nounsOf alt)[i]? = p[i]?.bind fun j => (Join.nounsOf prim)[j]? := by
  unfold Join.permOf at h
  split at h
  · cases h
  · simp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      intro i hi
      exact beq_iff_eq.mp (List.all_eq_true.mp hc.1.2 i (List.mem_range.mpr hi))
    · cases h

theorem pair_of_length_two {α : Type} {l : List α} (h : l.length = 2) : ∃ x y, l = [x, y] := by
  match l, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩

theorem assign_ring (a : Words) : Join.assign [a, a] [a, a] [] = some [1, 0] := by
  simp [Join.assign, List.range, List.range.loop]

/-- Where a noun repeats in a fact type of more than two roles, its nouns do not say which of that noun's roles each of
an alternate's is, and no convention does, so no placement is made. -/
theorem permOf_unsettled {prim alt : BReading} (h2 : 2 < (Join.nounsOf prim).length)
    (hd : ¬ (Join.nounsOf prim).Nodup) : Join.permOf prim alt = none := by
  have h2' : ¬ (Join.nounsOf prim).length ≤ 2 := by omega
  unfold Join.permOf
  split
  · rfl
  · simp [h2', hd]

/-- An alternate of a binary ring fact type is its inverse reading: its first role is placed at the declared reading's
second, and its second at the first. -/
theorem permOf_ring {prim alt : BReading} {a : Words} {p q : List Nat} (hn : Join.nounsOf alt = [a, a])
    (h : Join.permOf prim alt = some (p, q)) : p = [1, 0] := by
  have hl := permOf_length h
  have hnoun := permOf_nouns h
  obtain ⟨-, -, h1, -⟩ := Join.permB_spec (Join.permOf_permB h)
  have hpl : (Join.nounsOf prim).length = 2 := by rw [← hl.2.2, hn]; rfl
  obtain ⟨x, y, hxy⟩ := pair_of_length_two hpl
  have hp2 : p.length = 2 := by rw [hl.1, hn]; rfl
  obtain ⟨p0, p1, rfl⟩ := pair_of_length_two hp2
  have e0 := h1 0 (by simp)
  have e1 := h1 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1
  have lt0 := Join.lt_of_getElem?_some e0
  have lt1 := Join.lt_of_getElem?_some e1
  have hne : p0 ≠ p1 := by
    intro e
    subst e
    rw [e0] at e1
    cases e1
  have n0 := hnoun 0 (by omega)
  have n1 := hnoun 1 (by omega)
  rw [hn, hxy] at n0 n1
  have hprim : Join.nounsOf prim = [a, a] := by
    rw [hxy]
    rcases (by omega : p0 = 0 ∨ p0 = 1) with rfl | rfl <;>
      rcases (by omega : p1 = 0 ∨ p1 = 1) with rfl | rfl <;> simp_all
  unfold Join.permOf at h
  rw [hprim, hn, assign_ring] at h
  simp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · cases h

/-- Over a declared reading of distinct nouns, each of an alternate's nouns, distinct and each the declared reading's,
takes the declared reading's role of that noun. -/
theorem assign_nodup {P : List Words} (hP : P.Nodup) : ∀ (ws : List Words) (acc : List Nat),
    (∀ w ∈ ws, w ∈ P) → ws.Nodup → (∀ w ∈ ws, ∀ j ∈ acc, P[j]? ≠ some w) →
      Join.assign P ws acc = some (acc.reverse ++ ws.map fun w => P.idxOf w) := by
  intro ws
  induction ws with
  | nil => intro acc _ _ _; simp [Join.assign]
  | cons w ws ih =>
    intro acc hm hn ha
    have hw : w ∈ P := hm w (List.mem_cons_self ..)
    have hlt : P.idxOf w < P.length := List.idxOf_lt_length_of_mem hw
    have hget : P[P.idxOf w]? = some w := by
      rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
    have hnot : P.idxOf w ∉ acc := fun hj => ha w (List.mem_cons_self ..) _ hj hget
    have huniq : ∀ j, P[j]? = some w → j = P.idxOf w := by
      intro j hj
      have hjl := Join.lt_of_getElem?_some hj
      rw [List.getElem?_eq_getElem hjl] at hj
      simp only [Option.some.injEq] at hj
      rw [← hj, hP.idxOf_getElem j hjl]
    have hlast : ((List.range P.length).filter fun j => P[j]? == some w && !acc.contains j).getLast? =
        some (P.idxOf w) := by
      have hmem : P.idxOf w ∈ (List.range P.length).filter fun j => P[j]? == some w && !acc.contains j :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hlt, by simp [hget, hnot]⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (by
        rw [Ne, List.getLast?_eq_none_iff]
        exact List.ne_nil_of_mem hmem)
      have hxm := (List.mem_filter.mp (List.mem_of_getLast? hx)).2
      simp only [Bool.and_eq_true, beq_iff_eq] at hxm
      rw [hx, huniq x hxm.1]
    rw [Join.assign, hlast]
    simp only
    have hn' := List.nodup_cons.mp hn
    rw [ih (P.idxOf w :: acc) (fun w' hw' => hm w' (List.mem_cons_of_mem _ hw')) hn'.2 ?_]
    · simp
    · intro w' hw' j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hget]
        intro e
        simp only [Option.some.injEq] at e
        exact hn'.1 (e ▸ hw')
      · exact ha w' (List.mem_cons_of_mem _ hw') j hj

/-- Distinct numbers each among s are at most as many as s's. -/
theorem nodup_length_le : ∀ {l s : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ s) → l.length ≤ s.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, s, hd, hs => by
    have hx : x ∉ xs := (List.nodup_cons.mp hd).1
    have hmem : x ∈ s := hs x (List.mem_cons_self ..)
    have ih := nodup_length_le (s := s.erase x) (List.nodup_cons.mp hd).2 fun y hy =>
      (List.mem_erase_of_ne fun (e : y = x) => hx (e ▸ hy)).mpr (hs y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hmem] at ih
    have := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

/-- n distinct positions, each below n, are a permutation of the n positions (nodup_length_le), and its inverse takes
each position to where it is listed. -/
theorem permB_of_nodup {n : Nat} {p : List Nat} (hl : p.length = n) (hd : p.Nodup) (hb : ∀ x ∈ p, x < n) :
    Join.permB n p ((List.range n).map fun j => p.idxOf j) = true := by
  have hr : ∀ j < n, j ∈ p := by
    intro j hj
    by_cases hm : j ∈ p
    · exact hm
    · have hle := nodup_length_le (s := (List.range n).erase j) hd fun x hx =>
        (List.mem_erase_of_ne fun (e : x = j) => hm (e ▸ hx)).mpr (List.mem_range.mpr (hb x hx))
      rw [List.length_erase_of_mem (List.mem_range.mpr hj), List.length_range] at hle
      omega
  simp only [Join.permB, Bool.and_eq_true, beq_iff_eq, List.length_map, List.length_range, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hl, trivial⟩, ?_⟩, ?_⟩
  · intro k hk
    have hk' : k < p.length := by omega
    rw [List.getElem?_eq_getElem hk']
    simp only
    have hpk : p[k] < n := hb _ (List.getElem_mem hk')
    simp [hpk, hd.idxOf_getElem k hk']
  · intro j hj
    have hj' : j < ((List.range n).map fun j => p.idxOf j).length := by simp [hj]
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some]
    have hlt : p.idxOf j < p.length := List.idxOf_lt_length_of_mem (hr j hj)
    simp [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- In a fact type of distinct nouns, an alternate whose nouns are the declared reading's in some order is placed, each
of its roles at the role with its noun (permOf_nouns). -/
theorem permOf_nodup {prim alt : BReading} (hd : (Join.nounsOf prim).Nodup)
    (hp : (Join.nounsOf alt).Perm (Join.nounsOf prim)) : ∃ pq, Join.permOf prim alt = some pq := by
  have hAn : (Join.nounsOf alt).Nodup := hp.nodup_iff.mpr hd
  have hAm : ∀ w ∈ Join.nounsOf alt, w ∈ Join.nounsOf prim := fun w hw => hp.subset hw
  have hlen : (Join.nounsOf alt).length = (Join.nounsOf prim).length := hp.length_eq
  have has := assign_nodup hd (Join.nounsOf alt) [] hAm hAn (by simp)
  simp only [List.reverse_nil, List.nil_append] at has
  unfold Join.permOf
  rw [has]
  simp only
  split
  · exact ⟨_, rfl⟩
  rename_i hc
  exfalso
  apply hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, Or.inr hd⟩
  · apply permB_of_nodup
    · simp [hlen]
    · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ hAn)
      intro x y hx hy hxy e
      apply hxy
      have gx : (Join.nounsOf prim)[(Join.nounsOf prim).idxOf x]? = some x := by
        have hl := List.idxOf_lt_length_of_mem (hAm x hx)
        rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
      have gy : (Join.nounsOf prim)[(Join.nounsOf prim).idxOf y]? = some y := by
        have hl := List.idxOf_lt_length_of_mem (hAm y hy)
        rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]
      rw [e, gy] at gx
      exact (Option.some.inj gx).symm
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact List.idxOf_lt_length_of_mem (hAm w hw)
  · rw [List.all_eq_true]
    intro k hk
    have hk' : k < (Join.nounsOf alt).length := by rw [hlen]; exact List.mem_range.mp hk
    have hm := hAm _ (List.getElem_mem hk')
    have hlt := List.idxOf_lt_length_of_mem hm
    simp [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

/-- In a ring, a binary fact type of one noun, an alternate is placed as the inverse reading. -/
theorem permOf_ring_some {prim alt : BReading} {a : Words} (hp : Join.nounsOf prim = [a, a])
    (ha : Join.nounsOf alt = [a, a]) : Join.permOf prim alt = some ([1, 0], [1, 0]) := by
  unfold Join.permOf
  rw [hp, ha, assign_ring]
  simp [Join.permB, List.range, List.range.loop] <;> decide

/-- An alternate whose nouns are the declared reading's, in the same order or another, is placed in a fact type of at
most two roles or of distinct nouns: where the nouns are distinct, each of its roles at the role with its noun
(permOf_nodup), and in a ring as its inverse reading (permOf_ring_some). -/
theorem permOf_complete {prim alt : BReading} (hp : (Join.nounsOf alt).Perm (Join.nounsOf prim))
    (hs : (Join.nounsOf prim).length ≤ 2 ∨ (Join.nounsOf prim).Nodup) : ∃ pq, Join.permOf prim alt = some pq := by
  by_cases hd : (Join.nounsOf prim).Nodup
  · exact permOf_nodup hd hp
  · have h2 := hs.resolve_right hd
    have hl : (Join.nounsOf prim).length = 2 := by
      rcases hn : Join.nounsOf prim with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
      · simp [hn] at hd
      · simp [hn] at hd
      · rfl
      · rw [hn] at h2
        simp at h2
    obtain ⟨x, y, hxy⟩ := pair_of_length_two hl
    have hx : x = y := by
      rw [hxy] at hd
      simpa using hd
    subst hx
    rw [hxy] at hp
    have h2' : (Join.nounsOf alt).Perm (List.replicate 2 x) := hp
    exact ⟨_, permOf_ring_some hxy (List.perm_replicate.mp h2')⟩

/-- A reading resolved with no placement is the one its fact type is declared in. -/
theorem resolve_decl {objs : List Verbalization.Obj} {r : BReading} {k : String}
    (h : Join.resolve objs r = some (k, none)) : ftKey objs r = some k := by
  unfold Join.resolve at h
  split at h
  · rename_i k' hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [hk, h.1]
  · obtain ⟨pa, -, hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hf
      obtain ⟨_, -, _, -, -, h2⟩ := hf
      cases h2
    · cases hf

/-- A reading some sentence declares names its fact type, its first role the fact type's first (firstRole). -/
theorem resolve_declared {objs : List Verbalization.Obj} {r : BReading}
    (h : (∃ d, Verbalization.Obj.factType r d ∈ objs) ∨ ∃ as d, Verbalization.Obj.readings r as d ∈ objs) :
    ∃ k, ftKey objs r = some k ∧ Join.resolve objs r = some (k, none) ∧
      firstRole (Join.resolve objs r) = some (k, 0) := by
  have hd : r ∈ declared objs := by
    unfold declared
    rw [List.mem_filterMap]
    rcases h with ⟨d, hd⟩ | ⟨as, d, hd⟩
    · exact ⟨_, hd, rfl⟩
    · exact ⟨_, hd, rfl⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hd)
  have hk : ftKey objs r = some (ftName (objectified objs) (declared objs) r i) := by simp [ftKey, hi]
  have hres : Join.resolve objs r = some (ftName (objectified objs) (declared objs) r i, none) := by
    simp [Join.resolve, hk]
  exact ⟨_, hk, hres, by rw [hres]; rfl⟩

/-- A reading resolved as an alternate is placed by permOf from the reading the fact type it names is declared in. -/
theorem resolve_alt {objs : List Verbalization.Obj} {r : BReading} {k : String} {p q : List Nat}
    (h : Join.resolve objs r = some (k, some (p, q))) :
    ∃ prim, ftKey objs prim = some k ∧ Join.permOf prim r = some (p, q) := by
  unfold Join.resolve at h
  split at h
  · simp at h
  · obtain ⟨pa, -, hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    · rename_i he
      subst he
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq] at hf
      obtain ⟨_, hk, pq, hpq, rfl, rfl⟩ := hf
      exact ⟨pa.1, hk, hpq⟩
    · cases hf

/-- No two declared readings, each at its first place, share a name: two names nameOf gives are one reading's where
either names it alone (pascalOK), a name nameOf gives holds no space where a place's name does, and two places' names
are one place's. -/
theorem ftName_inj {os : List (BReading × Words)} {ds : List BReading} {r r' : BReading} {i i' : Nat}
    (hi : ds.idxOf? r = some i) (hi' : ds.idxOf? r' = some i') (he : ftName os ds r' i' = ftName os ds r i) :
    r' = r := by
  have hm' : r' ∈ ds := List.isSome_idxOf?.mp (by rw [hi']; rfl)
  have hm : r ∈ ds := List.isSome_idxOf?.mp (by rw [hi]; rfl)
  have sp : ∀ (b : BReading) (j : Nat), pascalOK os ds b = true → nameOf os b ≠ "FT " ++ Nat.repr j := by
    intro b j hb hp
    simp only [pascalOK, Bool.and_eq_true, Bool.not_eq_true'] at hb
    have hs : (nameOf os b).toList.contains ' ' = true := by rw [hp]; simp [String.toList_append]
    rw [hb.1] at hs
    exact Bool.false_ne_true hs
  unfold ftName at he
  by_cases h' : pascalOK os ds r' = true <;> by_cases h : pascalOK os ds r = true <;>
    simp only [h, h', ↓reduceIte, Bool.false_eq_true] at he
  · have hb := h
    simp only [pascalOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hb
    rcases hb.2 r' hm' with e | e
    · exact absurd he e
    · exact e
  · exact absurd he (sp r' i h')
  · exact absurd he.symm (sp r i' h)
  · have hii : i' = i := Nat.repr_injective ((String.append_right_inj "FT ").mp he)
    subst hii
    obtain ⟨_, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
    obtain ⟨_, hget', -⟩ := List.idxOf?_eq_some_iff.mp hi'
    exact hget'.symm.trans hget

/-- A reading has a fact type name only where some sentence declares it, and no two readings share one: a name is
ftName at a declared reading's first place among the declared readings (ftName_inj). -/
theorem ftKey_some {objs : List Verbalization.Obj} {r : BReading} {k : String} (h : ftKey objs r = some k) :
    ((∃ d, Verbalization.Obj.factType r d ∈ objs) ∨ ∃ as d, Verbalization.Obj.readings r as d ∈ objs) ∧
      ∀ r', ftKey objs r' = some k → r' = r := by
  unfold ftKey at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  constructor
  · have hm : r ∈ declared objs := List.isSome_idxOf?.mp (by rw [hi]; rfl)
    unfold declared at hm
    rw [List.mem_filterMap] at hm
    obtain ⟨o, ho, he⟩ := hm
    cases o <;> simp only [reduceCtorEq, Option.some.injEq] at he
    · subst he; exact Or.inl ⟨_, ho⟩
    · subst he; exact Or.inr ⟨_, _, ho⟩
  · intro r' h'
    unfold ftKey at h'
    obtain ⟨i', hi', he⟩ := Option.map_eq_some_iff.mp h'
    exact ftName_inj hi hi' he

/-- A reading names a fact type only as one some sentence declares, its fact type named as the reading is (ftKey), or
as an alternate some sentence lists, which no sentence declares, placed from the reading it is listed with: a reading
neither declared nor listed as an alternate names none. -/
theorem resolve_some {objs : List Verbalization.Obj} {r : BReading} {k : String}
    {pq : Option (List Nat × List Nat)} (h : Join.resolve objs r = some (k, pq)) :
    (pq = none ∧ ftKey objs r = some k) ∨
      (ftKey objs r = none ∧ ∃ prim as d p, Verbalization.Obj.readings prim as d ∈ objs ∧ r ∈ as ∧
        ftKey objs prim = some k ∧ Join.permOf prim r = some p ∧ pq = some p) := by
  unfold Join.resolve at h
  split at h
  · rename_i k' hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, hk⟩
  · rename_i hk
    obtain ⟨pa, hpa, hf⟩ := List.exists_of_findSome?_eq_some h
    split at hf
    · rename_i he
      subst he
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hf
      obtain ⟨k', hk', p, hp, rfl, rfl⟩ := hf
      rw [List.mem_flatMap] at hpa
      obtain ⟨o, ho, hmem⟩ := hpa
      cases o <;> simp only [List.not_mem_nil] at hmem
      rename_i prim as d
      rw [List.mem_map] at hmem
      obtain ⟨a, ha, rfl⟩ := hmem
      exact Or.inr ⟨hk, prim, as, d, p, ho, ha, hk', hp, rfl⟩
    · cases hf

/-- The role a resolved reading's first role is lies among the reading's roles. -/
theorem firstRole_lt {objs : List Verbalization.Obj} {r : BReading} {k : String} {j : Nat}
    (h : firstRole (Join.resolve objs r) = some (k, j)) : j < (Join.nounsOf r).length := by
  unfold firstRole at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [Join.nounsOf]
  · rename_i k' p q hr
    obtain ⟨prim, -, hp⟩ := resolve_alt hr
    obtain ⟨-, hql, -⟩ := permOf_length hp
    obtain ⟨-, -, h1, -⟩ := Join.permB_spec (Join.permOf_permB hp)
    cases p with
    | nil => simp at h
    | cons j' p' =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have hq := Join.lt_of_getElem?_some (h1 0 (by simp))
      simp only [List.getElem_cons_zero] at hq
      omega
  · cases h

/-- A resolved reading, its arguments placed in the declared reading's order, keeps its arity. -/
theorem placed_length {objs : List Verbalization.Obj} {r : BReading} {k : String}
    {pq : Option (List Nat × List Nat)} (h : Join.resolve objs r = some (k, pq)) (args : List Join.Arg)
    (ha : args.length = (Join.nounsOf r).length) : (Join.placed pq args).length = (Join.nounsOf r).length := by
  cases pq with
  | none => simpa [Join.placed] using ha
  | some pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨prim, -, hp⟩ := resolve_alt h
    simp [Join.placed, Join.toPrim, (permOf_length hp).2.1]

/-- The role a binary reading's first role is has the reading's first noun, and the fact type's other role its second:
the reading the fact type is declared in has the two nouns at those roles. -/
theorem firstRole_nouns {objs : List Verbalization.Obj} {r : BReading} {k : String} {j : Nat}
    (h : firstRole (Join.resolve objs r) = some (k, j)) {a b : Words} (hr : Join.nounsOf r = [a, b]) :
    ∃ prim, ftKey objs prim = some k ∧ Join.nounsOf prim = if j = 0 then [a, b] else [b, a] := by
  unfold firstRole at h
  split at h
  · rename_i k' hres
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨r, resolve_decl hres, by simp [hr]⟩
  · rename_i k' p q hres
    obtain ⟨prim, hk, hp⟩ := resolve_alt hres
    obtain ⟨hpl, -, hn⟩ := permOf_length hp
    obtain ⟨-, hql, h1, -⟩ := Join.permB_spec (Join.permOf_permB hp)
    have hnoun := permOf_nouns hp
    rw [hr] at hpl hn
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hpl hn
    obtain ⟨j0, j1, rfl⟩ := pair_of_length_two hpl
    simp only [List.head?_cons, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e0 := h1 0 (by simp)
    have e1 := h1 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1
    have lt0 := Join.lt_of_getElem?_some e0
    have lt1 := Join.lt_of_getElem?_some e1
    have n0 := hnoun 0 (by omega)
    have n1 := hnoun 1 (by omega)
    rw [hr] at n0 n1
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at n0 n1
    obtain ⟨x, y, hxy⟩ := pair_of_length_two hn.symm
    refine ⟨prim, hk, ?_⟩
    rw [hxy] at n0 n1 ⊢
    have hne : j0 ≠ j1 := by
      intro e
      subst e
      rw [e0] at e1
      cases e1
    rcases (by omega : j0 = 0 ∨ j0 = 1) with rfl | rfl <;>
      rcases (by omega : j1 = 0 ∨ j1 = 1) with rfl | rfl <;> simp_all
  · cases h

theorem spanOf_spec {a : Verbalization.Atom} {i : Nat} {b : Verbalization.Q} (h : spanOf a = some (i, b)) :
    i < 2 ∧ (Join.nounsOf a.r).length = 2 := by
  unfold spanOf at h
  split at h
  · rename_i t0 t1 m ht hm
    have hl : (Join.nounsOf a.r).length = 2 := by simp [Join.nounsOf, hm]
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, hl⟩
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨by omega, hl⟩
      · cases h
  · cases h

/-- The role a reading's i-th role is lies among the reading's roles, as many as the fact type's. -/
theorem roleAt_lt {objs : List Verbalization.Obj} {r : BReading} {i : Nat} {k : String} {j : Nat}
    (h : roleAt (Join.resolve objs r) i = some (k, j)) (hi : i < (Join.nounsOf r).length) :
    j < (Join.nounsOf r).length := by
  unfold roleAt at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hi
  · rename_i k' p q hr
    obtain ⟨prim, -, hp⟩ := resolve_alt hr
    obtain ⟨hpl, hql, -⟩ := permOf_length hp
    obtain ⟨-, -, h1, -⟩ := Join.permB_spec (Join.permOf_permB hp)
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have hi' : i < p.length := Join.lt_of_getElem?_some hj'
    have hq := h1 i hi'
    have hpj : p[i] = j' := by
      rw [List.getElem?_eq_getElem hi'] at hj'
      exact Option.some.inj hj'
    rw [hpj] at hq
    have := Join.lt_of_getElem?_some hq
    omega
  · cases h

/-- A reading that names a fact type names the role its i-th role is, for each of its roles. -/
theorem roleAt_some {objs : List Verbalization.Obj} {r : BReading} {k : String} {pq : Option (List Nat × List Nat)}
    (h : Join.resolve objs r = some (k, pq)) {i : Nat} (hi : i < (Join.nounsOf r).length) :
    ∃ j, roleAt (Join.resolve objs r) i = some (k, j) := by
  rw [h]
  cases pq with
  | none => exact ⟨i, rfl⟩
  | some pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨prim, -, hp⟩ := resolve_alt h
    have hl := (permOf_length hp).1
    have hi' : i < p.length := by omega
    exact ⟨p[i], by simp [roleAt, List.getElem?_eq_getElem hi']⟩

/-- The role a binary reading's i-th role is has that role's noun, and the fact type's other role the other's: the
reading the fact type is declared in has the two nouns at those roles. -/
theorem roleAt_nouns {objs : List Verbalization.Obj} {r : BReading} {i : Nat} {k : String} {j : Nat}
    (h : roleAt (Join.resolve objs r) i = some (k, j)) (hi : i < 2) (hn : (Join.nounsOf r).length = 2) :
    ∃ prim, ftKey objs prim = some k ∧
      Join.nounsOf prim = if j = 0 then [nounAt r i, nounAt r (1 - i)] else [nounAt r (1 - i), nounAt r i] := by
  obtain ⟨a, b, hr⟩ := pair_of_length_two hn
  unfold roleAt at h
  split at h
  · rename_i k' hres
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨r, resolve_decl hres, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [nounAt, hr]
  · rename_i k' p q hres
    obtain ⟨prim, hk, hp⟩ := resolve_alt hres
    obtain ⟨hpl, -, hn'⟩ := permOf_length hp
    obtain ⟨-, hql, h1, -⟩ := Join.permB_spec (Join.permOf_permB hp)
    have hnoun := permOf_nouns hp
    rw [hr] at hpl hn'
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at hpl hn'
    obtain ⟨j0, j1, rfl⟩ := pair_of_length_two hpl
    have e0 := h1 0 (by simp)
    have e1 := h1 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1
    have lt0 := Join.lt_of_getElem?_some e0
    have lt1 := Join.lt_of_getElem?_some e1
    have n0 := hnoun 0 (by omega)
    have n1 := hnoun 1 (by omega)
    rw [hr] at n0 n1
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some] at n0 n1
    obtain ⟨x, y, hxy⟩ := pair_of_length_two hn'.symm
    refine ⟨prim, ?_⟩
    rw [hxy] at n0 n1 ⊢
    have hne : j0 ≠ j1 := by
      intro e
      subst e
      rw [e0] at e1
      cases e1
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      rcases (by omega : j0 = 0 ∨ j0 = 1) with rfl | rfl <;>
      rcases (by omega : j1 = 0 ∨ j1 = 1) with rfl | rfl <;> simp_all [nounAt]
  · cases h

/-- A sentence said in a ring's alternate constrains the declared reading's second role. -/
theorem firstRole_ring {objs : List Verbalization.Obj} {r : BReading} {k : String} {pq : List Nat × List Nat}
    (hres : Join.resolve objs r = some (k, some pq)) {a : Words} (hr : Join.nounsOf r = [a, a]) :
    firstRole (Join.resolve objs r) = some (k, 1) := by
  obtain ⟨p, q⟩ := pq
  obtain ⟨prim, -, hp⟩ := resolve_alt hres
  have := permOf_ring hr hp
  subst this
  rw [hres]
  rfl

/-- A reading names a declared fact type with as many roles, and places at each of them the term it says with that
role's noun. -/
theorem placed_nouns {objs : List Verbalization.Obj} {r : BReading} {k : String} {pq : Option (List Nat × List Nat)}
    (h : Join.resolve objs r = some (k, pq)) :
    ∃ prim, ftKey objs prim = some k ∧ (Join.nounsOf prim).length = (Join.nounsOf r).length ∧
      ∀ args : List Join.Arg, args.length = (Join.nounsOf r).length → ∀ j < (Join.nounsOf prim).length,
        ∃ i : Nat, (Join.nounsOf r)[i]? = (Join.nounsOf prim)[j]? ∧ (Join.placed pq args)[j]? = args[i]? := by
  cases pq with
  | none => exact ⟨r, resolve_decl h, rfl, fun _ _ j _ => ⟨j, rfl, rfl⟩⟩
  | some pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨prim, hk, hp⟩ := resolve_alt h
    obtain ⟨hpl, hql, hn⟩ := permOf_length hp
    obtain ⟨-, -, -, h2⟩ := Join.permB_spec (Join.permOf_permB hp)
    refine ⟨prim, hk, hn.symm, fun args ha j hj => ?_⟩
    have hjq : j < q.length := by omega
    have hpq := h2 j hjq
    have hlt : q[j] < (Join.nounsOf prim).length := by
      have := Join.lt_of_getElem?_some hpq
      omega
    refine ⟨q[j], ?_, ?_⟩
    · rw [permOf_nouns hp q[j] hlt, hpq]
      rfl
    · have hla : q[j] < args.length := by omega
      simp [Join.placed, Join.toPrim, hjq, hla]

/-- The roles the binary fact type declared in the reading r gives a noun; rolesOf asks it of an asserted one. -/
def rolesOfR (objs : List Verbalization.Obj) (a : Words) (r : BReading) : List (String × Nat) :=
  match r.mids, ftKey objs r with
  | [m], some k => (if r.head = a then [(k, 0)] else []) ++ (if m.2.2 = a then [(k, 1)] else [])
  | _, _ => []

/-- The roles a declared asserted binary fact type gives a noun, declared in one reading or with alternates. -/
def rolesOf (objs : List Verbalization.Obj) (a : Words) : Verbalization.Obj → List (String × Nat)
  | .factType r false => rolesOfR objs a r
  | .readings r _ false => rolesOfR objs a r
  | _ => []

/-- Every role a noun plays among the objects. -/
def played (objs : List Verbalization.Obj) (a : Words) : List (String × Nat) := objs.flatMap (rolesOf objs a)

/-- The roles a noun plays, as a mandatory counts them: each role whose noun it is in the reading an asserted binary
fact type is declared in, alone or with alternates. -/
theorem mem_played {objs : List Verbalization.Obj} {a : Words} {k : String} {j : Nat} :
    (k, j) ∈ played objs a ↔ ∃ r m, (Verbalization.Obj.factType r false ∈ objs ∨
      ∃ as, Verbalization.Obj.readings r as false ∈ objs) ∧ r.mids = [m] ∧ ftKey objs r = some k ∧
        (j = 0 ∧ r.head = a ∨ j = 1 ∧ m.2.2 = a) := by
  unfold played
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hm⟩
    cases o with
    | factType r d =>
      cases d with
      | true => simp [rolesOf] at hm
      | false =>
        simp only [rolesOf, rolesOfR] at hm
        split at hm
        · rename_i m k' hmid hk
          refine ⟨r, m, Or.inl ho, hmid, ?_⟩
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
          · exact ⟨hk, Or.inl ⟨rfl, h⟩⟩
          · exact ⟨hk, Or.inr ⟨rfl, h⟩⟩
        · simp at hm
    | readings r alts d =>
      cases d with
      | true => simp [rolesOf] at hm
      | false =>
        simp only [rolesOf, rolesOfR] at hm
        split at hm
        · rename_i m k' hmid hk
          refine ⟨r, m, Or.inr ⟨alts, ho⟩, hmid, ?_⟩
          simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
          rcases hm with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
          · exact ⟨hk, Or.inl ⟨rfl, h⟩⟩
          · exact ⟨hk, Or.inr ⟨rfl, h⟩⟩
        · simp at hm
    | _ => simp [rolesOf] at hm
  · rintro ⟨r, m, ho, hmid, hk, hj⟩
    have hr : (k, j) ∈ rolesOfR objs a r := by
      simp only [rolesOfR, hmid, hk]
      rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h]
    rcases ho with ho | ⟨as, ho⟩
    · exact ⟨_, ho, by simpa [rolesOf] using hr⟩
    · exact ⟨_, ho, by simpa [rolesOf] using hr⟩

/-- The nouns t is or is a subtype of, through at most n of the subtype pairs ps: t, and those of each supertype a pair
gives it. -/
def upsOf (ps : List (Words × Words)) : Nat → Words → List Words
  | 0, t => [t]
  | n + 1, t => t :: (ps.filter (·.1 == t)).flatMap fun p => upsOf ps n p.2

/-- upsOf lists exactly the nouns t is or is a subtype of (Join.isSubOf). -/
theorem mem_upsOf (ps : List (Words × Words)) :
    ∀ (n : Nat) (t a : Words), a ∈ upsOf ps n t ↔ Join.isSubOf ps n t a = true
  | 0, t, a => by
    simp only [upsOf, List.mem_singleton, Join.isSubOf_zero, beq_iff_eq]
    exact eq_comm
  | n + 1, t, a => by
    simp only [upsOf, List.mem_cons, List.mem_flatMap, List.mem_filter, beq_iff_eq, mem_upsOf ps n,
      Join.isSubOf_succ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro (rfl | ⟨p, ⟨hp, he⟩, ha⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp, he, ha⟩
    · rintro (h | ⟨p, hp, he, ha⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨p, ⟨hp, he⟩, ha⟩

/-- The roles the fact type declared in the reading r gives a noun a, of any arity, as a mandatory counts them: each
role whose noun in r is a or one of its subtypes through the subtype pairs ps (Join.isSubOf); rolesAll asks it of an
asserted one. -/
def rolesAllR (ps : List (Words × Words)) (objs : List Verbalization.Obj) (a : Words) (r : BReading) :
    List (String × Nat) :=
  match ftKey objs r with
  | some k => (List.range (Join.nounsOf r).length).filterMap fun j =>
      if Join.isSubOf ps ps.length (nounAt r j) a then some (k, j) else none
  | none => []

/-- The roles a fact type declared asserted gives a noun and its subtypes, declared in one reading or with
alternates. -/
def rolesAll (ps : List (Words × Words)) (objs : List Verbalization.Obj) (a : Words) :
    Verbalization.Obj → List (String × Nat)
  | .factType r false => rolesAllR ps objs a r
  | .readings r _ false => rolesAllR ps objs a r
  | _ => []

/-- Every role a noun or one of its subtypes plays among the objects, in a fact type of any arity declared asserted:
the roles whose players a mandatory on the noun counts, as the population files an instance under each type it is an
instance of. -/
def playedAll (objs : List Verbalization.Obj) (a : Words) : List (String × Nat) :=
  objs.flatMap (rolesAll (Join.subPairs objs) objs a)

theorem mem_rolesAllR {ps : List (Words × Words)} {objs : List Verbalization.Obj} {a : Words} {r : BReading}
    {k : String} {j : Nat} :
    (k, j) ∈ rolesAllR ps objs a r ↔
      ftKey objs r = some k ∧ j < (Join.nounsOf r).length ∧ Join.isSubOf ps ps.length (nounAt r j) a = true := by
  unfold rolesAllR
  split
  · rename_i k' hk
    rw [hk, List.mem_filterMap]
    constructor
    · rintro ⟨j', hj, he⟩
      split at he
      · rename_i hs
        cases he
        exact ⟨rfl, List.mem_range.mp hj, hs⟩
      · cases he
    · rintro ⟨he, hj, hs⟩
      cases he
      exact ⟨j, List.mem_range.mpr hj, by simp [hs]⟩
  · rename_i hk
    simp [hk]

/-- The roles a noun plays as a mandatory counts them: each role, of a fact type of any arity declared asserted in a
reading alone or with alternates, whose noun in that reading is the noun or one of its subtypes. -/
theorem mem_playedAll {objs : List Verbalization.Obj} {a : Words} {k : String} {j : Nat} :
    (k, j) ∈ playedAll objs a ↔ ∃ r, (Verbalization.Obj.factType r false ∈ objs ∨
      ∃ as, Verbalization.Obj.readings r as false ∈ objs) ∧ ftKey objs r = some k ∧ j < (Join.nounsOf r).length ∧
        Join.isSubOf (Join.subPairs objs) (Join.subPairs objs).length (nounAt r j) a = true := by
  unfold playedAll
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hm⟩
    cases o with
    | factType r d =>
      cases d with
      | true => simp [rolesAll] at hm
      | false =>
        simp only [rolesAll] at hm
        exact ⟨r, Or.inl ho, mem_rolesAllR.mp hm⟩
    | readings r as d =>
      cases d with
      | true => simp [rolesAll] at hm
      | false =>
        simp only [rolesAll] at hm
        exact ⟨r, Or.inr ⟨as, ho⟩, mem_rolesAllR.mp hm⟩
    | _ => simp [rolesAll] at hm
  · rintro ⟨r, ho | ⟨as, ho⟩, h⟩
    · exact ⟨_, ho, by simp only [rolesAll]; exact mem_rolesAllR.mpr h⟩
    · exact ⟨_, ho, by simp only [rolesAll]; exact mem_rolesAllR.mpr h⟩

/-- The roles the fact type declared in the reading r gives a noun or one of its subtypes, as rolesAllR gives them, each
with the fact type's arity. -/
def rolesArR (ps : List (Words × Words)) (objs : List Verbalization.Obj) (a : Words) (r : BReading) :
    List (String × Nat × Nat) :=
  (rolesAllR ps objs a r).map fun kj => (kj.1, kj.2, (Join.nounsOf r).length)

def rolesAr (ps : List (Words × Words)) (objs : List Verbalization.Obj) (a : Words) :
    Verbalization.Obj → List (String × Nat × Nat)
  | .factType r false => rolesArR ps objs a r
  | .readings r _ false => rolesArR ps objs a r
  | _ => []

/-- The roles a noun's population is read from: those a mandatory counts (playedAll), each with its fact type's arity.
-/
def playedAr (objs : List Verbalization.Obj) (a : Words) : List (String × Nat × Nat) :=
  objs.flatMap (rolesAr (Join.subPairs objs) objs a)

theorem mem_rolesArR {ps : List (Words × Words)} {objs : List Verbalization.Obj} {a : Words} {r : BReading}
    {k : String} {j n : Nat} :
    (k, j, n) ∈ rolesArR ps objs a r ↔ (k, j) ∈ rolesAllR ps objs a r ∧ n = (Join.nounsOf r).length := by
  simp only [rolesArR, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k', j'⟩, h, rfl, rfl, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(k, j), h, rfl, rfl, rfl⟩

/-- The roles a noun's population is read from: each role, of a fact type of any arity declared asserted in a reading
alone or with alternates, whose noun in that reading is the noun or one of its subtypes, with the fact type's arity. -/
theorem mem_playedAr {objs : List Verbalization.Obj} {a : Words} {k : String} {j n : Nat} :
    (k, j, n) ∈ playedAr objs a ↔ ∃ r, (Verbalization.Obj.factType r false ∈ objs ∨
      ∃ as, Verbalization.Obj.readings r as false ∈ objs) ∧ ftKey objs r = some k ∧ j < (Join.nounsOf r).length ∧
        Join.isSubOf (Join.subPairs objs) (Join.subPairs objs).length (nounAt r j) a = true ∧
          n = (Join.nounsOf r).length := by
  unfold playedAr
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hm⟩
    cases o with
    | factType r d =>
      cases d with
      | true => simp [rolesAr] at hm
      | false =>
        simp only [rolesAr] at hm
        obtain ⟨hr, hn⟩ := mem_rolesArR.mp hm
        obtain ⟨hk, hj, hs⟩ := mem_rolesAllR.mp hr
        exact ⟨r, Or.inl ho, hk, hj, hs, hn⟩
    | readings r as d =>
      cases d with
      | true => simp [rolesAr] at hm
      | false =>
        simp only [rolesAr] at hm
        obtain ⟨hr, hn⟩ := mem_rolesArR.mp hm
        obtain ⟨hk, hj, hs⟩ := mem_rolesAllR.mp hr
        exact ⟨r, Or.inr ⟨as, ho⟩, hk, hj, hs, hn⟩
    | _ => simp [rolesAr] at hm
  · rintro ⟨r, ho | ⟨as, ho⟩, hk, hj, hs, hn⟩
    · exact ⟨_, ho, by simp only [rolesAr]; exact mem_rolesArR.mpr ⟨mem_rolesAllR.mpr ⟨hk, hj, hs⟩, hn⟩⟩
    · exact ⟨_, ho, by simp only [rolesAr]; exact mem_rolesArR.mpr ⟨mem_rolesAllR.mpr ⟨hk, hj, hs⟩, hn⟩⟩

/-- Each role a noun's population is read from is one of its fact type's. -/
theorem playedAr_lt {objs : List Verbalization.Obj} {a : Words} {kjn : String × Nat × Nat}
    (h : kjn ∈ playedAr objs a) : kjn.2.1 < kjn.2.2 := by
  obtain ⟨k, j, n⟩ := kjn
  obtain ⟨_, _, _, hj, _, rfl⟩ := mem_playedAr.mp h
  exact hj

/-- The reading instance-of is declared in, `Object Type Instance is instance of Object Type`. -/
def instReading : BReading := ⟨Join.instanceNoun, [(["is", "instance", "of"], [], ["Object", "Type"])], []⟩

/-- A disjunctive mandatory's clauses' roles, each clause's reading resolved by res: its fact type, its arity and the
position of the noun's role in it (Verbalization.disjRole), where every clause names one and says each other role with
"some" (Verbalization.someRest). -/
def disjRoles (res : BReading → Option (String × Option (List Nat × List Nat))) (e : Bool) (x : Words)
    (as : List Verbalization.Atom) : Option (List (String × Nat × Nat)) :=
  (as.mapM fun a => (Verbalization.disjRole e x a).bind fun i => (roleAt (res a.r) i).bind fun kj =>
    if Verbalization.someRest i a then some (kj.1, a.r.mids.length + 1, kj.2) else none).filter
      fun cs => cs.all fun c => decide (c.2.2 < c.2.1)

/-- Multiple clauses require a joint test. A single clause contributes its mandatory role through mcOfIn. -/
def jointRoles (res : BReading → Option (String × Option (List Nat × List Nat))) (e : Bool) (x : Words)
    (as : List Verbalization.Atom) : Option (List (String × Nat × Nat)) :=
  (disjRoles res e x as).filter fun cs => cs.length > 1

/-- The uniqueness constraints a sentence says: a uniqueness quantifier's, where its reading names a fact type, on the
role its reading's first role is (firstRole); a combination's, where its reading names a fact type, on both roles of a
binary one whose two nouns are the reading's in either order, and on the roles its nouns name of one of three roles or
more (combOf); and a For-each uniqueness's, where its reading names a fact type, on the role said "that" of a binary one
(spanOf, roleAt), and on every role but the one not said "that" of one of three roles or more (freeOf, butOne). -/
def ucOf (objs : List Verbalization.Obj) : Verbalization.Obj → List (String × List Nat)
  | .quantified q a p adj b t =>
    if uniqQ q then (firstRole (Join.resolve objs (qReading a p adj b t))).toList.map fun kj => (kj.1, [kj.2]) else []
  | .combination ns r =>
    match r.mids, Join.resolve objs r with
    | [m], some (k, _) => if ns == [r.head, m.2.2] || ns == [m.2.2, r.head] then [(k, [0, 1])] else []
    | _ :: _ :: _, o => (combOf ns r o).toList
    | _, _ => []
  | .forEach _ _ a =>
    match spanOf a with
    | some (i, b) => if uniqB b then (roleAt (Join.resolve objs a.r) i).toList.map fun kj => (kj.1, [kj.2]) else []
    | none =>
      match freeOf a with
      | some (i, b) =>
        if uniqB b then
          (roleAt (Join.resolve objs a.r) i).toList.map fun kj => (kj.1, butOne (a.r.mids.length + 1) kj.2)
        else []
      | none => []
  | _ => []

/-- Each mandatory's subject plays a declared role, possibly through a subtype. Resolve its position in
the primary reading. A single clause can bind several other roles with "some" and still require just one
role of its subject. The same rule applies to the role an instance plays in instance-of. -/
def mcOfIn (res : BReading → Option (String × Option (List Nat × List Nat))) (pl : Words → List (String × Nat)) :
    Verbalization.Obj → List (List (String × Nat) × String × Nat)
  | .quantified q a p adj b t =>
    if mandQ q && !(pl a).isEmpty then
      (firstRole (res (qReading a p adj b t))).toList.map fun kj => (pl a, kj.1, kj.2)
    else []
  | .forEach _ _ a =>
    match spanOf a with
    | some (i, b) =>
      if mandB b && !(pl (nounAt a.r i)).isEmpty then
        (roleAt (res a.r) i).toList.map fun kj => (pl (nounAt a.r i), kj.1, kj.2)
      else []
    | none => []
  | .disj e x as =>
    match disjRoles res e x as with
    | some [(k, n, j)] => if (pl x).isEmpty = false then [(pl x, k, j)] else []
    | _ => []
  | _ => []

def mcOf (objs : List Verbalization.Obj) := mcOfIn (Join.resolve objs) (playedAll objs)

/-- An external uniqueness's clauses after its first, from the roles after the first of a reading of the head noun h:
a role whose text opens with "and" a clause of h, its "and" taken off (`and has that Local Name`), and a role whose
text is "and" alone, its noun bound to no adjective, before a role of h a clause whose reading's first role is that
role's noun and its second h (`and that Predicate is performed during that Transition`), each with whether h is its
reading's first role. -/
def andClauses (h : Words) : List (Words × Words × Words) → Option (List (BReading × Bool))
  | [] => some []
  | (["and"], [], b) :: (s, adj, a) :: ms =>
    if a == h && s.head? != some "and" then
      (andClauses h ms).map (((⟨b, [(s, adj, h)], []⟩ : BReading), false) :: ·)
    else none
  | ("and" :: v, adj, b) :: ms => (andClauses h ms).map (((⟨h, [(v, adj, b)], []⟩ : BReading), true) :: ·)
  | _ => none

/-- An external uniqueness's reading split at its "and"s: a reading of a head noun and two predicates or more, the
first not opening with "and", as a binary reading for each clause (andClauses), each with whether the head noun is its
first role (Halpin and Curland's `For each B and C, at most one A r that B and s that C`). -/
def splitAnd (r : BReading) : Option (List (BReading × Bool)) :=
  match r.mids, r.tail with
  | m :: ms@(_ :: _), [] =>
    if m.1.head? = some "and" then none
    else (andClauses r.head ms).map (((⟨r.head, [m], []⟩ : BReading), true) :: ·)
  | _, _ => none

/-- The leg an external uniqueness joins for one of its binary readings, at the i-th variable: the fact type the reading
names, with the first variable, the head noun's, at the role the reading's first role is, and the i-th at the role its
second is, where the head noun is the reading's first role (lead), and the other way about where it is its second. -/
def xucLegOf (o : Option (String × Option (List Nat × List Nat))) (lead : Bool) (i : Nat) : Option Join.Leg :=
  match roleAt o 0, roleAt o 1 with
  | some (k, 0), some (_, 1) => some { ft := k, args := if lead then [.var 0, .var i] else [.var i, .var 0] }
  | some (k, 1), some (_, 0) => some { ft := k, args := if lead then [.var i, .var 0] else [.var 0, .var i] }
  | _, _ => none

/-- The legs of an external uniqueness's binary readings, from the i-th variable on, where each names a fact type
(res, the reading's resolution). -/
def xucLegs (res : BReading → Option (String × Option (List Nat × List Nat))) :
    List (BReading × Bool) → Nat → Option (List Join.Leg)
  | [], _ => some []
  | b :: bs, i => (xucLegOf (res b.1) b.2 i).bind fun l => (xucLegs res bs (i + 1)).map (l :: ·)

/-- An external uniqueness's join: each row the head noun's object and the value it holds through each leg, in the
legs' order, named by the sentence's reading. -/
def xucJoin (r : BReading) (legs : List Join.Leg) : Join.JRule :=
  { head := " ".intercalate r.words, out := (List.range (legs.length + 1)).map .var, legs, cmps := [] }

/-- The external uniqueness constraints a sentence says, its readings resolved by res: a For-each uniqueness whose role
said with the quantifier is its reading's first, whose reading names no fact type, and whose reading splits at its
"and"s into binary readings each naming a fact type, joins those fact types on the head noun's role (xucJoin). -/
def xucOfIn (res : BReading → Option (String × Option (List Nat × List Nat))) :
    Verbalization.Obj → List Join.JRule
  | .forEach _ _ a =>
    match freeOf a, res a.r, splitAnd a.r with
    | some (0, b), none, some bs => if uniqB b then ((xucLegs res bs 1).map (xucJoin a.r)).toList else []
    | _, _, _ => []
  | _ => []

/-- The external uniqueness constraints a sentence says, its readings resolved over the objects. -/
def xucOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule := xucOfIn (Join.resolve objs)

/-! ### A compound reference scheme: the sentences it abbreviates -/

/-- A word of a reference mode, its dot dropped. -/
def undot (w : String) : String := String.ofList (w.toList.dropWhile (· == '.'))

/-- The parts of a reference mode said as a list, "," or "+" between each two, each its words, its dot dropped: the
mode of `Line(.Hexagram, .Position) is an entity type.` gives Hexagram and Position. A mode of one part gives none. -/
def refParts (m : String) : List Words :=
  let ps := (m.splitToList fun c => c == ',' || c == '+').map fun p =>
    (((p.splitOn " ").filter (!·.isEmpty)).map undot).filter (!·.isEmpty)
  if 2 ≤ ps.length && ps.all (!·.isEmpty) then ps else []

/-- The declared readings of a part c of an entity n, each once: a binary reading of n, a predicate and c, or of c, a
predicate and n, with no adjective and no tail, and with whether it reads n first. Halpin: the roles of a reference
scheme are roles of the fact types the readings declare. -/
def partCands (ds : List BReading) (n c : Words) : List (Bool × BReading) :=
  (ds.filterMap fun r => match r.mids, r.tail with
    | [(p, [], b)], [] =>
      if !p.isEmpty && r.head == n && b == c then some (true, r)
      else if !p.isEmpty && r.head == c && b == n then some (false, r) else none
    | _, _ => none).eraseDups

/-- `n has c`, the reading a part with no declared reading is had through. -/
def hasPartReading (n c : Words) : BReading := ⟨n, [(["has"], [], c)], []⟩

/-- The reading a part c of an entity n is had through, and whether it reads n first: the one declared reading of it
(partCands), `n has c` where none is declared, and none where more than one is. -/
def partReading (ds : List BReading) (n c : Words) : Option (Bool × BReading) :=
  match partCands ds n c with
  | [] => some (true, hasPartReading n c)
  | [rc] => some rc
  | _ => none

/-- The sentences a part c's reading implies: each n has at most one c and some c through it, said in its own reading,
`Each n p at most one c` and `Each n p some c` of one reading n first, and `For each n, at most one c p that n` and
`For each n, some c p that n` of one reading c first. -/
def partSents (n c : Words) : Bool × BReading → List Verbalization.Obj
  | (true, r) => match r.mids with
    | [(p, _, _)] => [.quantified .atMostOne n p [] c [], .quantified .some n p [] c []]
    | _ => []
  | (false, r) =>
    [.forEach [] n ⟨r, [{ q := .quant .atMostOne }, { q := .that }]⟩,
      .forEach [] n ⟨r, [{ q := .some }, { q := .that }]⟩]

/-- The external uniqueness a compound reference scheme's parts cs imply, n's preferred identifier, where every part's
reading reads n first: `For each c1, … and ck, at most one n p1 that c1 and p2 that c2 …`, its readings joined by
"and" as splitAnd splits them. -/
def schemeXuc (n : Words) (cs : List Words) (rs : List (Bool × BReading)) : List Verbalization.Obj :=
  if rs.all (·.1) then
    match rs.filterMap (·.2.mids.head?), cs.reverse with
    | m :: ms, x :: xs =>
      [.forEach xs.reverse x ⟨⟨n, m :: ms.map (fun m' => ("and" :: m'.1, m'.2)), []⟩,
        { q := .quant .atMostOne } :: (m :: ms).map fun _ => { q := .that }⟩]
    | _, _ => []
  else []

/-- Whether a sentence of objs declares the object type c: an entity type, a value type or a subtype. -/
def namedNoun (objs : List Verbalization.Obj) (c : Words) : Bool :=
  objs.any fun
    | .entityType n _ | .valueType n | .subtype n _ => n == c
    | _ => false

/-- The sentences an entity type's compound reference scheme abbreviates (Halpin's reference scheme, unpacked by Rmap):
the value type of each part no sentence names, the fact type `n has c` of each part no sentence declares a reading of,
each part's uniqueness and mandatory (partSents), and n's preferred identifier (schemeXuc); nothing where a part has
more than one declared reading, which none of them is preferred over. -/
def compoundOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Verbalization.Obj
  | .entityType n m =>
    match (refParts m).mapM (partReading (declared objs) n) with
    | some rs =>
      ((refParts m).filter (!namedNoun objs ·)).map .valueType ++
        ((refParts m).filter fun c => (partCands (declared objs) n c).isEmpty).map
          (fun c => .factType (hasPartReading n c) false) ++
        ((refParts m).zip rs).flatMap (fun p => partSents n p.1 p.2) ++ schemeXuc n (refParts m) rs
    | none => []
  | _ => []

/-- Whether a sentence says itself that the parts cs identify an n, and so which readings n has them through: `For each
Student and Subject, at most one Final Enrollment has that Student and belongs to that Subject.` -/
def saysScheme (n : Words) (cs : List Words) : Verbalization.Obj → Bool
  | .forEach xs x a => a.r.head == n && (xs ++ [x]).isPerm cs &&
    match freeOf a with
    | some (0, b) => uniqB b
    | _ => false
  | _ => false

/-- The parts of an entity type's compound reference scheme that more than one declared reading gives, each with those
readings, where no sentence says which of them does (saysScheme). Such a scheme maps to no table, so the readings are
refused. -/
def unsettledParts (objs : List Verbalization.Obj) : Verbalization.Obj → List (Words × List BReading)
  | .entityType n m =>
    if objs.any (saysScheme n (refParts m)) then [] else
      ((refParts m).map fun c => (c, (partCands (declared objs) n c).map (·.2))).filter fun p => decide (2 ≤ p.2.length)
  | _ => []

/-- The objects of a corpus with the sentences its compound reference schemes abbreviate and it does not say, each
once. -/
def withCompounds (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  objs ++ ((objs.flatMap (compoundOf objs)).filter (!objs.contains ·)).eraseDups

/-- compoundOf over the declared readings, each listed once, and a test of whether a sentence names a noun. -/
def compoundOfIn (ds : List BReading) (named : Words → Bool) : Verbalization.Obj → List Verbalization.Obj
  | .entityType n m =>
    match (refParts m).mapM (partReading ds n) with
    | some rs =>
      ((refParts m).filter (!named ·)).map .valueType ++
        ((refParts m).filter fun c => (partCands ds n c).isEmpty).map
          (fun c => .factType (hasPartReading n c) false) ++
        ((refParts m).zip rs).flatMap (fun p => partSents n p.1 p.2) ++ schemeXuc n (refParts m) rs
    | none => []
  | _ => []

/-- withCompounds, the declared readings gathered once. -/
def withCompoundsFast (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  let ds := declared objs
  objs ++ ((objs.flatMap (compoundOfIn ds (namedNoun objs))).filter (!objs.contains ·)).eraseDups

@[csimp] theorem withCompounds_eq_withCompoundsFast : @withCompounds = @withCompoundsFast := by
  funext objs
  have h : compoundOf objs = compoundOfIn (declared objs) (namedNoun objs) := by funext o; cases o <;> rfl
  rw [withCompounds, withCompoundsFast, h]

/-- The objects with a corpus's compound reference schemes are its own and those its schemes abbreviate. -/
theorem mem_withCompounds {objs : List Verbalization.Obj} {o : Verbalization.Obj} :
    o ∈ withCompounds objs ↔ o ∈ objs ∨ ∃ e ∈ objs, o ∈ compoundOf objs e := by
  unfold withCompounds
  simp only [List.mem_append, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases ho : o ∈ objs
      · exact Or.inl ho
      · exact Or.inr ⟨h, by simpa using ho⟩

/-- What an entity type's compound reference scheme abbreviates, where each of its parts has one reading or none
declared: the value types of the parts no sentence names, `n has c` of each part with no reading declared, each part's
uniqueness and mandatory in its reading (partSents), and the external uniqueness over the parts (schemeXuc). -/
theorem mem_compoundOf {objs : List Verbalization.Obj} {n : Words} {m : String} {o : Verbalization.Obj} :
    o ∈ compoundOf objs (.entityType n m) ↔
      ∃ rs, (refParts m).mapM (partReading (declared objs) n) = some rs ∧
        o ∈ ((refParts m).filter (!namedNoun objs ·)).map .valueType ++
          ((refParts m).filter fun c => (partCands (declared objs) n c).isEmpty).map
            (fun c => .factType (hasPartReading n c) false) ++
          ((refParts m).zip rs).flatMap (fun p => partSents n p.1 p.2) ++ schemeXuc n (refParts m) rs := by
  simp only [compoundOf]
  split
  · rename_i rs h
    simp only [h, Option.some.injEq, exists_eq_left']
  · rename_i h
    simp [h]

/-- A part read n first implies each n has at most one c and some c through its reading. -/
theorem partSents_first (n c p a b : Words) :
    partSents n c (true, (⟨n, [(p, a, b)], []⟩ : BReading)) =
      [.quantified .atMostOne n p [] c [], .quantified .some n p [] c []] :=
  rfl

/-- A part with no reading declared is had through `n has c`, read n first. -/
theorem partReading_none {ds : List BReading} {n c : Words} (h : partCands ds n c = []) :
    partReading ds n c = some (true, hasPartReading n c) := by
  simp [partReading, h]

/-- A part with one reading declared is had through it. -/
theorem partReading_one {ds : List BReading} {n c : Words} {rc : Bool × BReading} (h : partCands ds n c = [rc]) :
    partReading ds n c = some rc := by
  simp [partReading, h]

/-- Where no part is unsettled and no sentence says the scheme itself, each part has its reading, so what the scheme
abbreviates is said (compoundOf). -/
theorem settled_parts {objs : List Verbalization.Obj} {n : Words} {m : String}
    (h : unsettledParts objs (.entityType n m) = []) (hs : objs.any (saysScheme n (refParts m)) = false) :
    ((refParts m).mapM (partReading (declared objs) n)).isSome = true := by
  simp only [unsettledParts, hs, Bool.false_eq_true, if_false, List.filter_eq_nil_iff, List.mem_map,
    decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.length_map] at h
  have one : ∀ c ∈ refParts m, (partReading (declared objs) n c).isSome = true := by
    intro c hc
    have := h c hc
    unfold partReading
    match partCands (declared objs) n c, this with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, this => exact absurd (by simp) this
  generalize refParts m = cs at one
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (one c List.mem_cons_self)
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp (ih fun c' hc' => one c' (List.mem_cons_of_mem _ hc'))
    simp [List.mapM_cons, hr, hrs]

/-- Whether a consequent's and two antecedents' nouns chain as in `A q C if A p B and B r C`. -/
def chain (c p q : BReading) : Bool :=
  match c.mids, p.mids, q.mids with
  | [mc], [mp], [mq] => c.head == p.head && mp.2.2 == q.head && mq.2.2 == mc.2.2
  | _, _, _ => false

/-- A consequent's and two antecedents' nouns chain where the three readings are binary, the consequent and the first
antecedent have the same first noun, the first antecedent's second noun is the second's first, and the second
antecedent's second noun is the consequent's second. -/
theorem chain_iff {c p q : BReading} :
    chain c p q = true ↔ ∃ mc mp mq, c.mids = [mc] ∧ p.mids = [mp] ∧ q.mids = [mq] ∧
      c.head = p.head ∧ mp.2.2 = q.head ∧ mq.2.2 = mc.2.2 := by
  unfold chain
  split
  · rename_i mc mp mq hc hp hq
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨mc, mp, mq, hc, hp, hq, h1, h2, h3⟩
    · rintro ⟨mc', mp', mq', hc', hp', hq', h1, h2, h3⟩
      rw [hc, List.cons.injEq] at hc'
      rw [hp, List.cons.injEq] at hp'
      rw [hq, List.cons.injEq] at hq'
      obtain ⟨rfl, -⟩ := hc'
      obtain ⟨rfl, -⟩ := hp'
      obtain ⟨rfl, -⟩ := hq'
      exact ⟨⟨h1, h2⟩, h3⟩
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨mc, mp, mq, hc, hp, hq, -⟩
    exact hn mc mp mq hc hp hq

/-- Each sentence declaring a fact type, with or without alternates: the fact type's name and whether the sentence
declares it derived. -/
def declsOf (objs : List Verbalization.Obj) : List (String × Bool) :=
  objs.filterMap fun o => match o with
    | .factType r d => (ftKey objs r).map (·, d)
    | .readings r _ d => (ftKey objs r).map (·, d)
    | _ => none

/-- Whether a fact type is declared derived only: some sentence declares it derived and none declares it asserted. A
sentence declares the fact type its first reading names (ftKey), whatever alternates it lists. -/
def derivedOnlyIn (dk : List (String × Bool)) (k : String) : Bool := dk.contains (k, true) && !dk.contains (k, false)

/-- Whether the fact type a reading says, as the reading it is declared in or as an alternate, is declared derived
only. -/
def derivedOnly (objs : List Verbalization.Obj) (c : BReading) : Bool :=
  match Join.resolve objs c with
  | some (k, _) => derivedOnlyIn (declsOf objs) k
  | none => false

/-- A fact type's declarations: each sentence whose first reading is named by it (ftKey), with whether the sentence
declares it derived. -/
theorem mem_decls {objs : List Verbalization.Obj} {k : String} {d : Bool} :
    (k, d) ∈ declsOf objs ↔ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r d ∈ objs ∨
      ∃ as, Verbalization.Obj.readings r as d ∈ objs) := by
  unfold declsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, he⟩
    split at he
    · obtain ⟨k', hk, he'⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact ⟨_, hk, Or.inl ho⟩
    · obtain ⟨k', hk, he'⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact ⟨_, hk, Or.inr ⟨_, ho⟩⟩
    · cases he
  · rintro ⟨r, hk, ho | ⟨as, ho⟩⟩
    · exact ⟨_, ho, by simp [hk]⟩
    · exact ⟨_, ho, by simp [hk]⟩

/-- A fact type is declared derived only where some sentence declaring it declares it derived and none declares it
asserted. -/
theorem derivedOnlyIn_iff {objs : List Verbalization.Obj} {k : String} :
    derivedOnlyIn (declsOf objs) k = true ↔
      (∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs)) ∧
      ¬ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r false ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as false ∈ objs) := by
  rw [← mem_decls, ← mem_decls]
  simp [derivedOnlyIn]

/-- The fact type a reading says is declared derived only where the reading names a fact type, as the reading it is
declared in or as an alternate, that is declared derived only. -/
theorem derivedOnly_iff {objs : List Verbalization.Obj} {c : BReading} :
    derivedOnly objs c = true ↔
      ∃ k pq, Join.resolve objs c = some (k, pq) ∧ derivedOnlyIn (declsOf objs) k = true := by
  unfold derivedOnly
  split
  · rename_i k pq hres
    constructor
    · intro h; exact ⟨k, pq, hres, h⟩
    · rintro ⟨k', pq', hres', h⟩
      rw [hres] at hres'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
      exact h
  · rename_i hres
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨k, pq, h, -⟩
    rw [hres] at h
    cases h

/-- Whether a fact type is declared derived: some sentence declares it derived, whether or not another declares it
asserted. One declared both is semiderived: its facts are those asserted and those its rules derive. -/
def derivedIn (dk : List (String × Bool)) (k : String) : Bool := dk.contains (k, true)

/-- Whether the fact type a reading says, as the reading it is declared in or as an alternate, is declared derived. -/
def derived (objs : List Verbalization.Obj) (c : BReading) : Bool :=
  match Join.resolve objs c with
  | some (k, _) => derivedIn (declsOf objs) k
  | none => false

/-- A fact type is declared derived where some sentence declaring it declares it derived. -/
theorem derivedIn_iff {objs : List Verbalization.Obj} {k : String} :
    derivedIn (declsOf objs) k = true ↔
      ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs) := by
  rw [← mem_decls]
  simp [derivedIn]

/-- The fact type a reading says is declared derived where the reading names a fact type, as the reading it is declared
in or as an alternate, that is declared derived. -/
theorem derived_iff {objs : List Verbalization.Obj} {c : BReading} :
    derived objs c = true ↔ ∃ k pq, Join.resolve objs c = some (k, pq) ∧ derivedIn (declsOf objs) k = true := by
  unfold derived
  split
  · rename_i k pq hres
    constructor
    · intro h; exact ⟨k, pq, hres, h⟩
    · rintro ⟨k', pq', hres', h⟩
      rw [hres] at hres'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
      exact h
  · rename_i hres
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨k, pq, h, -⟩
    rw [hres] at h
    cases h

/-- Whether a fact type is declared asserted only: some sentence declares it asserted and none declares it derived. -/
def assertedOnlyIn (dk : List (String × Bool)) (k : String) : Bool := dk.contains (k, false) && !dk.contains (k, true)

/-- Whether the fact type a reading says, as the reading it is declared in or as an alternate, is declared asserted
only. -/
def assertedOnly (objs : List Verbalization.Obj) (c : BReading) : Bool :=
  match Join.resolve objs c with
  | some (k, _) => assertedOnlyIn (declsOf objs) k
  | none => false

/-- A fact type is declared asserted only where a sentence declaring it declares it asserted and none declares it
derived. -/
theorem assertedOnlyIn_iff {objs : List Verbalization.Obj} {k : String} :
    assertedOnlyIn (declsOf objs) k = true ↔
      (∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r false ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as false ∈ objs)) ∧
      ¬ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs) := by
  rw [← mem_decls, ← mem_decls]
  simp [assertedOnlyIn]

/-- The fact type a reading says is declared asserted only where the reading names a fact type, as the reading it is
declared in or as an alternate, that is declared asserted only. -/
theorem assertedOnly_iff {objs : List Verbalization.Obj} {c : BReading} :
    assertedOnly objs c = true ↔
      ∃ k pq, Join.resolve objs c = some (k, pq) ∧ assertedOnlyIn (declsOf objs) k = true := by
  unfold assertedOnly
  split
  · rename_i k pq hres
    constructor
    · intro h; exact ⟨k, pq, hres, h⟩
    · rintro ⟨k', pq', hres', h⟩
      rw [hres] at hres'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hres')
      exact h
  · rename_i hres
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨k, pq, h, -⟩
    rw [hres] at h
    cases h

/-- A compiled join the core's round runs: no leg over an object type's population, which a population holds no facts
of (Join.typeKey); its comparisons are tests on the rows the legs join (JoinForm.passF). Each other leg reads a
declared fact type with one argument for each of its roles, at whatever arity it is declared, and the consequent
derives facts of its fact type's arity; a fact of another arity in the population matches no such leg, and BinOn asks
the arity only of the fact types a constraint covers. -/
def roundJoin (r : Join.JRule) : Bool :=
  r.legs.all fun l => !l.ft.startsWith "OT "

/-- Whether a condition mentions each variable of a rule's consequent: a leg, said or denied, or a comparison. A
sentence whose consequent names what no condition mentions derives no fact, since a datalog rule's head has no variable
its body lacks (Halpin 2010, section 2): it says that some such fact is there, which is a constraint. -/
def grounded (r : Join.JRule) : Bool :=
  (Join.vars r.out).all fun i => r.legs.any (fun l => (Join.vars l.args).contains i) ||
    r.cmps.any fun c => (Join.vars [c.a, c.b]).contains i

/-- A name begins with `"OT "` exactly where it is an object type's population (Join.typeKey). -/
theorem startsWith_typeKey {s : String} : s.startsWith "OT " = true ↔ ∃ n, s = Join.typeKey n := by
  constructor
  · intro h
    have h' : "OT ".toList <+: s.toList := String.startsWith_string_iff.mp h
    obtain ⟨t, ht⟩ := h'
    refine ⟨[String.ofList t], ?_⟩
    apply String.toList_inj.mp
    simp [Join.typeKey, String.intercalate_singleton, ← ht]
  · rintro ⟨n, rfl⟩
    apply String.startsWith_string_iff.mpr
    simp [Join.typeKey]

/-- The core's round runs a join none of whose legs reads an object type's population. -/
theorem roundJoin_iff {r : Join.JRule} :
    roundJoin r = true ↔ ∀ l ∈ r.legs, ∀ n, l.ft ≠ Join.typeKey n := by
  simp only [roundJoin, List.all_eq_true, Bool.not_eq_true']
  apply forall_congr'
  intro l
  apply imp_congr_right
  intro _
  rw [← Bool.not_eq_true, startsWith_typeKey]
  simp only [not_exists]

/-- `A q C if A p B and B r C`, each reading's terms placed in the order of the reading its fact type is declared
in: Join.chainJ, where every reading is the declared one. -/
def chainA (kp : String) (pp : Option (List Nat × List Nat)) (kq : String) (pq : Option (List Nat × List Nat))
    (kc : String) (pc : Option (List Nat × List Nat)) : Join.JRule :=
  { head := kc, out := Join.placed pc [.var 0, .var 2],
    legs := [⟨kp, Join.placed pp [.var 0, .var 1], false⟩, ⟨kq, Join.placed pq [.var 1, .var 2], false⟩] }

/-- Over readings each the one its fact type is declared in, the chained rule is Join.chainJ, whose derivation is the
join of the two fact types (Join.chain_derive). -/
theorem chainA_primary (kp kq kc : String) : chainA kp none kq none kc none = Join.chainJ kp kq kc := rfl

/-- The values of a binary reading's terms, placed in its fact type's order. -/
def placedV (pq : Option (List Nat × List Nat)) (vs : List String) : List String :=
  match pq with
  | none => vs
  | some (_, q) => Join.toPrim q vs

/-- A binary reading's placement: none, or a pair of inverse permutations of two positions. -/
def BinPlaced (pq : Option (List Nat × List Nat)) : Prop := ∀ p q, pq = some (p, q) → Join.permB 2 p q = true

/-- Inverse permutations of two positions are both the identity or both the swap. -/
theorem permB_two {p q : List Nat} (h : Join.permB 2 p q = true) :
    (p = [0, 1] ∧ q = [0, 1]) ∨ (p = [1, 0] ∧ q = [1, 0]) := by
  obtain ⟨hp, hq, h1, h2⟩ := Join.permB_spec h
  obtain ⟨p0, p1, rfl⟩ := pair_of_length_two hp
  obtain ⟨q0, q1, rfl⟩ := pair_of_length_two hq
  have f0 := h2 0 (by simp)
  have f1 := h2 1 (by simp)
  have g0 := h1 0 (by simp)
  have g1 := h1 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at f0 f1 g0 g1
  have l0 := Join.lt_of_getElem?_some f0
  have l1 := Join.lt_of_getElem?_some f1
  have m0 := Join.lt_of_getElem?_some g0
  have m1 := Join.lt_of_getElem?_some g1
  simp only [List.length_cons, List.length_nil] at l0 l1 m0 m1
  rcases (by omega : q0 = 0 ∨ q0 = 1) with rfl | rfl <;>
    rcases (by omega : q1 = 0 ∨ q1 = 1) with rfl | rfl <;>
    rcases (by omega : p0 = 0 ∨ p0 = 1) with rfl | rfl <;>
    rcases (by omega : p1 = 0 ∨ p1 = 1) with rfl | rfl <;> simp_all

theorem placed_two {pq : Option (List Nat × List Nat)} (h : BinPlaced pq) (x y : Join.Arg) :
    Join.placed pq [x, y] = [x, y] ∨ Join.placed pq [x, y] = [y, x] := by
  match pq, h with
  | none, _ => exact Or.inl rfl
  | some (p, q), h =>
    rcases permB_two (h p q rfl) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      simp [Join.placed, Join.toPrim]
    · right
      simp [Join.placed, Join.toPrim]

theorem map_ev_placed {pq : Option (List Nat × List Nat)} (h : BinPlaced pq) (σ : Nat → String) (x y : Join.Arg) :
    (Join.placed pq [x, y]).map (Join.ev σ) = placedV pq [Join.ev σ x, Join.ev σ y] := by
  match pq, h with
  | none, _ => rfl
  | some (p, q), h =>
    rcases permB_two (h p q rfl) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Join.placed, Join.toPrim, placedV]

theorem vars_placed {pq : Option (List Nat × List Nat)} (h : BinPlaced pq) (x y : Nat) (i : Nat) :
    i ∈ Join.vars (Join.placed pq [.var x, .var y]) ↔ i = x ∨ i = y := by
  rcases placed_two h (.var x) (.var y) with e | e <;> rw [e] <;> simp [Join.vars] <;> omega

/-- `A q C if A p B and B r C`, each reading said in any of its fact type's readings: for each b joining an a and a c,
the two antecedents' facts and the consequent's, each placed in its fact type's order. -/
theorem chainA_derive {P : List Fact} {kp kq kc : String} {pp pq pc : Option (List Nat × List Nat)}
    (hpp : BinPlaced pp) (hpq : BinPlaced pq) (hpc : BinPlaced pc) (f : Fact) :
    f ∈ Join.derive P (chainA kp pp kq pq kc pc) ↔
      ∃ a b c, (kp, placedV pp [a, b]) ∈ P ∧ (kq, placedV pq [b, c]) ∈ P ∧ f = (kc, placedV pc [a, c]) := by
  have hpos : Join.Positive (chainA kp pp kq pq kc pc) := by
    intro l hl
    simp only [chainA, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> rfl
  have hsafe : Join.Safe (chainA kp pp kq pq kc pc) := by
    refine ⟨?_, by simp [chainA]⟩
    intro i hi
    have hi' : i = 0 ∨ i = 2 := (vars_placed hpc 0 2 i).mp (by simpa [chainA] using hi)
    rcases hi' with rfl | rfl
    · exact ⟨⟨kp, Join.placed pp [.var 0, .var 1], false⟩, by simp [chainA], (vars_placed hpp 0 1 0).mpr (by simp)⟩
    · exact ⟨⟨kq, Join.placed pq [.var 1, .var 2], false⟩, by simp [chainA], (vars_placed hpq 1 2 2).mpr (by simp)⟩
  rw [Join.mem_derive hpos hsafe]
  simp only [chainA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies,
    implies_true, true_and, map_ev_placed hpp, map_ev_placed hpq, map_ev_placed hpc, Join.ev]
  constructor
  · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
    exact ⟨σ 0, σ 1, σ 2, h1, h2, rfl⟩
  · rintro ⟨a, b, c, h1, h2, rfl⟩
    exact ⟨fun i => if i = 0 then a else if i = 1 then b else c, ⟨by simpa using h1, by simpa using h2⟩, by simp⟩

/-- A chained rule's readings are binary. -/
theorem chain_binary {c p q : BReading} (h : chain c p q = true) :
    (Join.nounsOf c).length = 2 ∧ (Join.nounsOf p).length = 2 ∧ (Join.nounsOf q).length = 2 := by
  unfold chain at h
  split at h
  · simp_all [Join.nounsOf]
  · cases h

/-- A rule over bare nouns, `A q C if A p B and B r C` or `A q C if B r C and A p B`, as a join of the fact types its
readings say, where its consequent is declared derived. -/
def chainRule (objs : List Verbalization.Obj) (c p q : BReading) : List Join.JRule :=
  match Join.resolve objs c, Join.resolve objs p, Join.resolve objs q with
  | some (kc, pc), some (kp, pp), some (kq, pq) =>
    if derivedIn (declsOf objs) kc then
      if chain c p q then [chainA kp pp kq pq kc pc] else if chain c q p then [chainA kq pq kp pp kc pc] else []
    else []
  | _, _, _ => []

/-- A rule over bare nouns whose three readings name fact types, the consequent's declared derived, compiles to the
chained rule where its nouns chain, in either order of its antecedents, and to none where they do not. -/
theorem chainRule_of {objs : List Verbalization.Obj} {c p q : BReading} {kc kp kq : String}
    {pc pp pq : Option (List Nat × List Nat)} (hc : Join.resolve objs c = some (kc, pc))
    (hp : Join.resolve objs p = some (kp, pp)) (hq : Join.resolve objs q = some (kq, pq))
    (hd : derivedIn (declsOf objs) kc = true) :
    chainRule objs c p q = if chain c p q then [chainA kp pp kq pq kc pc]
      else if chain c q p then [chainA kq pq kp pp kc pc] else [] := by
  simp only [chainRule, hc, hp, hq, hd, ite_true]

/-- A chained rule derives a binary fact type. -/
theorem chainRule_out (objs : List Verbalization.Obj) (c p q : BReading) :
    ∀ r ∈ chainRule objs c p q, r.out.length = 2 := by
  intro r hr
  unfold chainRule at hr
  rcases hc : Join.resolve objs c with _ | ⟨kc, pc⟩
  · simp [hc] at hr
  rcases hp : Join.resolve objs p with _ | ⟨kp, pp⟩
  · simp [hc, hp] at hr
  rcases hq : Join.resolve objs q with _ | ⟨kq, pq⟩
  · simp [hc, hp, hq] at hr
  simp only [hc, hp, hq] at hr
  split at hr
  · split at hr
    · rename_i hch
      simp only [List.mem_singleton] at hr
      subst hr
      exact (placed_length hc [.var 0, .var 2] (by simp [(chain_binary hch).1])).trans (chain_binary hch).1
    · split at hr
      · rename_i hch
        simp only [List.mem_singleton] at hr
        subst hr
        exact (placed_length hc [.var 0, .var 2] (by simp [(chain_binary hch).1])).trans (chain_binary hch).1
      · simp at hr
  · simp at hr

/-- A chained rule's legs are said. -/
theorem chainRule_said {objs : List Verbalization.Obj} {c p q : BReading} {r : Join.JRule}
    (hr : r ∈ chainRule objs c p q) : ∀ l ∈ r.legs, l.neg = false := by
  intro l hl
  unfold chainRule at hr
  rcases hc : Join.resolve objs c with _ | ⟨kc, pc⟩
  · simp [hc] at hr
  rcases hp : Join.resolve objs p with _ | ⟨kp, pp⟩
  · simp [hc, hp] at hr
  rcases hq : Join.resolve objs q with _ | ⟨kq, pq⟩
  · simp [hc, hp, hq] at hr
  simp only [hc, hp, hq] at hr
  split at hr
  · split at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      simp only [chainA, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl
    · split at hr
      · simp only [List.mem_singleton] at hr
        subst hr
        simp only [chainA, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> rfl
      · simp at hr
  · simp at hr

theorem resolve_binPlaced {objs : List Verbalization.Obj} {r : BReading} {k : String}
    {pq : Option (List Nat × List Nat)} (h : Join.resolve objs r = some (k, pq)) (hr : (Join.nounsOf r).length = 2) :
    BinPlaced pq := by
  intro p q e
  subst e
  obtain ⟨prim, -, hp⟩ := resolve_alt h
  have hb := Join.permOf_permB hp
  rwa [← (permOf_length hp).2.2, hr] at hb

/-- A chained rule derives the join of the two fact types its antecedents say, chained as its nouns chain: for each b
joining an a and a d, each antecedent's fact said in its reading's order and the consequent's, each placed in its fact
type's order. -/
theorem chainRule_derive {objs : List Verbalization.Obj} {c p q : BReading} {r : Join.JRule}
    (hr : r ∈ chainRule objs c p q) :
    ∃ (x y : BReading) (kx ky kc : String) (px py pc : Option (List Nat × List Nat)),
      ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ∧ chain c x y = true ∧
      Join.resolve objs x = some (kx, px) ∧ Join.resolve objs y = some (ky, py) ∧
      Join.resolve objs c = some (kc, pc) ∧ derivedIn (declsOf objs) kc = true ∧
      ∀ (P : List Fact) (f : Fact), f ∈ Join.derive P r ↔
        ∃ a b d, (kx, placedV px [a, b]) ∈ P ∧ (ky, placedV py [b, d]) ∈ P ∧ f = (kc, placedV pc [a, d]) := by
  unfold chainRule at hr
  rcases hc : Join.resolve objs c with _ | ⟨kc, pc⟩
  · simp [hc] at hr
  rcases hp : Join.resolve objs p with _ | ⟨kp, pp⟩
  · simp [hc, hp] at hr
  rcases hq : Join.resolve objs q with _ | ⟨kq, pq⟩
  · simp [hc, hp, hq] at hr
  simp only [hc, hp, hq] at hr
  split at hr
  · rename_i hd
    split at hr
    · rename_i hch
      simp only [List.mem_singleton] at hr
      subst hr
      obtain ⟨l1, l2, l3⟩ := chain_binary hch
      exact ⟨p, q, kp, kq, kc, pp, pq, pc, Or.inl ⟨rfl, rfl⟩, hch, hp, hq, rfl, hd,
        fun P f => chainA_derive (resolve_binPlaced hp l2) (resolve_binPlaced hq l3) (resolve_binPlaced hc l1) f⟩
    · split at hr
      · rename_i hch
        simp only [List.mem_singleton] at hr
        subst hr
        obtain ⟨l1, l2, l3⟩ := chain_binary hch
        exact ⟨q, p, kq, kp, kc, pq, pp, pc, Or.inr ⟨rfl, rfl⟩, hch, hq, hp, rfl, hd,
          fun P f => chainA_derive (resolve_binPlaced hq l2) (resolve_binPlaced hp l3) (resolve_binPlaced hc l1) f⟩
      · simp at hr
  · simp at hr

/-! ### A variable no said leg binds: read from its noun's population -/

/-- The variables a join's said legs bind. -/
def saidVars (r : Join.JRule) : List Nat := (r.legs.filter fun l => !l.neg).flatMap fun l => Join.vars l.args

/-- A variable is a said leg's exactly where some said leg's arguments hold it. -/
theorem mem_saidVars {r : Join.JRule} {i : Nat} :
    i ∈ saidVars r ↔ ∃ l ∈ r.legs, l.neg = false ∧ i ∈ Join.vars l.args := by
  simp [saidVars, List.mem_flatMap, List.mem_filter, and_assoc]

/-- The variables of a join's consequent and of its comparisons that no said leg binds, each once. -/
def freeVars (r : Join.JRule) : List Nat :=
  ((Join.vars r.out ++ r.cmps.flatMap fun c => Join.vars [c.a, c.b]).filter fun i => !(saidVars r).contains i).eraseDups

/-- One more than the greatest of a list of numbers, and zero for none. -/
def supOf : List Nat → Nat
  | [] => 0
  | i :: is => max (i + 1) (supOf is)

/-- A variable no part of a join reads: one more than each its consequent, its legs and its comparisons read. -/
def freshOf (r : Join.JRule) : Nat :=
  supOf (Join.vars r.out ++ r.legs.flatMap (fun l => Join.vars l.args) ++ r.cmps.flatMap fun c => Join.vars [c.a, c.b])

/-- A pattern's argument for the variable i: its variable 0 is i, each other variable p + 1 is fr + p, and a value is
itself. -/
def popArg (fr i : Nat) : Join.Arg → Join.Arg
  | .var 0 => .var i
  | .var (p + 1) => .var (fr + p)
  | .val v => .val v

/-- A said leg binding the variable i by a pattern l, a leg whose variable 0 is the one it binds: i there, and each
other variable of l numbered from fr on. -/
def popLeg (fr i : Nat) (l : Join.Leg) : Join.Leg := { ft := l.ft, args := l.args.map (popArg fr i), neg := false }

/-- Each choice of a leg binding each of the variables is in turn: for a variable i, a leg by each pattern its noun nf i
is read from (pr), its other variables numbered from fr on, the next variable's from after them. -/
def popChoices (nf : Nat → Words) (pr : Words → List Join.Leg) : List Nat → Nat → List (List Join.Leg)
  | [], _ => [[]]
  | i :: is, fr => (pr (nf i)).flatMap fun l =>
      (popChoices nf pr is (fr + supOf (Join.vars l.args))).map (popLeg fr i l :: ·)

/-- A join with each variable of its consequent and its comparisons that no said leg binds read from its noun's
population: a join for each choice of a pattern the noun is read from for each such variable (popChoices), those legs
said after the join's said legs and before its denied ones, their other variables read by no other leg. -/
def bindPop (nf : Nat → Words) (pr : Words → List Join.Leg) (r : Join.JRule) : List Join.JRule :=
  (popChoices nf pr (freeVars r) (freshOf r)).map fun ls =>
    { r with legs := r.legs.filter (!·.neg) ++ ls ++ r.legs.filter (·.neg) }

/-- The noun of a bound rule's variable i, over the subtype pairs sp: that of its i-th key (Join.keysOf), the variable
each of its terms is through the subtype links its atoms say. -/
def varNounIn (sp : List (Words × Words)) (atoms : List Verbalization.Atom) (i : Nat) : Words :=
  ((Join.keysOf (Join.linksIn sp atoms) atoms).getD i ([], none)).1

theorem popChoices_said {nf : Nat → Words} {pr : Words → List Join.Leg} :
    ∀ {is : List Nat} {fr : Nat} {ls : List Join.Leg}, ls ∈ popChoices nf pr is fr → ∀ l ∈ ls, l.neg = false
  | [], fr, ls, h => by
    simp only [popChoices, List.mem_singleton] at h
    subst h
    simp
  | i :: is, fr, ls, h => by
    simp only [popChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨kjn, -, ls', hls', rfl⟩ := h
    intro l hl
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · rfl
    · exact popChoices_said hls' l hl

theorem popLeg_var {fr i : Nat} {l : Join.Leg} (h : 0 ∈ Join.vars l.args) : i ∈ Join.vars (popLeg fr i l).args := by
  simp only [Join.vars, List.mem_filterMap] at h
  obtain ⟨a, ha, he⟩ := h
  simp only [popLeg, Join.vars, List.mem_filterMap, List.mem_map]
  refine ⟨.var i, ⟨a, ha, ?_⟩, rfl⟩
  cases a with
  | var p => cases he; rfl
  | val v => cases he

/-- Each variable a choice of legs binds is an argument of one of them, where each pattern read holds the variable it
binds. -/
theorem popChoices_binds {nf : Nat → Words} {pr : Words → List Join.Leg}
    (hpr : ∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) :
    ∀ {is : List Nat} {fr : Nat} {ls : List Join.Leg}, ls ∈ popChoices nf pr is fr →
      ∀ i ∈ is, ∃ l ∈ ls, i ∈ Join.vars l.args
  | [], _, _, _, i, hi => by simp at hi
  | i' :: is, fr, ls, h, i, hi => by
    simp only [popChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨kjn, hk, ls', hls', rfl⟩ := h
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact ⟨_, List.mem_cons_self, popLeg_var (hpr _ _ hk)⟩
    · obtain ⟨l, hl, hv⟩ := popChoices_binds hpr hls' i hi
      exact ⟨l, List.mem_cons_of_mem _ hl, hv⟩

/-- The legs of a join bindPop gives: the join's said legs, the legs that bind, the join's denied legs. -/
theorem bindPop_legs {nf : Nat → Words} {pr : Words → List Join.Leg} {r r' : Join.JRule}
    (h : r' ∈ bindPop nf pr r) : ∃ ls ∈ popChoices nf pr (freeVars r) (freshOf r),
      r' = { r with legs := r.legs.filter (!·.neg) ++ ls ++ r.legs.filter (·.neg) } := by
  simp only [bindPop, List.mem_map] at h
  obtain ⟨ls, hls, rfl⟩ := h
  exact ⟨ls, hls, rfl⟩

/-- A join bindPop gives lists its said legs first. -/
theorem bindPop_saidFirst {nf : Nat → Words} {pr : Words → List Join.Leg} {r r' : Join.JRule}
    (h : r' ∈ bindPop nf pr r) : Join.saidFirst r'.legs = r'.legs := by
  obtain ⟨ls, hls, rfl⟩ := bindPop_legs h
  have hs := popChoices_said hls
  have h1 : ls.filter (!·.neg) = ls := List.filter_eq_self.mpr fun l hl => by simp [hs l hl]
  have h2 : ls.filter (·.neg) = [] := List.filter_eq_nil_iff.mpr fun l hl => by simp [hs l hl]
  have hf : ∀ legs : List Join.Leg, legs.filter (fun _ => false) = [] := fun _ =>
    List.filter_eq_nil_iff.mpr fun _ _ => by simp
  simp [Join.saidFirst, List.filter_append, List.filter_filter, h1, h2, hf]

/-- The said legs of each join bindPop gives bind every variable its consequent and its comparisons read, where each
role a noun is read from is one of its fact type's. -/
theorem bindPop_bound {nf : Nat → Words} {pr : Words → List Join.Leg}
    (hpr : ∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) {r r' : Join.JRule} (h : r' ∈ bindPop nf pr r) :
    freeVars r' = [] := by
  obtain ⟨ls, hls, rfl⟩ := bindPop_legs h
  have hs := popChoices_said hls
  have hb := popChoices_binds hpr hls
  unfold freeVars
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x hx
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem]
    rw [mem_saidVars]
    by_cases hsx : x ∈ saidVars r
    · obtain ⟨l, hl, hn, hv⟩ := mem_saidVars.mp hsx
      exact ⟨l, by simp [List.mem_filter, hl, hn], hn, hv⟩
    · have hfx : x ∈ freeVars r := by
        unfold freeVars
        exact List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hx, by simpa using hsx⟩)
      obtain ⟨l, hl, hv⟩ := hb x hfx
      exact ⟨l, by simp [hl], hs l hl, hv⟩

/-- Each number of a list is below supOf of it. -/
theorem lt_supOf : ∀ {xs : List Nat} {i : Nat}, i ∈ xs → i < supOf xs
  | i' :: is, i, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (lt_supOf h) (Nat.le_max_right _ _)

/-- Each variable a join reads, in its consequent, its legs or its comparisons, is below freshOf. -/
theorem lt_freshOf {r : Join.JRule} {i : Nat}
    (h : i ∈ Join.vars r.out ∨ (∃ l ∈ r.legs, i ∈ Join.vars l.args) ∨ ∃ c ∈ r.cmps, i ∈ Join.vars [c.a, c.b]) :
    i < freshOf r := by
  apply lt_supOf
  simp only [List.mem_append, List.mem_flatMap]
  rcases h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- A variable is free in a join where its consequent or a comparison reads it and no said leg binds it. -/
theorem mem_freeVars {r : Join.JRule} {i : Nat} :
    i ∈ freeVars r ↔ (i ∈ Join.vars r.out ∨ ∃ c ∈ r.cmps, i ∈ Join.vars [c.a, c.b]) ∧ i ∉ saidVars r := by
  unfold freeVars
  rw [List.mem_eraseDups, List.mem_filter]
  simp [List.mem_append, List.mem_flatMap]

/-- Arguments read alike under two assignments agreeing on their variables. -/
theorem map_ev_congr {σ τ : Nat → String} {as : List Join.Arg} (h : ∀ i ∈ Join.vars as, σ i = τ i) :
    as.map (Join.ev σ) = as.map (Join.ev τ) := by
  apply List.map_congr_left
  intro a ha
  cases a with
  | var i => exact h i (by simp [Join.vars]; exact ⟨_, ha, rfl⟩)
  | val c => rfl

/-- A binding leg's arguments under an assignment: the pattern's under the one that gives its variable 0 the bound
variable's value and each other variable p + 1 the value of fr + p. -/
theorem popLeg_args {σ : Nat → String} {fr i : Nat} {l : Join.Leg} :
    (popLeg fr i l).args.map (Join.ev σ) =
      l.args.map (Join.ev fun | 0 => σ i | p + 1 => σ (fr + p)) := by
  simp only [popLeg, List.map_map]
  apply List.map_congr_left
  intro a _
  match a with
  | .var 0 => rfl
  | .var (p + 1) => rfl
  | .val v => rfl

/-- A binding leg's variables: the one it binds, and those numbered from fr, as many as its pattern holds. -/
theorem popLeg_vars {fr i x : Nat} {l : Join.Leg} (h : x ∈ Join.vars (popLeg fr i l).args) :
    x = i ∨ fr ≤ x ∧ x < fr + supOf (Join.vars l.args) := by
  simp only [popLeg, Join.vars, List.mem_filterMap, List.mem_map] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := h
  match a with
  | .var 0 => cases he; exact Or.inl rfl
  | .var (p + 1) =>
    cases he
    have := lt_supOf (xs := Join.vars l.args) (i := p + 1) (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
    exact Or.inr ⟨by omega, by omega⟩
  | .val v => cases he

/-- Each variable of a choice of legs is one of the variables it binds or one numbered from fr on. -/
theorem popChoices_vars {nf : Nat → Words} {pr : Words → List Join.Leg} :
    ∀ {is : List Nat} {fr : Nat} {ls : List Join.Leg}, ls ∈ popChoices nf pr is fr →
      ∀ l ∈ ls, ∀ x ∈ Join.vars l.args, x ∈ is ∨ fr ≤ x
  | [], fr, ls, h, l, hl, x, hx => by
    simp only [popChoices, List.mem_singleton] at h
    subst h
    simp at hl
  | i :: is, fr, ls, h, l, hl, x, hx => by
    simp only [popChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨kjn, -, ls', hls', rfl⟩ := h
    simp only [List.mem_cons] at hl
    rcases hl with rfl | hl
    · rcases popLeg_vars hx with rfl | ⟨h1, -⟩
      · exact Or.inl List.mem_cons_self
      · exact Or.inr h1
    · rcases popChoices_vars hls' l hl x hx with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (by omega)

/-- A choice of legs, each a fact under σ, puts each variable it binds in its noun's population: some fact matches a
pattern the noun is read from, σ's value of it at the pattern's variable 0. -/
theorem popChoices_sound {nf : Nat → Words} {pr : Words → List Join.Leg} {P : List Fact} {σ : Nat → String} :
    ∀ {is : List Nat} {fr : Nat} {ls : List Join.Leg}, ls ∈ popChoices nf pr is fr →
      (∀ l ∈ ls, (l.ft, l.args.map (Join.ev σ)) ∈ P) →
      ∀ i ∈ is, ∃ p ∈ pr (nf i), ∃ τ : Nat → String, τ 0 = σ i ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P
  | [], _, _, _, _, i, hi => by simp at hi
  | i' :: is, fr, ls, h, hP, i, hi => by
    simp only [popChoices, List.mem_flatMap, List.mem_map] at h
    obtain ⟨p, hk, ls', hls', rfl⟩ := h
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · have hf := hP _ List.mem_cons_self
      rw [popLeg_args] at hf
      exact ⟨p, hk, _, rfl, hf⟩
    · exact popChoices_sound hls' (fun l hl => hP l (List.mem_cons_of_mem _ hl)) i hi

/-- Where each variable of is, all below fr, is in its noun's population under σ, some choice of legs is facts under an
assignment agreeing with σ below fr. -/
theorem popChoices_complete {nf : Nat → Words} {pr : Words → List Join.Leg} {P : List Fact} :
    ∀ {is : List Nat} {fr : Nat} {σ : Nat → String}, (∀ i ∈ is, i < fr) →
      (∀ i ∈ is, ∃ p ∈ pr (nf i), ∃ τ : Nat → String, τ 0 = σ i ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P) →
      ∃ ls ∈ popChoices nf pr is fr, ∃ σ' : Nat → String, (∀ x < fr, σ' x = σ x) ∧
        ∀ l ∈ ls, (l.ft, l.args.map (Join.ev σ')) ∈ P
  | [], fr, σ, _, _ => ⟨[], by simp [popChoices], σ, fun _ _ => rfl, by simp⟩
  | i :: is, fr, σ, hlt, hw => by
    obtain ⟨p, hk, τ, hτ, hf⟩ := hw i List.mem_cons_self
    let n := supOf (Join.vars p.args)
    let σ1 : Nat → String := fun x => if fr ≤ x ∧ x < fr + n then τ (x - fr + 1) else σ x
    have hi : i < fr := hlt i List.mem_cons_self
    have h1 : ∀ x < fr, σ1 x = σ x := fun x hx => by simp [σ1]; intro h; omega
    obtain ⟨ls, hls, σ', hσ', hP⟩ := popChoices_complete (is := is) (fr := fr + n) (σ := σ1)
      (fun x hx => by have := hlt x (List.mem_cons_of_mem _ hx); omega)
      (fun x hx => by
        rw [h1 x (hlt x (List.mem_cons_of_mem _ hx))]
        exact hw x (List.mem_cons_of_mem _ hx))
    refine ⟨popLeg fr i p :: ls, ?_, σ', fun x hx => by rw [hσ' x (by omega), h1 x hx], ?_⟩
    · simp only [popChoices, List.mem_flatMap, List.mem_map]
      exact ⟨p, hk, ls, hls, rfl⟩
    · intro l hl
      simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · rw [popLeg_args]
        have he : p.args.map (Join.ev fun | 0 => σ' i | q + 1 => σ' (fr + q)) = p.args.map (Join.ev τ) := by
          apply map_ev_congr
          intro x hx
          have hn : x < n := lt_supOf hx
          match x with
          | 0 => show σ' i = τ 0; rw [hσ' i (by omega), h1 i hi, hτ]
          | q + 1 =>
            show σ' (fr + q) = τ (q + 1)
            rw [hσ' _ (by omega)]
            have hr : fr ≤ fr + q ∧ fr + q < fr + n := ⟨by omega, by omega⟩
            simp only [σ1, hr, and_self, ite_true]
            congr 1
            omega
        show (p.ft, _) ∈ P
        rw [he]
        exact hf
      · exact hP l hl

/-- What the joins bindPop gives derive, together: the consequent under each assignment that makes the join's said
legs facts, puts each variable of its consequent and its comparisons that no said leg binds in its noun's population
(some fact matches a pattern the noun is read from, its value at the variable the pattern binds), passes the
comparisons, and makes no denied leg a fact under any assignment agreeing with it on the said legs' variables and those.
-/
theorem mem_bindPop_derive {nf : Nat → Words} {pr : Words → List Join.Leg}
    (hpr : ∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) {P : List Fact} {r : Join.JRule} {said denied : List Join.Leg}
    (hl : r.legs = said ++ denied) (hs : ∀ l ∈ said, l.neg = false) (hd : ∀ l ∈ denied, l.neg = true) (f : Fact) :
    (∃ r' ∈ bindPop nf pr r, f ∈ Join.derive P r') ↔
      ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
        (∀ i ∈ freeVars r, ∃ p ∈ pr (nf i), ∃ τ : Nat → String, τ 0 = σ i ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P) ∧
        (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
          (∀ i ∈ freeVars r, τ i = σ i) → (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧
        (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
        f = (r.head, r.out.map (Join.ev σ)) := by
  have hsf : r.legs.filter (!·.neg) = said := by
    rw [hl, List.filter_append, List.filter_eq_self.mpr fun l h => by simp [hs l h],
      List.filter_eq_nil_iff.mpr fun l h => by simp [hd l h], List.append_nil]
  have hdf : r.legs.filter (·.neg) = denied := by
    rw [hl, List.filter_append, List.filter_eq_nil_iff.mpr fun l h => by simp [hs l h],
      List.filter_eq_self.mpr fun l h => by simp [hd l h], List.nil_append]
  have hlt : ∀ l ∈ r.legs, ∀ x ∈ Join.vars l.args, x < freshOf r :=
    fun l hl x hx => lt_freshOf (Or.inr (Or.inl ⟨l, hl, hx⟩))
  have hfree_lt : ∀ i ∈ freeVars r, i < freshOf r := by
    intro i hi
    rcases (mem_freeVars.mp hi).1 with h | h
    · exact lt_freshOf (Or.inl h)
    · exact lt_freshOf (Or.inr (Or.inr h))
  have hSF : ∀ ls ∈ popChoices nf pr (freeVars r) (freshOf r),
      SaidFirst { r with legs := said ++ ls ++ denied } (said ++ ls) denied := by
    intro ls hls
    refine ⟨rfl, ?_, hd, ?_, ?_⟩
    · intro l hl'
      rcases List.mem_append.mp hl' with h | h
      · exact hs l h
      · exact popChoices_said hls l h
    · intro i hi
      by_cases hsv : i ∈ saidVars r
      · obtain ⟨l, hl', hn, hv⟩ := mem_saidVars.mp hsv
        refine ⟨l, List.mem_append_left _ ?_, hv⟩
        rw [← hsf]
        exact List.mem_filter.mpr ⟨hl', by simp [hn]⟩
      · obtain ⟨l, hl', hv⟩ := popChoices_binds hpr hls i (mem_freeVars.mpr ⟨Or.inl hi, hsv⟩)
        exact ⟨l, List.mem_append_right _ hl', hv⟩
    · intro c hc i hi
      by_cases hsv : i ∈ saidVars r
      · obtain ⟨l, hl', hn, hv⟩ := mem_saidVars.mp hsv
        refine ⟨l, List.mem_append_left _ ?_, hv⟩
        rw [← hsf]
        exact List.mem_filter.mpr ⟨hl', by simp [hn]⟩
      · obtain ⟨l, hl', hv⟩ := popChoices_binds hpr hls i (mem_freeVars.mpr ⟨Or.inr ⟨c, hc, hi⟩, hsv⟩)
        exact ⟨l, List.mem_append_right _ hl', hv⟩
  have hmem : ∀ r', r' ∈ bindPop nf pr r ↔ ∃ ls ∈ popChoices nf pr (freeVars r) (freshOf r),
      r' = { r with legs := said ++ ls ++ denied } := by
    intro r'
    simp only [bindPop, List.mem_map, hsf, hdf]
    constructor
    · rintro ⟨ls, hls, rfl⟩; exact ⟨ls, hls, rfl⟩
    · rintro ⟨ls, hls, rfl⟩; exact ⟨ls, hls, rfl⟩
  constructor
  · rintro ⟨r', hr', hf⟩
    obtain ⟨ls, hls, rfl⟩ := (hmem r').mp hr'
    obtain ⟨σ, hP, hD, hC, rfl⟩ := (mem_derive_saidFirst (hSF ls hls) f).mp hf
    refine ⟨σ, fun l h => hP l (List.mem_append_left _ h),
      popChoices_sound hls (fun l h => hP l (List.mem_append_right _ h)), ?_, hC, rfl⟩
    intro l hl' τ hτs hτf
    let τ' : Nat → String := fun x => if x < freshOf r then τ x else σ x
    have hagree : ∀ l' ∈ said ++ ls, ∀ i ∈ Join.vars l'.args, τ' i = σ i := by
      intro l' hl'' i hi
      rcases List.mem_append.mp hl'' with h | h
      · have : i < freshOf r := hlt l' (by rw [hl]; exact List.mem_append_left _ h) i hi
        simp only [τ', ite_eq_left this]
        exact hτs l' h i hi
      · rcases popChoices_vars hls l' h i hi with h' | h'
        · simp only [τ', ite_eq_left (hfree_lt i h')]
          exact hτf i h'
        · simp only [τ', ite_eq_right (by omega : ¬ i < freshOf r)]
    have hn := hD l hl' τ' hagree
    have he : l.args.map (Join.ev τ') = l.args.map (Join.ev τ) := by
      apply map_ev_congr
      intro i hi
      simp only [τ', ite_eq_left (hlt l (by rw [hl]; exact List.mem_append_right _ hl') i hi)]
    rwa [he] at hn
  · rintro ⟨σ, hP, hW, hD, hC, rfl⟩
    obtain ⟨ls, hls, σ', hσ', hPls⟩ := popChoices_complete (nf := nf) (pr := pr) (P := P) hfree_lt hW
    refine ⟨_, (hmem _).mpr ⟨ls, hls, rfl⟩, (mem_derive_saidFirst (hSF ls hls) _).mpr ⟨σ', ?_, ?_, ?_, ?_⟩⟩
    · intro l hl'
      rcases List.mem_append.mp hl' with h | h
      · have he : l.args.map (Join.ev σ') = l.args.map (Join.ev σ) := map_ev_congr fun i hi =>
          hσ' i (hlt l (by rw [hl]; exact List.mem_append_left _ h) i hi)
        rw [he]
        exact hP l h
      · exact hPls l h
    · intro l hl' τ hτ
      apply hD l hl' τ
      · intro l' hl'' i hi
        rw [hτ l' (List.mem_append_left _ hl'') i hi]
        exact hσ' i (hlt l' (by rw [hl]; exact List.mem_append_left _ hl'') i hi)
      · intro i hi
        obtain ⟨l', hl'', hv⟩ := popChoices_binds hpr hls i hi
        rw [hτ l' (List.mem_append_right _ hl'') i hv]
        exact hσ' i (hfree_lt i hi)
    · intro c hc
      have ha : Join.ev σ' c.a = Join.ev σ c.a := by
        have := map_ev_congr (as := [c.a]) (σ := σ') (τ := σ) fun i hi =>
          hσ' i (lt_freshOf (Or.inr (Or.inr ⟨c, hc, Join.vars_pair hi⟩)))
        simpa using this
      have hb : Join.ev σ' c.b = Join.ev σ c.b := by
        have := map_ev_congr (as := [c.b]) (σ := σ') (τ := σ) fun i hi =>
          hσ' i (lt_freshOf (Or.inr (Or.inr ⟨c, hc, Join.vars_pair' hi⟩)))
        simpa using this
      rw [ha, hb]
      exact hC c hc
    · have he : r.out.map (Join.ev σ') = r.out.map (Join.ev σ) := map_ev_congr fun i hi =>
        hσ' i (lt_freshOf (Or.inl hi))
      simp [he]

/-! ### A variable a comparison gives its value -/

/-- What says an argument's value: a value itself, a variable the said legs bind itself, and any other variable what G
gives it. -/
def giverOf (said : List Nat) (G : List (Nat × Join.Arg)) : Join.Arg → Option Join.Arg
  | .val v => some (.val v)
  | .var j => if said.contains j then some (.var j) else G.lookup j

/-- A variable ok names that nothing says yet, with what says the argument y it is set equal to. -/
def giveOne (ok : Nat → Bool) (said : List Nat) (G : List (Nat × Join.Arg)) (x y : Join.Arg) :
    Option (Nat × Join.Arg) :=
  match x with
  | .var i => if ok i && (giverOf said G (.var i)).isNone then (giverOf said G y).map (i, ·) else none
  | .val _ => none

/-- The variable an equality gives its value, from either side of it. -/
def giveBy (ok : Nat → Bool) (said : List Nat) (G : List (Nat × Join.Arg)) (c : Join.Comp) :
    Option (Nat × Join.Arg) :=
  if c.op = .eq then (giveOne ok said G c.a c.b).orElse fun _ => giveOne ok said G c.b c.a else none

/-- The variables the comparisons cs give their values, one a round, for at most n rounds. -/
def givenBy (ok : Nat → Bool) (said : List Nat) (cs : List Join.Comp) :
    Nat → List (Nat × Join.Arg) → List (Nat × Join.Arg)
  | 0, G => G
  | n + 1, G => match cs.findSome? (giveBy ok said G) with
    | some g => givenBy ok said cs n (g :: G)
    | none => G

/-- The variables ok names that a join's equalities give their values, each with the value or the said legs' variable
it is: a rule may say its consequent's value equal to one its clauses bind. -/
def givenOf (ok : Nat → Bool) (r : Join.JRule) : List (Nat × Join.Arg) :=
  givenBy ok (saidVars r) r.cmps r.cmps.length []

/-- An argument with each given variable what it is given. -/
def setArg (G : List (Nat × Join.Arg)) : Join.Arg → Join.Arg
  | .var i => (G.lookup i).getD (.var i)
  | .val v => .val v

/-- A comparison with each given variable what it is given, or none where that says one argument equal to itself. -/
def setComp (G : List (Nat × Join.Arg)) (c : Join.Comp) : Option Join.Comp :=
  let c' := { c with a := setArg G c.a, b := setArg G c.b }
  if c.op = .eq ∧ c'.a = c'.b ∧ c' ≠ c then none else some c'

/-- A leg with each given variable what it is given. -/
def setLeg (G : List (Nat × Join.Arg)) (l : Join.Leg) : Join.Leg := { l with args := l.args.map (setArg G) }

/-- A join with each given variable what it is given. -/
def setGiven (G : List (Nat × Join.Arg)) (r : Join.JRule) : Join.JRule :=
  { r with out := r.out.map (setArg G), legs := r.legs.map (setLeg G), cmps := r.cmps.filterMap (setComp G) }

theorem lookup_cons_mem {G : List (Nat × Join.Arg)} {g : Nat × Join.Arg} {i : Nat} {a : Join.Arg}
    (h : (g :: G).lookup i = some a) : (i = g.1 ∧ a = g.2) ∨ G.lookup i = some a := by
  rw [List.lookup_cons] at h
  split at h
  · rename_i he
    exact Or.inl ⟨by simpa using he, (Option.some.inj h).symm⟩
  · exact Or.inr h

theorem lookup_cons_some {G : List (Nat × Join.Arg)} {g : Nat × Join.Arg} {i : Nat}
    (h : (G.lookup i).isSome = true) : ((g :: G).lookup i).isSome = true := by
  rw [List.lookup_cons]
  split
  · rfl
  · exact h

theorem giverOf_cons {said : List Nat} {G : List (Nat × Join.Arg)} {g : Nat × Join.Arg} {x : Join.Arg}
    (h : (giverOf said G x).isSome = true) : (giverOf said (g :: G) x).isSome = true := by
  cases x with
  | val v => rfl
  | var j =>
    simp only [giverOf] at h ⊢
    split at h
    · rename_i hs; rw [ite_eq_left hs]; rfl
    · rename_i hs; rw [ite_eq_right hs]; exact lookup_cons_some h

/-- What an equality gives: a variable ok names, unsaid and not given yet, on one side, and what says the other. -/
theorem giveBy_some {ok : Nat → Bool} {said : List Nat} {G : List (Nat × Join.Arg)} {c : Join.Comp} {i : Nat}
    {a : Join.Arg} (h : giveBy ok said G c = some (i, a)) :
    c.op = .eq ∧ ok i = true ∧ giverOf said G (.var i) = none ∧
      ((c.a = .var i ∧ giverOf said G c.b = some a) ∨ (c.b = .var i ∧ giverOf said G c.a = some a)) := by
  have one : ∀ {x y : Join.Arg}, giveOne ok said G x y = some (i, a) →
      ok i = true ∧ giverOf said G (.var i) = none ∧ x = .var i ∧ giverOf said G y = some a := by
    intro x y h
    unfold giveOne at h
    split at h
    · rename_i j
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        exact ⟨hc.1, hc.2, rfl, hb⟩
      · cases h
    · cases h
  unfold giveBy at h
  split at h
  · rename_i ho
    cases h1 : giveOne ok said G c.a c.b with
    | some g =>
      rw [h1] at h
      simp only [Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨p, q, r, s⟩ := one h1
      exact ⟨ho, p, q, Or.inl ⟨r, s⟩⟩
    | none =>
      rw [h1] at h
      simp only [Option.orElse_none] at h
      obtain ⟨p, q, r, s⟩ := one h
      exact ⟨ho, p, q, Or.inr ⟨r, s⟩⟩
  · cases h

/-- An equality gives nothing only where neither side is a variable ok names, unsaid and not given, the other side's
value said. -/
theorem giveBy_none {ok : Nat → Bool} {said : List Nat} {G : List (Nat × Join.Arg)} {c : Join.Comp}
    (h : giveBy ok said G c = none) (ho : c.op = .eq) {i : Nat} (hi : ok i = true) {y : Join.Arg}
    (hc : (c.a = .var i ∧ c.b = y) ∨ (c.b = .var i ∧ c.a = y)) (hy : (giverOf said G y).isSome = true) :
    (giverOf said G (.var i)).isSome = true := by
  have one : ∀ {x y : Join.Arg}, giveOne ok said G x y = none → x = .var i → (giverOf said G y).isSome = true →
      (giverOf said G (.var i)).isSome = true := by
    intro x y h hx hy
    subst hx
    refine Classical.byContradiction fun hn => ?_
    rw [Bool.not_eq_true, Option.isSome_eq_false_iff] at hn
    simp only [giveOne, hi, hn, Bool.and_self, ite_true, Option.map_eq_none_iff] at h
    rw [h] at hy
    cases hy
  unfold giveBy at h
  rw [ite_eq_left ho] at h
  cases h1 : giveOne ok said G c.a c.b with
  | some g => rw [h1] at h; cases h
  | none =>
    rw [h1] at h
    simp only [Option.orElse_none] at h
    rcases hc with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · exact one h1 h2 hy
    · exact one h h2 hy

/-- Both of an equality's sides are said or given. -/
def bothGiven (said : List Nat) (G : List (Nat × Join.Arg)) (c : Join.Comp) : Bool :=
  (giverOf said G c.a).isSome && (giverOf said G c.b).isSome

/-- The rounds end with no equality left that gives a variable. -/
theorem givenBy_closed {ok : Nat → Bool} {said : List Nat} {cs : List Join.Comp} :
    ∀ (n : Nat) (G : List (Nat × Join.Arg)), (cs.countP fun c => !bothGiven said G c) ≤ n →
      ∀ c ∈ cs, giveBy ok said (givenBy ok said cs n G) c = none
  | 0, G, h, c, hc => by
    have hb : bothGiven said G c = true := by
      have := List.countP_eq_zero.mp (Nat.le_zero.mp h) c hc
      simpa using this
    simp only [bothGiven, Bool.and_eq_true] at hb
    cases hg : giveBy ok said G c with
    | none => exact hg
    | some g =>
      obtain ⟨-, -, hn, ⟨he, -⟩ | ⟨he, -⟩⟩ := giveBy_some (i := g.1) (a := g.2) hg
      · rw [← he] at hn; rw [hn] at hb; simp at hb
      · rw [← he] at hn; rw [hn] at hb; simp at hb
  | n + 1, G, h, c, hc => by
    unfold givenBy
    split
    · rename_i g hg
      refine givenBy_closed n _ ?_ c hc
      obtain ⟨d, hd, hdg⟩ := List.exists_of_findSome?_eq_some hg
      obtain ⟨-, -, hn, hs⟩ := giveBy_some (i := g.1) (a := g.2) hdg
      have hself : (giverOf said (g :: G) (.var g.1)).isSome = true := by
        simp only [giverOf]
        split
        · rfl
        · simp [List.lookup_cons]
      have hdone : bothGiven said (g :: G) d = true := by
        simp only [bothGiven, Bool.and_eq_true]
        rcases hs with ⟨he, ho⟩ | ⟨he, ho⟩
        · exact ⟨by rw [he]; exact hself, giverOf_cons (by rw [ho]; rfl)⟩
        · exact ⟨giverOf_cons (by rw [ho]; rfl), by rw [he]; exact hself⟩
      have hnot : bothGiven said G d = false := by
        rcases hs with ⟨he, -⟩ | ⟨he, -⟩ <;> simp [bothGiven, he, hn]
      have hlt : (cs.countP fun c => !bothGiven said (g :: G) c) < cs.countP fun c => !bothGiven said G c := by
        clear h hc hg
        induction cs with
        | nil => cases hd
        | cons e cs ih =>
          have hle : (cs.countP fun c => !bothGiven said (g :: G) c) ≤ cs.countP fun c => !bothGiven said G c := by
            apply List.countP_mono_left
            intro x _ hx
            simp only [Bool.not_eq_true'] at hx ⊢
            refine Classical.byContradiction fun hb => ?_
            rw [Bool.not_eq_false] at hb
            simp only [bothGiven, Bool.and_eq_true] at hb
            have : bothGiven said (g :: G) x = true := by
              simp only [bothGiven, Bool.and_eq_true]
              exact ⟨giverOf_cons hb.1, giverOf_cons hb.2⟩
            rw [this] at hx
            cases hx
          rcases List.mem_cons.mp hd with rfl | hd
          · simp only [List.countP_cons, hdone, hnot]
            simp only [Bool.not_true, Bool.not_false, ite_true]
            simp only [Bool.false_eq_true, ite_false]
            omega
          · have := ih hd
            have hm : ((if (!bothGiven said (g :: G) e) = true then 1 else 0) : Nat) ≤
                if (!bothGiven said G e) = true then 1 else 0 := by
              by_cases hb : bothGiven said G e = true
              · have : bothGiven said (g :: G) e = true := by
                  simp only [bothGiven, Bool.and_eq_true] at hb ⊢
                  exact ⟨giverOf_cons hb.1, giverOf_cons hb.2⟩
                simp [hb, this]
              · rw [Bool.not_eq_true] at hb
                simp only [hb, Bool.not_false, ite_true]
                split <;> omega
            simp only [List.countP_cons]
            omega
      omega
    · rename_i hg
      exact List.findSome?_eq_none_iff.mp hg c hc

/-- What the rounds give: only a variable ok names, unsaid, that some comparison reads, and only a value or a variable
the said legs bind. -/
theorem givenBy_shape {ok : Nat → Bool} {said : List Nat} {cs : List Join.Comp} :
    ∀ (n : Nat) (G : List (Nat × Join.Arg)),
      (∀ i a, G.lookup i = some a → ok i = true ∧ i ∉ said ∧ (∃ c ∈ cs, i ∈ Join.vars [c.a, c.b]) ∧
        ∀ j, a = .var j → j ∈ said) →
      ∀ i a, (givenBy ok said cs n G).lookup i = some a → ok i = true ∧ i ∉ said ∧
        (∃ c ∈ cs, i ∈ Join.vars [c.a, c.b]) ∧ ∀ j, a = .var j → j ∈ said
  | 0, _, h => h
  | n + 1, G, h => by
    unfold givenBy
    split
    · rename_i g hg
      refine givenBy_shape n _ fun i a hl => ?_
      rcases lookup_cons_mem hl with ⟨rfl, rfl⟩ | hl
      · obtain ⟨c, hc, hcg⟩ := List.exists_of_findSome?_eq_some hg
        obtain ⟨-, hok, hn, hs⟩ := giveBy_some (i := g.1) (a := g.2) hcg
        have hns : g.1 ∉ said := by
          intro hs
          simp [giverOf, hs] at hn
        have hsaid : ∀ {y : Join.Arg}, giverOf said G y = some g.2 → ∀ j, g.2 = .var j → j ∈ said := by
          intro y hy j hj
          cases y with
          | val v => simp only [giverOf, Option.some.injEq] at hy; rw [hj] at hy; cases hy
          | var k =>
            simp only [giverOf] at hy
            split at hy
            · rename_i hk
              rw [hj] at hy
              cases hy
              simpa using hk
            · exact (h k _ hy).2.2.2 j hj
        rcases hs with ⟨he, ho⟩ | ⟨he, ho⟩
        · exact ⟨hok, hns, ⟨c, hc, by simp [Join.vars, he]⟩, hsaid ho⟩
        · refine ⟨hok, hns, ⟨c, hc, ?_⟩, hsaid ho⟩
          rw [Join.vars, List.mem_filterMap]
          exact ⟨.var g.1, by simp [he], rfl⟩
      · exact h i a hl
    · exact h

/-- What a join's equalities give is a variable ok names that no said leg binds and a comparison reads, and what it is
given is a value or a variable the said legs bind. -/
theorem givenOf_shape {ok : Nat → Bool} {r : Join.JRule} {i : Nat} {a : Join.Arg}
    (h : (givenOf ok r).lookup i = some a) :
    ok i = true ∧ i ∈ freeVars r ∧ ∀ j, a = .var j → j ∈ saidVars r := by
  obtain ⟨h1, h2, h3, h4⟩ := givenBy_shape (ok := ok) (said := saidVars r) (cs := r.cmps) r.cmps.length []
    (fun i a h => by simp at h) i a h
  exact ⟨h1, mem_freeVars.mpr ⟨Or.inr h3, h2⟩, h4⟩

/-- A join's equalities give each variable ok names that one of them sets equal to a value, to a variable the said legs
bind, or to one they give. -/
theorem givenOf_all {ok : Nat → Bool} {r : Join.JRule} {c : Join.Comp} (hc : c ∈ r.cmps) (ho : c.op = .eq) {i : Nat}
    (hi : ok i = true) (hs : i ∉ saidVars r) {y : Join.Arg}
    (hy : (c.a = .var i ∧ c.b = y) ∨ (c.b = .var i ∧ c.a = y))
    (hg : ∀ j, y = .var j → j ∈ saidVars r ∨ ((givenOf ok r).lookup j).isSome = true) :
    ((givenOf ok r).lookup i).isSome = true := by
  have hn := givenBy_closed (ok := ok) (said := saidVars r) (cs := r.cmps) r.cmps.length []
    List.countP_le_length c hc
  have := giveBy_none hn ho hi hy (by
    cases y with
    | val v => rfl
    | var j =>
      simp only [giverOf]
      split
      · rfl
      · rename_i hj
        rcases hg j rfl with h | h
        · simp [h] at hj
        · exact h)
  simp only [giverOf, List.contains_eq_mem, decide_eq_true_eq, ite_eq_right hs] at this
  exact this

/-- A value stands equal to itself. -/
theorem holds_eq_self (x : String) : Join.holds .eq x x = true := by
  have : Join.compareVal x x = .eq := by
    unfold Join.compareVal
    split
    · rename_i h1 h2
      rw [h1] at h2
      cases h2
      exact Std.ReflCmp.compare_self
    · exact Std.ReflCmp.compare_self
  simp [Join.holds, this]

section
variable {G : List (Nat × Join.Arg)} {r : Join.JRule}

theorem setArg_said (hG : ∀ i a, G.lookup i = some a → i ∉ saidVars r) {i : Nat} (hi : i ∈ saidVars r) :
    setArg G (.var i) = .var i := by
  cases h : G.lookup i with
  | none => simp [setArg, h]
  | some a => exact absurd hi (hG i a h)

/-- A given join's said legs are the join's. -/
theorem setGiven_said (hG : ∀ i a, G.lookup i = some a → i ∉ saidVars r) {l : Join.Leg} (hl : l ∈ r.legs)
    (hn : l.neg = false) : setLeg G l = l := by
  unfold setLeg
  have : l.args.map (setArg G) = l.args := by
    conv => rhs; rw [← List.map_id l.args]
    apply List.map_congr_left
    intro a ha
    cases a with
    | val v => rfl
    | var i => exact setArg_said hG (mem_saidVars.mpr ⟨l, hl, hn, List.mem_filterMap.mpr ⟨_, ha, rfl⟩⟩)
  rw [this]

/-- A given join's said legs bind the variables the join's do. -/
theorem saidVars_setGiven (hG : ∀ i a, G.lookup i = some a → i ∉ saidVars r) {i : Nat} :
    i ∈ saidVars (setGiven G r) ↔ i ∈ saidVars r := by
  constructor
  · intro h
    obtain ⟨l, hl, hn, hi⟩ := mem_saidVars.mp h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    rw [setGiven_said hG hm hn] at hi
    exact mem_saidVars.mpr ⟨m, hm, hn, hi⟩
  · intro h
    obtain ⟨l, hl, hn, hi⟩ := mem_saidVars.mp h
    exact mem_saidVars.mpr ⟨_, List.mem_map_of_mem hl, hn, by rw [setGiven_said hG hl hn]; exact hi⟩

theorem mem_vars_iff {as : List Join.Arg} {i : Nat} : i ∈ Join.vars as ↔ Join.Arg.var i ∈ as := by
  unfold Join.vars
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | var j => cases he; exact ha
    | val v => cases he
  · intro h
    exact ⟨_, h, rfl⟩

/-- A given argument is a variable no said leg binds just where it was and is given nothing. -/
theorem setArg_var (hG : ∀ i a, G.lookup i = some a → ∀ j, a = .var j → j ∈ saidVars r) {x : Join.Arg} {i : Nat}
    (hi : i ∉ saidVars r) : setArg G x = .var i ↔ x = .var i ∧ G.lookup i = none := by
  constructor
  · intro h
    cases x with
    | val v => cases h
    | var j =>
      simp only [setArg] at h
      cases hl : G.lookup j with
      | none =>
        rw [hl] at h
        cases h
        exact ⟨rfl, hl⟩
      | some a =>
        rw [hl] at h
        exact absurd (hG j a hl i h) hi
  · rintro ⟨rfl, h⟩
    simp [setArg, h]

/-- The variables a given join leaves unbound are those the join does that are given nothing. -/
theorem freeVars_setGiven (hG : ∀ i a, G.lookup i = some a → i ∉ saidVars r ∧ ∀ j, a = .var j → j ∈ saidVars r)
    {i : Nat} : i ∈ freeVars (setGiven G r) ↔ i ∈ freeVars r ∧ G.lookup i = none := by
  have h1 : ∀ i a, G.lookup i = some a → i ∉ saidVars r := fun i a h => (hG i a h).1
  have h2 : ∀ i a, G.lookup i = some a → ∀ j, a = .var j → j ∈ saidVars r := fun i a h => (hG i a h).2
  rw [mem_freeVars, mem_freeVars, saidVars_setGiven h1]
  constructor
  · rintro ⟨ho | ⟨c, hc, hv⟩, hs⟩
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp (mem_vars_iff.mp ho)
      obtain ⟨rfl, hn⟩ := (setArg_var h2 hs).mp he
      exact ⟨⟨Or.inl (mem_vars_iff.mpr hx), hs⟩, hn⟩
    · obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
      unfold setComp at hdc
      simp only at hdc
      split at hdc
      · cases hdc
      · simp only [Option.some.injEq] at hdc
        subst hdc
        have := mem_vars_iff.mp hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with he | he
        · obtain ⟨ha, hn⟩ := (setArg_var h2 hs).mp he.symm
          exact ⟨⟨Or.inr ⟨d, hd, mem_vars_iff.mpr (by simp [ha])⟩, hs⟩, hn⟩
        · obtain ⟨ha, hn⟩ := (setArg_var h2 hs).mp he.symm
          exact ⟨⟨Or.inr ⟨d, hd, mem_vars_iff.mpr (by simp [ha])⟩, hs⟩, hn⟩
  · rintro ⟨⟨ho | ⟨c, hc, hv⟩, hs⟩, hn⟩
    · exact ⟨Or.inl (mem_vars_iff.mpr (List.mem_map.mpr ⟨_, mem_vars_iff.mp ho, (setArg_var h2 hs).mpr ⟨rfl, hn⟩⟩)), hs⟩
    · refine ⟨Or.inr ⟨{ c with a := setArg G c.a, b := setArg G c.b }, List.mem_filterMap.mpr ⟨c, hc, ?_⟩, ?_⟩, hs⟩
      · unfold setComp
        simp only
        rw [ite_eq_right]
        rintro ⟨-, he, hne⟩
        have := mem_vars_iff.mp hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        have hself := (setArg_var h2 hs).mpr ⟨rfl, hn⟩
        apply hne
        rcases this with ha | hb
        · rw [← ha, hself] at he
          have hb := ((setArg_var h2 hs).mp he.symm).1
          obtain ⟨op, a, b⟩ := c
          simp only at ha hb
          subst ha hb
          simp only [hself]
        · rw [← hb, hself] at he
          have ha := ((setArg_var h2 hs).mp he).1
          obtain ⟨op, a, b⟩ := c
          simp only at ha hb
          subst ha hb
          simp only [hself]
      · have := mem_vars_iff.mp hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        have hself := (setArg_var h2 hs).mpr ⟨rfl, hn⟩
        refine mem_vars_iff.mpr ?_
        rcases this with ha | hb
        · simp [← ha, hself]
        · simp [← hb, hself]
end

/-- A join with each variable ok names that its equalities give a value what it is given. -/
def withGiven (ok : Nat → Bool) (r : Join.JRule) : Join.JRule := setGiven (givenOf ok r) r

/-- What a join's rules derive together, each variable ok names that an equality gives its value taken as given: the
consequent under each assignment that makes the said legs facts, gives each variable no said leg binds what the
equalities give it or, where they give it nothing, a value of its noun's population, passes the comparisons, and makes
no denied leg a fact under any assignment agreeing with it on the said legs' variables and those. -/
theorem mem_given_derive {nf : Nat → Words} {pr : Words → List Join.Leg}
    (hpr : ∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) {ok : Nat → Bool} {P : List Fact} {r : Join.JRule}
    {said denied : List Join.Leg} (hl : r.legs = said ++ denied) (hs : ∀ l ∈ said, l.neg = false)
    (hd : ∀ l ∈ denied, l.neg = true) (f : Fact) :
    (∃ r' ∈ bindPop nf pr (withGiven ok r), f ∈ Join.derive P r') ↔
      ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
        (∀ i ∈ freeVars r, match (givenOf ok r).lookup i with
          | some a => σ i = Join.ev σ a
          | none => ∃ p ∈ pr (nf i), ∃ τ : Nat → String, τ 0 = σ i ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P) ∧
        (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
          (∀ i ∈ freeVars r, τ i = σ i) → (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧
        (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
        f = (r.head, r.out.map (Join.ev σ)) := by
  have hsh : ∀ i a, (givenOf ok r).lookup i = some a → i ∈ freeVars r ∧ ∀ j, a = .var j → j ∈ saidVars r :=
    fun i a h => (givenOf_shape h).2
  unfold withGiven
  generalize givenOf ok r = G at hsh ⊢
  have hG : ∀ i a, G.lookup i = some a → i ∉ saidVars r ∧ ∀ j, a = .var j → j ∈ saidVars r :=
    fun i a h => ⟨(mem_freeVars.mp (hsh i a h).1).2, (hsh i a h).2⟩
  have hG1 : ∀ i a, G.lookup i = some a → i ∉ saidVars r := fun i a h => (hG i a h).1
  have hsv : ∀ {i : Nat}, i ∈ saidVars r ↔ ∃ l ∈ said, i ∈ Join.vars l.args := by
    intro i
    rw [mem_saidVars, hl]
    constructor
    · rintro ⟨l, hl', hn, hi⟩
      rcases List.mem_append.mp hl' with h | h
      · exact ⟨l, h, hi⟩
      · rw [hd l h] at hn; cases hn
    · rintro ⟨l, hl', hi⟩
      exact ⟨l, List.mem_append_left _ hl', hs l hl', hi⟩
  have hsaid : said.map (setLeg G) = said := by
    conv => rhs; rw [← List.map_id said]
    exact List.map_congr_left fun l h => setGiven_said hG1 (by rw [hl]; exact List.mem_append_left _ h) (hs l h)
  have hl' : (setGiven G r).legs = said ++ denied.map (setLeg G) := by
    show r.legs.map (setLeg G) = _
    rw [hl, List.map_append, hsaid]
  have hd' : ∀ l ∈ denied.map (setLeg G), l.neg = true := by
    intro l h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact hd m hm
  -- an argument as given reads under σ as it does under σ with each given variable what it is given
  let up : (Nat → String) → Nat → String := fun σ i => Join.ev σ (setArg G (.var i))
  have hup : ∀ (σ : Nat → String) (x : Join.Arg), Join.ev (up σ) x = Join.ev σ (setArg G x) := by
    intro σ x
    cases x <;> rfl
  have hupA : ∀ (σ : Nat → String) (as : List Join.Arg),
      as.map (Join.ev (up σ)) = (as.map (setArg G)).map (Join.ev σ) := by
    intro σ as
    rw [List.map_map]
    exact List.map_congr_left fun x _ => hup σ x
  have hupS : ∀ (σ : Nat → String) {i : Nat}, i ∈ saidVars r → up σ i = σ i := by
    intro σ i hi
    show Join.ev σ (setArg G (.var i)) = σ i
    rw [setArg_said hG1 hi]
    rfl
  have hupN : ∀ (σ : Nat → String) {i : Nat}, G.lookup i = none → up σ i = σ i := by
    intro σ i hi
    show Join.ev σ (setArg G (.var i)) = σ i
    simp only [setArg, hi, Option.getD_none, Join.ev]
  have hupG : ∀ (σ : Nat → String) {i : Nat} {a : Join.Arg}, G.lookup i = some a → up σ i = Join.ev σ a := by
    intro σ i a hi
    show Join.ev σ (setArg G (.var i)) = _
    simp only [setArg, hi, Option.getD_some]
  have hbound : ∀ (σ τ : Nat → String) {i : Nat} {a : Join.Arg}, G.lookup i = some a →
      (∀ j ∈ saidVars r, σ j = τ j) → Join.ev σ a = Join.ev τ a := by
    intro σ τ i a hi h
    cases a with
    | val v => rfl
    | var j => exact h j ((hG i _ hi).2 j rfl)
  rw [mem_bindPop_derive hpr hl' hs hd' f]
  constructor
  · rintro ⟨σ, hP, hF, hD, hC, rfl⟩
    refine ⟨up σ, ?_, ?_, ?_, ?_, ?_⟩
    · intro l h
      have : l.args.map (Join.ev (up σ)) = l.args.map (Join.ev σ) :=
        map_ev_congr fun i hi => hupS σ (hsv.mpr ⟨l, h, hi⟩)
      rw [this]
      exact hP l h
    · intro i hi
      split
      · rename_i a ha
        rw [hupG σ ha]
        exact hbound _ _ ha fun j hj => (hupS σ hj).symm
      · rename_i hn
        rw [hupN σ hn]
        exact hF i ((freeVars_setGiven hG).mpr ⟨hi, hn⟩)
    · intro l h τ hτs hτf
      have := hD (setLeg G l) (List.mem_map_of_mem h) τ
        (fun l' hl'' i hi => by rw [hτs l' hl'' i hi, hupS σ (hsv.mpr ⟨l', hl'', hi⟩)])
        (fun i hi => by
          obtain ⟨h1, h2⟩ := (freeVars_setGiven hG).mp hi
          rw [hτf i h1, hupN σ h2])
      have he : (l.args.map (setArg G)).map (Join.ev τ) = l.args.map (Join.ev τ) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x _
        cases x with
        | val v => rfl
        | var i =>
          show Join.ev τ (setArg G (.var i)) = τ i
          cases hi : G.lookup i with
          | none => simp only [setArg, hi, Option.getD_none, Join.ev]
          | some a =>
            simp only [setArg, hi, Option.getD_some]
            rw [hτf i (hsh i a hi).1, hupG σ hi]
            refine hbound _ _ hi fun j hj => ?_
            obtain ⟨l', hl'', hj'⟩ := hsv.mp hj
            rw [hτs l' hl'' j hj', hupS σ hj]
      rw [← he]
      exact this
    · intro c hc
      rw [hup, hup]
      cases hk : setComp G c with
      | some d =>
        have := hC d (List.mem_filterMap.mpr ⟨c, hc, hk⟩)
        unfold setComp at hk
        simp only at hk
        split at hk
        · cases hk
        · cases hk
          exact this
      | none =>
        unfold setComp at hk
        simp only at hk
        split at hk
        · rename_i he
          rw [he.1, he.2.1]
          exact holds_eq_self _
        · cases hk
    · show (r.head, (r.out.map (setArg G)).map (Join.ev σ)) = _
      rw [hupA]
  · rintro ⟨σ, hP, hF, hD, hC, rfl⟩
    have hev : ∀ x : Join.Arg, (∀ i, x = .var i → i ∈ saidVars r ∨ i ∈ freeVars r) →
        Join.ev σ (setArg G x) = Join.ev σ x := by
      intro x hx
      cases x with
      | val v => rfl
      | var i =>
        cases hi : G.lookup i with
        | none => simp only [setArg, hi, Option.getD_none]
        | some a =>
          have := hF i (hsh i a hi).1
          rw [hi] at this
          simp only [setArg, hi, Option.getD_some]
          exact this.symm
    have hread : ∀ i, i ∈ saidVars r ∨ i ∉ saidVars r := fun i => Classical.em _
    refine ⟨σ, hP, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := (freeVars_setGiven hG).mp hi
      have := hF i h1
      rw [h2] at this
      exact this
    · intro l h τ hτs hτf
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      show (m.ft, (m.args.map (setArg G)).map (Join.ev τ)) ∉ P
      rw [← hupA]
      apply hD m hm
      · intro l' hl'' i hi
        rw [hupS τ (hsv.mpr ⟨l', hl'', hi⟩)]
        exact hτs l' hl'' i hi
      · intro i hi
        cases hg : G.lookup i with
        | none =>
          rw [hupN τ hg]
          exact hτf i ((freeVars_setGiven hG).mpr ⟨hi, hg⟩)
        | some a =>
          have := hF i hi
          rw [hg] at this
          rw [hupG τ hg, this]
          refine hbound _ _ hg fun j hj => ?_
          obtain ⟨l', hl'', hj'⟩ := hsv.mp hj
          exact hτs l' hl'' j hj'
    · intro d hd
      obtain ⟨c, hc, hk⟩ := List.mem_filterMap.mp hd
      unfold setComp at hk
      simp only at hk
      split at hk
      · cases hk
      · cases hk
        have hsf : ∀ {x : Join.Arg}, x ∈ [c.a, c.b] → ∀ i, x = .var i → i ∈ saidVars r ∨ i ∈ freeVars r := by
          intro x hx i hi
          subst hi
          rcases hread i with h | h
          · exact Or.inl h
          · exact Or.inr (mem_freeVars.mpr ⟨Or.inr ⟨c, hc, mem_vars_iff.mpr hx⟩, h⟩)
        show Join.holds c.op (Join.ev σ (setArg G c.a)) (Join.ev σ (setArg G c.b)) = true
        rw [hev c.a (hsf (by simp)), hev c.b (hsf (by simp))]
        exact hC c hc
    · show (r.head, _) = (r.head, (r.out.map (setArg G)).map (Join.ev σ))
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro x hx
      refine (hev x fun i hi => ?_).symm
      subst hi
      rcases hread i with h | h
      · exact Or.inl h
      · exact Or.inr (mem_freeVars.mpr ⟨Or.inl (mem_vars_iff.mpr hx), h⟩)

/-- A list is its values read at each of its positions. -/
theorem range_getD {vs : List String} {n : Nat} (h : vs.length = n) :
    (List.range n).map (fun p => vs.getD p "") = vs := by
  subst h
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The pattern of the role j of the fact type k of n roles, kjn: its variable 0 at that role, and another at each other
role. -/
def rolePat (kjn : String × Nat × Nat) : Join.Leg :=
  { ft := kjn.1, args := (List.range kjn.2.2).map fun p => if p = kjn.2.1 then .var 0 else .var (p + 1) }

theorem rolePat_binds {kjn : String × Nat × Nat} (h : kjn.2.1 < kjn.2.2) : 0 ∈ Join.vars (rolePat kjn).args := by
  simp only [rolePat, Join.vars, List.mem_filterMap, List.mem_map, List.mem_range]
  exact ⟨.var 0, ⟨kjn.2.1, h, by simp⟩, rfl⟩

/-- A fact matches a role's pattern with x at its variable 0 exactly where it is a fact of that fact type holding x at
that role. -/
theorem rolePat_match {P : List Fact} {kjn : String × Nat × Nat} (hj : kjn.2.1 < kjn.2.2) {x : String} :
    (∃ τ : Nat → String, τ 0 = x ∧ ((rolePat kjn).ft, (rolePat kjn).args.map (Join.ev τ)) ∈ P) ↔
      ∃ vs, (kjn.1, vs) ∈ P ∧ vs.length = kjn.2.2 ∧ vs[kjn.2.1]? = some x := by
  constructor
  · rintro ⟨τ, rfl, h⟩
    exact ⟨_, h, by simp [rolePat], by simp [rolePat, hj, Join.ev]⟩
  · rintro ⟨vs, h, hl, hx⟩
    refine ⟨fun | 0 => x | p + 1 => vs.getD p "", rfl, ?_⟩
    have he : (rolePat kjn).args.map (Join.ev fun | 0 => x | p + 1 => vs.getD p "") = vs := by
      refine Eq.trans ?_ (range_getD hl)
      simp only [rolePat, List.map_map]
      apply List.map_congr_left
      intro p _
      by_cases hp : p = kjn.2.1
      · subst hp
        simp [Join.ev, List.getD_eq_getElem?_getD, hx]
      · simp [hp, Join.ev, List.getD_eq_getElem?_getD]
    rw [he]
    exact h

/-- The pattern of a noun's instances, over the subtype pairs sp, the resolver res and the value types vt: of a noun
whose members the readings say, that fact type's, the variable 0 at both its roles (Join.memberFact); and else, of any
but a value type, whose values are not filed, instance-of with the variable 0 at its instance and the noun's name at its
object type, or, of the noun every instance is of, any object type. -/
def extentPat (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Words → Bool) (a : Words) : Option Join.Leg :=
  match Join.memberFact sp res a with
  | some kp => some { ft := kp.1, args := Join.placed kp.2 [.var 0, .var 0] }
  | none => if vt a then none else (res Join.instOfReading).map fun kp =>
      { ft := kp.1, args := Join.placed kp.2 [.var 0, if a == Join.instanceNoun then .var 1 else .val (" ".intercalate a)] }

/-- The patterns a noun's population is read from. An object type's population is the values its roles and those of its
subtypes hold (Halpin), and instance-of, where the readings declare it, holds each under its object type, so one pattern
reads it whole, as one does where the readings say its members (extentPat); a value type, and any noun where instance-of
is not declared, are read from each role pr gives them. -/
def popIn (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Words → Bool) (pr : Words → List (String × Nat × Nat)) (a : Words) : List Join.Leg :=
  match (extentPat sp res vt a).filter fun l => (Join.vars l.args).contains 0 with
  | some l => [l]
  | none => (pr a).map rolePat

/-- The patterns a noun's population is read from, over the sentences. -/
def popOf (objs : List Verbalization.Obj) : Words → List Join.Leg :=
  popIn (Join.subPairs objs) (Join.resolve objs) (valueNouns objs).contains (playedAr objs)

theorem popIn_binds {sp : List (Words × Words)} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {vt : Words → Bool} {pr : Words → List (String × Nat × Nat)} (hpr : ∀ a kjn, kjn ∈ pr a → kjn.2.1 < kjn.2.2) :
    ∀ a p, p ∈ popIn sp res vt pr a → 0 ∈ Join.vars p.args := by
  intro a p hp
  unfold popIn at hp
  split at hp
  · rename_i l hl
    rw [List.mem_singleton.mp hp]
    simpa using (Option.filter_eq_some_iff.mp hl).2
  · obtain ⟨kjn, hk, rfl⟩ := List.mem_map.mp hp
    exact rolePat_binds (hpr a kjn hk)

/-- Each pattern a noun's population is read from holds the variable it binds. -/
theorem popOf_binds {objs : List Verbalization.Obj} : ∀ a p, p ∈ popOf objs a → 0 ∈ Join.vars p.args :=
  popIn_binds fun _ _ h => playedAr_lt h

/-- Reading a noun's population from its instances is reading it from its roles, over a population whose instance-of
holds of the noun just the values some role of it or of its subtypes holds. -/
theorem popOf_roles {objs : List Verbalization.Obj} {a : Words} {P : List Fact} {x : String}
    (hf : ∀ l, extentPat (Join.subPairs objs) (Join.resolve objs) (valueNouns objs).contains a = some l →
      ((∃ τ : Nat → String, τ 0 = x ∧ (l.ft, l.args.map (Join.ev τ)) ∈ P) ↔
        ∃ kjn ∈ playedAr objs a, ∃ vs, (kjn.1, vs) ∈ P ∧ vs.length = kjn.2.2 ∧ vs[kjn.2.1]? = some x)) :
    (∃ p ∈ popOf objs a, ∃ τ : Nat → String, τ 0 = x ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P) ↔
      ∃ kjn ∈ playedAr objs a, ∃ vs, (kjn.1, vs) ∈ P ∧ vs.length = kjn.2.2 ∧ vs[kjn.2.1]? = some x := by
  unfold popOf popIn
  split
  · rename_i l hl
    rw [← hf l (Option.filter_eq_some_iff.mp hl).1]
    simp
  · constructor
    · rintro ⟨_, hp, h⟩
      obtain ⟨kjn, hk, rfl⟩ := List.mem_map.mp hp
      exact ⟨kjn, hk, (rolePat_match (playedAr_lt hk)).mp h⟩
    · rintro ⟨kjn, hk, h⟩
      exact ⟨_, List.mem_map_of_mem hk, (rolePat_match (playedAr_lt hk)).mpr h⟩

/-- A reading's atom with each role's term a bare noun: no binder, subscript or value. -/
def bareAtom (r : BReading) : Verbalization.Atom := ⟨r, List.replicate (r.mids.length + 1) {}⟩

/-- A rule over bare nouns as the rule bound to its variables it says: a bare noun's variable is its noun (Join.keyOf),
so each noun one variable however often the rule says it, as in a rule bound to its variables. Any other sentence is
itself. -/
def boundOf : Verbalization.Obj → Verbalization.Obj
  | .rule i c as => .drule i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2))
  | o => o

/-- Whether a bound rule's variable i is a value type's, over the subtype pairs sp and the value types vt: an equality
may give it its value (withGiven), since a value is its own identity, where an entity's is what identifies it. -/
def valueVarIn (sp : List (Words × Words)) (vt : Words → Bool) (atoms : List Verbalization.Atom) (i : Nat) : Bool :=
  Join.valueIn sp vt (varNounIn sp atoms i)

/-- The rules a rule bound to its variables compiles to: its join, where each of its atoms says a fact type, is a
subtype atom or, an antecedent, compares two values (Join.jruleOf_spec), its consequent's fact type is declared
derived, in full or in part, and the core's round runs the join (roundJoin), each variable of its consequent and its
comparisons that no said leg binds what an equality gives it, where it is a value type's (withGiven), and else read from
its noun's population: its instances where the readings declare instance-of, and else each role it or one of its
subtypes plays in a fact type declared asserted (bindPop, popOf). -/
def druleOf (objs : List Verbalization.Obj) (i : Bool) (c : Verbalization.Atom)
    (as : List (Bool × Verbalization.Atom)) : List Join.JRule :=
  match Join.jruleOf objs (.drule i c as) with
  | some (_, r) =>
    if derived objs c.r && roundJoin r && grounded r then
      bindPop (varNounIn (Join.subPairs objs) (c :: as.map (·.2))) (popOf objs)
        (withGiven (valueVarIn (Join.subPairs objs) (valueNouns objs).contains (c :: as.map (·.2))) r)
    else []
  | none => []

/-- The rules a sentence compiles to: for a rule over bare nouns of two said antecedents, the chained rule, where its
three readings name fact types, its consequent's declared derived, and its nouns chain (chainRule_of); where they do
not, and for any other rule over bare nouns, the rule bound to its variables it says (boundOf); and for a rule bound to
its variables, its join (druleOf). -/
def ruleOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule
  | .rule i c as =>
    match as with
    | [(false, p), (false, q)] =>
      if (chainRule objs c p q).isEmpty then druleOf objs i (bareAtom c) [(false, bareAtom p), (false, bareAtom q)]
      else chainRule objs c p q
    | _ => druleOf objs i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2))
  | .drule i c as => druleOf objs i c as
  | _ => []

/-- The fact type a rule sentence's consequent says, whether or not the sentence compiles. -/
def consKey (objs : List Verbalization.Obj) : Verbalization.Obj → Option String
  | .rule _ c _ => (Join.resolve objs c).map (·.1)
  | .drule _ c _ => (Join.resolve objs c.r).map (·.1)
  | _ => none

/-- The fact type a sentence says a rule for, whether or not the sentence compiles: a rule's consequent, or an
aggregate's. -/
def ruledKey (objs : List Verbalization.Obj) : Verbalization.Obj → Option String
  | .agg _ c .. => (Join.resolve objs c.r).map (·.1)
  | o => consKey objs o

/-- The fact types the sentences say a rule for. -/
def ruledOf (objs : List Verbalization.Obj) : List String := objs.filterMap (ruledKey objs)

/-! ### Calculated values: a function a predicate carries, applied within one row of a rule's join -/

/-- The values a join's said legs bind. -/
def saidArgs (r : Join.JRule) : List Join.Arg := (r.legs.filter (!·.neg)).flatMap (·.args)

/-- The value type every value is of (instances.md: Value is a value type). -/
def valueNoun : Words := ["Value"]

/-- A fact type a function calculates (Function has Implementation, a Fact Type being a Function): its reading, the
role the function answers, and the function, of the other roles in their order. One with no such role is a test, whose
function answers whether the fact holds of its roles. -/
structure FnType where
  r : BReading
  result : Option Nat
  form : Form

/-- The role of a fact type k of n roles that a uniqueness constraint over all its others says they determine. -/
def resultIn (ucs : List (String × List Nat)) (k : String) (n : Nat) : Option Nat :=
  (List.range n).find? fun i => ucs.any fun u =>
    u.1 == k && !u.2.contains i && (List.range n).all fun j => j == i || u.2.contains j

/-- That a function named so has the implementation text (Function has Implementation). -/
def implFact (name text : String) : Verbalization.Obj :=
  .fact ⟨["Function"], [(["has"], [], ["Implementation"])], []⟩ [name, text]

/-- The fact types the sentences say a function for, among the declared readings rs, each fact type key names, over the
uniqueness constraints ucs. A sentence names its fact type by its key, as the metamodel does, or by its reading. A text
that writes no function says none. -/
def fnTypesIn (key : BReading → Option String) (rs : List BReading) (ucs : List (String × List Nat))
    (objs : List Verbalization.Obj) : List FnType :=
  objs.filterMap fun o => match o with
    | .fact ⟨["Function"], [(["has"], [], ["Implementation"])], []⟩ [name, text] =>
      if Fn.writes text then
        ((rs.find? fun r => key r == some name).orElse fun _ => rs.find? fun r => r.words == name.splitOn " ").bind
          fun r => (key r).map fun k =>
            { r := r, result := resultIn ucs k (r.mids.length + 1), form := Fn.formOf text }
      else none
    | _ => none

/-- fnTypesIn, the first reading of each key found by an index. -/
def fnTypesInFast (key : BReading → Option String) (rs : List BReading) (ucs : List (String × List Nat))
    (objs : List Verbalization.Obj) : List FnType :=
  let first := byName key rs
  objs.filterMap fun o => match o with
    | .fact ⟨["Function"], [(["has"], [], ["Implementation"])], []⟩ [name, text] =>
      if Fn.writes text then
        (first[name]?.orElse fun _ => rs.find? fun r => r.words == name.splitOn " ").bind
          fun r => (key r).map fun k =>
            { r := r, result := resultIn ucs k (r.mids.length + 1), form := Fn.formOf text }
      else none
    | _ => none

@[csimp] theorem fnTypesIn_eq_fnTypesInFast : @fnTypesIn = @fnTypesInFast := by
  funext key rs ucs objs
  simp only [fnTypesIn, fnTypesInFast, byName_get]

/-- A function said for a declared fact type by its key is read, with the form its text writes. -/
theorem fnTypesIn_named {key : BReading → Option String} {rs : List BReading} {ucs : List (String × List Nat)}
    {objs : List Verbalization.Obj} {r : BReading} {name text : String} (hr : r ∈ rs) (hk : key r = some name)
    (ho : implFact name text ∈ objs) (hw : Fn.writes text = true) :
    ∃ f ∈ fnTypesIn key rs ucs objs, key f.r = some name ∧ f.form = Fn.formOf text := by
  obtain ⟨r', hf⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨r, hr, by simp [hk]⟩ : (rs.find? fun r => key r == some name).isSome)
  have hk' : key r' = some name := by simpa using List.find?_some hf
  exact ⟨_, List.mem_filterMap.mpr ⟨_, ho, by simp [implFact, hw, hf, hk']; rfl⟩, hk', rfl⟩

/-- What names each fact of a fact type that an object type objectifies: a function of its values, said in words that
declare no fact type (Nested.names). -/
def namesFns (nests : List (BReading × Words)) : List FnType :=
  nests.map fun (r, n) =>
    { r := Nested.names n r, result := some 0, form := Nested.nameForm (Nested.names n r).mids.length }

/-- The number of decimals each noun is held to (Object Type has Scale). -/
def scalesOf (objs : List Verbalization.Obj) : List (Words × String) :=
  objs.filterMap fun o => match o with
    | .fact ⟨["Object", "Type"], [(["has"], [], ["Scale"])], []⟩ [n, s] => some (n.splitOn " ", s)
    | _ => none

/-- Whether a reading says a function's fact type: its words, each noun the function's, a subtype of it, or, where the
function takes any value, a value type. -/
def saysFn (plays : Words → Words → Bool) (r0 r : BReading) : Bool :=
  r0.tail == r.tail && r0.mids.length == r.mids.length && plays r0.head r.head &&
    (r0.mids.zip r.mids).all fun p => p.1.1 == p.2.1 && p.1.2.1 == p.2.2.1 && plays p.1.2.2 p.2.2.2

/-- What a rule's calculation has still to take: a function over an atom's arguments, with the argument it answers where
it is no test, or a comparison of two values. -/
inductive Todo where
  | fn (f : Form) (xs : List Join.Arg) (out : Option Join.Arg)
  | cmp (q : Join.Comp)

/-- The arguments a step takes or answers. -/
def Todo.args : Todo → List Join.Arg
  | .fn _ xs o => xs ++ o.toList
  | .cmp q => [q.a, q.b]

/-- An antecedent as a function applied: said, its fact type's function, answering its role; a test, said or denied. A
fact type of the same words that the readings declare for themselves is that one, and no function's. -/
def callIn (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Words → Bool) (fs : List FnType) (na : Bool × Verbalization.Atom) : Option FnType :=
  let plays := fun n0 n => n0 == n || Join.isSubOf sp sp.length n n0 || (n0 == valueNoun && Join.valueIn sp vt n)
  match fs.find? fun f => f.r == na.2.r || (saysFn plays f.r na.2.r && (res na.2.r).isNone) with
  | some f =>
    if na.1 then if f.result.isNone then some { f with form := .comp (.prim "not") f.form } else none else some f
  | none => none

/-- callIn, which asks once whether the readings declare the words for themselves. -/
def callInFast (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Words → Bool) (fs : List FnType) (na : Bool × Verbalization.Atom) : Option FnType :=
  let plays := fun n0 n => n0 == n || Join.isSubOf sp sp.length n n0 || (n0 == valueNoun && Join.valueIn sp vt n)
  let found := if fs.isEmpty then none else if (res na.2.r).isNone then
      fs.find? fun f => f.r == na.2.r || saysFn plays f.r na.2.r
    else fs.find? fun f => f.r == na.2.r
  match found with
  | some f =>
    if na.1 then if f.result.isNone then some { f with form := .comp (.prim "not") f.form } else none else some f
  | none => none

@[csimp] theorem callIn_eq_callInFast : @callIn = @callInFast := by
  funext sp res vt fs na
  unfold callIn callInFast
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases h : (res na.2.r).isNone <;> simp only [h, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      Bool.and_true, Bool.or_false]

/-- A function applied to an atom's arguments. -/
def todoOf (f : FnType) (args : List Join.Arg) : Todo :=
  .fn f.form (match f.result with | some i => args.eraseIdx i | none => args) (f.result.bind (args[·]?))

/-- Where a step finds an argument among the values known: a value is itself. -/
def inOf (vs : List Join.Arg) : Join.Arg → Option Fn.In
  | .val v => some (.val v)
  | .var i => (vs.idxOf? (.var i)).map .at

/-- A step taken where the values it reads are known: the values known then and the row's steps. A function that answers
a value known already is a test that the two are equal. -/
def Todo.take (vs : List Join.Arg) : Todo → Option (List Join.Arg × List Fn.Step)
  | .fn f xs none => (xs.mapM (inOf vs)).map fun ys => (vs, [.ask f ys])
  | .fn f xs (some o) => (xs.mapM (inOf vs)).map fun ys =>
    match inOf vs o with
    | none => (o :: vs, [.put f ys])
    | some _ => (.val "" :: vs, [.put f ys, .ask (Compare.holdsF .eq) [.at 0, (inOf (.val "" :: vs) o).getD (.at 0)]])
  | .cmp q => (inOf vs q.a).bind fun a => (inOf vs q.b).map fun b => (vs, [.ask (Compare.holdsF q.op) [a, b]])

/-- The first of the steps left that can be taken, and those left after it. -/
def takeFirst (vs : List Join.Arg) : List Todo → Option (List Join.Arg × List Fn.Step × List Todo)
  | [] => none
  | t :: ts => match t.take vs with
    | some (vs', ss) => some (vs', ss, ts)
    | none => (takeFirst vs ts).map fun p => (p.1, p.2.1, t :: p.2.2)

/-- Every step taken, each once the values it reads are known, with the values known in the end; none where some never
are. -/
def takeAll : Nat → List Join.Arg → List Todo → Option (List Join.Arg × List Fn.Step)
  | _, vs, [] => some (vs, [])
  | 0, _, _ :: _ => none
  | n + 1, vs, ts => (takeFirst vs ts).bind fun p => (takeAll n p.1 p.2.2).map fun q => (q.1, p.2.1 ++ q.2)

/-- A calculated value's rule over a join r: its consequent's arguments regrouped as the key grp and, for the function,
the values ins, the comparisons cs left to the join, the function's answer standing at pos among the head's values. -/
def calcRule (r : Join.JRule) (grp ins : List Join.Arg) (cs : List Join.Comp) (pos : Nat) (f : String) : Agg.ARule :=
  { head := r.head, jr := { r with out := grp ++ ins, cmps := cs }, nkey := grp.length, pos := pos, op := .calc f }

/-- A row's calculation, its answer rounded to the number of decimals its value type is held to, where it is. -/
def scaled (ss : List Fn.Step) (k : Fn.In) : Option String → Form
  | some s => Fn.calcF (ss ++ [.put (.prim "value:rounded") [k, .val s]]) (.at 0)
  | none => Fn.calcF ss k

theorem scaled_steps (ss : List Fn.Step) (k : Fn.In) : ∀ o, ∃ ss' k', scaled ss k o = Fn.calcF ss' k'
  | some _ => ⟨_, _, rfl⟩
  | none => ⟨_, _, rfl⟩

/-- The rule of a calculation that its text reads back as, and none where the text says another. -/
def writtenAs (f : Form) (g : String → Agg.ARule) : Option Agg.ARule :=
  if Fn.formOf (Fn.textOf f) = f then some (g (Fn.textOf f)) else none

theorem writtenAs_some {f : Form} {g : String → Agg.ARule} {a : Agg.ARule} (h : writtenAs f g = some a) :
    Fn.formOf (Fn.textOf f) = f ∧ a = g (Fn.textOf f) := by
  unfold writtenAs at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

/-- A rule sentence's calculated value, from the join r its consequent and its other antecedents compile to as a bound
rule's, and the functions ts its antecedents apply. The value is the one argument of the consequent that no said leg
binds, or, where each is bound and the functions only test, its last. A row is the consequent's other arguments and the
values the functions read; a comparison that reads a calculated value is a step too. A value whose noun is held to a
number of decimals is rounded to it (scale). None where the consequent has two such arguments or says one twice, or
where a function reads a value nothing gives. -/
def calcOfJ (r : Join.JRule) (ts : List Todo) (scale : Join.Arg → Option String) : Option Agg.ARule :=
  let bound := ((saidArgs r).filter fun a => a matches .var _).eraseDups
  let free := fun a => (a matches .var _) && !bound.contains a
  let todo := ts ++ (r.cmps.filter fun q => free q.a || free q.b).map .cmp
  let pos := (r.out.findIdx? free).getD (r.out.length - 1)
  match r.out[pos]? with
  | none => none
  | some xa =>
    let grp := r.out.eraseIdx pos
    let ins := bound.filter fun a => a == xa || todo.any fun t => t.args.contains a
    if ins.isEmpty || grp.any free then none
    else
      (takeAll todo.length ins todo).bind fun p => (inOf p.1 xa).bind fun k =>
        writtenAs (scaled p.2 k (if free xa then scale xa else none))
          (calcRule r grp ins (r.cmps.filter fun q => !(free q.a || free q.b)) pos)

/-- A rule sentence's calculated value: where some of its antecedents apply functions (callIn), over the join its
consequent, declared derived only (don), and its other antecedents compile to as a bound rule's, through jr. -/
def calcOfIn (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (sp : List (Words × Words))
    (res : BReading → Option (String × Option (List Nat × List Nat))) (vt : Words → Bool) (fs : List FnType)
    (scales : List (Words × String)) (don : BReading → Bool) (o : Verbalization.Obj) : Option Agg.ARule :=
  match boundOf o with
  | .drule i c as =>
    let calls := as.filterMap fun na => (callIn sp res vt fs na).map (·, na.2)
    if calls.isEmpty || !don c.r then none
    else
      let rest := as.filter fun na => (callIn sp res vt fs na).isNone
      (jr (.drule i c rest)).bind fun br =>
        let al := Join.linksIn sp (c :: rest.map (·.2))
        let ks := Join.keysOf al (c :: rest.map (·.2) ++ calls.map (·.2))
        calcOfJ br.2 (calls.map fun fa => todoOf fa.1 (Join.argsOf al ks fa.2)) fun a => match a with
          | .var j => (ks[j]?).bind fun k => scales.lookup k.1
          | .val _ => none
  | _ => none

/-- The functions that the sentences say: those of the fact types they say one for, and those that name the facts which
are things. -/
def fnTypes (objs : List Verbalization.Obj) : List FnType :=
  fnTypesIn (ftKey objs) (declared objs) (objs.flatMap (ucOf objs)) objs ++ namesFns (objectified objs)

/-- Each objectification has the function that names its facts: over a fact's values, in the order of its roles, it
answers them joined with a dot. -/
theorem namesFn_mem {objs : List Verbalization.Obj} {r : BReading} {n : Words} (h : (r, n) ∈ objectified objs) :
    ∃ f ∈ fnTypes objs, f.r = Nested.names n r ∧ f.result = some 0 ∧
      ∀ vs : List String, vs.length = (Nested.players r).length →
        evF f.form (row vs) = some (.a (".".intercalate vs)) := by
  refine ⟨_, List.mem_append_right _ (List.mem_map_of_mem h), rfl, rfl, fun vs hv => ?_⟩
  have hn : (Nested.names n r).mids.length = vs.length := by rw [hv]; simp [Nested.names, Nested.players]
  show evF (Nested.nameForm _) _ = _
  rw [hn]
  exact Nested.evF_nameForm vs

/-- A rule sentence's calculated value, over what the sentences declare. -/
def calcOf (objs : List Verbalization.Obj) : Verbalization.Obj → Option Agg.ARule :=
  calcOfIn (Join.jruleOf objs) (Join.subPairs objs) (Join.resolve objs) (valueNouns objs).contains (fnTypes objs)
    (scalesOf objs) (derivedOnly objs)

/-- A calculated value's rule is well formed: a row holds a value past its key. Its join is the rule's with the
consequent regrouped and the comparisons of calculated values left to the function, which is the row's calculation the
steps say. -/
theorem calcOfJ_some {r : Join.JRule} {ts : List Todo} {scale : Join.Arg → Option String} {a : Agg.ARule}
    (h : calcOfJ r ts scale = some a) :
    ∃ grp ins cs pos f ss k, a = calcRule r grp ins cs pos f ∧ ins ≠ [] ∧ Fn.formOf f = Fn.calcF ss k ∧
      ∃ xa, r.out[pos]? = some xa ∧ grp = r.out.eraseIdx pos := by
  unfold calcOfJ at h
  simp only at h
  split at h
  · cases h
  · rename_i xa hx
    split at h
    · cases h
    · rename_i hi
      simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hi
      obtain ⟨p, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hf, ha⟩ := writtenAs_some h
      obtain ⟨ss, k', hs⟩ := scaled_steps p.2 k _
      exact ⟨_, _, _, _, _, ss, k', ha, hi.1, hf.trans hs, xa, hx, rfl⟩

theorem calcOfIn_some {jr : Verbalization.Obj → Option (Bool × Join.JRule)} {sp : List (Words × Words)}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {vt : Words → Bool} {fs : List FnType}
    {scales : List (Words × String)} {don : BReading → Bool} {o : Verbalization.Obj} {a : Agg.ARule}
    (h : calcOfIn jr sp res vt fs scales don o = some a) :
    ∃ i c as b r ts scale, boundOf o = .drule i c as ∧ don c.r = true ∧
      jr (.drule i c (as.filter fun na => (callIn sp res vt fs na).isNone)) = some (b, r) ∧
      calcOfJ r ts scale = some a := by
  unfold calcOfIn at h
  split at h
  · rename_i i c as ho
    simp only at h
    split at h
    · cases h
    · rename_i hd
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] at hd
      obtain ⟨⟨b, r⟩, hj, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨i, c, as, b, r, _, _, ho, hd.2, hj, h⟩
  · cases h

/-- The declared readings, each with its name over the objectifications os (nameOf), computed once for every lookup
ftKeyIn makes of them. -/
def named (os : List (BReading × Words)) (ds : List BReading) : List (BReading × String) :=
  ds.map fun b => (b, nameOf os b)

/-- ftName over the named declared readings: the name named gives the reading at place i where it holds no space and
no other reading has it, else its place after "FT ". -/
def nameIn (nm : List (BReading × String)) (r : BReading) (i : Nat) : String :=
  let p := ((nm[i]?).map (·.2)).getD ""
  if !p.toList.contains ' ' && nm.all (fun q => q.2 != p || q.1 == r) then p else "FT " ++ Nat.repr i

/-- A reading hashed by its words, for the sets the census keeps of readings and the index of the named readings. -/
instance : Hashable BReading := ⟨fun r => hash (r.head, r.mids, r.tail)⟩

/-- Each reading's first place among the named readings l, counted from k: the head's entry is put in last, so a
reading's first entry is the one kept (firstFrom_get). -/
def firstFrom (l : List (BReading × String)) (k : Nat) : Std.HashMap BReading Nat :=
  (l.zipIdx k).foldr (fun p m => m.insert p.1.1 p.2) ∅

/-- A reading's entry in firstFrom is its first place in l, after k. -/
theorem firstFrom_get (l : List (BReading × String)) (k : Nat) (r : BReading) :
    (firstFrom l k)[r]? = (l.findIdx? (·.1 == r)).map (· + k) := by
  induction l generalizing k with
  | nil => simp [firstFrom]
  | cons e l ih =>
    have h1 : firstFrom (e :: l) k = (firstFrom l (k + 1)).insert e.1 k := by
      simp only [firstFrom, List.zipIdx_cons, List.foldr_cons]
    rw [h1, Std.HashMap.getElem?_insert, ih, List.findIdx?_cons]
    by_cases h : e.1 == r
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.map_map, Function.comp_def]
      congr 1; funext x; omega

/-- For each name, the readings of l it names, in l's order. -/
def ownersOf (l : List (BReading × String)) : Std.HashMap String (List BReading) :=
  l.foldr (fun q m => m.insert q.2 (q.1 :: m.getD q.2 [])) ∅

/-- A name's readings in ownersOf are those of l's entries with that name. -/
theorem ownersOf_get (l : List (BReading × String)) (p : String) :
    (ownersOf l).getD p [] = (l.filter (·.2 == p)).map (·.1) := by
  induction l with
  | nil => simp [ownersOf]
  | cons q l ih =>
    have h1 : ownersOf (q :: l) = (ownersOf l).insert q.2 (q.1 :: (ownersOf l).getD q.2 []) := by
      simp only [ownersOf, List.foldr_cons]
    rw [h1, Std.HashMap.getD_insert]
    by_cases h : q.2 == p
    · have he : q.2 = p := by simpa using h
      simp only [h, ↓reduceIte, List.filter_cons, List.map_cons]
      rw [he, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      exact ih

/-- The readings a name names are all r exactly where every entry of l with that name is r's, as nameIn tests. -/
theorem all_owners (l : List (BReading × String)) (p : String) (r : BReading) :
    ((ownersOf l).getD p []).all (· == r) = l.all (fun q => q.2 != p || q.1 == r) := by
  rw [ownersOf_get]
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases h : q.2 == p
    · have hb : (q.2 != p) = false := by simp [bne, h]
      simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, List.all_cons, ih, hb, Bool.false_or]
    · have hb : (q.2 != p) = true := by simp [bne, h]
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.all_cons, ih, hb, Bool.true_or,
        Bool.true_and]

/-- The named declared readings with what a fact type name asks of them formed once: the readings as an array, each
reading's first place (firstFrom) and each name's readings (ownersOf), so a reading's name is found by lookups where
the list is scanned for each (ftKeyIn_list). -/
structure Named where
  list : List (BReading × String)
  arr : Array (BReading × String)
  first : Std.HashMap BReading Nat
  owners : Std.HashMap String (List BReading)
  names : Array String
  formed : arr = list.toArray ∧ first = firstFrom list 0 ∧ owners = ownersOf list ∧
    names = (list.zipIdx.map fun p => nameIn list p.1.1 p.2).toArray

/-- The named readings with their index. -/
def Named.of (nm : List (BReading × String)) : Named :=
  let owners := ownersOf nm
  { list := nm, arr := nm.toArray, first := firstFrom nm 0, owners
    names := (nm.zipIdx.map fun p =>
      if !p.1.2.toList.contains ' ' && (owners.getD p.1.2 []).all (· == p.1.1) then p.1.2 else "FT " ++ Nat.repr p.2).toArray
    formed := ⟨rfl, rfl, rfl, by
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have h : nm[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
      simp only [nameIn, h, Option.map_some, Option.getD_some, owners, all_owners]⟩ }

@[simp] theorem Named.of_list (nm : List (BReading × String)) : (Named.of nm).list = nm := rfl

/-- nameIn over the index: the name at place i where it holds no space and names the reading r alone (owners), else
its place after "FT ". -/
def nameAt (N : Named) (r : BReading) (i : Nat) : String :=
  let p := ((N.arr[i]?).map (·.2)).getD ""
  if !p.toList.contains ' ' && (N.owners.getD p []).all (· == r) then p else "FT " ++ Nat.repr i

theorem nameAt_eq (N : Named) (r : BReading) (i : Nat) : nameAt N r i = nameIn N.list r i := by
  have ha : N.arr = N.list.toArray := N.formed.1
  have ho : N.owners = ownersOf N.list := N.formed.2.2.1
  simp only [nameAt, nameIn, ha, ho, List.getElem?_toArray, all_owners]

/-- A reading's fact type name among the named declared readings: the name at its first place (nameAt). -/
def ftKeyIn (N : Named) (r : BReading) : Option String :=
  N.first[r]?.map (nameAt N r)

/-- ftKeyIn, the name asked of those formed once. -/
def ftKeyInFast (N : Named) (r : BReading) : Option String := N.first[r]?.map (N.names.getD · "")

@[csimp] theorem ftKeyIn_eq_ftKeyInFast : @ftKeyIn = @ftKeyInFast := by
  funext N r
  have hf : N.first = firstFrom N.list 0 := N.formed.2.1
  have hn := N.formed.2.2.2
  cases h : N.first[r]? with
  | none => simp only [ftKeyIn, ftKeyInFast, h, Option.map_none]
  | some i =>
    simp only [ftKeyIn, ftKeyInFast, h, Option.map_some, Option.some.injEq, nameAt_eq]
    rw [hf, firstFrom_get] at h
    simp only [Nat.add_zero, Option.map_id'] at h
    obtain ⟨hi, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have hr : N.list[i].1 = r := by simpa using he
    simp only [hn, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, Nat.zero_add, hr]

/-- ftKeyIn asks the index for what a scan of the named readings finds: the reading's first place, and its name there
(nameIn). -/
theorem ftKeyIn_list (N : Named) (r : BReading) :
    ftKeyIn N r = (N.list.findIdx? (·.1 == r)).map (nameIn N.list r) := by
  have hf : N.first = firstFrom N.list 0 := N.formed.2.1
  rw [ftKeyIn, hf, firstFrom_get, Option.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Nat.add_zero, nameAt_eq]

/-- Over the declared readings named, ftKeyIn is the name ftKey gives: the same place, and the same check made over the
names computed once. -/
theorem ftKeyIn_named (os : List (BReading × Words)) (ds : List BReading) (r : BReading) :
    ftKeyIn (Named.of (named os ds)) r = (ds.idxOf? r).map (ftName os ds r) := by
  have hf : (named os ds).findIdx? (·.1 == r) = ds.idxOf? r := by
    simp only [named, List.findIdx?_map, Function.comp_def, List.idxOf?]
  rw [ftKeyIn_list, Named.of_list, hf]
  cases h : ds.idxOf? r with
  | none => rfl
  | some i =>
    obtain ⟨hi, hget, -⟩ := List.idxOf?_eq_some_iff.mp h
    have hp : (((named os ds)[i]?).map (·.2)).getD "" = nameOf os r := by
      simp [named, hi, hget]
    simp only [Option.map_some, nameIn, hp]
    simp only [ftName, pascalOK, named, List.all_map, Function.comp_def]
    rfl

/-- The alternate readings the objects declare, each with the reading its fact type is declared in. -/
def altsOf (objs : List Verbalization.Obj) : List (BReading × BReading) :=
  objs.flatMap fun o => match o with
    | .readings prim as _ => as.map (prim, ·)
    | _ => []

/-- Join.resolve over the declared readings and the alternates, each listed once. -/
def resolveIn (ds : Named) (as : List (BReading × BReading)) (r : BReading) :
    Option (String × Option (List Nat × List Nat)) :=
  match ftKeyIn ds r with
  | some k => some (k, none)
  | none => as.findSome? fun pa =>
      if pa.2 = r then (ftKeyIn ds pa.1).bind fun k => (Join.permOf pa.1 pa.2).map fun pq => (k, some pq) else none

/-- The objects' declared readings, named over their objectifications, with their index (Named). -/
def namedOf (objs : List Verbalization.Obj) : Named := Named.of (named (objectified objs) (declared objs))

theorem ftKey_eq (objs : List Verbalization.Obj) (r : BReading) : ftKey objs r = ftKeyIn (namedOf objs) r :=
  (ftKeyIn_named (objectified objs) (declared objs) r).symm

theorem resolve_eq (objs : List Verbalization.Obj) (r : BReading) :
    Join.resolve objs r = resolveIn (namedOf objs) (altsOf objs) r := by
  simp only [Join.resolve, resolveIn, ftKey_eq]
  rfl

/-- The atoms of a bound rule, its consequent first, under a modality or not. -/
def atomsOf : Verbalization.Obj → List Verbalization.Atom
  | .deontic _ o => atomsOf o
  | .drule _ c as => c :: as.map (·.2)
  | .jrule _ cs as => cs ++ as.map (·.2)
  | _ => []

/-- The readings of a restricted constraint (Verbalization.restricted), over each place after its "that" its
restriction may end, whose every atom says a reading res resolves. -/
def restrictedAll (S : Segmenter) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (ts : List Verbalization.Tok) : List Verbalization.Obj :=
  ((List.range ts.length).filterMap fun k => Verbalization.restricted S (k + 1) ts).filter fun o =>
    (atomsOf o).all fun a => (res a.r).isSome

/-- A restricted constraint read where its restriction ends: its one reading, among each place after its "that" the
restriction may end, whose every atom says a declared reading or an alternate (res). A sentence with no such reading,
or with two, is not read. -/
def restrictedIn (S : Segmenter) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (ts : List Verbalization.Tok) : Option Verbalization.Obj :=
  match (restrictedAll S res ts).eraseDups with
  | [o] => some o
  | _ => none

theorem mem_restrictedAll {S : Segmenter} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {ts : List Verbalization.Tok} {o : Verbalization.Obj} :
    o ∈ restrictedAll S res ts ↔ (∃ k, 0 < k ∧ k ≤ ts.length ∧ Verbalization.restricted S k ts = some o) ∧
      ∀ a ∈ atomsOf o, (res a.r).isSome = true := by
  unfold restrictedAll
  simp only [List.mem_filter, List.mem_filterMap, List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨⟨k, hk, h⟩, ha⟩
    exact ⟨⟨k + 1, by omega, by omega, h⟩, ha⟩
  · rintro ⟨⟨k, h0, hk, h⟩, ha⟩
    refine ⟨⟨k - 1, by omega, ?_⟩, ha⟩
    rwa [show k - 1 + 1 = k by omega]

theorem restrictedIn_eq {S : Segmenter} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {ts : List Verbalization.Tok} {o : Verbalization.Obj} (h : restrictedIn S res ts = some o) :
    (restrictedAll S res ts).eraseDups = [o] := by
  unfold restrictedIn at h
  split at h
  · rename_i o' he
    cases h
    exact he
  · cases h

/-- A restricted constraint is read as a reading of it, its restriction ending at some place after its "that", whose
every atom says a reading res resolves. -/
theorem restrictedIn_spec {S : Segmenter} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {ts : List Verbalization.Tok} {o : Verbalization.Obj} (h : restrictedIn S res ts = some o) :
    (∃ k, 0 < k ∧ k ≤ ts.length ∧ Verbalization.restricted S k ts = some o) ∧
      ∀ a ∈ atomsOf o, (res a.r).isSome = true :=
  mem_restrictedAll.mp (List.mem_eraseDups.mp (by rw [restrictedIn_eq h]; exact List.mem_singleton_self o))

/-- The reading a restricted constraint is read as is its only one whose every atom says a reading res resolves. -/
theorem restrictedIn_unique {S : Segmenter} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {ts : List Verbalization.Tok} {o : Verbalization.Obj} (h : restrictedIn S res ts = some o) {k : Nat}
    {o' : Verbalization.Obj} (h0 : 0 < k) (hk : k ≤ ts.length) (hr : Verbalization.restricted S k ts = some o')
    (ha : ∀ a ∈ atomsOf o', (res a.r).isSome = true) : o' = o := by
  have hm : o' ∈ (restrictedAll S res ts).eraseDups :=
    List.mem_eraseDups.mpr (mem_restrictedAll.mpr ⟨⟨k, h0, hk, hr⟩, ha⟩)
  rw [restrictedIn_eq h] at hm
  simpa using hm

/-- The reading that says what a Function's answer gives: `Function 'f' yields Role 'r' from JSON Path 'p'`. -/
def yieldsReading : BReading := ⟨["Function"], [(["yields"], [], ["Role"]), (["from"], [], ["JSON", "Path"])], []⟩

/-- The fact type a role is of: `OrderIsPaid.1` is the first role of OrderIsPaid. -/
def ownerOf (role : String) : Option String :=
  let parts := role.splitOn "."
  if (parts.getLast?.bind String.toNat?).isSome && 1 < parts.length then some (".".intercalate parts.dropLast) else none

/-- A reading as a fact quotes it, the hyphen of a bound adjective at its word. -/
def quoted (r : BReading) : String := (" ".intercalate r.words).replace " - " "- "

/-- The reading that says where a federated fact type's value stands in the document its first role's object is read from:
`Fact Type 'R' is federated at JSON Path 'p'`. -/
def federatedReading : BReading := ⟨["Fact", "Type"], [(["is", "federated", "at"], [], ["JSON", "Path"])], []⟩

/-- The fact type a fact says some Function yields: the one the role it names is of. -/
def yielded? : Verbalization.Obj → Option String
  | .fact r (_ :: role :: _) => if r == yieldsReading then ownerOf role else none
  | _ => none

/-- The reading of the fact type a fact says is federated. -/
def federated? : Verbalization.Obj → Option String
  | .fact r (t :: _) => if r == federatedReading then some t else none
  | _ => none

/-- The fact types the sentences say some Function yields, or are federated: these are each named by one of the readings
rs, key giving the fact type a reading names. -/
def yieldedIn (key : BReading → Option String) (rs : List BReading) (objs : List Verbalization.Obj) : List String :=
  let ts := (objs.filterMap federated?).eraseDups
  (objs.filterMap yielded?).eraseDups ++ if ts.isEmpty then [] else
    let named := rs.map fun r => (quoted r, r)
    ts.filterMap fun t => (named.find? (·.1 == t)).bind fun p => key p.2

/-- The fact types the sentences say some Function yields, or are federated, named by a declared reading or an alternate
of one. -/
def yieldedOf (objs : List Verbalization.Obj) : List String :=
  yieldedIn (fun r => (Join.resolve objs r).map (·.1)) (declared objs ++ (altsOf objs).map (·.2)) objs

/-- The fact types the sentences declare derived (dk), each with a rule for it among the ruled (H) or declared derived
only: those a rule may add to, whether or not the core compiles the rule. Some facts of a semi-derived fact type are
entered and the others derived (Halpin), so one no sentence says a rule for holds what was entered, and a rule may deny
it as it may an asserted one. One declared derived only that no sentence says a rule for is among them: the sentences
say that it is derived, and not how. One some Function yields (Y) they do say it of: it holds what the Function's answers
gave, so without a rule beside it a rule may deny it too. An alethic rule whose consequent's fact type is declared asserted only adds
nothing: it is a subset or an equality constraint, which rejects rather than fills, so a rule may deny that fact type,
whose population is the population's while the rules run. A rule under a deontic modality (`It is obligatory that …`)
warns, and neither fills nor rejects. -/
def unfixedIn (dk : List (String × Bool)) (H Y : List String) : List String :=
  dk.filterMap fun p =>
    if p.2 && (H.contains p.1 || (!dk.contains (p.1, false) && !Y.contains p.1)) then some p.1 else none

/-- The fact types a denied leg may not read: those a sentence declaring them declares derived, less those another
declares asserted, semi-derived ones, and those some Function yields, that no sentence says a rule for. -/
theorem mem_unfixed {objs : List Verbalization.Obj} {k : String} :
    k ∈ unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs) ↔
      (∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs)) ∧
      ((∃ o ∈ objs, ruledKey objs o = some k) ∨
        (¬ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r false ∈ objs ∨
          ∃ as, Verbalization.Obj.readings r as false ∈ objs)) ∧ k ∉ yieldedOf objs) := by
  rw [← mem_decls, ← mem_decls]
  unfold unfixedIn ruledOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨k', d⟩, hm, he⟩
    split at he
    · rename_i hc
      cases he
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
        decide_eq_false_iff_not, List.mem_filterMap] at hc
      obtain ⟨rfl, hc⟩ := hc
      exact ⟨hm, hc⟩
    · cases he
  · rintro ⟨h, hc⟩
    refine ⟨(k, true), h, if_pos ?_⟩
    simp only [Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
      decide_eq_false_iff_not, List.mem_filterMap]
    exact hc

/-- The rules whose denied legs each read a fact type none of U and none of the rules derives: what a denied leg
denies is then the population's, fixed while the rules run. -/
def keepFixed (U : List String) (C : List Join.JRule) : List Join.JRule :=
  C.filter fun r => r.legs.all fun l => !l.neg || (!U.contains l.ft && C.all fun r' => r'.head != l.ft)

theorem mem_keepFixed {U : List String} {C : List Join.JRule} {r : Join.JRule} (h : r ∈ keepFixed U C) : r ∈ C :=
  (List.mem_filter.mp h).1

theorem keepFixed_fixed (U : List String) (C : List Join.JRule) : Join.DeniedFixed (keepFixed U C) := by
  intro r hr l hl hn r' hr' heq
  have h := List.all_eq_true.mp (List.mem_filter.mp hr).2 l hl
  simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact h.2 r' (mem_keepFixed hr') heq

/-- The positions the mandatory constraints ms read, at which validation reads facts: each one's mandatory role and the
roles whose players it counts, as CSchema.mcPos lists them. -/
def mcPosOf (ms : List (List (String × Nat) × String × Nat)) : List (String × Nat) :=
  ms.flatMap fun m => (m.2.1, m.2.2) :: m.1

/-- Whether a rule derives a value at each position of B of the fact type it derives. -/
def posKeep (B : List (String × Nat)) (r : Join.JRule) : Bool :=
  B.all fun bp => bp.1 != r.head || decide (bp.2 < r.out.length)

theorem posKeep_iff {B : List (String × Nat)} {r : Join.JRule} :
    posKeep B r = true ↔ ∀ p, (r.head, p) ∈ B → p < r.out.length := by
  simp only [posKeep, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h p hb
    rcases h _ hb with h | h
    · exact absurd rfl h
    · exact h
  · intro h bp hb
    by_cases he : bp.1 = r.head
    · right
      obtain ⟨b, q⟩ := bp
      simp only at he
      subst he
      exact h q hb
    · exact Or.inl he

/-- The rules each of which derives a value at each position of B of the fact type it derives. -/
def posRules (B : List (String × Nat)) (C : List Join.JRule) : List Join.JRule := C.filter (posKeep B)

theorem mem_posRules {B : List (String × Nat)} {C : List Join.JRule} {r : Join.JRule} :
    r ∈ posRules B C ↔ r ∈ C ∧ ∀ p, (r.head, p) ∈ B → p < r.out.length := by
  simp only [posRules, List.mem_filter, posKeep_iff]

/-- The fact types of the rules posRules leaves out: each rule's that derives no value at a position of B of the fact
type it derives. -/
def dropHeads (B : List (String × Nat)) (C : List Join.JRule) : List String :=
  (C.filter fun r => !posKeep B r).map (·.head)

/-- The fact types whose derivation the rules C leave short, from those of S: each a rule with a leg over one of them
derives, round by round, until a round adds none; |C| + 1 rounds suffice, since each that adds one adds a head. -/
def shortRounds (C : List Join.JRule) : Nat → List String → List String
  | 0, S => S
  | n + 1, S =>
    let add := (C.filter fun r => !S.contains r.head && r.legs.any fun l => S.contains l.ft).map (·.head)
    if add.isEmpty then S else shortRounds C n (S ++ add)

/-- Complete inputs furnished by the machine fold before the ordinary
strata run. The transition history is derived-only. Its absence is
decidable even though no join rule computes the fold. -/
def foldHeads : List String := ["ObjectTypeInstanceHasPassedTransition"]

/-- The fact types a sentence declares derived (U) that the rules C derive short of what the sentences say: those no
rule or fold derives, those of F, the consequents of rule sentences that compile to no rule of C, and those a rule with a
leg over one of them derives. A denial of one reads fewer facts than the sentences derive. -/
def shortOf (U F : List String) (C : List Join.JRule) : List String :=
  shortRounds C (C.length + 1)
    ((U.filter fun k => !foldHeads.contains k && !C.any (·.head == k)) ++ F.filter U.contains)

/-- A fact type the rules C derive short of what the sentences say: declared derived (U) with no rule or fold for it,
declared derived with a sentence that compiles to none (F), or derived by a rule that reads one that is short. -/
inductive Short (U F : List String) (C : List Join.JRule) : String → Prop
  | none {k : String} : k ∈ U → k ∉ foldHeads → (∀ r ∈ C, r.head ≠ k) → Short U F C k
  | failed {k : String} : k ∈ F → k ∈ U → Short U F C k
  | over {r : Join.JRule} {l : Join.Leg} : r ∈ C → l ∈ r.legs → Short U F C l.ft → Short U F C r.head

theorem shortRounds_mono (C : List Join.JRule) :
    ∀ (n : Nat) (S : List String) (k : String), k ∈ S → k ∈ shortRounds C n S
  | 0, _, _, h => h
  | n + 1, S, k, h => by
    simp only [shortRounds]
    split
    · exact h
    · exact shortRounds_mono C n _ k (List.mem_append_left _ h)

theorem shortRounds_sound {C : List Join.JRule} {P : String → Prop}
    (hP : ∀ r ∈ C, ∀ l ∈ r.legs, P l.ft → P r.head) :
    ∀ (n : Nat) (S : List String), (∀ k ∈ S, P k) → ∀ k ∈ shortRounds C n S, P k
  | 0, _, h, k, hk => h k hk
  | n + 1, S, h, k, hk => by
    simp only [shortRounds] at hk
    split at hk
    · exact h k hk
    · refine shortRounds_sound hP n _ (fun k' hk' => ?_) k hk
      rcases List.mem_append.mp hk' with hk' | hk'
      · exact h k' hk'
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk'
        obtain ⟨hr, hc⟩ := List.mem_filter.mp hr
        simp only [Bool.and_eq_true, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
        obtain ⟨l, hl, hs⟩ := hc.2
        exact hP r hr l hl (h _ hs)

/-- The rounds end with no rule over a short fact type whose own is not short. -/
theorem shortRounds_closed {C : List Join.JRule} : ∀ (n : Nat) (S : List String),
    (C.filter fun r => !S.contains r.head).length < n →
    ∀ r ∈ C, ∀ l ∈ r.legs, l.ft ∈ shortRounds C n S → r.head ∈ shortRounds C n S
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, S, h => by
    intro r hr l hl hs
    simp only [shortRounds] at hs ⊢
    split at hs
    · rename_i he
      rw [ite_eq_left he]
      refine Classical.byContradiction fun hn => ?_
      rw [List.isEmpty_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at he
      refine he r hr ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.any_eq_true,
        decide_eq_true_eq]
      exact ⟨hn, l, hl, hs⟩
    · rename_i he
      rw [ite_eq_right he]
      refine shortRounds_closed n _ (Nat.lt_of_lt_of_le ?_ (Nat.le_of_lt_succ h)) r hr l hl hs
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (fun e => he (List.isEmpty_iff.mpr e))
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hqC, hq'⟩ := List.mem_filter.mp hq
      rw [Bool.and_eq_true] at hq'
      have hsub : (C.filter fun r => !(S ++ (C.filter fun r => !S.contains r.head &&
          r.legs.any fun l => S.contains l.ft).map (·.head)).contains r.head).Sublist
          (C.filter fun r => !S.contains r.head) := by
        have he : ∀ (p q : Join.JRule → Bool), (∀ x, p x = true → q x = true) → C.filter p = (C.filter q).filter p := by
          intro p q hpq
          rw [List.filter_filter]
          refine List.filter_congr fun x _ => ?_
          cases hp : p x
          · rfl
          · rw [hpq x hp]; rfl
        refine he _ _ (fun x hx => ?_) ▸ List.filter_sublist
        simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append, not_or] at hx ⊢
        exact hx.1
      refine Nat.lt_of_le_of_ne hsub.length_le fun e => ?_
      have heq := hsub.eq_of_length e
      have hin : q ∈ C.filter fun r => !S.contains r.head := List.mem_filter.mpr ⟨hqC, hq'.1⟩
      rw [← heq] at hin
      have := (List.mem_filter.mp hin).2
      simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append, not_or] at this
      exact this.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- shortOf lists the short fact types, and no others. -/
theorem mem_shortOf {U F : List String} {C : List Join.JRule} {k : String} : k ∈ shortOf U F C ↔ Short U F C k := by
  constructor
  · refine shortRounds_sound (fun r hr l hl h => .over hr hl h) _ _ (fun k' hk' => ?_) k
    rcases List.mem_append.mp hk' with hk' | hk'
    · obtain ⟨hU, h⟩ := List.mem_filter.mp hk'
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.any_eq_false, beq_iff_eq] at h
      exact .none hU h.1 h.2
    · obtain ⟨hF, hU⟩ := List.mem_filter.mp hk'
      exact .failed hF (by simpa using hU)
  · intro h
    induction h with
    | none hU hf hn =>
      refine shortRounds_mono _ _ _ _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hU, ?_⟩))
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.any_eq_false, beq_iff_eq]
      exact ⟨hf, hn⟩
    | failed hF hU =>
      exact shortRounds_mono _ _ _ _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hF, by simpa using hU⟩))
    | over hr hl _ ih =>
      exact shortRounds_closed _ _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) _ hr _ hl ih

/-- Whether each fact type a rule's denied legs read is no one of U, or no one of S. -/
def deniesFull (U S : List String) (r : Join.JRule) : Bool :=
  r.legs.all fun l => !l.neg || !U.contains l.ft || !S.contains l.ft

theorem deniesFull_iff {U S : List String} {r : Join.JRule} :
    deniesFull U S r = true ↔ ∀ l ∈ r.legs, l.neg = true → l.ft ∈ U → l.ft ∉ S := by
  simp only [deniesFull, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not]
  constructor
  · intro h l hl hn hU
    rcases h l hl with (h | h) | h
    · rw [hn] at h; cases h
    · exact absurd hU h
    · exact h
  · intro h l hl
    by_cases hn : l.neg = true
    · by_cases hU : l.ft ∈ U
      · exact .inr (h l hl hn hU)
      · exact .inl (.inr hU)
    · exact .inl (.inl (by simpa using hn))

theorem not_deniesFull {U S : List String} {r : Join.JRule} (h : ¬ deniesFull U S r = true) :
    ∃ l ∈ r.legs, l.neg = true ∧ l.ft ∈ S := by
  refine Classical.byContradiction fun hn => h (deniesFull_iff.mpr fun l hl hneg _ hs => hn ⟨l, hl, hneg, hs⟩)

/-- The rules whose denied legs each read a fact type no sentence declares derived (U), or one the rules derive in full
(shortOf), where those are stratified; keepFixed's where they are not. -/
def keepStrat (U F : List String) (C : List Join.JRule) : List Join.JRule :=
  let S := shortOf U F C
  let K := C.filter (deniesFull U S)
  if stratB K then K else keepFixed U C

theorem mem_keepStrat {U F : List String} {C : List Join.JRule} {r : Join.JRule} (h : r ∈ keepStrat U F C) : r ∈ C := by
  dsimp only [keepStrat] at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact mem_keepFixed h

/-- The rules keepStrat keeps are stratified. -/
theorem keepStrat_strat (U F : List String) (C : List Join.JRule) : stratB (keepStrat U F C) = true := by
  dsimp only [keepStrat]
  split
  · assumption
  · exact deniedFixed_strat (keepFixed_fixed U C)

/-- keepStrat keeps every rule keepFixed does: one whose denied legs each read a fact type no sentence declares
derived. -/
theorem keepFixed_keepStrat {U F : List String} {C : List Join.JRule} {r : Join.JRule} (h : r ∈ keepFixed U C) :
    r ∈ keepStrat U F C := by
  dsimp only [keepStrat]
  split
  · refine List.mem_filter.mpr ⟨mem_keepFixed h, deniesFull_iff.mpr fun l hl hn hU => ?_⟩
    have hf := List.all_eq_true.mp (List.mem_filter.mp h).2 l hl
    simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hf
    exact absurd hU hf.1
  · exact h

/-- The rules of a corpus, from the rules its sentences compile to (C), the fact types its sentences declare derived
(U), the consequents of its rule sentences that compile to none (F) and the positions its mandatory constraints read
(B): those keepStrat keeps, the fact types of those posRules leaves out derived short, each deriving a value at each
position of B of the fact type it derives. -/
def rulesOf (B : List (String × Nat)) (U F : List String) (C : List Join.JRule) : List Join.JRule :=
  posRules B (keepStrat U (F ++ dropHeads B C) C)

/-- The fact types a sentence declares derived (U) that the rules K kept of a corpus's rules (C) derive short of what
its sentences say: shortOf's, a rule left out counted with the sentences that compile to none (F). -/
def shortKept (U F : List String) (C K : List Join.JRule) : List String :=
  shortOf U (F ++ (C.filter fun r => !K.contains r).map (·.head)) C

/-- shortKept, each rule looked for among the kept ones of its fact type. -/
def shortKeptFast (U F : List String) (C K : List Join.JRule) : List String :=
  let kept := byKey Join.JRule.head K
  shortOf U (F ++ (C.filter fun r => !(kept.getD r.head []).contains r).map (·.head)) C

@[csimp] theorem shortKept_eq_shortKeptFast : @shortKept = @shortKeptFast := by
  funext U F C K
  simp only [shortKept, shortKeptFast, byKey_contains]

theorem rulesOf_strat (B : List (String × Nat)) (U F : List String) (C : List Join.JRule) :
    stratB (rulesOf B U F C) = true :=
  stratB_sub (fun _ hr => (mem_posRules.mp hr).1) (keepStrat_strat _ _ _)

/-! ### Aggregates: a fold over a bound rule's join -/

/-- The aggregate a fold is. -/
def foldOp : Verbalization.Fold → Agg.AggOp
  | .count => .count
  | .sum => .sum
  | .avg => .avg
  | .max => .max
  | .min => .min

/-- The words a role of a reading is said in: its noun, after the adjective it binds. -/
def roleWords (r : BReading) : Nat → Words
  | 0 => r.head
  | k + 1 => (r.mids[k]?.map fun m => Verbalization.hyph m.2.1 ++ m.2.2).getD []

/-- The variable of the first role of an atom said in the words and with the subscript n names, and held to no value. -/
def namedKey (al : List ((Words × Option Nat) × (Words × Option Nat))) (n : Words × Option Nat)
    (a : Verbalization.Atom) : Option (Words × Option Nat) :=
  (a.ts.zipIdx.find? fun tj => roleWords a.r tj.2 == n.1 && tj.1.sub == n.2 && tj.1.val.isNone).map
    fun tj => Join.varKey al a tj.2 tj.1

/-- A subscript no term of the atoms has. -/
def freshSub (atoms : List Verbalization.Atom) : Nat :=
  (atoms.flatMap fun a => a.ts.filterMap (·.sub)).foldl max 0 + 1

/-- An aggregate sentence's consequent with the first role V names, held to no value, given the subscript n: the fold
binds V's variable, and no antecedent reads it, whatever words the noun V names shares with another term's, as
`total- Amount` shares its noun with the `Amount` it sums. -/
def foldAtom (c : Verbalization.Atom) (v : Words × Option Nat) (n : Nat) : Verbalization.Atom :=
  match c.ts.zipIdx.find? (fun tj => roleWords c.r tj.2 == v.1 && tj.1.sub == v.2 && tj.1.val.isNone) with
  | some (_, j) => { c with ts := c.ts.zipIdx.map fun tj => if tj.2 == j then { tj.1 with sub := some n } else tj.1 }
  | none => c

/-- The aggregate over a join r: its consequent's arguments regrouped as the group's key grp, the value folded xa, and
the other values extra, the fold's answer standing at pos among the head's values. -/
def aggRule (r : Join.JRule) (grp : List Join.Arg) (xa : Join.Arg) (extra : List Join.Arg) (pos : Nat)
    (f : Verbalization.Fold) : Agg.ARule :=
  { head := r.head, jr := { r with out := grp ++ xa :: extra }, nkey := grp.length, pos := pos, op := foldOp f }

/-- Whether an aggregate's join r cannot give it: a leg or a comparison reads the variable va the fold answers, or the
value folded xa or a variable of the key grp is bound by no said leg. -/
def aggBad (r : Join.JRule) (va xa : Join.Arg) (grp : List Join.Arg) : Bool :=
  (r.legs.any fun l => l.args.contains va) || (r.cmps.any fun q => q.a == va || q.b == va) ||
    !((xa :: grp).all fun a => !(a matches .var _) || (saidArgs r).contains a)

/-- A row's values past the key grp and the value folded xa: for a sum every other variable the said legs bind, so a
value is summed once for each row of the join that holds it, and none for another fold, whose answer a value that is
folded twice does not change. -/
def aggExtra (f : Verbalization.Fold) (r : Join.JRule) (xa : Join.Arg) (grp : List Join.Arg) : List Join.Arg :=
  match f with
  | .count | .max | .min => []
  | .sum | .avg => ((saidArgs r).filter fun a => !(xa :: grp).contains a && a matches .var _).eraseDups

/-- An aggregate sentence's aggregate, from the join r its consequent and antecedents compile to as a bound rule's
(Join.jruleOfIn), its subtype links al and its variables ks: the fold's answer stands at the consequent's role V names,
and the group's key is the consequent's other roles, in the order the fact type is declared in; a row is the key and
the value of the role X names in an antecedent, and, for a sum, every other variable the said legs bind, so a value is
summed once for each row of the join that holds it. None where V names no role of the consequent, an antecedent reads
V's variable, or the key or X's variable is bound by no said leg. -/
def aggOfJ (al : List ((Words × Option Nat) × (Words × Option Nat))) (ks : List (Words × Option Nat))
    (c : Verbalization.Atom) (v : Words × Option Nat) (f : Verbalization.Fold) (x : Words × Option Nat)
    (as : List (Bool × Verbalization.Atom)) (r : Join.JRule) : Option Agg.ARule :=
  match namedKey al v c, (as.map (·.2)).findSome? (namedKey al x) with
  | some vk, some xk =>
    match r.out.idxOf? (.var (ks.idxOf vk)) with
    | some pos =>
      if aggBad r (.var (ks.idxOf vk)) (.var (ks.idxOf xk)) (r.out.eraseIdx pos) then none
      else some (aggRule r (r.out.eraseIdx pos) (.var (ks.idxOf xk))
        (aggExtra f r (.var (ks.idxOf xk)) (r.out.eraseIdx pos)) pos f)
    | none => none
  | _, _ => none

theorem aggOfJ_some {al : List ((Words × Option Nat) × (Words × Option Nat))} {ks : List (Words × Option Nat)}
    {c : Verbalization.Atom} {v : Words × Option Nat} {f : Verbalization.Fold} {x : Words × Option Nat}
    {as : List (Bool × Verbalization.Atom)} {r : Join.JRule} {a : Agg.ARule} (h : aggOfJ al ks c v f x as r = some a) :
    ∃ grp xa extra pos, a = aggRule r grp xa extra pos f := by
  unfold aggOfJ at h
  split at h
  · split at h
    · split at h
      · cases h
      · exact ⟨_, _, _, _, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- An aggregate is well formed, its join is the rule's with the consequent regrouped, and its head is the rule's. -/
theorem aggRule_spec (r : Join.JRule) (grp : List Join.Arg) (xa : Join.Arg) (extra : List Join.Arg) (pos : Nat)
    (f : Verbalization.Fold) :
    (aggRule r grp xa extra pos f).WF ∧ (aggRule r grp xa extra pos f).jr.legs = r.legs ∧
      (aggRule r grp xa extra pos f).jr.head = r.head ∧ (aggRule r grp xa extra pos f).head = r.head := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [Agg.ARule.WF, aggRule, List.length_append, List.length_cons]
  omega

/-- Whether an aggregate is kept: its join reads no object type's population and its head is a fact type, and it
derives a value at each position of B of the fact type it derives. -/
def aggKeep (B : List (String × Nat)) (a : Agg.ARule) : Bool :=
  roundJoin a.jr && !a.head.startsWith "OT " && B.all fun bp => bp.1 != a.head || decide (bp.2 < a.nkey + 1)

/-- The aggregates the sentences objs give, each compiled through jr, the bound rules' compiler over the subtype pairs
sp, its consequent's role V names given a subscript of its own (foldAtom), where its consequent's fact type is declared
derived only (don) and aggKeep keeps it; and the values its rules calculate, given by cr, that aggKeep keeps. -/
def aggCandsIn (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (sp : List (Words × Words))
    (don : BReading → Bool) (cr : Verbalization.Obj → Option Agg.ARule) (B : List (String × Nat))
    (objs : List Verbalization.Obj) : List Agg.ARule :=
  objs.filterMap fun o => match o with
    | .agg i c v f x as =>
      if don c.r then
        match jr (.drule i (foldAtom c v (freshSub (c :: as.map (·.2)))) as) with
        | some (_, r) =>
          let c' := foldAtom c v (freshSub (c :: as.map (·.2)))
          let atoms := c' :: as.map (·.2)
          let al := Join.linksIn sp atoms
          (aggOfJ al (Join.keysOf al atoms) c' (v.1, some (freshSub (c :: as.map (·.2)))) f x as r).filter
            (aggKeep B)
        | none => none
      else none
    | o => (cr o).filter (aggKeep B)

/-- The aggregates of A kept beside the rules R, each in turn where the rules and the aggregates kept with it are
stratified as the levels see them (CSchema.lv), after those of acc. -/
def keepEach (R : List Join.JRule) : List Agg.ARule → List Agg.ARule → List Agg.ARule
  | acc, [] => acc
  | acc, a :: as =>
    keepEach R (if stratB (R ++ (acc ++ [a]).map Agg.ARule.stand) then acc ++ [a] else acc) as

theorem keepEach_strat (R : List Join.JRule) :
    ∀ (acc A : List Agg.ARule), stratB (R ++ acc.map Agg.ARule.stand) = true →
      stratB (R ++ (keepEach R acc A).map Agg.ARule.stand) = true
  | acc, [], h => h
  | acc, a :: as, h => by
    unfold keepEach
    split
    · exact keepEach_strat R _ as (by assumption)
    · exact keepEach_strat R _ as h

theorem mem_keepEach {R : List Join.JRule} :
    ∀ {acc A : List Agg.ARule} {a : Agg.ARule}, a ∈ keepEach R acc A → a ∈ acc ∨ a ∈ A
  | acc, [], a, h => .inl h
  | acc, b :: bs, a, h => by
    unfold keepEach at h
    rcases mem_keepEach h with h | h
    · split at h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- The aggregates of A kept beside the stratified rules R: all of them where the rules and they are stratified as the
levels see them, and otherwise those keepEach keeps, one at a time. Checking them together costs one stratification
where most corpora need no other. -/
def keepAggs (R : List Join.JRule) (A : List Agg.ARule) : List Agg.ARule :=
  if stratB (R ++ A.map Agg.ARule.stand) then A else keepEach R [] A

theorem keepAggs_strat {R : List Join.JRule} (A : List Agg.ARule) (h : stratB R = true) :
    stratB (R ++ (keepAggs R A).map Agg.ARule.stand) = true := by
  unfold keepAggs
  split
  · assumption
  · exact keepEach_strat R [] A (by rw [List.map_nil, List.append_nil]; exact h)

theorem mem_keepAggs {R : List Join.JRule} {A : List Agg.ARule} {a : Agg.ARule} (h : a ∈ keepAggs R A) : a ∈ A := by
  unfold keepAggs at h
  split at h
  · exact h
  · exact (mem_keepEach h).resolve_left List.not_mem_nil

/-! ### What is kept: rules and aggregates that deny only what is derived in full -/

/-- The rules C and the aggregates A as the levels see them. -/
def withAggs (C : List Join.JRule) (A : List Agg.ARule) : List Join.JRule := C ++ A.map Agg.ARule.stand

/-- The rules and the aggregates that deny no fact type the two together derive short, the rules deriving a value at
each position of B of the fact type they derive. -/
def fullOf (B : List (String × Nat)) (U F : List String) (C : List Join.JRule) (A : List Agg.ARule) :
    List Join.JRule × List Agg.ARule :=
  let S := shortOf U (F ++ dropHeads B C) (withAggs C A)
  (posRules B (C.filter (deniesFull U S)), A.filter fun a => deniesFull U S a.jr)

/-- The rules and the aggregates of a corpus, from those its sentences compile to (C, A), the fact types its sentences
declare derived (U), the consequents of its rule sentences that compile to none (F) and the positions its mandatory
constraints read (B): fullOf's, where the two are stratified as the levels see them; and otherwise the rules that are
kept with each aggregate's fact type counted short, and beside them the aggregates that deny no fact type then derived
short, each in turn where they stay stratified. -/
def keptOf (B : List (String × Nat)) (U F : List String) (C : List Join.JRule) (A : List Agg.ARule) :
    List Join.JRule × List Agg.ARule :=
  let p := fullOf B U F C A
  if stratB (withAggs p.1 p.2) then p else
    let F' := F ++ A.map (·.head)
    let R := rulesOf B U F' C
    let S := shortKept U F' C R
    (R, keepAggs R (A.filter fun a => deniesFull U S a.jr))

theorem keptOf_strat (B : List (String × Nat)) (U F : List String) (C : List Join.JRule) (A : List Agg.ARule) :
    stratB (withAggs (keptOf B U F C A).1 (keptOf B U F C A).2) = true := by
  unfold keptOf
  dsimp only
  split
  · assumption
  · exact keepAggs_strat _ (rulesOf_strat _ _ _ _)

theorem mem_keptOf_rules {B : List (String × Nat)} {U F : List String} {C : List Join.JRule} {A : List Agg.ARule}
    {r : Join.JRule} (h : r ∈ (keptOf B U F C A).1) : r ∈ C ∧ ∀ p, (r.head, p) ∈ B → p < r.out.length := by
  unfold keptOf at h
  dsimp only at h
  split at h
  · obtain ⟨h1, h2⟩ := mem_posRules.mp h
    exact ⟨(List.mem_filter.mp h1).1, h2⟩
  · obtain ⟨h1, h2⟩ := mem_posRules.mp h
    exact ⟨mem_keepStrat h1, h2⟩

theorem mem_keptOf_aggs {B : List (String × Nat)} {U F : List String} {C : List Join.JRule} {A : List Agg.ARule}
    {a : Agg.ARule} (h : a ∈ (keptOf B U F C A).2) : a ∈ A := by
  unfold keptOf at h
  dsimp only at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact (List.mem_filter.mp (mem_keepAggs h)).1

/-- A rule that derives a value at each position of B, and whose denied legs each read a fact type neither U nor a rule
derives, is kept. -/
theorem keptOf_fixed {B : List (String × Nat)} {U F : List String} {C : List Join.JRule} {A : List Agg.ARule}
    {r : Join.JRule} (h : r ∈ keepFixed U C) (hb : ∀ p, (r.head, p) ∈ B → p < r.out.length) :
    r ∈ (keptOf B U F C A).1 := by
  unfold keptOf
  dsimp only
  split
  · refine mem_posRules.mpr ⟨List.mem_filter.mpr ⟨mem_keepFixed h, deniesFull_iff.mpr fun l hl hn hU => ?_⟩, hb⟩
    have := List.all_eq_true.mp (List.mem_filter.mp h).2 l hl
    simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at this
    exact absurd hU this.1
  · exact mem_posRules.mpr ⟨keepFixed_keepStrat h, hb⟩

/-- The heads a selection leaves out add nothing that is short beside S, where S is closed under the rules and holds
each head left out that a sentence declares derived. -/
theorem Short.within {U F F' : List String} {C C' : List Join.JRule} {k : String} (h : Short U F' C' k)
    (hn : ∀ k ∈ U, k ∉ foldHeads → (∀ r ∈ C', r.head ≠ k) → Short U F C k)
    (hF : ∀ k ∈ F', k ∈ U → Short U F C k)
    (hC : ∀ r ∈ C', ∀ l ∈ r.legs, Short U F C l.ft → Short U F C r.head) : Short U F C k := by
  induction h with
  | none hU hf hr => exact hn _ hU hf hr
  | failed hk hU => exact hF _ hk hU
  | over hr hl _ ih => exact hC _ hr _ hl ih

/-- No rule rulesOf keeps denies a fact type declared derived that the rules it keeps derive short. -/
theorem rulesOf_denied {B : List (String × Nat)} {U F : List String} {C : List Join.JRule} {r : Join.JRule}
    (hr : r ∈ rulesOf B U F C) {l : Join.Leg} (hl : l ∈ r.legs) (hn : l.neg = true) (hU : l.ft ∈ U) :
    l.ft ∉ shortKept U F C (rulesOf B U F C) := by
  intro hs
  have hs := mem_shortOf.mp hs
  have hk := (mem_posRules.mp hr).1
  unfold keepStrat at hk
  dsimp only at hk
  split at hk
  · rename_i hst
    refine (deniesFull_iff (r := r) (U := U) (S := shortOf U (F ++ dropHeads B C) C)).mp (List.mem_filter.mp hk).2 l hl
      hn hU (mem_shortOf.mpr (hs.within (fun k hU hf h => .none hU hf h) (fun k hF hU => ?_) fun r hr l hl h =>
        .over hr hl h))
    rcases List.mem_append.mp hF with hF | hF
    · exact .failed (List.mem_append_left _ hF) hU
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hF
      obtain ⟨hqC, hq⟩ := List.mem_filter.mp hq
      by_cases hp : posKeep B q = true
      · by_cases hd : deniesFull U (shortOf U (F ++ dropHeads B C) C) q = true
        · have hin : q ∈ rulesOf B U F C := by
            refine mem_posRules.mpr ⟨?_, posKeep_iff.mp hp⟩
            unfold keepStrat
            dsimp only
            rw [ite_eq_left hst]
            exact List.mem_filter.mpr ⟨hqC, hd⟩
          have hout : q ∉ rulesOf B U F C := by simpa using hq
          exact absurd hin hout
        · obtain ⟨l', hl', _, h⟩ := not_deniesFull hd
          exact .over hqC hl' (mem_shortOf.mp h)
      · exact .failed (List.mem_append_right _ (List.mem_map.mpr
          ⟨q, List.mem_filter.mpr ⟨hqC, by simpa using hp⟩, rfl⟩)) hU
  · have := List.all_eq_true.mp (List.mem_filter.mp hk).2 l hl
    simp only [hn, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at this
    exact this.1 hU

/-- The fact types a corpus's rules C and aggregates A derive short, those of them that are left out counted with the
sentences that compile to none (F). -/
def shortWith (U F : List String) (C : List Join.JRule) (A : List Agg.ARule) (p : List Join.JRule × List Agg.ARule) :
    List String :=
  shortKept U F (withAggs C A) (withAggs p.1 p.2)

/-- No rule kept and no aggregate kept denies a fact type declared derived that the kept ones derive short: what a
denied leg reads is all that the sentences derive. -/
theorem keptOf_denied {B : List (String × Nat)} {U F : List String} {C : List Join.JRule} {A : List Agg.ARule}
    (hA : ∀ a ∈ A, a.head ∈ U) {l : Join.Leg} (hn : l.neg = true) (hU : l.ft ∈ U)
    (h : (∃ r ∈ (keptOf B U F C A).1, l ∈ r.legs) ∨ ∃ a ∈ (keptOf B U F C A).2, l ∈ a.jr.legs) :
    l.ft ∉ shortWith U F C A (keptOf B U F C A) := by
  intro hs
  have hs := mem_shortOf.mp hs
  by_cases hst : stratB (withAggs (fullOf B U F C A).1 (fullOf B U F C A).2) = true
  · have he : keptOf B U F C A = fullOf B U F C A := by
      unfold keptOf
      dsimp only
      rw [ite_eq_left hst]
    rw [he] at hs h
    have hin : Short U (F ++ dropHeads B C) (withAggs C A) l.ft := by
      refine hs.within (fun k hU hf h => .none hU hf h) (fun k hF hU => ?_) fun r hr l hl h => .over hr hl h
      rcases List.mem_append.mp hF with hF | hF
      · exact .failed (List.mem_append_left _ hF) hU
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hF
        obtain ⟨hqC, hq⟩ := List.mem_filter.mp hq
        have hq : q ∉ withAggs (fullOf B U F C A).1 (fullOf B U F C A).2 := by simpa using hq
        rcases List.mem_append.mp hqC with hc | hc
        · by_cases hp : posKeep B q = true
          · by_cases hd : deniesFull U (shortOf U (F ++ dropHeads B C) (withAggs C A)) q = true
            · exact absurd (List.mem_append_left _ (mem_posRules.mpr
                ⟨List.mem_filter.mpr ⟨hc, hd⟩, posKeep_iff.mp hp⟩)) hq
            · obtain ⟨l', hl', _, h⟩ := not_deniesFull hd
              exact .over hqC hl' (mem_shortOf.mp h)
          · exact .failed (List.mem_append_right _ (List.mem_map.mpr
              ⟨q, List.mem_filter.mpr ⟨hc, by simpa using hp⟩, rfl⟩)) hU
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          by_cases hd : deniesFull U (shortOf U (F ++ dropHeads B C) (withAggs C A)) a.jr = true
          · exact absurd (List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hd⟩, rfl⟩)) hq
          · obtain ⟨l', hl', _, h⟩ := not_deniesFull hd
            exact .over hqC (List.mem_map.mpr ⟨l', hl', rfl⟩) (mem_shortOf.mp h)
    have hin := mem_shortOf.mpr hin
    rcases h with ⟨r, hr, hl⟩ | ⟨a, ha, hl⟩
    · exact deniesFull_iff.mp (List.mem_filter.mp (mem_posRules.mp hr).1).2 l hl hn hU hin
    · exact deniesFull_iff.mp (List.mem_filter.mp ha).2 l hl hn hU hin
  · generalize hF' : F ++ A.map (·.head) = F'
    have he : keptOf B U F C A = (rulesOf B U F' C, keepAggs (rulesOf B U F' C)
        (A.filter fun a => deniesFull U (shortKept U F' C (rulesOf B U F' C)) a.jr)) := by
      unfold keptOf
      dsimp only
      rw [ite_eq_right hst, hF']
    rw [he] at hs h
    have hhead : ∀ a ∈ A, Short U (F' ++ (C.filter fun r => !(rulesOf B U F' C).contains r).map (·.head)) C a.head :=
      fun a ha => .failed (List.mem_append_left _ (hF' ▸ List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
        (hA a ha)
    have hin : l.ft ∈ shortKept U F' C (rulesOf B U F' C) := by
      refine mem_shortOf.mpr (hs.within (fun k hU hf h => .none hU hf fun r hr => h r (List.mem_append_left _ hr))
        (fun k hF hU => ?_) fun r hr l hl h => ?_)
      · rcases List.mem_append.mp hF with hF | hF
        · exact .failed (List.mem_append_left _ (hF' ▸ List.mem_append_left _ hF)) hU
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hF
          obtain ⟨hqC, hq⟩ := List.mem_filter.mp hq
          rcases List.mem_append.mp hqC with hc | hc
          · refine .failed (List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩)) hU
            simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not, withAggs, List.mem_append,
              not_or] at hq ⊢
            exact hq.1
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
            exact hhead a ha
      · rcases List.mem_append.mp hr with hr | hr
        · exact .over hr hl h
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
          exact hhead a ha
    rcases h with ⟨r, hr, hl⟩ | ⟨a, ha, hl⟩
    · exact rulesOf_denied hr hl hn hU hin
    · exact deniesFull_iff.mp (List.mem_filter.mp (mem_keepAggs ha)).2 l hl hn hU hin

/-- The fact types of the consequents of the rule sentences that compile to no rule, no aggregate and no calculated
value. -/
def failedOf (objs : List Verbalization.Obj) : List String :=
  objs.filterMap fun o => if (ruleOf objs o).isEmpty && (aggCandsIn (Join.jruleOf objs) (Join.subPairs objs)
    (derivedOnly objs) (calcOf objs) (mcPosOf (objs.flatMap (mcOf objs))) [o]).isEmpty then ruledKey objs o else none

/-- The aggregates and the calculated values the sentences compile to. -/
def aggsSaid (objs : List Verbalization.Obj) : List Agg.ARule :=
  aggCandsIn (Join.jruleOf objs) (Join.subPairs objs) (derivedOnly objs) (calcOf objs)
    (mcPosOf (objs.flatMap (mcOf objs))) objs

/-- The rules, the aggregates and the calculated values the sentences keep (keptOf). -/
def keptBy (objs : List Verbalization.Obj) : List Join.JRule × List Agg.ARule :=
  keptOf (mcPosOf (objs.flatMap (mcOf objs))) (unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs)) (failedOf objs)
    (objs.flatMap (ruleOf objs)) (aggsSaid objs)

/-- The fact types the sentences declare derived that what is kept of their rules and aggregates derives short of what
they say. -/
def shortHeads (objs : List Verbalization.Obj) : List String :=
  shortWith (unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs)) (failedOf objs) (objs.flatMap (ruleOf objs)) (aggsSaid objs)
    (keptBy objs)

/-- The fact type a rule derives whose consequent is declared derived only is one the sentences declare derived, where a
sentence says a rule for it. -/
theorem jruleOf_derives {objs : List Verbalization.Obj} {i : Bool} {c : Verbalization.Atom}
    {as : List (Bool × Verbalization.Atom)} {b : Bool} {r : Join.JRule} {H : List String} (Y : List String)
    (hH : ∀ k, (Join.resolve objs c.r).map (·.1) = some k → k ∈ H)
    (h : Join.jruleOf objs (.drule i c as) = some (b, r)) (hd : derivedOnly objs c.r = true)
    (ho : r.head.startsWith "OT " = false) : r.head ∈ unfixedIn (declsOf objs) H Y := by
  rcases Join.atomLeg_spec.mp (Join.jruleOf_spec.mp h).2.1 with ⟨pq, hr, _⟩ | ⟨_, _, n, _, he, _⟩
  · have hk := hH r.head (by rw [hr]; rfl)
    unfold derivedOnly at hd
    rw [hr] at hd
    simp only [derivedOnlyIn, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hd
    refine List.mem_filterMap.mpr ⟨(r.head, true), hd.1, ?_⟩
    simp [List.contains_eq_mem, hk]
  · rw [he] at ho
    exact Bool.noConfusion ((startsWith_typeKey.mpr ⟨n, rfl⟩).symm.trans ho)

/-- A rule sentence says a rule for the fact type its consequent names, bound to its variables or not. -/
theorem ruledKey_of_bound {objs : List Verbalization.Obj} {o : Verbalization.Obj} {i : Bool} {c : Verbalization.Atom}
    {as : List (Bool × Verbalization.Atom)} (h : boundOf o = .drule i c as) :
    ruledKey objs o = (Join.resolve objs c.r).map (·.1) := by
  cases o <;> simp only [boundOf, Verbalization.Obj.drule.injEq, reduceCtorEq] at h
  · obtain ⟨-, rfl, -⟩ := h; rfl
  · obtain ⟨-, rfl, -⟩ := h; rfl

/-- The fact type an aggregate of the sentences derives is one they declare derived. -/
theorem aggCands_derives {objs : List Verbalization.Obj} {B : List (String × Nat)} {a : Agg.ARule} (Y : List String)
    (h : a ∈ aggCandsIn (Join.jruleOf objs) (Join.subPairs objs) (derivedOnly objs) (calcOf objs) B objs) :
    a.head ∈ unfixedIn (declsOf objs) (ruledOf objs) Y := by
  have ot : aggKeep B a = true → a.head.startsWith "OT " = false := by
    intro hk
    simp only [aggKeep, Bool.and_eq_true, Bool.not_eq_true'] at hk
    exact hk.1.2
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp h
  cases o with
  | agg i c v f x as =>
    simp only at he
    split at he
    · rename_i hd
      split at he
      · rename_i b r hj
        obtain ⟨he, hk⟩ := Option.filter_eq_some_iff.mp he
        obtain ⟨grp, xa, extra, pos, rfl⟩ := aggOfJ_some he
        have hr : (foldAtom c v (freshSub (c :: as.map (·.2)))).r = c.r := by unfold foldAtom; split <;> rfl
        exact jruleOf_derives Y (fun k he => List.mem_filterMap.mpr ⟨_, ho, by rw [hr] at he; exact he⟩) hj
          (by rw [hr]; exact hd) (ot hk)
      · cases he
    · cases he
  | _ =>
    simp only at he
    obtain ⟨he, hk⟩ := Option.filter_eq_some_iff.mp he
    obtain ⟨_, _, _, _, r, _, _, hb, hd, hj, hc⟩ := calcOfIn_some he
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := calcOfJ_some hc
    exact jruleOf_derives Y (fun k hk' => List.mem_filterMap.mpr ⟨_, ho, by rw [ruledKey_of_bound hb]; exact hk'⟩) hj hd
      (ot hk)

/-! ### Membership tests: rules over fact types declared asserted only -/

/-- The consequent of a rule as a leg, said or denied. -/
def consLeg (r : Join.JRule) (neg : Bool) : Join.Leg := { ft := r.head, args := r.out, neg := neg }

/-- The legs a rule's test denies: the rule's denied legs, then its consequent. -/
def deniedLegs (r : Join.JRule) : List Join.Leg := r.legs.filter (·.neg) ++ [consLeg r true]

/-- Whether neither a join's consequent nor a leg reads an object type's population (Join.typeKey), which the
population holds no facts of, so that a said leg over one would never match and a denied one never exclude. -/
def factLegs (r : Join.JRule) : Bool := !r.head.startsWith "OT " && r.legs.all fun l => !l.ft.startsWith "OT "

/-- A rule the core checks as a test: neither its consequent nor any leg over an object type's population (factLegs);
every variable of its comparisons occurs in a said leg; and no two of the legs its test denies share a variable no said
leg binds. A variable no said leg binds is read inside the one denial that reads it, as some instance; shared by two, it
would be read in each apart, where the sentence speaks of one instance
(`Person has some Badge if Person is a member and it is not true that that Badge is revoked`) or of each
(`A has C if it is not true that A has B`). -/
def testable (r : Join.JRule) : Bool :=
  factLegs r && (r.cmps.all fun c => (Join.vars [c.a, c.b]).all fun i => (saidVars r).contains i) &&
    decide ((deniedLegs r).Pairwise fun l₁ l₂ => ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ saidVars r)

/-- A rule whose consequent's fact type is declared asserted only, as its test: the rule's legs and comparisons with its
consequent denied, answering each binding of its said legs' variables under which its said antecedents hold, no denied
one does and its consequent does not, a variable no said leg binds read inside the one denial that reads it. -/
def testOfJ (r : Join.JRule) : Join.JRule :=
  { head := r.head, out := (saidVars r).eraseDups.map .var, legs := r.legs ++ [consLeg r true], cmps := r.cmps }

/-- An equality's converse as tests, where no two of its legs share a variable its consequent does not hold and every
variable of its comparisons is its consequent's: the converse, the consequent implying each leg and each comparison, a
leg's own variables read inside it, is a test for each leg, the consequent said with that leg in the opposite polarity,
and for each comparison, the consequent said with its complement, each answering the consequent's binding. -/
def converseTests (r : Join.JRule) : List Join.JRule :=
  let out := (Join.vars r.out).eraseDups.map .var
  if decide (r.legs.Pairwise fun l₁ l₂ => ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ Join.vars r.out) &&
      r.cmps.all (fun c => (Join.vars [c.a, c.b]).all fun i => (Join.vars r.out).contains i) then
    (r.legs.map fun l => { head := r.head, out := out, legs := [consLeg r false, { l with neg := !l.neg }] }) ++
      r.cmps.map fun c => { head := r.head, out := out, legs := [consLeg r false], cmps := [{ c with op := c.op.not }] }
  else []

/-- The tests a sentence compiles to, read as a rule bound to its variables (boundOf): for one whose join compiles
(Join.jruleOf_spec), whose consequent's fact type is declared asserted only (assertedOnly) and neither whose consequent
nor any of whose legs is over an object type's population (factLegs), its test where the core checks it (testable), and
for an iff, its converse's. -/
def testsOf (objs : List Verbalization.Obj) (o : Verbalization.Obj) : List Join.JRule :=
  match boundOf o with
  | o@(.drule i c _) =>
    match Join.jruleOf objs o with
    | some (_, r) =>
      if (assertedOnly objs c.r || !grounded r) && factLegs r then
        (if testable r then [testOfJ r] else []) ++ (if i then converseTests r else [])
      else []
    | none => []
  | _ => []

/-- The tests an obliged sentence compiles to, its bound rules compiled by jr. An obligation fills nothing
(deonticOf_rules_lits), and its warnings read the population create commits, which holds the closure's derived facts;
so an obliged rule is read as its test whether its consequent's fact type is declared asserted or derived: for one
whose join compiles and neither whose consequent nor any of whose legs is over an object type's population (factLegs),
its test where the core checks it (testable), and for an iff, its converse's. -/
def obligedTestsIn (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (o : Verbalization.Obj) : List Join.JRule :=
  match boundOf o with
  | o@(.drule i _ _) =>
    match jr o with
    | some (_, r) =>
      if factLegs r then (if testable r then [testOfJ r] else []) ++ (if i then converseTests r else []) else []
    | none => []
  | _ => []

/-- obligedTestsIn over the objects' rule compiler. -/
def obligedTestsOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule :=
  obligedTestsIn (Join.jruleOf objs)

/-- The fact type of the literal relation of the value constraint on the noun n, its words joined by spaces. Where no
word is empty or holds a space, as none the census's lexer reads is (Census.rawLex), two nouns have two keys; and none
is a fact type's name (ftKey), which holds no space. -/
def valKey (n : Words) : String := "VC " ++ " ".intercalate n

/-- Bind each role in primary order. A value absent from the literal
relation at position j makes the whole fact a witness of the violation. -/
def valTest (key k : String) (j ar : Nat) : Join.JRule :=
  let args := (List.range ar).map Join.Arg.var
  { head := k, out := args, legs := [{ ft := k, args }, { ft := key, args := [.var j], neg := true }] }

/-- The value sentences: each one's noun and the values it lists. -/
def valsOf (objs : List Verbalization.Obj) : List (Words × List String) :=
  objs.filterMap fun o => match o with
    | .values n vs => some (n, vs)
    | _ => none

/-- Whether every value sentence on the noun n lists the values vs, in any order and with any repeats. -/
def agreed (vals : List (Words × List String)) (n : Words) (vs : List String) : Bool :=
  vals.all fun p => p.1 != n || (p.2.all (vs.contains ·) && vs.all (p.2.contains ·))

/-- Admission must reject a malformed or conflicting enumeration. Otherwise
filtering by agreement would silently remove the constraint on that noun.
Order and repetition do not matter to membership in the allowed set. -/
def enumerationsOK (objs : List Verbalization.Obj) : Bool :=
  let vals := valsOf objs
  vals.all fun (n, vs) => !n.isEmpty && n.all (fun w => !w.isEmpty && !w.contains ' ') &&
    !vs.isEmpty && agreed vals n vs

/-- The value sentences compiled: those listing a value, on a noun whose value sentences agree. -/
def valsAgreed (vals : List (Words × List String)) : List (Words × List String) :=
  vals.filter fun p => !p.2.isEmpty && agreed vals p.1 p.2

/-- Admission preserves every value sentence, including repeated occurrences. -/
theorem valsAgreed_of_enumerationsOK {objs : List Verbalization.Obj} (h : enumerationsOK objs = true) :
    valsAgreed (valsOf objs) = valsOf objs := by
  apply List.filter_eq_self.mpr
  rintro ⟨n, vs⟩ hp
  have ok := List.all_eq_true.mp h (n, vs) hp
  simp only [Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1.2, ok.2⟩

/-- The literal facts the value sentences state: one fact of a noun's relation for each value, each once. -/
def litsOfV (vals : List (Words × List String)) : List Fact :=
  ((valsAgreed vals).flatMap fun p => p.2.map fun v => (valKey p.1, [v])).eraseDups

/-- The tests the value sentences compile to: for each noun, once, one for each role it plays, as pl answers them. -/
def valTestsOfV (pl : Words → List (String × Nat × Nat)) (vals : List (Words × List String)) : List Join.JRule :=
  ((valsAgreed vals).map (·.1)).eraseDups.flatMap fun n =>
    (pl n).eraseDups.map fun (k, j, ar) => valTest (valKey n) k j ar

/-- A value test lists its said leg first, and the leg binds every variable its consequent reads. -/
theorem valTest_saidFirst (key k : String) (j ar : Nat) :
    SaidFirst (valTest key k j ar) [{ ft := k, args := (List.range ar).map Join.Arg.var }]
      [{ ft := key, args := [.var j], neg := true }] := by
  refine ⟨rfl, by simp, by simp, fun i hi => ?_, by simp [valTest]⟩
  exact ⟨_, List.mem_singleton_self _, hi⟩

/-- At every arity the test returns exactly the rows whose player at the
specified role is absent from the schema's literal relation. -/
theorem mem_valTest {P lits : List Fact} {key k : String} {j ar : Nat} (hj : j < ar) (f : Fact) :
    f ∈ denialViol P lits (valTest key k j ar) ↔
      ∃ (row : List String) (v : String), row.length = ar ∧ row[j]? = some v ∧ (k, row) ∈ withLits lits P ∧
        (key, [v]) ∉ withLits lits P ∧ f = (k, row) := by
  rw [mem_denialViol (valTest_saidFirst key k j ar)]
  let args := (List.range ar).map Join.Arg.var
  have bound : j ∈ Join.vars args := by
    simp [args, Join.vars, List.filterMap_map, Function.comp_def, hj]
  have read (σ : Nat → String) : args.map (Join.ev σ) = (List.range ar).map σ := by
    simp [args, Function.comp_def, Join.ev]
  constructor
  · rintro ⟨σ, hs, hd, -, rfl⟩
    refine ⟨args.map (Join.ev σ), σ j, by simp [args], ?_, hs _ (List.mem_singleton_self _),
      hd _ (List.mem_singleton_self _) σ (fun _ _ _ _ => rfl), rfl⟩
    rw [read]
    simp [List.getElem?_range hj]
  · rintro ⟨row, v, hlen, hv, hrow, hn, rfl⟩
    let σ := fun i => row.getD i ""
    have hr : args.map (Join.ev σ) = row := (read σ).trans (range_getD hlen)
    have value : σ j = v := by simp [σ, List.getD_eq_getElem?_getD, hv]
    refine ⟨σ, ?_, ?_, by simp [valTest], ?_⟩
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      change (k, args.map (Join.ev σ)) ∈ _
      exact hr.symm ▸ hrow
    · intro l hl τ hτ
      obtain rfl := List.mem_singleton.mp hl
      have h := hτ _ (List.mem_singleton_self _) j bound
      change (key, [τ j]) ∉ _
      rwa [h, value]
    · exact congrArg (fun vs => (k, vs)) hr.symm

/-! ### Ring constraints: tests of a binary fact type of one noun -/
/-- A join whose denied legs read only variables its said legs bind answers the bindings under which its said legs are
facts and its denied legs are not. -/
theorem mem_derive_bound {P : List Fact} {q : Join.JRule} {said denied : List Join.Leg}
    (hq : SaidFirst q said denied)
    (hb : ∀ l ∈ denied, ∀ i ∈ Join.vars l.args, ∃ l' ∈ said, i ∈ Join.vars l'.args) (f : Fact) :
    f ∈ Join.derive P q ↔ ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
      (∀ l ∈ denied, (l.ft, l.args.map (Join.ev σ)) ∉ P) ∧
      (∀ c ∈ q.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (q.head, q.out.map (Join.ev σ)) := by
  rw [mem_derive_saidFirst hq]
  have he : ∀ σ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
      ∀ l ∈ denied, l.args.map (Join.ev τ) = l.args.map (Join.ev σ) := by
    intro σ τ h l hl
    apply List.map_congr_left
    intro a ha
    cases a with
    | val c => rfl
    | var i =>
      obtain ⟨l', hl', hi⟩ := hb l hl i (List.mem_filterMap.mpr ⟨.var i, ha, rfl⟩)
      exact h l' hl' i hi
  constructor
  · rintro ⟨σ, hs, hd, hc, rfl⟩
    exact ⟨σ, hs, fun l hl => hd l hl σ (fun _ _ _ _ => rfl), hc, rfl⟩
  · rintro ⟨σ, hs, hd, hc, rfl⟩
    refine ⟨σ, hs, fun l hl τ hτ => ?_, hc, rfl⟩
    rw [he σ τ hτ l hl]
    exact hd l hl

/-- A leg over the binary fact type k at the variables i and j, said or denied. -/
def rleg (k : String) (i j : Nat) (neg : Bool := false) : Join.Leg :=
  { ft := k, args := [.var i, .var j], neg := neg }

/-- A ring constraint's tests over the binary fact type k, for the kinds a join over k tests, each answering the fact of
k at issue: a fact it forbids, which holds, or a fact it requires, which does not. -/
def ringTests (k : String) : Verbalization.Ring → List Join.JRule
  | .irreflexive => [{ head := k, out := [.var 0, .var 0], legs := [rleg k 0 0] }]
  | .asymmetric => [{ head := k, out := [.var 0, .var 1], legs := [rleg k 0 1, rleg k 1 0] }]
  | .antisymmetric =>
      [{ head := k, out := [.var 0, .var 1], legs := [rleg k 0 1, rleg k 1 0], cmps := [⟨.other, .var 0, .var 1⟩] }]
  | .symmetric => [{ head := k, out := [.var 1, .var 0], legs := [rleg k 0 1, rleg k 1 0 true] }]
  | .intransitive => [{ head := k, out := [.var 0, .var 2], legs := [rleg k 0 1, rleg k 1 2, rleg k 0 2] }]
  | .transitive => [{ head := k, out := [.var 0, .var 2], legs := [rleg k 0 1, rleg k 1 2, rleg k 0 2 true] }]
  | .reflexive => [{ head := k, out := [.var 0, .var 0], legs := [rleg k 0 1, rleg k 0 0 true] },
      { head := k, out := [.var 1, .var 1], legs := [rleg k 0 1, rleg k 1 1 true] }]
  | _ => []

/-- The kinds of ring constraint a join over the fact type tests: all but acyclic, whose violation is a path of any
length. -/
def ringTested : Verbalization.Ring → Bool
  | .acyclic => false
  | _ => true

/-- The binary fact type k's facts in P, as a relation of its first value to its second. -/
def ringRel (P : List Fact) (k : String) (x y : String) : Prop := (k, [x, y]) ∈ P

/-- A ring constraint over k as Halpin states it of a population (7.3), the facts of k in P its relation R:
irreflexive, no x R x; asymmetric, no y R x where x R y; antisymmetric, x = y where x R y and y R x; symmetric, y R x
where x R y; intransitive, no x R z where x R y and y R z; transitive, x R z where x R y and y R z; acyclic, no x
reaches itself through R; and reflexive, x R x of each x that plays either role. -/
def ringHolds (P : List Fact) (k : String) : Verbalization.Ring → Prop
  | .irreflexive => ∀ x, ¬ ringRel P k x x
  | .asymmetric => ∀ x y, ringRel P k x y → ¬ ringRel P k y x
  | .antisymmetric => ∀ x y, ringRel P k x y → ringRel P k y x → x = y
  | .symmetric => ∀ x y, ringRel P k x y → ringRel P k y x
  | .intransitive => ∀ x y z, ringRel P k x y → ringRel P k y z → ¬ ringRel P k x z
  | .transitive => ∀ x y z, ringRel P k x y → ringRel P k y z → ringRel P k x z
  | .acyclic => ∀ x, ¬ Relation.TransGen (ringRel P k) x x
  | .reflexive => ∀ x, (∃ y, ringRel P k x y ∨ ringRel P k y x) → ringRel P k x x

/-- What a ring constraint over k forbids or requires of the population P, as the facts at issue. A fact it forbids,
which holds: of irreflexive, a fact of a value with itself; of asymmetric, a fact whose inverse holds; of antisymmetric,
a fact of two values that differ whose inverse holds; of intransitive, x R z where x R y and y R z hold; of acyclic, a
fact on a cycle. A fact it requires, which does not hold: of symmetric, the inverse of a fact; of transitive, x R z
where x R y and y R z hold; of reflexive, x R x of each x that plays either role. -/
def ringViol (P : List Fact) (k : String) : Verbalization.Ring → Fact → Prop
  | .irreflexive, f => ∃ x, (k, [x, x]) ∈ P ∧ f = (k, [x, x])
  | .asymmetric, f => ∃ x y, (k, [x, y]) ∈ P ∧ (k, [y, x]) ∈ P ∧ f = (k, [x, y])
  | .symmetric, f => ∃ x y, (k, [x, y]) ∈ P ∧ (k, [y, x]) ∉ P ∧ f = (k, [y, x])
  | .intransitive, f => ∃ x y z, (k, [x, y]) ∈ P ∧ (k, [y, z]) ∈ P ∧ (k, [x, z]) ∈ P ∧ f = (k, [x, z])
  | .transitive, f => ∃ x y z, (k, [x, y]) ∈ P ∧ (k, [y, z]) ∈ P ∧ (k, [x, z]) ∉ P ∧ f = (k, [x, z])
  | .reflexive, f => ∃ x, (∃ y, (k, [x, y]) ∈ P ∨ (k, [y, x]) ∈ P) ∧ (k, [x, x]) ∉ P ∧ f = (k, [x, x])
  | .antisymmetric, f => ∃ x y, x ≠ y ∧ (k, [x, y]) ∈ P ∧ (k, [y, x]) ∈ P ∧ f = (k, [x, y])
  | .acyclic, f => ∃ x y, (k, [x, y]) ∈ P ∧ Relation.TransGen (ringRel P k) y x ∧ f = (k, [x, y])

private theorem transGen_head {r : String → String → Prop} {a c : String} (h : Relation.TransGen r a c) :
    r a c ∨ ∃ b, r a b ∧ Relation.TransGen r b c := by
  induction h with
  | single h => exact .inl h
  | tail _ hbc ih =>
    rcases ih with h | ⟨b', h1, h2⟩
    · exact .inr ⟨_, h, .single hbc⟩
    · exact .inr ⟨b', h1, .tail h2 hbc⟩

private theorem transGen_cons {r : String → String → Prop} {a b c : String} (hab : r a b)
    (h : Relation.TransGen r b c) : Relation.TransGen r a c := by
  induction h with
  | single hbc => exact .tail (.single hab) hbc
  | tail _ hcd ih => exact .tail ih hcd

private theorem transGen_swap {r : String → String → Prop} {a b : String} (h : Relation.TransGen r a b) :
    Relation.TransGen (fun x y => r y x) b a := by
  induction h with
  | single h => exact .single h
  | tail _ hbc ih => exact transGen_cons (r := fun x y => r y x) hbc ih

/-- A population passes a ring constraint's facts at issue, none answering, exactly where the constraint holds as
Halpin states it. -/
theorem ringHolds_iff {P : List Fact} {k : String} {rk : Verbalization.Ring} :
    (∀ f, ¬ ringViol P k rk f) ↔ ringHolds P k rk := by
  cases rk with
  | irreflexive =>
    exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, fun h f ⟨x, hx, _⟩ => h x hx⟩
  | asymmetric =>
    exact ⟨fun h x y hxy hyx => h _ ⟨x, y, hxy, hyx, rfl⟩, fun h f ⟨x, y, hxy, hyx, _⟩ => h x y hxy hyx⟩
  | antisymmetric =>
    exact ⟨fun h x y hxy hyx => Classical.byContradiction fun hne => h _ ⟨x, y, hne, hxy, hyx, rfl⟩,
      fun h f ⟨x, y, hne, hxy, hyx, _⟩ => hne (h x y hxy hyx)⟩
  | symmetric =>
    exact ⟨fun h x y hxy => Classical.byContradiction fun hn => h _ ⟨x, y, hxy, hn, rfl⟩,
      fun h f ⟨x, y, hxy, hn, _⟩ => hn (h x y hxy)⟩
  | intransitive =>
    exact ⟨fun h x y z hxy hyz hxz => h _ ⟨x, y, z, hxy, hyz, hxz, rfl⟩,
      fun h f ⟨x, y, z, hxy, hyz, hxz, _⟩ => h x y z hxy hyz hxz⟩
  | transitive =>
    exact ⟨fun h x y z hxy hyz => Classical.byContradiction fun hn => h _ ⟨x, y, z, hxy, hyz, hn, rfl⟩,
      fun h f ⟨x, y, z, hxy, hyz, hn, _⟩ => hn (h x y z hxy hyz)⟩
  | acyclic =>
    refine ⟨fun h x hx => ?_, fun h f ⟨x, y, hxy, hyx, _⟩ => h x (transGen_cons hxy hyx)⟩
    rcases transGen_head hx with hxx | ⟨b, hxb, hbx⟩
    · exact h _ ⟨x, x, hxx, .single hxx, rfl⟩
    · exact h _ ⟨x, b, hxb, hbx, rfl⟩
  | reflexive =>
    exact ⟨fun h x hp => Classical.byContradiction fun hn => h _ ⟨x, hp, hn, rfl⟩,
      fun h f ⟨x, hp, hn, _⟩ => hn (h x hp)⟩

private theorem sigma2 {p : String → String → Prop} : (∃ σ : Nat → String, p (σ 0) (σ 1)) ↔ ∃ x y, p x y :=
  ⟨fun ⟨σ, h⟩ => ⟨_, _, h⟩, fun ⟨x, y, h⟩ => ⟨fun i => if i = 0 then x else y, by simpa using h⟩⟩

private theorem sigma3 {p : String → String → String → Prop} :
    (∃ σ : Nat → String, p (σ 0) (σ 1) (σ 2)) ↔ ∃ x y z, p x y z :=
  ⟨fun ⟨σ, h⟩ => ⟨_, _, _, h⟩,
    fun ⟨x, y, z, h⟩ => ⟨fun i => if i = 0 then x else if i = 1 then y else z, by simpa using h⟩⟩

/-- A ring constraint's tests answer, over a population, the facts at issue its kind says. -/
theorem mem_ringTests_derive {P : List Fact} {k : String} {rk : Verbalization.Ring} (ht : ringTested rk = true)
    (f : Fact) : (∃ q ∈ ringTests k rk, f ∈ Join.derive P q) ↔ ringViol P k rk f := by
  cases rk with
  | irreflexive =>
    simp only [ringTests, ringViol, List.mem_singleton, exists_eq_left]
    rw [mem_derive_bound (said := [rleg k 0 0]) (denied := [])
      ⟨by simp, by simp [rleg], by simp, (Join.safeB_iff _).mp rfl⟩ (by simp)]
    simp only [List.mem_singleton, forall_eq, rleg, List.map_cons, List.map_nil, Join.ev,
      false_imp_iff, implies_true, true_and, List.mem_nil_iff]
    exact ⟨fun ⟨σ, h, e⟩ => ⟨σ 0, h, e⟩, fun ⟨x, h, e⟩ => ⟨fun _ => x, h, e⟩⟩
  | asymmetric =>
    simp only [ringTests, ringViol, List.mem_singleton, exists_eq_left]
    rw [mem_derive_bound (said := [rleg k 0 1, rleg k 1 0]) (denied := [])
      ⟨by simp, by simp [rleg], by simp, (Join.safeB_iff _).mp rfl⟩ (by simp)]
    simp only [List.mem_cons, forall_eq_or_imp, rleg, List.map_cons, List.map_nil,
      Join.ev, false_imp_iff, implies_true, true_and, List.mem_nil_iff, and_assoc]
    exact sigma2 (p := fun x y => (k, [x, y]) ∈ P ∧ (k, [y, x]) ∈ P ∧ f = (k, [x, y]))
  | symmetric =>
    simp only [ringTests, ringViol, List.mem_singleton, exists_eq_left]
    rw [mem_derive_bound (said := [rleg k 0 1]) (denied := [rleg k 1 0 true])
      ⟨by simp, by simp [rleg], by simp [rleg], (Join.safeB_iff _).mp rfl⟩
      (by intro l hl i hi; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨rleg k 0 1, by simp, ?_⟩; simp [rleg, Join.vars] at hi ⊢; omega)]
    simp only [List.mem_singleton, forall_eq, rleg, List.map_cons, List.map_nil, Join.ev,
      false_imp_iff, implies_true, true_and, List.mem_nil_iff]
    exact sigma2 (p := fun x y => (k, [x, y]) ∈ P ∧ (k, [y, x]) ∉ P ∧ f = (k, [y, x]))
  | intransitive =>
    simp only [ringTests, ringViol, List.mem_singleton, exists_eq_left]
    rw [mem_derive_bound (said := [rleg k 0 1, rleg k 1 2, rleg k 0 2]) (denied := [])
      ⟨by simp, by simp [rleg], by simp, (Join.safeB_iff _).mp rfl⟩ (by simp)]
    simp only [List.mem_cons, forall_eq_or_imp, rleg, List.map_cons, List.map_nil,
      Join.ev, false_imp_iff, implies_true, true_and, List.mem_nil_iff, and_assoc]
    exact sigma3 (p := fun x y z => (k, [x, y]) ∈ P ∧ (k, [y, z]) ∈ P ∧ (k, [x, z]) ∈ P ∧ f = (k, [x, z]))
  | transitive =>
    simp only [ringTests, ringViol, List.mem_singleton, exists_eq_left]
    rw [mem_derive_bound (said := [rleg k 0 1, rleg k 1 2]) (denied := [rleg k 0 2 true])
      ⟨by simp, by simp [rleg], by simp [rleg], (Join.safeB_iff _).mp rfl⟩
      (by intro l hl i hi; simp only [List.mem_singleton] at hl; subst hl
          simp only [rleg, Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨rleg k 0 1, by simp, by simp [rleg, Join.vars]⟩
          · exact ⟨rleg k 1 2, by simp, by simp [rleg, Join.vars]⟩)]
    simp only [List.mem_cons, forall_eq_or_imp, rleg, List.map_cons, List.map_nil,
      Join.ev, false_imp_iff, implies_true, true_and, List.mem_nil_iff, and_assoc]
    exact sigma3 (p := fun x y z => (k, [x, y]) ∈ P ∧ (k, [y, z]) ∈ P ∧ (k, [x, z]) ∉ P ∧ f = (k, [x, z]))
  | reflexive =>
    have h1 := mem_derive_bound (P := P) (said := [rleg k 0 1]) (denied := [rleg k 0 0 true])
      (q := { head := k, out := [.var 0, .var 0], legs := [rleg k 0 1, rleg k 0 0 true] })
      ⟨by simp, by simp [rleg], by simp [rleg], (Join.safeB_iff _).mp rfl⟩
      (by intro l hl i hi; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨rleg k 0 1, by simp, ?_⟩; simp [rleg, Join.vars] at hi ⊢; omega) f
    have h2 := mem_derive_bound (P := P) (said := [rleg k 0 1]) (denied := [rleg k 1 1 true])
      (q := { head := k, out := [.var 1, .var 1], legs := [rleg k 0 1, rleg k 1 1 true] })
      ⟨by simp, by simp [rleg], by simp [rleg], (Join.safeB_iff _).mp rfl⟩
      (by intro l hl i hi; simp only [List.mem_singleton] at hl; subst hl
          refine ⟨rleg k 0 1, by simp, ?_⟩; simp [rleg, Join.vars] at hi ⊢; omega) f
    simp only [ringTests, ringViol, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [h1, h2]
    simp only [List.mem_singleton, forall_eq, rleg, List.map_cons, List.map_nil, Join.ev,
      false_imp_iff, implies_true, true_and, List.mem_nil_iff]
    constructor
    · rintro (⟨σ, h, hn, rfl⟩ | ⟨σ, h, hn, rfl⟩)
      · exact ⟨σ 0, ⟨σ 1, .inl h⟩, hn, rfl⟩
      · exact ⟨σ 1, ⟨σ 0, .inr h⟩, hn, rfl⟩
    · rintro ⟨x, ⟨y, h | h⟩, hn, rfl⟩
      · exact .inl ⟨fun i => if i = 0 then x else y, by simpa using h, by simpa using hn, by simp⟩
      · exact .inr ⟨fun i => if i = 0 then y else x, by simpa using h, by simpa using hn, by simp⟩
  | antisymmetric =>
    simp only [ringTests, ringViol, List.mem_singleton, exists_eq_left]
    rw [mem_derive_bound (said := [rleg k 0 1, rleg k 1 0]) (denied := [])
      ⟨by simp, by simp [rleg], by simp, (Join.safeB_iff _).mp rfl⟩ (by simp)]
    simp only [List.mem_cons, forall_eq_or_imp, rleg, List.map_cons, List.map_nil, Join.ev, false_imp_iff,
      implies_true, true_and, List.mem_nil_iff, and_assoc, Join.holds, bne_iff_ne, and_true]
    refine Iff.trans (sigma2 (p := fun x y => (k, [x, y]) ∈ P ∧ (k, [y, x]) ∈ P ∧ x ≠ y ∧ f = (k, [x, y]))) ?_
    exact ⟨fun ⟨x, y, h, h', n, e⟩ => ⟨x, y, n, h, h', e⟩, fun ⟨x, y, n, h, h', e⟩ => ⟨x, y, h, h', n, e⟩⟩
  | acyclic => simp [ringTested] at ht

/-- The kinds no join tests compile to no test. -/
theorem ringTests_untested {k : String} {rk : Verbalization.Ring} (h : ringTested rk = false) :
    ringTests k rk = [] := by
  cases rk <;> simp_all [ringTested, ringTests]

/-- A ring constraint's tests, of a kind a join tests, answer, as the core checks a test over a population beside the
schema's literal relations (denialViol), the facts at issue its kind says over that population (ringViol). -/
theorem mem_ringTests {P lits : List Fact} {k : String} {rk : Verbalization.Ring} (ht : ringTested rk = true)
    (f : Fact) : (∃ q ∈ ringTests k rk, f ∈ denialViol P lits q) ↔ ringViol (withLits lits P) k rk f :=
  mem_ringTests_derive ht f

/-- A fact of the binary fact type k as its inverse reading says it: its two values swapped. -/
def inverseOf (k : String) (f : Fact) : Fact := if f.1 = k then (f.1, f.2.reverse) else f

theorem inverseOf_pair (k x y : String) : inverseOf k (k, [x, y]) = (k, [y, x]) := by simp [inverseOf]

theorem inverseOf_inverseOf (k : String) (f : Fact) : inverseOf k (inverseOf k f) = f := by
  obtain ⟨a, b⟩ := f
  unfold inverseOf
  by_cases h : a = k <;> simp [h]

theorem mem_map_inverseOf {P : List Fact} {k x y : String} : (k, [x, y]) ∈ P.map (inverseOf k) ↔ (k, [y, x]) ∈ P := by
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := List.mem_map.mp h
    have := congrArg (inverseOf k) he
    rw [inverseOf_inverseOf, inverseOf_pair] at this
    exact this ▸ hg
  · intro h
    exact List.mem_map.mpr ⟨_, h, inverseOf_pair k y x⟩

/-- A ring constraint said in the inverse reading of k is the same constraint: over the population as the inverse
reading reads it, its violations are the facts at issue over the population, each as the inverse reading says it. -/
theorem ringViol_inverse {P : List Fact} {k : String} {rk : Verbalization.Ring} (f : Fact) :
    ringViol (P.map (inverseOf k)) k rk f ↔ ringViol P k rk (inverseOf k f) := by
  cases rk with
  | irreflexive =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, h, rfl⟩; exact ⟨x, h, inverseOf_pair k x x⟩
    · rintro ⟨x, h, e⟩
      refine ⟨x, h, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | asymmetric =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨y, x, h1, h2, inverseOf_pair k x y⟩
    · rintro ⟨x, y, h1, h2, e⟩
      refine ⟨y, x, h1, h2, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | symmetric =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨y, x, h1, h2, inverseOf_pair k y x⟩
    · rintro ⟨x, y, h1, h2, e⟩
      refine ⟨y, x, h1, h2, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | intransitive =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, y, z, h1, h2, h3, rfl⟩; exact ⟨z, y, x, h2, h1, h3, inverseOf_pair k x z⟩
    · rintro ⟨x, y, z, h1, h2, h3, e⟩
      refine ⟨z, y, x, h2, h1, h3, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | transitive =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, y, z, h1, h2, h3, rfl⟩; exact ⟨z, y, x, h2, h1, h3, inverseOf_pair k x z⟩
    · rintro ⟨x, y, z, h1, h2, h3, e⟩
      refine ⟨z, y, x, h2, h1, h3, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | reflexive =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, ⟨y, h | h⟩, hn, rfl⟩
      · exact ⟨x, ⟨y, .inr h⟩, hn, inverseOf_pair k x x⟩
      · exact ⟨x, ⟨y, .inl h⟩, hn, inverseOf_pair k x x⟩
    · rintro ⟨x, ⟨y, h | h⟩, hn, e⟩
      all_goals
        refine ⟨x, ⟨y, ?_⟩, hn, ?_⟩
        · first | exact .inr h | exact .inl h
        · have := congrArg (inverseOf k) e
          rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | antisymmetric =>
    simp only [ringViol, mem_map_inverseOf]
    constructor
    · rintro ⟨x, y, hne, h1, h2, rfl⟩; exact ⟨y, x, Ne.symm hne, h1, h2, inverseOf_pair k x y⟩
    · rintro ⟨x, y, hne, h1, h2, e⟩
      refine ⟨y, x, Ne.symm hne, h1, h2, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this
  | acyclic =>
    have hr : ringRel (P.map (inverseOf k)) k = fun a b => ringRel P k b a :=
      funext fun a => funext fun b => propext mem_map_inverseOf
    simp only [ringViol, mem_map_inverseOf, hr]
    constructor
    · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨y, x, h1, transGen_swap h2, inverseOf_pair k x y⟩
    · rintro ⟨x, y, h1, h2, e⟩
      refine ⟨y, x, h1, transGen_swap (r := ringRel P k) h2, ?_⟩
      have := congrArg (inverseOf k) e
      rwa [inverseOf_inverseOf, inverseOf_pair] at this

/-- The inverse reading is the alternate a ring is declared with: its placement reads a fact's two values swapped
(permOf_ring), as inverseOf does. -/
theorem inverseOf_alt {prim alt : BReading} {a : Words} {p q : List Nat} (hn : Join.nounsOf alt = [a, a])
    (h : Join.permOf prim alt = some (p, q)) (k x y : String) :
    inverseOf k (k, [x, y]) = (k, Join.toAlt p [x, y]) := by
  rw [permOf_ring hn h]
  simp [inverseOf, Join.toAlt]

/-- A ring constraint's tests each list their said legs first, and their said legs bind every variable their
consequent reads. -/
theorem ringTests_testWF {k : String} {rk : Verbalization.Ring} {q : Join.JRule} (h : q ∈ ringTests k rk) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  cases rk <;> simp only [ringTests, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | (subst h; exact ⟨rfl, (Join.safeB_iff _).mp rfl⟩)
    | (rcases h with rfl | rfl <;> exact ⟨rfl, (Join.safeB_iff _).mp rfl⟩)

/-- The tests a ring sentence compiles to: where its reading is binary, has one noun at both roles, and names a fact
type, as the reading the fact type is declared in or as an alternate, the tests of its kind over that fact type, derived
or asserted. -/
def ringOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule
  | .ring rk r =>
    match r.mids, Join.resolve objs r with
    | [m], some (k, _) => if m.2.2 == r.head then ringTests k rk else []
    | _, _ => []
  | _ => []

/-- The ring tests of sentences os, over the declarations of objs, are the ring sentences' among them: each, where its
reading is binary with one noun twice and names a fact type, tests that fact type as its kind says. -/
theorem mem_ringOf {objs os : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ os.flatMap (ringOf objs) ↔ ∃ rk r m k pq, Verbalization.Obj.ring rk r ∈ os ∧ r.mids = [m] ∧
      m.2.2 = r.head ∧ Join.resolve objs r = some (k, pq) ∧ t ∈ ringTests k rk := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, ht⟩
    unfold ringOf at ht
    split at ht
    · rename_i rk r
      split at ht
      · rename_i m k pq hm hres
        split at ht
        · rename_i hc
          exact ⟨rk, r, m, k, pq, ho, hm, beq_iff_eq.mp hc, hres, ht⟩
        · cases ht
      · cases ht
    · cases ht
  · rintro ⟨rk, r, m, k, pq, ho, hm, he, hres, ht⟩
    refine ⟨_, ho, ?_⟩
    simp only [ringOf, hm, hres, he, beq_self_eq_true, ↓reduceIte]
    exact ht

/-! ### Choice constraints: an exclusion and an inclusive-or over what is said of one noun's object

A clause says its noun's object plays a unary fact type, or is a member of a subtype. -/

/-- What a clause says of an object: a fact type, and what its fact holds after the object, a value or the object again
(none). Nothing follows the object of a unary fact type. Of a subtype's clause, that Theme is a Dark Theme, the fact
type is the one that says the subtype's members, and the object follows itself, or instance-of, and the subtype's name
follows it (Join.memberLegIn). -/
structure Clause where
  ft : String
  after : List (Option String) := []
deriving DecidableEq, Repr

/-- What stands after the object, as a leg's argument. -/
def Clause.arg : Option String → Join.Arg
  | some v => .val v
  | none => .var 0

/-- A clause's leg at the variable 0, said or denied. -/
def Clause.leg (c : Clause) (neg : Bool := false) : Join.Leg :=
  { ft := c.ft, args := .var 0 :: c.after.map Clause.arg, neg := neg }

/-- The fact a clause says of the object x. -/
def Clause.fact (c : Clause) (x : String) : Fact := (c.ft, x :: c.after.map (·.getD x))

theorem Clause.leg_fact (c : Clause) (neg : Bool) (σ : Nat → String) :
    ((c.leg neg).ft, (c.leg neg).args.map (Join.ev σ)) = c.fact (σ 0) := by
  simp only [Clause.leg, Clause.fact, List.map_cons, List.map_map, Join.ev, Prod.mk.injEq, List.cons.injEq, true_and]
  refine List.map_congr_left fun a _ => ?_
  cases a <;> rfl

theorem Clause.leg_vars (c : Clause) (neg : Bool) (i : Nat) : i ∈ Join.vars (c.leg neg).args ↔ i = 0 := by
  simp only [Clause.leg, Join.vars, List.mem_filterMap, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨a, rfl | ⟨b, _, rfl⟩, h⟩
    · simpa using h.symm
    · cases b <;> simp [Clause.arg] at h
      exact h.symm
  · rintro rfl
    exact ⟨.var 0, Or.inl rfl, rfl⟩

/-- The clause a leg says of the variable 0, where it is one: the variable first, and it or a value at each other
place. -/
def clauseOfLeg (l : Join.Leg) : Option Clause :=
  let c : Clause := { ft := l.ft, after := l.args.tail.map fun | .val v => some v | .var _ => none }
  if c.leg = l then some c else none

theorem clauseOfLeg_some {l : Join.Leg} {c : Clause} : clauseOfLeg l = some c ↔ c.leg = l := by
  unfold clauseOfLeg
  constructor
  · intro h
    simp only at h
    split at h
    · rename_i hc; cases h; exact hc
    · cases h
  · rintro rfl
    have ha : (c.leg.args.tail.map fun | .val v => some v | .var _ => none) = c.after := by
      simp only [Clause.leg, List.tail_cons, List.map_map]
      conv => rhs; rw [← List.map_id c.after]
      refine List.map_congr_left fun a _ => ?_
      cases a <;> rfl
    simp only [ha, show c.leg.ft = c.ft from rfl, ite_true]

/-- A subtype that a clause names, is a Dark Theme, over the subtype pairs sp: one of the noun's own. -/
def subtypeSaid (sp : List (Words × Words)) (x : Words) : Words → Option Words
  | "is" :: art :: n => if (art = "a" ∨ art = "an") ∧ n ≠ x ∧ Join.isSubOf sp sp.length n x = true then some n else none
  | _ => none

/-- What a clause says of its noun's object: the unary fact type it names, and else membership of the subtype it
names. -/
def clauseIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) (x c : Words) : Option Clause :=
  match res ⟨x, [], c⟩ with
  | some kp => some ⟨kp.1, []⟩
  | none => (subtypeSaid sp x c).bind fun n => (Join.memberLegIn sp vt res n (.var 0)).bind clauseOfLeg

/-- A clause says a unary fact type of its noun's object, or where it names none, that the object is a member of the
noun's subtype it names, as a rule's leg says it. -/
theorem clauseIn_some {sp : List (Words × Words)} {vt : Words → Bool}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {x c : Words} {k : Clause} :
    clauseIn sp vt res x c = some k ↔ (∃ pq, res ⟨x, [], c⟩ = some (k.ft, pq) ∧ k.after = []) ∨
      (res ⟨x, [], c⟩ = none ∧ ∃ n, subtypeSaid sp x c = some n ∧
        Join.memberLegIn sp vt res n (.var 0) = some k.leg) := by
  unfold clauseIn
  cases hr : res ⟨x, [], c⟩ with
  | some kp =>
    obtain ⟨ft, after⟩ := k
    simp only [Option.some.injEq, Clause.mk.injEq, reduceCtorEq, false_and, or_false]
    exact ⟨fun ⟨h1, h2⟩ => ⟨kp.2, by rw [← h1], h2.symm⟩, fun ⟨_, h1, h2⟩ => ⟨by rw [h1], h2.symm⟩⟩
  | none =>
    simp only [Option.bind_eq_some_iff, clauseOfLeg_some, reduceCtorEq, false_and, exists_false, false_or, true_and]
    exact ⟨fun ⟨n, hn, l, hl, hk⟩ => ⟨n, hn, by rw [hl, hk]⟩, fun ⟨n, hn, hl⟩ => ⟨n, hn, _, hl, rfl⟩⟩

/-- What a choice's clauses say, where every clause says a fact type or a subtype. -/
def clausesIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) (x : Words) (cs : List Words) :
    Option (List Clause) :=
  cs.mapM (clauseIn sp vt res x)

/-- What a choice's clauses say over the objects. -/
def clausesOf (objs : List Verbalization.Obj) : Words → List Words → Option (List Clause) :=
  clausesIn (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs)

/-- Whether a choice is an exclusion, at most one of its clauses holding (at most one, exactly one). -/
def exclH : Verbalization.Holds → Bool
  | .atMostOne | .exactlyOne => true
  | .atLeastOne => false

/-- Whether a choice is an inclusive-or, at least one of its clauses holding (at least one, exactly one); Halpin's
exclusive-or, exactly one, is an exclusion and an inclusive-or together. -/
def inclH : Verbalization.Holds → Bool
  | .atLeastOne | .exactlyOne => true
  | .atMostOne => false

/-- Each two members of a list, once each, in the list's order. -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ pairsOf as

/-- The values of a fact of a binary role's fact type, x at the role (its place j) and y at the other. -/
def roleArgs {α : Type} (j : Nat) (x y : α) : List α := if j = 0 then [x, y] else [y, x]

theorem roleArgs_map {α β : Type} (f : α → β) (j : Nat) (x y : α) :
    (roleArgs j x y).map f = roleArgs j (f x) (f y) := by
  unfold roleArgs; split <;> rfl

/-- The leg of a role a noun plays, its binary fact type and its place: the variable 0 at the role, 1 at the other. -/
def roleLeg (r : String × Nat) : Join.Leg := { ft := r.1, args := roleArgs r.2 (.var 0) (.var 1) }

/-- An exclusion's test of two of its clauses: the objects of which both hold, as the first clause's facts. -/
def exclTest (p : Clause × Clause) : Join.JRule :=
  { head := p.1.ft, out := p.1.leg.args, legs := [p.1.leg, p.2.leg] }

/-- An inclusive-or's test of a role its noun plays: the objects that play the role and of which none of the clauses ks
holds. -/
def inclTest (ks : List Clause) (r : String × Nat) : Join.JRule :=
  { head := r.1, out := [.var 0], legs := roleLeg r :: ks.map (·.leg true) }

/-- A choice's tests over its clauses ks and the roles pl its noun plays: of an exclusion, a test of each two of ks
(exclTest); of an inclusive-or, a test of each role of pl (inclTest). -/
def choiceTests (h : Verbalization.Holds) (ks : List Clause) (pl : List (String × Nat)) : List Join.JRule :=
  (if exclH h then (pairsOf ks).map exclTest else []) ++ (if inclH h then pl.map (inclTest ks) else [])

/-- What a choice forbids of a population P, as the facts at issue: of an exclusion, the first of two of ks's facts of
an object, where both hold of it; of an inclusive-or, the fact of a role of pl's fact type and an object that plays the
role and of which none of ks holds. -/
def choiceViol (P : List Fact) (h : Verbalization.Holds) (ks : List Clause) (pl : List (String × Nat)) (f : Fact) :
    Prop :=
  (exclH h = true ∧ ∃ p ∈ pairsOf ks, ∃ x, p.1.fact x ∈ P ∧ p.2.fact x ∈ P ∧ f = p.1.fact x) ∨
    (inclH h = true ∧ ∃ r ∈ pl, ∃ x y, (r.1, roleArgs r.2 x y) ∈ P ∧ (∀ k ∈ ks, k.fact x ∉ P) ∧ f = (r.1, [x]))

/-- A choice as Halpin states it of a population P: of an exclusion, no two of its clauses ks hold of one object; of an
inclusive-or, one of them holds of each object that plays a role of pl, the objects that play a role of pl being the
noun's population as a mandatory counts it (mcOf). -/
def choiceHolds (P : List Fact) (h : Verbalization.Holds) (ks : List Clause) (pl : List (String × Nat)) : Prop :=
  (exclH h = true → ∀ p ∈ pairsOf ks, ∀ x, p.1.fact x ∈ P → p.2.fact x ∉ P) ∧
    (inclH h = true → ∀ r ∈ pl, ∀ x y, (r.1, roleArgs r.2 x y) ∈ P → ∃ k ∈ ks, k.fact x ∈ P)

/-- A population passes a choice's facts at issue, none answering, exactly where the choice holds as Halpin states
it. -/
theorem choiceHolds_iff {P : List Fact} {h : Verbalization.Holds} {ks : List Clause} {pl : List (String × Nat)} :
    (∀ f, ¬ choiceViol P h ks pl f) ↔ choiceHolds P h ks pl := by
  constructor
  · intro hv
    refine ⟨fun he p hp x h1 h2 => hv _ (.inl ⟨he, p, hp, x, h1, h2, rfl⟩), fun hi r hr x y hxy => ?_⟩
    exact Classical.byContradiction fun hn =>
      hv _ (.inr ⟨hi, r, hr, x, y, hxy, fun k hk hkx => hn ⟨k, hk, hkx⟩, rfl⟩)
  · rintro ⟨he, hi⟩ f (⟨hx, p, hp, x, h1, h2, -⟩ | ⟨hx, r, hr, x, y, hxy, hn, -⟩)
    · exact he hx p hp x h1 h2
    · obtain ⟨k, hk, hkx⟩ := hi hx r hr x y hxy
      exact hn k hk hkx

/-- An exclusion's test lists its two said legs, which bind what it answers. -/
theorem exclTest_saidFirst (p : Clause × Clause) : SaidFirst (exclTest p) [p.1.leg, p.2.leg] [] := by
  refine ⟨by simp [exclTest], by simp [Clause.leg], by simp, ?_, by simp [exclTest]⟩
  intro i hi
  exact ⟨p.1.leg, List.mem_cons_self, hi⟩

/-- An inclusive-or's test lists its role's leg, said, then its clauses' legs, denied, each reading the variable the
role's leg binds. -/
theorem inclTest_saidFirst (ks : List Clause) (r : String × Nat) :
    SaidFirst (inclTest ks r) [roleLeg r] (ks.map (·.leg true)) := by
  refine ⟨rfl, by simp [roleLeg], by simp [Clause.leg], ?_⟩
  by_cases hj : r.2 = 0 <;> simp only [inclTest, roleLeg, roleArgs, hj, ite_true, ite_false] <;>
    exact (Join.safeB_iff _).mp rfl

theorem inclTest_bound (ks : List Clause) (r : String × Nat) :
    ∀ l ∈ ks.map (·.leg true), ∀ i ∈ Join.vars l.args, ∃ l' ∈ [roleLeg r], i ∈ Join.vars l'.args := by
  intro l hl i hi
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
  obtain rfl := (Clause.leg_vars k true i).mp hi
  refine ⟨roleLeg r, List.mem_singleton_self _, ?_⟩
  unfold roleLeg roleArgs
  split <;> simp [Join.vars]

/-- An exclusion's test of two clauses answers the first's fact of each object of which both hold. -/
theorem mem_exclTest {P : List Fact} (p : Clause × Clause) (f : Fact) :
    f ∈ Join.derive P (exclTest p) ↔ ∃ x, p.1.fact x ∈ P ∧ p.2.fact x ∈ P ∧ f = p.1.fact x := by
  rw [mem_derive_bound (exclTest_saidFirst p) (by simp)]
  simp only [List.mem_cons, forall_eq_or_imp, Clause.leg_fact, false_imp_iff,
    implies_true, true_and, List.mem_nil_iff, and_assoc, exclTest, and_true]
  exact ⟨fun ⟨σ, h1, h2, h3⟩ => ⟨σ 0, h1, h2, h3.trans (Clause.leg_fact p.1 false σ)⟩,
    fun ⟨x, h1, h2, h3⟩ => ⟨fun _ => x, h1, h2, h3.trans (Clause.leg_fact p.1 false fun _ => x).symm⟩⟩

/-- An inclusive-or's test of a role answers, of each fact of the role's fact type, the role's fact type and the
object at the role, where none of the clauses holds of that object. -/
theorem mem_inclTest {P : List Fact} (ks : List Clause) (r : String × Nat) (f : Fact) :
    f ∈ Join.derive P (inclTest ks r) ↔
      ∃ x y, (r.1, roleArgs r.2 x y) ∈ P ∧ (∀ k ∈ ks, k.fact x ∉ P) ∧ f = (r.1, [x]) := by
  rw [mem_derive_bound (inclTest_saidFirst ks r) (inclTest_bound ks r)]
  simp only [List.mem_singleton, forall_eq, roleLeg, roleArgs_map, Join.ev, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Clause.leg_fact, List.map_cons, List.map_nil, inclTest, List.not_mem_nil,
    false_imp_iff, implies_true, true_and]
  exact sigma2 (p := fun x y => (r.1, roleArgs r.2 x y) ∈ P ∧ (∀ k ∈ ks, k.fact x ∉ P) ∧ f = (r.1, [x]))

/-- A choice's tests answer, over a population, the facts at issue it says. -/
theorem mem_choiceTests_derive {P : List Fact} {h : Verbalization.Holds} {ks : List Clause}
    {pl : List (String × Nat)} (f : Fact) :
    (∃ q ∈ choiceTests h ks pl, f ∈ Join.derive P q) ↔ choiceViol P h ks pl f := by
  unfold choiceTests choiceViol
  simp only [List.mem_append, or_and_right, exists_or]
  apply or_congr
  · cases exclH h
    · simp
    · simp only [ite_true, List.mem_map, true_and]
      constructor
      · rintro ⟨q, ⟨p, hp, rfl⟩, hf⟩
        exact ⟨p, hp, (mem_exclTest p f).mp hf⟩
      · rintro ⟨p, hp, hx⟩
        exact ⟨_, ⟨p, hp, rfl⟩, (mem_exclTest p f).mpr hx⟩
  · cases inclH h
    · simp
    · simp only [ite_true, List.mem_map, true_and]
      constructor
      · rintro ⟨q, ⟨r, hr, rfl⟩, hf⟩
        exact ⟨r, hr, (mem_inclTest ks r f).mp hf⟩
      · rintro ⟨r, hr, hx⟩
        exact ⟨_, ⟨r, hr, rfl⟩, (mem_inclTest ks r f).mpr hx⟩

/-- A choice's tests answer, over the population beside the literal relations, the facts at issue it says. -/
theorem mem_choiceTests {P lits : List Fact} {h : Verbalization.Holds} {ks : List Clause}
    {pl : List (String × Nat)} (f : Fact) :
    (∃ q ∈ choiceTests h ks pl, f ∈ denialViol P lits q) ↔ choiceViol (withLits lits P) h ks pl f :=
  mem_choiceTests_derive f

/-- A choice's tests each list their said legs first, and their said legs bind every variable they read. -/
theorem choiceTests_testWF {h : Verbalization.Holds} {ks : List Clause} {pl : List (String × Nat)} {q : Join.JRule}
    (hq : q ∈ choiceTests h ks pl) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  unfold choiceTests at hq
  rcases List.mem_append.mp hq with hq | hq <;> split at hq <;>
    simp only [List.mem_map, List.not_mem_nil] at hq
  · obtain ⟨p, _, rfl⟩ := hq
    exact saidFirst_testWF (exclTest_saidFirst p)
  · obtain ⟨r, _, rfl⟩ := hq
    exact saidFirst_testWF (inclTest_saidFirst ks r)

/-! ### A disjunctive mandatory: an inclusive-or over roles of one noun -/

/-- The denied leg of a clause's role c, its fact type, its arity and the position of the noun's role: the variable 0
at the role and a variable of its own at each other role, read inside the leg's negation (mem_derive_saidFirst). -/
def roleDenied (c : String × Nat × Nat) : Join.Leg :=
  { ft := c.1, args := (List.range c.2.1).map fun m => if m = c.2.2 then .var 0 else .var (m + 2), neg := true }

/-- A disjunctive mandatory's test of a role its noun plays: the objects that play the role and none of the clauses'
roles cs. -/
def disjTest (cs : List (String × Nat × Nat)) (r : String × Nat) : Join.JRule :=
  { head := r.1, out := [.var 0], legs := roleLeg r :: cs.map roleDenied }

/-- What a disjunctive mandatory forbids of a population P, as the facts at issue: the fact of a role of pl's fact type
and an object that plays the role and none of the roles cs. -/
def disjViol (P : List Fact) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)) (f : Fact) : Prop :=
  ∃ r ∈ pl, ∃ x y, (r.1, roleArgs r.2 x y) ∈ P ∧
    (∀ c ∈ cs, ∀ v, (c.1, v) ∈ P → v.length = c.2.1 → v[c.2.2]? ≠ some x) ∧ f = (r.1, [x])

/-- A disjunctive mandatory as Halpin states it of a population P: each object that plays a role of pl plays one of the
roles cs, the objects that play a role of pl being the noun's population as a mandatory counts it (mcOf). -/
def disjHolds (P : List Fact) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)) : Prop :=
  ∀ r ∈ pl, ∀ x y, (r.1, roleArgs r.2 x y) ∈ P → ∃ c ∈ cs, ∃ v, (c.1, v) ∈ P ∧ v.length = c.2.1 ∧ v[c.2.2]? = some x

/-- A population passes a disjunctive mandatory's facts at issue, none answering, exactly where it holds as Halpin
states it. -/
theorem disjHolds_iff {P : List Fact} {cs : List (String × Nat × Nat)} {pl : List (String × Nat)} :
    (∀ f, ¬ disjViol P cs pl f) ↔ disjHolds P cs pl := by
  constructor
  · intro hv r hr x y hxy
    exact Classical.byContradiction fun hn =>
      hv _ ⟨r, hr, x, y, hxy, fun c hc v hcv hl hx => hn ⟨c, hc, v, hcv, hl, hx⟩, rfl⟩
  · rintro h f ⟨r, hr, x, y, hxy, hn, -⟩
    obtain ⟨c, hc, v, hcv, hl, hx⟩ := h r hr x y hxy
    exact hn c hc v hcv hl hx

/-- A disjunctive mandatory's test lists its role's leg, said, then its clauses' legs, denied. -/
theorem disjTest_saidFirst (cs : List (String × Nat × Nat)) (r : String × Nat) :
    SaidFirst (disjTest cs r) [roleLeg r] (cs.map roleDenied) := by
  refine ⟨rfl, by simp [roleLeg], fun l hl => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl; rfl, ?_⟩
  by_cases hj : r.2 = 0 <;> simp only [disjTest, roleLeg, roleArgs, hj, ite_true, ite_false] <;>
    exact (Join.safeB_iff _).mp rfl

/-- An assignment agrees with another on a role's leg's variables exactly where it does at 0 and 1. -/
theorem roleLeg_agree (r : String × Nat) (σ τ : Nat → String) :
    (∀ l ∈ [roleLeg r], ∀ i ∈ Join.vars l.args, τ i = σ i) ↔ τ 0 = σ 0 ∧ τ 1 = σ 1 := by
  unfold roleLeg roleArgs
  split <;> simp [Join.vars, and_comm] <;>
    exact ⟨fun h => ⟨(h 0).1 rfl, (h 1).2 rfl⟩, fun ⟨h0, h1⟩ i => ⟨fun e => e ▸ h0, fun e => e ▸ h1⟩⟩

/-- A clause's denied leg, under every assignment of x and y to 0 and 1, is no fact of P exactly where no fact of its
fact type of its arity holds x at the noun's role. -/
theorem roleDenied_none {P : List Fact} (c : String × Nat × Nat) (hc : c.2.2 < c.2.1) (x y : String) :
    (∀ τ : Nat → String, τ 0 = x → τ 1 = y → ((roleDenied c).ft, (roleDenied c).args.map (Join.ev τ)) ∉ P) ↔
      ∀ v, (c.1, v) ∈ P → v.length = c.2.1 → v[c.2.2]? ≠ some x := by
  obtain ⟨k, n, j⟩ := c
  simp only at hc ⊢
  constructor
  · intro h v hv hl hx
    refine h (fun i => if i = 0 then x else if i = 1 then y else v.getD (i - 2) "") rfl rfl ?_
    have e : (roleDenied (k, n, j)).args.map
        (Join.ev fun i => if i = 0 then x else if i = 1 then y else v.getD (i - 2) "") = v := by
      simp only [roleDenied]
      apply List.ext_getElem (by simp [hl])
      intro m h1 h2
      simp only [List.getElem_map, List.getElem_range]
      split
      · rename_i hm
        subst hm
        simp only [Join.ev, ↓reduceIte]
        exact (Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hx)).symm
      · have h3 : m + 2 ≠ 0 := by omega
        have h4 : m + 2 ≠ 1 := by omega
        simp [Join.ev, h3, h4, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [e]
    exact hv
  · intro h τ h0 _ hm
    refine h _ hm (by simp [roleDenied]) ?_
    simp [roleDenied, Join.ev, h0, hc]

/-- A disjunctive mandatory's test of a role answers, of each fact of the role's fact type, the role's fact type and
the object at the role, where that object plays none of the clauses' roles. -/
theorem mem_disjTest {P : List Fact} (cs : List (String × Nat × Nat)) (hcs : ∀ c ∈ cs, c.2.2 < c.2.1)
    (r : String × Nat) (f : Fact) :
    f ∈ Join.derive P (disjTest cs r) ↔ ∃ x y, (r.1, roleArgs r.2 x y) ∈ P ∧
      (∀ c ∈ cs, ∀ v, (c.1, v) ∈ P → v.length = c.2.1 → v[c.2.2]? ≠ some x) ∧ f = (r.1, [x]) := by
  rw [mem_derive_saidFirst (disjTest_saidFirst cs r)]
  constructor
  · rintro ⟨σ, h1, h2, -, rfl⟩
    refine ⟨σ 0, σ 1, ?_, fun c hc => (roleDenied_none c (hcs c hc) (σ 0) (σ 1)).mp fun τ h0 h1' =>
      h2 _ (List.mem_map_of_mem hc) τ ((roleLeg_agree r σ τ).mpr ⟨h0, h1'⟩), by simp [disjTest, Join.ev]⟩
    simpa [roleLeg, roleArgs_map, Join.ev] using h1 _ List.mem_cons_self
  · rintro ⟨x, y, hxy, hn, rfl⟩
    refine ⟨fun i => if i = 0 then x else y, ?_, ?_, by simp [disjTest], by simp [disjTest, Join.ev]⟩
    · intro l hl
      rw [List.mem_singleton] at hl
      subst hl
      simpa [roleLeg, roleArgs_map, Join.ev] using hxy
    · intro l hl τ hag
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      obtain ⟨h0, h1⟩ := (roleLeg_agree r _ τ).mp hag
      exact (roleDenied_none c (hcs c hc) x y).mpr (hn c hc) τ (by simpa using h0) (by simpa using h1)

/-- A disjunctive mandatory's tests answer, over a population, the facts at issue it says. -/
theorem mem_disjTests_derive {P : List Fact} {cs : List (String × Nat × Nat)} (hcs : ∀ c ∈ cs, c.2.2 < c.2.1)
    {pl : List (String × Nat)} (f : Fact) :
    (∃ q ∈ pl.map (disjTest cs), f ∈ Join.derive P q) ↔ disjViol P cs pl f := by
  simp only [List.mem_map, disjViol]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, hf⟩
    exact ⟨r, hr, (mem_disjTest cs hcs r f).mp hf⟩
  · rintro ⟨r, hr, hx⟩
    exact ⟨_, ⟨r, hr, rfl⟩, (mem_disjTest cs hcs r f).mpr hx⟩

/-- A disjunctive mandatory's tests answer, over the population beside the literal relations, the facts at issue it
says. -/
theorem mem_disjTests {P lits : List Fact} {cs : List (String × Nat × Nat)} (hcs : ∀ c ∈ cs, c.2.2 < c.2.1)
    {pl : List (String × Nat)} (f : Fact) :
    (∃ q ∈ pl.map (disjTest cs), f ∈ denialViol P lits q) ↔ disjViol (withLits lits P) cs pl f :=
  mem_disjTests_derive hcs f

/-- A disjunctive mandatory's tests each list their said legs first, and their said legs bind every variable they
read. -/
theorem disjTests_testWF {cs : List (String × Nat × Nat)} {pl : List (String × Nat)} {q : Join.JRule}
    (hq : q ∈ pl.map (disjTest cs)) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  exact saidFirst_testWF (disjTest_saidFirst cs r)

/-- Each role a disjunctive mandatory's clauses give lies within its fact type. -/
theorem disjRoles_lt {res : BReading → Option (String × Option (List Nat × List Nat))} {e : Bool} {x : Words}
    {as : List Verbalization.Atom} {cs : List (String × Nat × Nat)} (h : disjRoles res e x as = some cs) :
    ∀ c ∈ cs, c.2.2 < c.2.1 := by
  have := (Option.filter_eq_some_iff.mp h).2
  simpa using this

/-- The roles an inclusive-or tests of those its noun plays (pl): none of them where one of its fact types is derived
short of what the sentences say (sh), as an object the rules show playing none of them may play that one, and all of
them otherwise. -/
def orRoles (sh ks : List String) (pl : List (String × Nat)) : List (String × Nat) :=
  if ks.any sh.contains then [] else pl

/-! ### A choice over roles: an exclusion and an inclusive-or over roles one noun plays -/

/-- Whether an object x plays a role c of a population P, c its fact type, its arity and the role's position: some fact
of the fact type, of that arity, holds x at the role. -/
def playsRole (P : List Fact) (c : String × Nat × Nat) (x : String) : Prop :=
  ∃ v, (c.1, v) ∈ P ∧ v.length = c.2.1 ∧ v[c.2.2]? = some x

/-- The said leg of a role c a noun plays, its fact type, its arity and the role's position: the variable 0 at the role
and a variable of its own, from off on, at each other role. -/
def roleSaid (off : Nat) (c : String × Nat × Nat) : Join.Leg :=
  { ft := c.1, args := (List.range c.2.1).map fun m => if m = c.2.2 then .var 0 else .var (m + off) }

/-- An exclusion's test of two roles its noun plays, each of a fact type of any arity, each other role read with a
variable of its own: the objects that play both, as the first role's fact type. -/
def roleExclTest (p : (String × Nat × Nat) × (String × Nat × Nat)) : Join.JRule :=
  { head := p.1.1, out := [.var 0], legs := [roleSaid 1 p.1, roleSaid (p.1.2.1 + 1) p.2] }

/-- A role's said leg answers, under an assignment σ, the values of a fact of the role's arity that hold σ 0 at the role
and σ (m + off) at each other role m. -/
theorem roleSaid_eval {c : String × Nat × Nat} (hc : c.2.2 < c.2.1) {off : Nat} (σ : Nat → String)
    (v : List String) : (roleSaid off c).args.map (Join.ev σ) = v ↔
      v.length = c.2.1 ∧ v[c.2.2]? = some (σ 0) ∧ ∀ m < c.2.1, m ≠ c.2.2 → v[m]? = some (σ (m + off)) := by
  obtain ⟨k, n, j⟩ := c
  simp only at hc ⊢
  constructor
  · rintro rfl
    refine ⟨by simp [roleSaid], by simp [roleSaid, hc, Join.ev], fun m hm hmj => by simp [roleSaid, hm, hmj, Join.ev]⟩
  · rintro ⟨hl, hj, hm⟩
    apply List.ext_getElem (by simp [roleSaid, hl])
    intro m h1 h2
    have h3 : m < n := by simpa [roleSaid] using h1
    simp only [roleSaid, List.getElem_map, List.getElem_range]
    split
    · rename_i hmj
      subst hmj
      exact (Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans hj)).symm
    · rename_i hmj
      exact (Option.some.inj ((List.getElem?_eq_getElem h2).symm.trans (hm m h3 hmj))).symm

/-- An exclusion's test of two roles lists its two said legs, the first binding what it answers. -/
theorem roleExclTest_saidFirst {p : (String × Nat × Nat) × (String × Nat × Nat)} (hp : p.1.2.2 < p.1.2.1) :
    SaidFirst (roleExclTest p) [roleSaid 1 p.1, roleSaid (p.1.2.1 + 1) p.2] [] := by
  refine ⟨by simp [roleExclTest], by simp [roleSaid], by simp, ?_, by simp [roleExclTest]⟩
  intro i hi
  simp only [roleExclTest, Join.vars, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hi
  subst hi
  refine ⟨roleSaid 1 p.1, List.mem_cons_self, ?_⟩
  simp only [roleSaid, Join.vars, List.mem_filterMap, List.mem_map, List.mem_range]
  exact ⟨.var 0, ⟨p.1.2.2, hp, by simp⟩, rfl⟩

/-- An exclusion's test of two roles answers, of each object that plays both, the first role's fact type and the
object. -/
theorem mem_roleExclTest {P : List Fact} {p : (String × Nat × Nat) × (String × Nat × Nat)}
    (h1 : p.1.2.2 < p.1.2.1) (h2 : p.2.2.2 < p.2.2.1) (f : Fact) :
    f ∈ Join.derive P (roleExclTest p) ↔ ∃ x, playsRole P p.1 x ∧ playsRole P p.2 x ∧ f = (p.1.1, [x]) := by
  rw [mem_derive_bound (roleExclTest_saidFirst h1) (by simp) f]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, false_imp_iff, implies_true,
    true_and]
  constructor
  · rintro ⟨σ, ⟨hl1, hl2⟩, -, rfl⟩
    obtain ⟨e1, e2, -⟩ := (roleSaid_eval h1 σ _).mp rfl
    obtain ⟨e3, e4, -⟩ := (roleSaid_eval h2 σ _).mp rfl
    exact ⟨σ 0, ⟨_, hl1, e1, e2⟩, ⟨_, hl2, e3, e4⟩, by simp [roleExclTest, Join.ev, roleSaid]⟩
  · rintro ⟨x, ⟨v, hv, hvl, hvx⟩, ⟨w, hw, hwl, hwx⟩, rfl⟩
    let σ : Nat → String := fun i =>
      if i = 0 then x else if i < p.1.2.1 + 1 then v.getD (i - 1) "" else w.getD (i - (p.1.2.1 + 1)) ""
    have hσ0 : σ 0 = x := rfl
    refine ⟨σ, ⟨?_, ?_⟩, by simp [roleExclTest], by simp [roleExclTest, Join.ev, hσ0]⟩
    · rw [(roleSaid_eval h1 σ v).mpr ⟨hvl, hσ0 ▸ hvx, fun m hm _ => ?_⟩]
      · exact hv
      · have e : σ (m + 1) = v.getD m "" := by
          simp only [σ, show m + 1 ≠ 0 by omega, show m + 1 < p.1.2.1 + 1 by omega, ite_true, ite_false,
            Nat.add_sub_cancel]
        rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [(roleSaid_eval h2 σ w).mpr ⟨hwl, hσ0 ▸ hwx, fun m hm _ => ?_⟩]
      · exact hw
      · have e : σ (m + (p.1.2.1 + 1)) = w.getD m "" := by
          simp only [σ, show m + (p.1.2.1 + 1) ≠ 0 by omega, show ¬ m + (p.1.2.1 + 1) < p.1.2.1 + 1 by omega,
            ite_false, Nat.add_sub_cancel]
        rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- Each pair a list's pairs hold is of two of its members. -/
theorem pairsOf_mem {α : Type} : ∀ {l : List α} {p : α × α}, p ∈ pairsOf l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by simp [pairsOf] at h
  | a :: as, p, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hb⟩
    · obtain ⟨h1, h2⟩ := pairsOf_mem h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

/-- What an exclusion over the roles cs forbids of a population P, as the facts at issue: of each two of the roles, the
first's fact type and an object that plays both. -/
def roleExclViol (P : List Fact) (cs : List (String × Nat × Nat)) (f : Fact) : Prop :=
  ∃ p ∈ pairsOf cs, ∃ x, playsRole P p.1 x ∧ playsRole P p.2 x ∧ f = (p.1.1, [x])

/-- The tests of a choice over the roles cs its clauses give its noun, and the roles pl its noun plays: of an
exclusion, a test of each two of cs (roleExclTest); of an inclusive-or, a disjunctive mandatory's test of each role of
pl (disjTest). -/
def roleChoiceTests (h : Verbalization.Holds) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)) :
    List Join.JRule :=
  (if exclH h then (pairsOf cs).map roleExclTest else []) ++ (if inclH h then pl.map (disjTest cs) else [])

/-- What a choice over roles forbids of a population P, as the facts at issue: of an exclusion, an object that plays two
of its roles cs (roleExclViol); of an inclusive-or, an object that plays a role of pl and none of cs (disjViol). -/
def roleChoiceViol (P : List Fact) (h : Verbalization.Holds) (cs : List (String × Nat × Nat))
    (pl : List (String × Nat)) (f : Fact) : Prop :=
  (exclH h = true ∧ roleExclViol P cs f) ∨ (inclH h = true ∧ disjViol P cs pl f)

/-- A choice over roles as Halpin states it of a population P: of an exclusion, no object plays two of its roles cs; of
an inclusive-or, each object that plays a role of pl plays one of them (disjHolds), the objects that play a role of pl
being the noun's population as a mandatory counts it (mcOf). -/
def roleChoiceHolds (P : List Fact) (h : Verbalization.Holds) (cs : List (String × Nat × Nat))
    (pl : List (String × Nat)) : Prop :=
  (exclH h = true → ∀ p ∈ pairsOf cs, ∀ x, playsRole P p.1 x → ¬ playsRole P p.2 x) ∧
    (inclH h = true → disjHolds P cs pl)

/-- A population passes a choice over roles' facts at issue, none answering, exactly where the choice holds as Halpin
states it. -/
theorem roleChoiceHolds_iff {P : List Fact} {h : Verbalization.Holds} {cs : List (String × Nat × Nat)}
    {pl : List (String × Nat)} : (∀ f, ¬ roleChoiceViol P h cs pl f) ↔ roleChoiceHolds P h cs pl := by
  constructor
  · intro hv
    refine ⟨fun he p hp x h1 h2 => hv _ (.inl ⟨he, p, hp, x, h1, h2, rfl⟩), fun hi => ?_⟩
    exact disjHolds_iff.mp fun f hf => hv f (.inr ⟨hi, hf⟩)
  · rintro ⟨he, hi⟩ f (⟨hx, p, hp, x, h1, h2, -⟩ | ⟨hx, hf⟩)
    · exact he hx p hp x h1 h2
    · exact disjHolds_iff.mpr (hi hx) f hf

/-- A choice over roles' tests answer, over a population, the facts at issue it says. -/
theorem mem_roleChoiceTests_derive {P : List Fact} {h : Verbalization.Holds} {cs : List (String × Nat × Nat)}
    (hcs : ∀ c ∈ cs, c.2.2 < c.2.1) {pl : List (String × Nat)} (f : Fact) :
    (∃ q ∈ roleChoiceTests h cs pl, f ∈ Join.derive P q) ↔ roleChoiceViol P h cs pl f := by
  unfold roleChoiceTests roleChoiceViol
  simp only [List.mem_append, or_and_right, exists_or]
  apply or_congr
  · cases exclH h
    · simp
    · simp only [ite_true, List.mem_map, true_and, roleExclViol]
      constructor
      · rintro ⟨q, ⟨p, hp, rfl⟩, hf⟩
        have hm := pairsOf_mem hp
        exact ⟨p, hp, (mem_roleExclTest (hcs _ hm.1) (hcs _ hm.2) f).mp hf⟩
      · rintro ⟨p, hp, hx⟩
        have hm := pairsOf_mem hp
        exact ⟨_, ⟨p, hp, rfl⟩, (mem_roleExclTest (hcs _ hm.1) (hcs _ hm.2) f).mpr hx⟩
  · cases inclH h
    · simp
    · simp only [ite_true, true_and]
      exact mem_disjTests_derive hcs f

/-- A choice over roles' tests answer, over the population beside the literal relations, the facts at issue it says. -/
theorem mem_roleChoiceTests {P lits : List Fact} {h : Verbalization.Holds} {cs : List (String × Nat × Nat)}
    (hcs : ∀ c ∈ cs, c.2.2 < c.2.1) {pl : List (String × Nat)} (f : Fact) :
    (∃ q ∈ roleChoiceTests h cs pl, f ∈ denialViol P lits q) ↔ roleChoiceViol (withLits lits P) h cs pl f :=
  mem_roleChoiceTests_derive hcs f

/-- A choice over roles' tests each list their said legs first, and their said legs bind every variable they read. -/
theorem roleChoiceTests_testWF {h : Verbalization.Holds} {cs : List (String × Nat × Nat)}
    (hcs : ∀ c ∈ cs, c.2.2 < c.2.1) {pl : List (String × Nat)} {q : Join.JRule} (hq : q ∈ roleChoiceTests h cs pl) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  unfold roleChoiceTests at hq
  rcases List.mem_append.mp hq with hq | hq <;> split at hq
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact saidFirst_testWF (roleExclTest_saidFirst (hcs _ (pairsOf_mem hp).1))
  · simp at hq
  · exact disjTests_testWF hq
  · simp at hq

/-- The tests a choice sentence compiles to, its readings resolved by res over the subtype pairs sp and the value types
vt, sh the fact types derived short and pl the roles each noun plays: where every clause says a unary fact type or a
subtype of the choice's noun, the choice's tests over those clauses and the roles its inclusive-or tests (orRoles); and a disjunctive mandatory's, where every clause names a
role of its noun, a test of each role it tests of those its noun plays (orRoles, disjTest); and a choice over the roles
one noun plays, where every clause names a role of its noun, said "that", and says each other role "some" (disjRoles),
its tests over those roles and the roles its inclusive-or tests (orRoles, roleChoiceTests). -/
def choiceOfIn (sp : List (Words × Words)) (vt : Words → Bool)
    (res : BReading → Option (String × Option (List Nat × List Nat))) (sh : List String)
    (pl : Words → List (String × Nat)) : Verbalization.Obj → List Join.JRule
  | .choice h x cs =>
    match clausesIn sp vt res x cs with
    | some ks => choiceTests h ks (orRoles sh (ks.map (·.ft)) (pl x))
    | none => []
  | .disj e x as =>
    match jointRoles res e x as with
    | some cs => (orRoles sh (cs.map (·.1)) (pl x)).map (disjTest cs)
    | none => []
  | .choiceOf h [] x as =>
    match disjRoles res false x as with
    | some cs => roleChoiceTests h cs (orRoles sh (cs.map (·.1)) (pl x))
    | none => []
  | _ => []

/-- The tests a choice sentence compiles to, over the objects. -/
def choiceOf (objs : List Verbalization.Obj) : Verbalization.Obj → List Join.JRule :=
  choiceOfIn (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) (shortHeads objs) (played objs)

/-- The choice tests of sentences os, over the declarations of objs, are the choice sentences', the disjunctive
mandatories' and the choices over roles' among them: a choice, where every clause says a unary fact type or a subtype
of its noun, tests those clauses as its kind says, over the roles its inclusive-or tests; a disjunctive mandatory, where every
clause names a role of its noun, tests those roles over the roles it tests; a choice over the roles one noun plays,
where every clause names a role of its noun, tests those roles as its kind says, over the roles its inclusive-or
tests. -/
theorem mem_choiceOf {objs os : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ os.flatMap (choiceOf objs) ↔ (∃ h x cs ks, Verbalization.Obj.choice h x cs ∈ os ∧
      clausesOf objs x cs = some ks ∧
        t ∈ choiceTests h ks (orRoles (shortHeads objs) (ks.map (·.ft)) (played objs x))) ∨
      (∃ e x as cs, Verbalization.Obj.disj e x as ∈ os ∧ jointRoles (Join.resolve objs) e x as = some cs ∧
        t ∈ (orRoles (shortHeads objs) (cs.map (·.1)) (played objs x)).map (disjTest cs)) ∨
      ∃ h x as cs, Verbalization.Obj.choiceOf h [] x as ∈ os ∧ disjRoles (Join.resolve objs) false x as = some cs ∧
        t ∈ roleChoiceTests h cs (orRoles (shortHeads objs) (cs.map (·.1)) (played objs x)) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, ht⟩
    cases o with
    | choice h x cs =>
      simp only [choiceOf, choiceOfIn] at ht
      split at ht
      · rename_i ks hk
        exact .inl ⟨h, x, cs, ks, ho, hk, ht⟩
      · cases ht
    | disj e x as =>
      simp only [choiceOf, choiceOfIn] at ht
      split at ht
      · rename_i cs hk
        exact .inr (.inl ⟨e, x, as, cs, ho, hk, ht⟩)
      · cases ht
    | choiceOf h xs x as =>
      cases xs with
      | nil =>
        simp only [choiceOf, choiceOfIn] at ht
        split at ht
        · rename_i cs hk
          exact .inr (.inr ⟨h, x, as, cs, ho, hk, ht⟩)
        · cases ht
      | cons _ _ => simp [choiceOf, choiceOfIn] at ht
    | _ => simp [choiceOf, choiceOfIn] at ht
  · rintro (⟨h, x, cs, ks, ho, hk, ht⟩ | ⟨e, x, as, cs, ho, hk, ht⟩ | ⟨h, x, as, cs, ho, hk, ht⟩)
    · exact ⟨_, ho, by unfold clausesOf at hk; simp only [choiceOf, choiceOfIn, hk]; exact ht⟩
    · exact ⟨_, ho, by simp only [choiceOf, choiceOfIn, hk]; exact ht⟩
    · exact ⟨_, ho, by simp only [choiceOf, choiceOfIn, hk]; exact ht⟩

/-- A choice's, a disjunctive mandatory's or a choice over roles' tests each list their said legs first, and their said
legs bind every variable they read. -/
theorem choiceOf_testWF {objs os : List Verbalization.Obj} {q : Join.JRule} (hq : q ∈ os.flatMap (choiceOf objs)) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  rcases mem_choiceOf.mp hq with ⟨_, _, _, _, _, _, hm⟩ | ⟨_, _, _, _, _, _, hm⟩ | ⟨_, _, _, _, _, hd, hm⟩
  · exact choiceTests_testWF hm
  · exact disjTests_testWF hm
  · exact roleChoiceTests_testWF (disjRoles_lt hd) hm

/-! ### Facts said together: what is impossible, and what is forbidden -/

/-- Each value a list's options give satisfies what each option's value does. -/
theorem mapM_all {α β : Type} {f : α → Option β} {p : β → Prop} :
    ∀ {l : List α} {vs : List β}, (∀ a ∈ l, ∀ b, f a = some b → p b) → l.mapM f = some vs → ∀ b ∈ vs, p b
  | [], vs, _, h => by
    simp at h
    subst h
    simp
  | a :: l, vs, hf, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf a List.mem_cons_self _ hb
    · exact mapM_all (fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')) hbs x hx

/-- Facts said together as a bound rule: the first fact its consequent, each other an antecedent, said. -/
def conjRule (a : Verbalization.Atom) (as : List Verbalization.Atom) : Verbalization.Obj :=
  .drule false a (as.map ((false, ·)))

/-- The join of facts said together denies no leg: each antecedent is said. -/
theorem conjRule_said {objs : List Verbalization.Obj} {a : Verbalization.Atom} {as : List Verbalization.Atom}
    {b : Bool} {r : Join.JRule} (h : Join.jruleOf objs (conjRule a as) = some (b, r)) :
    ∀ l ∈ r.legs, l.neg = false := by
  obtain ⟨-, -, ⟨legs, hl, hr⟩, -⟩ := Join.jruleOf_spec.mp h
  have hf : ∀ l ∈ legs, l.neg = false := mapM_all (fun na hna l hls => by
    obtain ⟨a', -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hna).1
    exact Join.anteLeg_said hls) hl
  rw [hr]
  exact fun l hl' => hf l (List.mem_eraseDups.mp (Join.mem_saidFirst.mp hl'))

/-- The test of facts said together, r the join they say as a bound rule (conjRule): each binding under which every
fact holds, the first, the join's consequent, among them, and each comparison does, answered as the first fact. -/
def conjTest (r : Join.JRule) : Join.JRule :=
  { head := r.head, out := r.out, legs := consLeg r false :: r.legs, cmps := r.cmps }

/-- The tests facts said together compile to under a modality, the alethic ("It is impossible that", d false) or the
deontic ("It is forbidden that", d true), their join compiled by jr: where each role is said bare, "some" or "that"
(Verbalization.unquantified), neither the join's consequent nor any leg reads an object type's population (factLegs),
and a fact binds each value a comparison reads (Join.safeB), the test of their join (conjTest). A role said "more than
one" is Halpin and Curland's negative verbalization of a uniqueness, not a join, and gives no test. -/
def conjTestsIn (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (d : Bool) :
    Verbalization.Obj → List Join.JRule
  | .impossible d' (a :: as) =>
    if (d' == d && (a :: as).all Verbalization.unquantified) = true then
      match jr (conjRule a as) with
      | some (_, r) => if (factLegs r && Join.safeB (conjTest r)) = true then [conjTest r] else []
      | none => []
    else []
  | _ => []

/-- conjTestsIn over the objects' rule compiler. -/
def conjTestsOf (objs : List Verbalization.Obj) (d : Bool) : Verbalization.Obj → List Join.JRule :=
  conjTestsIn (Join.jruleOf objs) d

/-- The tests of facts said together among sentences os under a modality, over the declarations of objs: each such
sentence's whose roles are said bare, "some" or "that", whose join compiles as a bound rule's with the first fact its
consequent, reads no object type's population and binds what its comparisons read, the test of that join. -/
theorem mem_conjTestsOf {objs os : List Verbalization.Obj} {d : Bool} {t : Join.JRule} :
    t ∈ os.flatMap (conjTestsOf objs d) ↔ ∃ a as b r, Verbalization.Obj.impossible d (a :: as) ∈ os ∧
      (a :: as).all Verbalization.unquantified = true ∧ Join.jruleOf objs (conjRule a as) = some (b, r) ∧
        factLegs r = true ∧ Join.safeB (conjTest r) = true ∧ t = conjTest r := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, ht⟩
    cases o with
    | impossible d' as' =>
      cases as' with
      | nil => simp [conjTestsOf, conjTestsIn] at ht
      | cons a as =>
        simp only [conjTestsOf, conjTestsIn] at ht
        split at ht
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, hu⟩ := hc
          split at ht
          · rename_i b r hj
            split at ht
            · rename_i hk
              simp only [Bool.and_eq_true] at hk
              exact ⟨a, as, b, r, ho, hu, hj, hk.1, hk.2, List.mem_singleton.mp ht⟩
            · cases ht
          · cases ht
        · cases ht
    | _ => simp [conjTestsOf, conjTestsIn] at ht
  · rintro ⟨a, as, b, r, ho, hu, hj, hf, hs, rfl⟩
    refine ⟨_, ho, ?_⟩
    simp only [conjTestsOf, conjTestsIn, beq_self_eq_true, Bool.true_and, hu, ite_true, hj, hf, hs, Bool.and_self]
    exact List.mem_singleton_self _

/-- The test of a join whose legs are said and bind what its comparisons read lists its said legs first: the
consequent's leg, then the join's. -/
theorem conjTest_saidFirst {r : Join.JRule} (hp : ∀ l ∈ r.legs, l.neg = false) (hs : Join.safeB (conjTest r) = true) :
    SaidFirst (conjTest r) (consLeg r false :: r.legs) [] := by
  refine ⟨(List.append_nil _).symm, fun l hl => ?_, fun l hl => by simp at hl, (Join.safeB_iff _).mp hs⟩
  rcases List.mem_cons.mp hl with rfl | hl
  · rfl
  · exact hp l hl

/-- The test of facts said together, their join's legs said and binding what its comparisons read, answers each
binding under which the first fact, the join's consequent, and every leg are facts and each comparison holds, as the
first fact: no binding makes each of the facts a fact exactly where it answers none. -/
theorem mem_conjTest {P : List Fact} {r : Join.JRule} (hp : ∀ l ∈ r.legs, l.neg = false)
    (hs : Join.safeB (conjTest r) = true) (f : Fact) :
    f ∈ Join.derive P (conjTest r) ↔ ∃ σ : Nat → String, (r.head, r.out.map (Join.ev σ)) ∈ P ∧
      (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
      (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (r.head, r.out.map (Join.ev σ)) := by
  rw [mem_derive_saidFirst (conjTest_saidFirst hp hs)]
  constructor
  · rintro ⟨σ, hsd, -, hc, rfl⟩
    exact ⟨σ, hsd _ List.mem_cons_self, fun l hl => hsd l (List.mem_cons_of_mem _ hl), hc, rfl⟩
  · rintro ⟨σ, h0, hl, hc, rfl⟩
    refine ⟨σ, fun l hl' => ?_, fun l hl' => by simp at hl', hc, rfl⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact h0
    · exact hl l hl'

/-- The tests of facts said together list their said legs first, and their said legs bind every variable they read. -/
theorem conjTests_testWF {objs os : List Verbalization.Obj} {d : Bool} {q : Join.JRule}
    (hq : q ∈ os.flatMap (conjTestsOf objs d)) :
    Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) } := by
  obtain ⟨a, as, b, r, -, -, hj, -, hs, rfl⟩ := mem_conjTestsOf.mp hq
  exact saidFirst_testWF (conjTest_saidFirst (conjRule_said hj) hs)

/-! ### Value comparisons

A sentence whose consequent compares two values says a value comparison constraint, not a rule: nothing is derived, and
each row of its path compares as it says (LambdaHost.Core.Comparison). -/

/-- The consequents and the antecedents of a sentence that says "if", its atoms bound. -/
def saidIf : Verbalization.Obj → List Verbalization.Atom × List (Bool × Verbalization.Atom)
  | .drule false c as => ([c], as)
  | .jrule false cs as => (cs, as)
  | _ => ([], [])

/-- A comparison's test the core checks: no leg over an object type's population (factLegs), its said legs binding
every variable of what it reports and compares, and no two denied legs sharing a variable no said leg binds, as for a
rule's test (testable). -/
def comparable (t : Join.JRule) : Bool :=
  factLegs t && Join.safeB { t with legs := t.legs.filter (!·.neg) } &&
    decide ((t.legs.filter (·.neg)).Pairwise fun l₁ l₂ =>
      ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ saidVars t)

/-- The tests the value comparisons a sentence says compile to, over the subtype pairs, the resolver and the value types
of the readings, each named by the constraint's sentence after the modality it is said under: one for each comparison of
its consequent, over the path the rest of the sentence says (Join.comparisonOf), where the two nouns can be compared
(Join.compares) and the core checks the test (comparable). -/
def comparisonsIn (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Words → Bool) (modal : List Verbalization.Tok) (o : Verbalization.Obj) : List Join.JRule :=
  let s := saidIf (boundOf o)
  let path := Join.comparisonPath sp res s.1 s.2
  (s.1.filter (Join.compares sp vt res)).filterMap fun c =>
    (Join.comparisonOf sp vt res modal path c).filter comparable

/-- comparisonsIn over the objects' subtype pairs, resolver and value types. -/
def comparisonsOf (objs : List Verbalization.Obj) (modal : List Verbalization.Tok) :
    Verbalization.Obj → List Join.JRule :=
  comparisonsIn (Join.subPairs objs) (Join.resolve objs) (valueNouns objs).contains modal

/-- What a deontic constraint's sentence says before the constraint. -/
def obligatory : List Verbalization.Tok := [.kw (.deon .obligatory)]

/-- The tests of a sentence's value comparisons: each is of an atom of the sentence's consequent that says an operator
of two nouns that it can compare, over the path the rest of the sentence says, and is one the core checks. -/
theorem mem_comparisonsOf {objs : List Verbalization.Obj} {modal : List Verbalization.Tok} {o : Verbalization.Obj}
    {t : Join.JRule} : t ∈ comparisonsOf objs modal o ↔
      ∃ c ∈ (saidIf (boundOf o)).1, Join.compares (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) c =
        true ∧ Join.comparisonOf (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) modal
          (Join.comparisonPath (Join.subPairs objs) (Join.resolve objs) (saidIf (boundOf o)).1 (saidIf (boundOf o)).2)
          c = some t ∧ comparable t = true := by
  simp only [comparisonsOf, comparisonsIn, List.mem_filterMap, List.mem_filter, Option.filter_eq_some_iff, and_assoc]

/-- A value comparison's test is the join of a path with what an operator says of two arguments denied, its said legs
binding what it reads. -/
theorem comparisonsOf_test {objs : List Verbalization.Obj} {modal : List Verbalization.Tok} {o : Verbalization.Obj}
    {t : Join.JRule} (h : t ∈ comparisonsOf objs modal o) : ∃ (p : List Join.Leg × List Join.Comp) (op : Join.Op)
      (a b : Join.Arg), t = Join.comparisonTest t.head p op a b ∧
        Join.safeB { t with legs := t.legs.filter (!·.neg) } = true := by
  obtain ⟨c, -, -, hc, hk⟩ := mem_comparisonsOf.mp h
  obtain ⟨-, -, p, op, a, b, ht⟩ := Join.comparisonOf_some hc
  simp only [comparable, Bool.and_eq_true] at hk
  exact ⟨p, op, a, b, ht, hk.1.2⟩

/-- The sentence a value comparison's test is named by, read again, says that value comparison and no other: it parses,
and what it parses to compiles to the test, its name and all. The conditions are the grammar's own of the sentence it is
said in (Verbalization.wf), and that no reading of its path says "then". -/
theorem comparison_named {objs : List Verbalization.Obj} {o : Verbalization.Obj} {t : Join.JRule} (S : Segmenter)
    (h : t ∈ comparisonsOf objs [] o)
    (hc : ∀ a ∈ (saidIf (boundOf o)).1, Verbalization.atomOK S a = true ∧ Verbalization.unquantified a = true ∧
      ¬Join.Says "then" a.r)
    (ha : ∀ na ∈ (saidIf (boundOf o)).2, Verbalization.atomOK S na.2 = true ∧ Verbalization.anteOK na = true ∧
      ¬Join.Says "then" na.2.r) (hne : (saidIf (boundOf o)).2 ≠ []) :
    ∃ ts o', t.head = Join.sentenceText ts ∧ Verbalization.parse S ts = some o' ∧ comparisonsOf objs [] o' = [t] := by
  obtain ⟨c, hm, hv, ht, hk⟩ := mem_comparisonsOf.mp h
  generalize hs : saidIf (boundOf o) = s at hm ht hc ha hne
  let path := Join.comparisonPath (Join.subPairs objs) (Join.resolve objs) s.1 s.2
  have hpath : ∀ na ∈ path, Verbalization.atomOK S na.2 = true ∧ Verbalization.anteOK na = true ∧
      ¬Join.Says "then" na.2.r := by
    intro na h
    rcases List.mem_append.mp h with h | h
    · exact ha na h
    · obtain ⟨a, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2, h3⟩ := hc a (List.mem_filter.mp hf).1
      refine ⟨h1, ?_, h3⟩
      simp only [Verbalization.unquantified, List.all_eq_true] at h2
      simp only [Verbalization.anteOK, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun t ht => h2 t (List.mem_of_mem_drop ht), ?_⟩
      cases hts : a.ts with
      | nil => rfl
      | cons u us =>
        have := h2 u (by rw [hts]; exact List.mem_cons_self)
        simp only [List.headD_cons]
        split at this <;> simp_all
  have hpne : path ≠ [] := fun e => hne (List.append_eq_nil_iff.mp e).1
  refine ⟨Join.comparisonToks (Join.retoldAtom (Join.told path) c) (Join.retold [] path),
    .drule false (Join.retoldAtom (Join.told path) c) (Join.retold [] path), ?_,
    Join.parse_retold S (hc c hm).1 (hc c hm).2.1 hpne (fun na h => (hpath na h).1) (fun na h => (hpath na h).2.1)
      fun na h => (hpath na h).2.2, ?_⟩
  · exact (Join.comparisonOf_some ht).2.1
  · have hsame : Join.cmpAtomIn (Join.subPairs objs) (Join.resolve objs) (Join.retoldAtom (Join.told path) c) =
        Join.cmpAtomIn (Join.subPairs objs) (Join.resolve objs) c := by
      rw [← Join.cmpAtomIn_bare, Join.bare_retold, Join.cmpAtomIn_bare]
    have hop : (Join.cmpAtomIn (Join.subPairs objs) (Join.resolve objs) (Join.retoldAtom (Join.told path) c)).isNone =
        false := by
      rw [hsame]
      obtain ⟨⟨_, h⟩, -⟩ := Join.comparisonOf_some ht
      rw [h]
      rfl
    have hall : Join.compares (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs)
        (Join.retoldAtom (Join.told path) c) = true := by
      rw [Join.compares, hsame]
      exact hv
    simp only [comparisonsOf, comparisonsIn, boundOf, saidIf, Join.comparisonPath, List.filter_cons, hop,
      Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil, hall, List.filterMap_cons,
      List.filterMap_nil, Join.comparisonOf_retold]
    rw [show Join.comparisonOf (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) [] path c = some t from ht]
    simp [Option.filter, hk]

/-- A value comparison's test lists its said legs first, and they bind what it reads. -/
theorem comparisonsOf_testWF {objs : List Verbalization.Obj} {modal : List Verbalization.Tok} {o : Verbalization.Obj}
    {t : Join.JRule} (h : t ∈ comparisonsOf objs modal o) :
    Join.saidFirst t.legs = t.legs ∧ Join.Safe { t with legs := t.legs.filter (!·.neg) } := by
  obtain ⟨p, op, a, b, ht, hs⟩ := comparisonsOf_test h
  rw [ht] at hs ⊢
  exact saidFirst_testWF (Join.comparisonTest_saidFirst hs)

/-- The pairs of joins a join subset sentence compiles to (Join.jsubOfIn), over the subtype pairs the sentences declare
and their resolver; any other sentence gives none. -/
def subOf (objs : List Verbalization.Obj) (o : Verbalization.Obj) : List (Join.JRule × Join.JRule) :=
  Join.jsubOfIn (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) o

/-- The schema the objects parsed say. -/
def schemaOf (objs : List Verbalization.Obj) : CSchema where
  ucs := objs.flatMap (ucOf objs)
  mcs := objs.flatMap (mcOf objs)
  rules := (keptBy objs).1
  tests := objs.flatMap (testsOf objs) ++ valTestsOfV (playedAr objs) (valsOf objs) ++
    (objs.flatMap (ringOf objs)).eraseDups ++ objs.flatMap (choiceOf objs) ++ objs.flatMap (conjTestsOf objs false) ++
    (objs.flatMap (comparisonsOf objs [])).eraseDups
  lits := litsOfV (valsOf objs)
  xucs := objs.flatMap (xucOf objs)
  subs := objs.flatMap (subOf objs)
  aggs := (keptBy objs).2

/-- Each aggregate of the schema is an aggregate sentence's, its consequent's fact type declared derived only, compiled
from the join its consequent and antecedents compile to as a bound rule's, or the value a rule sentence calculates
(calcOf), and is kept by aggKeep. -/
theorem mem_aggs {objs : List Verbalization.Obj} {a : Agg.ARule} (h : a ∈ (schemaOf objs).aggs) :
    ((∃ i c v f x as b r, Verbalization.Obj.agg i c v f x as ∈ objs ∧ derivedOnly objs c.r = true ∧
        Join.jruleOf objs (.drule i (foldAtom c v (freshSub (c :: as.map (·.2)))) as) = some (b, r) ∧
        ∃ al ks c' vn, aggOfJ al ks c' vn f x as r = some a) ∨ ∃ o ∈ objs, calcOf objs o = some a) ∧
      aggKeep (mcPosOf (objs.flatMap (mcOf objs))) a = true := by
  obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp (mem_keptOf_aggs h)
  cases o with
  | agg i c v f x as =>
    simp only at he
    split at he
    · rename_i hd
      split at he
      · rename_i b r hj
        obtain ⟨he, hk⟩ := Option.filter_eq_some_iff.mp he
        exact ⟨.inl ⟨i, c, v, f, x, as, b, r, ho, hd, hj, _, _, _, _, he⟩, hk⟩
      · cases he
    · cases he
  | _ =>
    simp only at he
    obtain ⟨he, hk⟩ := Option.filter_eq_some_iff.mp he
    exact ⟨.inr ⟨_, ho, he⟩, hk⟩

/-- Each aggregate of the schema folds a row that holds a value past its key, over a join whose legs are a bound rule's
and whose head is its own. -/
theorem aggs_shape {objs : List Verbalization.Obj} {a : Agg.ARule} (h : a ∈ (schemaOf objs).aggs) :
    a.WF ∧ a.jr.head = a.head ∧ aggKeep (mcPosOf (objs.flatMap (mcOf objs))) a = true ∧
      ∃ i c as b r, Join.jruleOf objs (.drule i c as) = some (b, r) ∧ a.jr.legs = r.legs := by
  obtain ⟨⟨_, _, _, _, _, _, b, r, _, _, hr, _, _, _, _, hj⟩ | ⟨o, _, hc⟩, hk⟩ := mem_aggs h
  · obtain ⟨grp, xa, extra, pos, rfl⟩ := aggOfJ_some hj
    exact ⟨(aggRule_spec r grp xa extra pos _).1, rfl, hk, _, _, _, b, r, hr, rfl⟩
  · obtain ⟨_, _, _, b, r, _, _, _, _, hr, hj⟩ := calcOfIn_some hc
    obtain ⟨grp, ins, cs, pos, f, _, _, rfl, hi, _⟩ := calcOfJ_some hj
    refine ⟨?_, rfl, hk, _, _, _, b, r, hr, rfl⟩
    have := List.length_pos_iff.mpr hi
    simp only [Agg.ARule.WF, calcRule, List.length_append]
    omega

/-- A calculated value of the schema is what its steps give in each row of its join (Fn.answer): the value goes with the
row's key, and a row they give none has no fact. -/
theorem aggs_calc {objs : List Verbalization.Obj} {a : Agg.ARule} (h : a ∈ (schemaOf objs).aggs)
    (hs : a.op.single = true) : ∃ ss k, ∀ (r : List String) (o : Option String), r.length = a.jr.out.length →
      Fn.answer ss k (r.drop a.nkey) = some o →
        a.rowFact? r = o.map fun s => (a.head, a.place (r.take a.nkey) s) := by
  obtain ⟨⟨_, _, _, f, _, _, _, r, _, _, _, _, _, _, _, hj⟩ | ⟨o, _, hc⟩, _⟩ := mem_aggs h
  · obtain ⟨grp, xa, extra, pos, rfl⟩ := aggOfJ_some hj
    cases f <;> cases hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hj⟩ := calcOfIn_some hc
    obtain ⟨_, _, _, _, _, ss, k, rfl, _, hf, _⟩ := calcOfJ_some hj
    exact ⟨ss, k, fun r o hr ho => Agg.calc_row rfl hf (aggs_shape h).1 hr ho⟩

/-- The schema's rules and aggregates are stratified as the levels see them. -/
theorem schemaOf_lv_strat (objs : List Verbalization.Obj) : stratB (schemaOf objs).lv = true :=
  keptOf_strat _ _ _ _ _

/-- No rule and no aggregate of the schema denies a fact type declared derived that the schema derives short of what the
sentences say: a denied leg reads all that they derive. -/
theorem schemaOf_denied {objs : List Verbalization.Obj} {l : Join.Leg} (hn : l.neg = true)
    (hU : l.ft ∈ unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs))
    (h : (∃ r ∈ (schemaOf objs).rules, l ∈ r.legs) ∨ ∃ a ∈ (schemaOf objs).aggs, l ∈ a.jr.legs) :
    l.ft ∉ shortHeads objs :=
  keptOf_denied (fun _ ha => aggCands_derives _ ha) hn hU h

/-- The fact types derived short are those declared derived that no rule, aggregate or fold derives, those a sentence
says a rule for that is not kept, and those a rule or an aggregate derives from one that is short. -/
theorem mem_shortHeads {objs : List Verbalization.Obj} {k : String} :
    k ∈ shortHeads objs ↔ Short (unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs))
      (failedOf objs ++ ((withAggs (objs.flatMap (ruleOf objs)) (aggsSaid objs)).filter
        fun r => !(schemaOf objs).lv.contains r).map (·.head))
      (withAggs (objs.flatMap (ruleOf objs)) (aggsSaid objs)) k :=
  mem_shortOf

/-- A leg of an external uniqueness is said, and holds the head noun's variable and its own. -/
theorem xucLegOf_some {o : Option (String × Option (List Nat × List Nat))} {lead : Bool} {i : Nat} {l : Join.Leg}
    (h : xucLegOf o lead i = some l) : l.neg = false ∧ 0 ∈ Join.vars l.args ∧ i ∈ Join.vars l.args := by
  unfold xucLegOf at h
  split at h <;> (try cases h) <;> cases lead <;> simp [Join.vars]

/-- An external uniqueness has a leg for each of its binary readings, each said and holding the head noun's variable,
and each of its variables from the i-th on is held by a leg. -/
theorem xucLegs_some {res : BReading → Option (String × Option (List Nat × List Nat))} :
    ∀ {bs : List (BReading × Bool)} {i : Nat} {ls : List Join.Leg}, xucLegs res bs i = some ls →
      ls.length = bs.length ∧ (∀ l ∈ ls, l.neg = false ∧ 0 ∈ Join.vars l.args) ∧
        ∀ k, i ≤ k → k < i + bs.length → ∃ l ∈ ls, k ∈ Join.vars l.args
  | [], i, ls, h => by
    simp only [xucLegs, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp, fun k h1 h2 => by simp at h2; omega⟩
  | b :: bs, i, ls, h => by
    simp only [xucLegs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, ls', hls, rfl⟩ := h
    obtain ⟨hn, h0, hi⟩ := xucLegOf_some hl
    obtain ⟨hlen, hall, hk⟩ := xucLegs_some hls
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact ⟨hn, h0⟩
      · exact hall l' hl'
    · intro k h1 h2
      by_cases hki : k = i
      · subst hki; exact ⟨l, List.mem_cons_self, hi⟩
      · obtain ⟨l', hl', hk'⟩ := hk k (by omega) (by simp at h2; omega)
        exact ⟨l', List.mem_cons_of_mem _ hl', hk'⟩

/-- A reading split at its "and"s gives one binary reading or more. -/
theorem splitAnd_ne {r : BReading} {bs : List (BReading × Bool)} (h : splitAnd r = some bs) : bs ≠ [] := by
  unfold splitAnd at h
  split at h
  · split at h
    · cases h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      simp
  · cases h

/-- A join the reader makes of an external uniqueness: every leg said, every variable of its rows in a leg, no
comparison, and its rows the variables in order, one for the head noun's object and one for each leg. -/
theorem xucOfIn_shape {res : BReading → Option (String × Option (List Nat × List Nat))} {o : Verbalization.Obj}
    {x : Join.JRule} (h : x ∈ xucOfIn res o) :
    Join.Positive x ∧ Join.Safe x ∧ x.cmps = [] ∧ x.out = (List.range (x.legs.length + 1)).map .var := by
  unfold xucOfIn at h
  split at h
  · split at h
    · split at h
      · rename_i b bs hf hr hbs hu
        obtain ⟨ls, hls, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
        obtain ⟨hlen, hall, hk⟩ := xucLegs_some hls
        have hne := splitAnd_ne hbs
        refine ⟨fun l hl => (hall l hl).1, ⟨?_, by simp [xucJoin]⟩, rfl, rfl⟩
        intro k hk'
        have hv : ∀ m, Join.vars ((List.range m).map Join.Arg.var) = List.range m := fun m => by
          simp [Join.vars, List.filterMap_map, Function.comp_def]
        simp only [xucJoin, hv, List.mem_range] at hk' ⊢
        by_cases h0 : k = 0
        · subst h0
          have hl : ls ≠ [] := fun he => hne (List.eq_nil_of_length_eq_zero (by rw [← hlen, he]; rfl))
          obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil ls hl
          exact ⟨l, hl, (hall l hl).2⟩
        · exact hk k (by omega) (by omega)
      · simp at h
    · simp at h
  · simp at h

/-- Two rows of variables, the first the object's, offend no uniqueness over every value but the object exactly where
they agree on the object whenever they agree on every value. -/
theorem rows_agree (n : Nat) (σ τ : Nat → String) :
    (((List.range (n + 1)).map σ != (List.range (n + 1)).map τ &&
      (List.range (n + 1)).tail.all fun k => (((List.range (n + 1)).map σ)[k]?).isSome &&
        ((List.range (n + 1)).map σ)[k]? == ((List.range (n + 1)).map τ)[k]?) = false) ↔
      ((∀ i, 1 ≤ i → i ≤ n → σ i = τ i) → σ 0 = τ 0) := by
  have hall : ((List.range (n + 1)).tail.all fun k => (((List.range (n + 1)).map σ)[k]?).isSome &&
      ((List.range (n + 1)).map σ)[k]? == ((List.range (n + 1)).map τ)[k]?) = true ↔
      ∀ i, 1 ≤ i → i ≤ n → σ i = τ i := by
    rw [List.range_succ_eq_map]
    simp only [List.tail_cons, List.all_eq_true, List.mem_map, List.mem_range, Bool.and_eq_true]
    constructor
    · intro h i h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := (h (j + 1) ⟨j, by omega, rfl⟩).2
      simpa [List.getElem?_range (show j < n by omega)] using this
    · rintro h _ ⟨j, hj, rfl⟩
      simpa [List.getElem?_range hj] using h (j + 1) (by omega) (by omega)
  have heq : (List.range (n + 1)).map σ = (List.range (n + 1)).map τ ↔ ∀ i, i ≤ n → σ i = τ i := by
    rw [List.map_inj_left]
    simp only [List.mem_range]
    exact ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩
  rw [Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.eq_false_iff, Ne, hall, heq]
  constructor
  · rintro (h | h) h1
    · exact h 0 (Nat.zero_le _)
    · exact absurd h1 h
  · intro h
    by_cases h1 : ∀ i, 1 ≤ i → i ≤ n → σ i = τ i
    · refine Or.inl fun i hi => ?_
      by_cases h0 : i = 0
      · subst h0; exact h h1
      · exact h1 i (by omega) hi
    · exact Or.inr h1

/-- An external uniqueness holds exactly where no two rows of its join that agree on every joined value differ in the
object they join: Halpin's external uniqueness, for each combination of values at most one object. -/
theorem xuc_holds {x : Join.JRule} {n : Nat} (hp : Join.Positive x) (hs : Join.Safe x) (hc : x.cmps = [])
    (ho : x.out = (List.range (n + 1)).map .var) (P : List Fact) :
    (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty = true ↔
      ∀ σ τ : Nat → String, (∀ l ∈ x.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) →
        (∀ l ∈ x.legs, (l.ft, l.args.map (Join.ev τ)) ∈ P) → (∀ i, 1 ≤ i → i ≤ n → σ i = τ i) → σ 0 = τ 0 := by
  have hrow : ∀ v, (x.head, v) ∈ Join.derive P x ↔
      ∃ σ : Nat → String, (∀ l ∈ x.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧ v = (List.range (n + 1)).map σ := by
    intro v
    rw [Join.mem_derive hp hs]
    simp [hc, ho, List.map_map, Function.comp_def, Join.ev]
  have hks : xucKs x = (List.range (n + 1)).tail := by simp [xucKs, ho]
  rw [ucSpec_nil, hks]
  constructor
  · intro h σ τ hσ hτ
    exact (rows_agree n σ τ).mp (h _ ((hrow _).mpr ⟨σ, hσ, rfl⟩) _ ((hrow _).mpr ⟨τ, hτ, rfl⟩))
  · intro h v hv w hw
    obtain ⟨σ, hσ, rfl⟩ := (hrow v).mp hv
    obtain ⟨τ, hτ, rfl⟩ := (hrow w).mp hw
    exact (rows_agree n σ τ).mpr (h σ τ hσ hτ)

/-- The external uniqueness constraints a sentence says are those its reading's split gives, joined. -/
theorem mem_xucOfIn {res : BReading → Option (String × Option (List Nat × List Nat))} {o : Verbalization.Obj}
    {x : Join.JRule} :
    x ∈ xucOfIn res o ↔ ∃ xs n a b bs legs, o = .forEach xs n a ∧ freeOf a = some (0, b) ∧ uniqB b = true ∧
      res a.r = none ∧ splitAnd a.r = some bs ∧ xucLegs res bs 1 = some legs ∧ x = xucJoin a.r legs := by
  constructor
  · intro h
    unfold xucOfIn at h
    split at h
    · rename_i xs n a
      split at h
      · rename_i b bs hf hr hs
        split at h
        · rename_i hu
          obtain ⟨legs, hl, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp h)
          exact ⟨xs, n, a, b, bs, legs, rfl, hf, hu, hr, hs, hl, rfl⟩
        · simp at h
      · simp at h
    · simp at h
  · rintro ⟨xs, n, a, b, bs, legs, rfl, hf, hu, hr, hs, hl, rfl⟩
    simp [xucOfIn, hf, hr, hs, hu, hl]

/-- The schema's external uniqueness constraints are exactly those its sentences say. -/
theorem mem_xucs {objs : List Verbalization.Obj} {x : Join.JRule} :
    x ∈ (schemaOf objs).xucs ↔ ∃ xs n a b bs legs, Verbalization.Obj.forEach xs n a ∈ objs ∧
      freeOf a = some (0, b) ∧ uniqB b = true ∧ Join.resolve objs a.r = none ∧ splitAnd a.r = some bs ∧
        xucLegs (Join.resolve objs) bs 1 = some legs ∧ x = xucJoin a.r legs := by
  simp only [schemaOf, List.mem_flatMap, xucOf, mem_xucOfIn]
  constructor
  · rintro ⟨o, ho, xs, n, a, b, bs, legs, rfl, h⟩
    exact ⟨xs, n, a, b, bs, legs, ho, h⟩
  · rintro ⟨xs, n, a, b, bs, legs, ho, h⟩
    exact ⟨_, ho, xs, n, a, b, bs, legs, rfl, h⟩

/-- The schema's external uniqueness constraints are joins whose every leg is said and whose rows read every value
they report, with no comparison. -/
theorem xucs_shape {objs : List Verbalization.Obj} {x : Join.JRule} (h : x ∈ (schemaOf objs).xucs) :
    Join.Positive x ∧ Join.Safe x ∧ x.cmps = [] ∧ x.out = (List.range (x.legs.length + 1)).map .var := by
  simp only [schemaOf, List.mem_flatMap, xucOf] at h
  obtain ⟨_, _, hx⟩ := h
  exact xucOfIn_shape hx

/-- The schema's join subsets are exactly those its join subset sentences give. -/
theorem mem_schemaSubs {objs : List Verbalization.Obj} {s : Join.JRule × Join.JRule} :
    s ∈ (schemaOf objs).subs ↔
      ∃ i cs as, Verbalization.Obj.jrule i cs as ∈ objs ∧ s ∈ subOf objs (.jrule i cs as) := by
  simp only [schemaOf, List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hs⟩
    cases o with
    | jrule i cs as => exact ⟨i, cs, as, ho, hs⟩
    | _ => simp [subOf, Join.jsubOfIn] at hs
  · rintro ⟨i, cs, as, ho, hs⟩
    exact ⟨_, ho, hs⟩

/-- Each join subset of the schema is a pair of joins of one name reporting the same values, the second's legs and
comparisons holding the first's, each listing its said legs first. -/
theorem subs_shape {objs : List Verbalization.Obj} {s : Join.JRule × Join.JRule} (h : s ∈ (schemaOf objs).subs) :
    s.1.head = s.2.head ∧ s.1.out = s.2.out ∧ (∀ l ∈ s.1.legs, l ∈ s.2.legs) ∧ (∀ x ∈ s.1.cmps, x ∈ s.2.cmps) ∧
      Join.saidFirst s.1.legs = s.1.legs ∧ Join.saidFirst s.2.legs = s.2.legs := by
  simp only [schemaOf, List.mem_flatMap, subOf] at h
  obtain ⟨_, _, hs⟩ := h
  exact Join.jsubOfIn_shape hs

theorem two_le_cons {α : Type} : ∀ {l : List α}, 2 ≤ l.length → ∃ a b t, l = a :: b :: t
  | a :: b :: t, _ => ⟨a, b, t, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h

/-- A For-each sentence over three roles or more is not one over a binary reading. -/
theorem freeOf_two {a : Verbalization.Atom} {p : Nat × Verbalization.Q} (h : freeOf a = some p) :
    2 ≤ a.r.mids.length := by
  unfold freeOf at h
  split at h
  · assumption
  · cases h

theorem spanOf_none {a : Verbalization.Atom} {p : Nat × Verbalization.Q} (h : freeOf a = some p) :
    spanOf a = none := by
  have hl := freeOf_two h
  unfold spanOf
  split
  · simp_all
  · rfl

/-- The roles a For-each uniqueness spans over three roles or more are two or more, so never one role alone. -/
theorem butOne_ne {n j i : Nat} (hn : 3 ≤ n) : butOne n j ≠ [i] := by
  intro h
  have hm : ∀ x, x < n → x ≠ j → x = i := fun x hx hxj => by
    have hx' : x ∈ butOne n j := by simp [butOne, hx, hxj]
    rw [h] at hx'
    simpa using hx'
  rcases (by omega : j ≠ 0 ∧ j ≠ 1 ∨ j ≠ 0 ∧ j ≠ 2 ∨ j ≠ 1 ∧ j ≠ 2) with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := hm 0 (by omega) (Ne.symm ha)
    have := hm 1 (by omega) (Ne.symm hb)
    omega
  · have := hm 0 (by omega) (Ne.symm ha)
    have := hm 2 (by omega) (Ne.symm hb)
    omega
  · have := hm 1 (by omega) (Ne.symm ha)
    have := hm 2 (by omega) (Ne.symm hb)
    omega

/-- The roles a combination sentence's uniqueness spans over three roles or more are two or more. -/
theorem combOf_two {ns : List Words} {r : BReading} {o : Option (String × Option (List Nat × List Nat))}
    {u : String × List Nat} (h : combOf ns r o = some u) : 2 ≤ u.2.length := by
  unfold combOf at h
  split at h
  · rename_i hc
    obtain ⟨kp, -, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simpa using hc.1
  split at h
  · obtain ⟨kjs, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨kp, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      simp only
      omega
    · cases h
  · cases h

/-- The schema's uniqueness constraints are the sentences': a uniqueness sentence's, where its reading names a fact
type, on the role its reading's first role is; a combination sentence's, where its binary reading names a fact type
and its nouns are the reading's, on both roles of that fact type, and where its reading of three roles or more names
one, on the roles its nouns name (combOf); and a For-each uniqueness's, where its reading names a fact type, over a
binary reading on the role the reading's role whose noun it says after "that" is, and over a reading of three roles or
more on every role but the one its role not said "that" is. -/
theorem mem_ucs {objs : List Verbalization.Obj} {u : String × List Nat} :
    u ∈ (schemaOf objs).ucs ↔
      (∃ q a p adj b t kj, Verbalization.Obj.quantified q a p adj b t ∈ objs ∧ uniqQ q = true ∧
        firstRole (Join.resolve objs (qReading a p adj b t)) = some kj ∧ u = (kj.1, [kj.2])) ∨
      (∃ ns r m k pq, Verbalization.Obj.combination ns r ∈ objs ∧ r.mids = [m] ∧
        Join.resolve objs r = some (k, pq) ∧ (ns = [r.head, m.2.2] ∨ ns = [m.2.2, r.head]) ∧ u = (k, [0, 1])) ∨
      (∃ ns r, Verbalization.Obj.combination ns r ∈ objs ∧ 2 ≤ r.mids.length ∧
        combOf ns r (Join.resolve objs r) = some u) ∨
      (∃ xs x a i b kj, Verbalization.Obj.forEach xs x a ∈ objs ∧ spanOf a = some (i, b) ∧ uniqB b = true ∧
        roleAt (Join.resolve objs a.r) i = some kj ∧ u = (kj.1, [kj.2])) ∨
      (∃ xs x a i b kj, Verbalization.Obj.forEach xs x a ∈ objs ∧ freeOf a = some (i, b) ∧ uniqB b = true ∧
        roleAt (Join.resolve objs a.r) i = some kj ∧ u = (kj.1, butOne (a.r.mids.length + 1) kj.2)) := by
  simp only [schemaOf, List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hu⟩
    unfold ucOf at hu
    split at hu
    · rename_i q a p adj b t
      split at hu
      · rename_i hq
        simp only [List.mem_map, Option.mem_toList] at hu
        obtain ⟨kj, hkj, rfl⟩ := hu
        exact Or.inl ⟨q, a, p, adj, b, t, kj, ho, hq, hkj, rfl⟩
      · cases hu
    · rename_i ns r
      split at hu
      · rename_i m k pq hm hres
        split at hu
        · rename_i hns
          simp only [List.mem_singleton] at hu
          subst hu
          simp only [Bool.or_eq_true, beq_iff_eq] at hns
          exact Or.inr (Or.inl ⟨ns, r, m, k, pq, ho, hm, hres, hns, rfl⟩)
        · cases hu
      · rename_i hm
        exact Or.inr (Or.inr (Or.inl ⟨ns, r, ho, by simp [hm], Option.mem_toList.mp hu⟩))
      · cases hu
    · rename_i xs x a
      split at hu
      · rename_i i b hs
        split at hu
        · rename_i hb
          simp only [List.mem_map, Option.mem_toList] at hu
          obtain ⟨kj, hkj, rfl⟩ := hu
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, x, a, i, b, kj, ho, hs, hb, hkj, rfl⟩)))
        · cases hu
      · split at hu
        · rename_i i b hf
          split at hu
          · rename_i hb
            simp only [List.mem_map, Option.mem_toList] at hu
            obtain ⟨kj, hkj, rfl⟩ := hu
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨xs, x, a, i, b, kj, ho, hf, hb, hkj, rfl⟩)))
          · cases hu
        · cases hu
    · cases hu
  · rintro (⟨q, a, p, adj, b, t, kj, ho, hq, hkj, rfl⟩ | ⟨ns, r, m, k, pq, ho, hm, hres, hns, rfl⟩ |
      ⟨ns, r, ho, hl, hc⟩ | ⟨xs, x, a, i, b, kj, ho, hs, hb, hkj, rfl⟩ | ⟨xs, x, a, i, b, kj, ho, hf, hb, hkj, rfl⟩)
    · exact ⟨_, ho, by simp [ucOf, hq, hkj]⟩
    · refine ⟨_, ho, ?_⟩
      simp only [ucOf, hm, hres]
      rcases hns with rfl | rfl <;> simp
    · refine ⟨_, ho, ?_⟩
      obtain ⟨m1, m2, rest, hm⟩ := two_le_cons hl
      simp [ucOf, hm, hc]
    · exact ⟨_, ho, by simp [ucOf, hs, hb, hkj]⟩
    · exact ⟨_, ho, by simp [ucOf, spanOf_none hf, hf, hb, hkj]⟩

/-- The schema's mandatories are the sentences': a mandatory sentence's, where its noun or one of its subtypes plays a
role of a fact type declared asserted (mem_playedAll), obliging each object that plays one to play the role its
reading's first role is, and a For-each mandatory's over a binary reading, where the noun it says after "that" or one of
its subtypes plays one, obliging each object that plays one to play the role the reading's role of that noun is. A single clause with existentially
bound remaining roles likewise obliges its subject to play the resolved role. -/
theorem mem_mcs {objs : List Verbalization.Obj} {m : List (String × Nat) × String × Nat} :
    m ∈ (schemaOf objs).mcs ↔ (∃ q a p adj b t kj, Verbalization.Obj.quantified q a p adj b t ∈ objs ∧
      mandQ q = true ∧ (playedAll objs a).isEmpty = false ∧
        firstRole (Join.resolve objs (qReading a p adj b t)) = some kj ∧
          m = (playedAll objs a, kj.1, kj.2)) ∨
      (∃ xs x a i b kj, Verbalization.Obj.forEach xs x a ∈ objs ∧ spanOf a = some (i, b) ∧ mandB b = true ∧
        (playedAll objs (nounAt a.r i)).isEmpty = false ∧ roleAt (Join.resolve objs a.r) i = some kj ∧
          m = (playedAll objs (nounAt a.r i), kj.1, kj.2)) ∨
      (∃ e x as k n j, Verbalization.Obj.disj e x as ∈ objs ∧
        disjRoles (Join.resolve objs) e x as = some [(k, n, j)] ∧ (playedAll objs x).isEmpty = false ∧
          m = (playedAll objs x, k, j)) := by
  simp only [schemaOf, List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hm⟩
    unfold mcOf mcOfIn at hm
    split at hm
    · rename_i q a p adj b t
      split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        simp only [List.mem_map, Option.mem_toList, Option.mem_def] at hm
        obtain ⟨kj, hkj, rfl⟩ := hm
        exact Or.inl ⟨q, a, p, adj, b, t, kj, ho, hc.1, hc.2, hkj, rfl⟩
      · cases hm
    · rename_i xs x a
      split at hm
      · rename_i i b hs
        split at hm
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          simp only [List.mem_map, Option.mem_toList, Option.mem_def] at hm
          obtain ⟨kj, hkj, rfl⟩ := hm
          exact Or.inr (.inl ⟨xs, x, a, i, b, kj, ho, hs, hc.1, hc.2, hkj, rfl⟩)
        · cases hm
      · cases hm
    · rename_i e x as
      split at hm
      · rename_i k n j hr
        split at hm
        · rename_i hp
          exact .inr (.inr ⟨e, x, as, k, n, j, ho, hr, hp, List.mem_singleton.mp hm⟩)
        · cases hm
      · cases hm
    · cases hm
  · rintro (⟨q, a, p, adj, b, t, kj, ho, hq, hpl, hkj, rfl⟩ |
      ⟨xs, x, a, i, b, kj, ho, hs, hb, hpl, hkj, rfl⟩ | ⟨e, x, as, k, n, j, ho, hr, hp, rfl⟩)
    · exact ⟨_, ho, by simp [mcOf, mcOfIn, hq, hpl, hkj]⟩
    · exact ⟨_, ho, by simp [mcOf, mcOfIn, hs, hb, hpl, hkj]⟩
    · exact ⟨_, ho, by simp [mcOf, mcOfIn, hr, hp]⟩

/-- A rule bound to its variables compiles to a rule just where its join compiles, its consequent's fact type is
declared derived, the core's round runs the join and a condition mentions all that its consequent does (grounded): each
of the join's bindings over its nouns' populations. -/
theorem mem_druleOf {objs : List Verbalization.Obj} {i : Bool} {c : Verbalization.Atom}
    {as : List (Bool × Verbalization.Atom)} {r : Join.JRule} :
    r ∈ druleOf objs i c as ↔ ∃ b r0, Join.jruleOf objs (.drule i c as) = some (b, r0) ∧ derived objs c.r = true ∧
      roundJoin r0 = true ∧ grounded r0 = true ∧
      r ∈ bindPop (varNounIn (Join.subPairs objs) (c :: as.map (·.2))) (popOf objs)
        (withGiven (valueVarIn (Join.subPairs objs) (valueNouns objs).contains (c :: as.map (·.2))) r0) := by
  unfold druleOf
  split
  · rename_i b r0 hj
    constructor
    · intro h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact ⟨b, r0, hj, hc.1.1, hc.1.2, hc.2, h⟩
      · cases h
    · rintro ⟨b', r0', hj', hd, hround, hgr, hb⟩
      rw [hj] at hj'
      cases hj'
      simpa [hd, hround, hgr] using hb
  · rename_i hj
    constructor
    · intro h
      cases h
    · rintro ⟨b, r0, hj', -⟩
      rw [hj] at hj'
      cases hj'

/-- A rule over bare nouns not of two said antecedents compiles as the rule bound to its variables it says. -/
theorem ruleOf_plain {objs : List Verbalization.Obj} {i : Bool} {c : BReading} {as : List (Bool × BReading)}
    (h : ∀ p q, as ≠ [(false, p), (false, q)]) :
    ruleOf objs (.rule i c as) = druleOf objs i (bareAtom c) (as.map fun a => (a.1, bareAtom a.2)) := by
  simp only [ruleOf]

/-- The rules the sentences compile to: the chained rules of the rules over bare nouns of two said antecedents
(chainRule_of says where there is one), and the joins of each bound rule, and of each rule over bare nouns that chains
none read as the rule bound to its variables it says, that compiles (Join.jruleOf_spec) whose consequent is declared derived and
whose join the core's round runs, each variable of its consequent and its comparisons that no said leg binds what an
equality gives it, where it is a value type's (withGiven), and else read from its noun's population (bindPop). -/
theorem mem_ruleOf {objs : List Verbalization.Obj} {r : Join.JRule} :
    r ∈ objs.flatMap (ruleOf objs) ↔
      (∃ i c p q, Verbalization.Obj.rule i c [(false, p), (false, q)] ∈ objs ∧ r ∈ chainRule objs c p q) ∨
      (∃ i c as b r0, (Verbalization.Obj.drule i c as ∈ objs ∨ ∃ c' as', Verbalization.Obj.rule i c' as' ∈ objs ∧
          (∀ p q, as' = [(false, p), (false, q)] → chainRule objs c' p q = []) ∧ c = bareAtom c' ∧
          as = as'.map fun a => (a.1, bareAtom a.2)) ∧
        Join.jruleOf objs (.drule i c as) = some (b, r0) ∧ derived objs c.r = true ∧ roundJoin r0 = true ∧
        grounded r0 = true ∧
        r ∈ bindPop (varNounIn (Join.subPairs objs) (c :: as.map (·.2))) (popOf objs)
          (withGiven (valueVarIn (Join.subPairs objs) (valueNouns objs).contains (c :: as.map (·.2))) r0)) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hr⟩
    unfold ruleOf at hr
    split at hr
    · split at hr
      · split at hr
        · rename_i he
          obtain ⟨b, r0, hj, hd, hround, hgr, hb⟩ := mem_druleOf.mp hr
          refine Or.inr ⟨_, _, _, b, r0, Or.inr ⟨_, _, ho, fun p q h => ?_, rfl, rfl⟩, hj, hd, hround, hgr, hb⟩
          simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          exact List.isEmpty_iff.mp he
        · exact Or.inl ⟨_, _, _, _, ho, hr⟩
      · rename_i hne
        obtain ⟨b, r0, hj, hd, hround, hgr, hb⟩ := mem_druleOf.mp hr
        exact Or.inr ⟨_, _, _, b, r0, Or.inr ⟨_, _, ho, fun p q h => absurd h (hne p q), rfl, rfl⟩, hj, hd, hround, hgr, hb⟩
    · obtain ⟨b, r0, hj, hd, hround, hgr, hb⟩ := mem_druleOf.mp hr
      exact Or.inr ⟨_, _, _, b, r0, Or.inl ho, hj, hd, hround, hgr, hb⟩
    · cases hr
  · rintro (⟨i, c, p, q, ho, hr⟩ | ⟨i, c, as, b, r0, ho | ⟨c', as', ho, hch, rfl, rfl⟩, hj, hd, hround, hgr, hb⟩)
    · refine ⟨_, ho, ?_⟩
      simp only [ruleOf]
      rw [ite_eq_right fun h => by rw [List.isEmpty_iff.mp h] at hr; cases hr]
      exact hr
    · exact ⟨_, ho, by simp only [ruleOf]; exact mem_druleOf.mpr ⟨b, r0, hj, hd, hround, hgr, hb⟩⟩
    · refine ⟨_, ho, ?_⟩
      have hb := mem_druleOf.mpr ⟨b, r0, hj, hd, hround, hgr, hb⟩
      by_cases h : ∃ p q, as' = [(false, p), (false, q)]
      · obtain ⟨p, q, rfl⟩ := h
        simp only [ruleOf]
        rw [ite_eq_left (List.isEmpty_iff.mpr (hch p q rfl))]
        exact hb
      · rw [ruleOf_plain fun p q e => h ⟨p, q, e⟩]
        exact hb

/-- The schema's rules are stratified. -/
theorem schemaOf_strat (objs : List Verbalization.Obj) : stratB (schemaOf objs).rules = true :=
  stratB_sub (fun _ hr => List.mem_append_left _ hr) (schemaOf_lv_strat objs)

/-- The schema's rules are rules the sentences compile to, each deriving a value at each position a mandatory
constraint reads of its consequent's fact type; they hold each such rule whose denied legs each read a fact type that
no compiled rule derives and that no sentence declares derived, or one declared semi-derived that no sentence says a
rule for. -/
theorem mem_rules {objs : List Verbalization.Obj} {r : Join.JRule} :
    (r ∈ (schemaOf objs).rules → r ∈ objs.flatMap (ruleOf objs) ∧
      ∀ p, (r.head, p) ∈ (schemaOf objs).mcPos → p < r.out.length) ∧
    (r ∈ objs.flatMap (ruleOf objs) →
      (∀ l ∈ r.legs, l.neg = true → l.ft ∉ unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs) ∧
        ∀ r' ∈ objs.flatMap (ruleOf objs), r'.head ≠ l.ft) →
      (∀ p, (r.head, p) ∈ (schemaOf objs).mcPos → p < r.out.length) → r ∈ (schemaOf objs).rules) := by
  refine ⟨fun h => ?_, fun hr hd hb => ?_⟩
  · exact mem_keptOf_rules h
  · refine keptOf_fixed (List.mem_filter.mpr ⟨hr, List.all_eq_true.mpr fun l hl => ?_⟩) hb
    cases hn : l.neg
    · rfl
    · obtain ⟨h1, h2⟩ := hd l hl hn
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, h1, not_false_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, true_and]
      exact fun r' hr' => h2 r' hr'

/-! ### The tests the sentences give -/

/-- No leg of a join is over an object type's population where neither its consequent nor a leg reads one. -/
theorem factLegs_iff {r : Join.JRule} :
    factLegs r = true ↔ (∀ n, r.head ≠ Join.typeKey n) ∧ ∀ l ∈ r.legs, ∀ n, l.ft ≠ Join.typeKey n := by
  have hk : ∀ s : String, (!s.startsWith "OT ") = true ↔ ∀ n, s ≠ Join.typeKey n := by
    intro s
    rw [Bool.not_eq_true', ← Bool.not_eq_true, startsWith_typeKey]
    simp only [not_exists, ne_eq]
  simp only [factLegs, Bool.and_eq_true, List.all_eq_true, hk]

/-- The core checks a rule as a test where neither its consequent nor any leg is over an object type's population, every
variable of its comparisons is a said leg's, and every variable two of the legs its test denies share is a said leg's.
-/
theorem testable_iff {r : Join.JRule} :
    testable r = true ↔ factLegs r = true ∧ (∀ c ∈ r.cmps, ∀ i ∈ Join.vars [c.a, c.b], i ∈ saidVars r) ∧
      (deniedLegs r).Pairwise fun l₁ l₂ => ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ saidVars r := by
  simp only [testable, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq, and_assoc]

/-- A bound rule's join lists its said legs first (Join.jruleOf_spec). -/
theorem jruleOf_saidFirst {objs : List Verbalization.Obj} {i : Bool} {c : Verbalization.Atom}
    {as : List (Bool × Verbalization.Atom)} {b : Bool} {r : Join.JRule}
    (h : Join.jruleOf objs (.drule i c as) = some (b, r)) : Join.saidFirst r.legs = r.legs := by
  obtain ⟨-, -, ⟨legs, -, hl⟩, -⟩ := Join.jruleOf_spec.mp h
  rw [hl]
  exact Join.saidFirst_saidFirst legs.eraseDups

/-- The tests of sentences os, over the declarations of objs, are their bound rules', a rule over bare nouns read as
the bound rule it says (boundOf): each whose consequent's fact type is declared asserted only and whose join reads no
object type's population gives its test where the core checks it, and an equality its converse's tests. -/
theorem mem_testsOf {objs os : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ os.flatMap (testsOf objs) ↔
      ∃ i c as b r, Verbalization.Obj.drule i c as ∈ os.map boundOf ∧
        Join.jruleOf objs (.drule i c as) = some (b, r) ∧
        (assertedOnly objs c.r = true ∨ grounded r = false) ∧ factLegs r = true ∧
          ((testable r = true ∧ t = testOfJ r) ∨ (i = true ∧ t ∈ converseTests r)) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, ht⟩
    unfold testsOf at ht
    split at ht
    · rename_i hb
      split at ht
      · rename_i hj
        split at ht
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
          refine ⟨_, _, _, _, _, List.mem_map.mpr ⟨o, ho, hb⟩, hj, hc.1, hc.2, ?_⟩
          rcases List.mem_append.mp ht with ht | ht
          · split at ht
            · exact .inl ⟨by assumption, List.mem_singleton.mp ht⟩
            · cases ht
          · split at ht
            · exact .inr ⟨by assumption, ht⟩
            · cases ht
        · cases ht
      · cases ht
    · cases ht
  · rintro ⟨i, c, as, b, r, ho, hj, hd, hf, hm⟩
    obtain ⟨o, ho, hb⟩ := List.mem_map.mp ho
    refine ⟨o, ho, ?_⟩
    have hd : (assertedOnly objs c.r || !grounded r) = true := by simpa using hd
    simp only [testsOf, hb, hj, hd, hf, Bool.and_self, ↓reduceIte, List.mem_append]
    rcases hm with ⟨ht, rfl⟩ | ⟨rfl, hm⟩
    · exact .inl (by simp [ht])
    · exact .inr (by simpa using hm)

/-- The tests of obliged sentences os, over the declarations of objs, are their bound rules', a rule over bare nouns
read as the bound rule it says (boundOf): each whose join reads no object type's population gives its test where the
core checks it, whatever its consequent's declaration, and an equality its converse's tests. -/
theorem mem_obligedTestsOf {objs os : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ os.flatMap (obligedTestsOf objs) ↔
      ∃ i c as b r, Verbalization.Obj.drule i c as ∈ os.map boundOf ∧
        Join.jruleOf objs (.drule i c as) = some (b, r) ∧ factLegs r = true ∧
          ((testable r = true ∧ t = testOfJ r) ∨ (i = true ∧ t ∈ converseTests r)) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, ht⟩
    unfold obligedTestsOf obligedTestsIn at ht
    split at ht
    · rename_i hb
      split at ht
      · rename_i hj
        split at ht
        · rename_i hc
          refine ⟨_, _, _, _, _, List.mem_map.mpr ⟨o, ho, hb⟩, hj, hc, ?_⟩
          rcases List.mem_append.mp ht with ht | ht
          · split at ht
            · exact .inl ⟨by assumption, List.mem_singleton.mp ht⟩
            · cases ht
          · split at ht
            · exact .inr ⟨by assumption, ht⟩
            · cases ht
        · cases ht
      · cases ht
    · cases ht
  · rintro ⟨i, c, as, b, r, ho, hj, hf, hm⟩
    obtain ⟨o, ho, hb⟩ := List.mem_map.mp ho
    refine ⟨o, ho, ?_⟩
    simp only [obligedTestsOf, obligedTestsIn, hb, hj, hf, ↓reduceIte, List.mem_append]
    rcases hm with ⟨ht, rfl⟩ | ⟨rfl, hm⟩
    · exact .inl (by simp [ht])
    · exact .inr (by simpa using hm)

/-- A rule's test reads as Definition 6 reads a subset: its said legs first, its denied legs and its consequent denied
after them. -/
theorem testOfJ_saidFirst {r : Join.JRule} (hs : Join.saidFirst r.legs = r.legs) (ht : testable r = true) :
    SaidFirst (testOfJ r) (r.legs.filter fun l => !l.neg) (r.legs.filter (·.neg) ++ [consLeg r true]) := by
  obtain ⟨-, hcm, -⟩ := testable_iff.mp ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show r.legs ++ [consLeg r true] = _
    conv => lhs; rw [← hs]
    simp [Join.saidFirst]
  · intro l hl; simpa using (List.mem_filter.mp hl).2
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact (List.mem_filter.mp hl).2
    · simp at hl; subst hl; rfl
  · intro i hi
    simp only [testOfJ, Join.vars, List.filterMap_map, List.mem_filterMap, List.mem_eraseDups] at hi
    simpa [saidVars, List.mem_flatMap] using hi
  · intro c hc i hi
    simpa [saidVars, List.mem_flatMap] using hcm c hc i hi

/-- What a rule's test answers: each binding of its said legs' variables under which its said antecedents are facts, no
assignment agreeing with it on their variables makes a denied antecedent a fact or its consequent one, and its
comparisons hold. -/
theorem mem_testOfJ {P : List Fact} {r : Join.JRule} (hs : Join.saidFirst r.legs = r.legs) (ht : testable r = true)
    (f : Fact) :
    f ∈ Join.derive P (testOfJ r) ↔ ∃ σ : Nat → String,
      (∀ l ∈ r.legs, l.neg = false → (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
      (∀ τ : Nat → String, (∀ i ∈ saidVars r, τ i = σ i) →
        (∀ l ∈ r.legs, l.neg = true → (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧ (r.head, r.out.map (Join.ev τ)) ∉ P) ∧
      (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (r.head, (saidVars r).eraseDups.map fun i => σ i) := by
  rw [mem_derive_saidFirst (testOfJ_saidFirst hs ht)]
  have hag : ∀ σ τ : Nat → String, (∀ l' ∈ r.legs.filter (fun l => !l.neg), ∀ i ∈ Join.vars l'.args, τ i = σ i) ↔
      ∀ i ∈ saidVars r, τ i = σ i := by
    intro σ τ
    simp only [saidVars, List.mem_flatMap]
    exact ⟨fun h i ⟨l, hl, hi⟩ => h l hl i hi, fun h l hl i hi => h i ⟨l, hl, hi⟩⟩
  apply exists_congr
  intro σ
  simp only [hag]
  apply and_congr
  · simp only [List.mem_filter, Bool.not_eq_true']
    exact ⟨fun h l hl hn => h l ⟨hl, hn⟩, fun h l ⟨hl, hn⟩ => h l hl hn⟩
  apply and_congr
  · simp only [List.mem_append, List.mem_filter, List.mem_singleton]
    constructor
    · intro h τ hτ
      exact ⟨fun l hl hn => h l (.inl ⟨hl, hn⟩) τ hτ, by simpa [consLeg] using h _ (.inr rfl) τ hτ⟩
    · rintro h l (⟨hl, hn⟩ | rfl) τ hτ
      · exact (h τ hτ).1 l hl hn
      · simpa [consLeg] using (h τ hτ).2
  apply and_congr Iff.rfl
  have ho : (testOfJ r).out.map (Join.ev σ) = (saidVars r).eraseDups.map fun i => σ i := by
    simp only [testOfJ, List.map_map]
    rfl
  rw [ho]
  exact Iff.rfl

/-- Projecting a rule's test onto its consequent gives exactly the missing facts of one round.
The added denial filters the same bindings, including those surviving earlier denials. A binding
that cannot instantiate the consequent contributes no fact on either side. -/
theorem mem_newSpec_testOfJ {P : List Fact} {r : Join.JRule} (f : Fact) :
    f ∈ newSpec [r] P ↔ f ∈ Join.derive P { testOfJ r with out := r.out } := by
  have henv : Join.envsOf P (r.legs ++ [consLeg r true]) = (Join.envsOf P r.legs).filter fun e =>
      (ofType P r.head).all fun v => (Join.matchArgs e r.out v).isNone := by
    simp only [Join.envsOf, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [mem_newSpec]
  simp only [derivedSpec, List.flatMap_cons, List.flatMap_nil, List.append_nil, testOfJ, Join.derive,
    henv, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro ⟨⟨e, he, hf⟩, hn⟩
    refine ⟨e, ⟨he, List.all_eq_true.mpr ?_⟩, hf⟩
    intro v hv
    cases hm : Join.matchArgs e r.out v with
    | none => rfl
    | some e' =>
      exfalso
      split at hf
      · obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hf
        obtain ⟨hx, hv'⟩ := Join.matchArgs_sound hm
        rw [Join.mapM_inst_ext hx hvs] at hv'
        cases hv'
        exact hn (mem_ofType.mp hv)
      · cases hf
  · rintro ⟨e, ⟨he, hd⟩, hf⟩
    refine ⟨⟨e, he, hf⟩, ?_⟩
    change (if Join.cmpsOk e r.cmps then (r.out.mapM (Join.inst e)).map (r.head, ·) else none) = some f at hf
    split at hf
    · obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp hf
      intro h
      have ha : Join.Agrees (Join.total e) e := fun i w hi => by simp [Join.total, hi]
      obtain ⟨_, hm, -⟩ := Join.matchArgs_complete ha r.out
      rw [Join.map_ev_total hvs] at hm
      have hn := List.all_eq_true.mp hd _ (mem_ofType.mpr h)
      rw [hm] at hn
      cases hn
    · cases hf

/-- If the said legs bind every output variable, a rule's test has no offending binding exactly
when a round with that rule would add no facts. A denied leg alone cannot supply a value. -/
theorem testOfJ_nil_iff_newSpec_nil {P : List Fact} {r : Join.JRule}
    (hs : Join.saidFirst r.legs = r.legs) (ht : testable r = true)
    (hb : ∀ i ∈ Join.vars r.out, i ∈ saidVars r) :
    Join.derive P (testOfJ r) = [] ↔ newSpec [r] P = [] := by
  have hq := testOfJ_saidFirst hs ht
  have hfill : SaidFirst { testOfJ r with out := r.out }
      (r.legs.filter fun l => !l.neg) (r.legs.filter (·.neg) ++ [consLeg r true]) := by
    refine ⟨hq.1, hq.2.1, hq.2.2.1, ?_, hq.2.2.2.2⟩
    intro i hi
    simpa [saidVars, List.mem_flatMap] using hb i hi
  simp only [List.eq_nil_iff_forall_not_mem, mem_newSpec_testOfJ,
    mem_derive_saidFirst hq, mem_derive_saidFirst hfill]
  constructor
  · rintro h f ⟨σ, ha, hd, hc, -⟩
    exact h _ ⟨σ, ha, hd, hc, rfl⟩
  · rintro h f ⟨σ, ha, hd, hc, -⟩
    exact h _ ⟨σ, ha, hd, hc, rfl⟩

/-- An equality's converse tests: where no two of its legs share a variable its consequent does not hold and every
variable of its comparisons is a consequent's, for each leg the consequent said with the leg in the opposite polarity,
and for each comparison the consequent said with its complement, each answering the consequent's variables. -/
theorem mem_converseTests {r t : Join.JRule} :
    t ∈ converseTests r ↔
      (r.legs.Pairwise fun l₁ l₂ => ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ Join.vars r.out) ∧
      (∀ c ∈ r.cmps, ∀ i ∈ Join.vars [c.a, c.b], i ∈ Join.vars r.out) ∧
      ((∃ l ∈ r.legs, t =
          { head := r.head, out := (Join.vars r.out).eraseDups.map .var,
            legs := [consLeg r false, { l with neg := !l.neg }] }) ∨
        ∃ c ∈ r.cmps, t =
          { head := r.head, out := (Join.vars r.out).eraseDups.map .var, legs := [consLeg r false],
            cmps := [{ c with op := c.op.not }] }) := by
  unfold converseTests
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
    refine ⟨fun hm => ⟨h.1, h.2, ?_⟩, fun ⟨_, _, hm⟩ => ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
        exact .inl ⟨l, hl, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
        exact .inr ⟨c, hc, rfl⟩
    · rcases hm with ⟨l, hl, rfl⟩ | ⟨c, hc, rfl⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at h
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

/-- Each converse test reads as Definition 6 reads a test: the consequent said first, then the antecedent leg said
where it is denied in the rule, or denied where it is said. -/
theorem converse_saidFirst {r t : Join.JRule} (ht : t ∈ converseTests r) :
    ∃ said denied, SaidFirst t said denied := by
  obtain ⟨-, hc, hl | ⟨c, hcm, rfl⟩⟩ := mem_converseTests.mp ht
  · obtain ⟨l, -, rfl⟩ := hl
    cases hn : l.neg
    · refine ⟨[consLeg r false], [{ l with neg := true }], by simp, by simp [consLeg], by simp, ?_, by simp⟩
      intro i hi
      simp only [Join.vars, List.filterMap_map, List.mem_filterMap, List.mem_eraseDups] at hi
      exact ⟨consLeg r false, by simp, by simpa [consLeg, Join.vars] using hi⟩
    · refine ⟨[consLeg r false, { l with neg := false }], [], by simp, by simp [consLeg], by simp, ?_, by simp⟩
      intro i hi
      simp only [Join.vars, List.filterMap_map, List.mem_filterMap, List.mem_eraseDups] at hi
      exact ⟨consLeg r false, by simp, by simpa [consLeg, Join.vars] using hi⟩
  · refine ⟨[consLeg r false], [], by simp, by simp [consLeg], by simp, ?_, ?_⟩
    · intro i hi
      simp only [Join.vars, List.filterMap_map, List.mem_filterMap, List.mem_eraseDups] at hi
      exact ⟨consLeg r false, by simp, by simpa [consLeg, Join.vars] using hi⟩
    · intro c' hc' i hi
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact ⟨consLeg r false, by simp, by simpa [consLeg] using hc c hcm i hi⟩

theorem mem_valsOf {objs : List Verbalization.Obj} {n : Words} {vs : List String} :
    (n, vs) ∈ valsOf objs ↔ Verbalization.Obj.values n vs ∈ objs := by
  simp only [valsOf, List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact ho
  · intro h
    exact ⟨_, h, rfl⟩

/-- A value sentence that lists a value is compiled where every value sentence on its noun lists the same values, in
any order. -/
theorem agreed_iff {objs : List Verbalization.Obj} {n : Words} {vs : List String} :
    agreed (valsOf objs) n vs = true ↔
      ∀ vs', Verbalization.Obj.values n vs' ∈ objs → ∀ v, v ∈ vs' ↔ v ∈ vs := by
  simp only [agreed, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
    List.contains_iff_mem, Prod.forall, mem_valsOf]
  constructor
  · intro h vs' ho v
    rcases h n vs' ho with h | ⟨h1, h2⟩
    · exact absurd rfl h
    · exact ⟨fun hv => h1 v hv, fun hv => h2 v hv⟩
  · intro h n' vs' ho
    by_cases hn : n' = n
    · subst hn
      exact Or.inr ⟨fun v hv => (h vs' ho v).mp hv, fun v hv => (h vs' ho v).mpr hv⟩
    · exact Or.inl hn

theorem mem_litsOfV {objs : List Verbalization.Obj} {f : Fact} :
    f ∈ litsOfV (valsOf objs) ↔ ∃ n vs v, Verbalization.Obj.values n vs ∈ objs ∧
      agreed (valsOf objs) n vs = true ∧ v ∈ vs ∧ f = (valKey n, [v]) := by
  simp only [litsOfV, valsAgreed, List.mem_eraseDups, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.exists,
    Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨n, vs, ⟨hm, -, ha⟩, v, hv, rfl⟩
    exact ⟨n, vs, v, mem_valsOf.mp hm, ha, hv, rfl⟩
  · rintro ⟨n, vs, v, ho, ha, hv, rfl⟩
    exact ⟨n, vs, ⟨mem_valsOf.mpr ho, List.ne_nil_of_mem hv, ha⟩, v, hv, rfl⟩

theorem mem_valTestsOfV {pl : Words → List (String × Nat × Nat)} {objs : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ valTestsOfV pl (valsOf objs) ↔ ∃ n vs k j ar, Verbalization.Obj.values n vs ∈ objs ∧ vs ≠ [] ∧
      agreed (valsOf objs) n vs = true ∧ (k, j, ar) ∈ pl n ∧ t = valTest (valKey n) k j ar := by
  simp only [valTestsOfV, valsAgreed, List.mem_flatMap, List.mem_eraseDups, List.mem_map, List.mem_filter,
    Prod.exists, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨n, ⟨n', vs, ⟨hm, hne, ha⟩, rfl⟩, k, j, ar, hkj, rfl⟩
    exact ⟨n', vs, k, j, ar, mem_valsOf.mp hm, hne, ha, hkj, rfl⟩
  · rintro ⟨n, vs, k, j, ar, ho, hne, ha, hkj, rfl⟩
    exact ⟨n, ⟨n, vs, ⟨mem_valsOf.mpr ho, hne, ha⟩, rfl⟩, k, j, ar, hkj, rfl⟩

/-- The schema's tests are the tests the sentences compile to: the rules', the value constraints', the ring
constraints', the choices', those of facts said together under "It is impossible that" and the value comparisons'. -/
theorem mem_tests {objs : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ (schemaOf objs).tests ↔
      (∃ i c as b r, Verbalization.Obj.drule i c as ∈ objs.map boundOf ∧
        Join.jruleOf objs (.drule i c as) = some (b, r) ∧ (assertedOnly objs c.r = true ∨ grounded r = false) ∧
          factLegs r = true ∧
          ((testable r = true ∧ t = testOfJ r) ∨ (i = true ∧ t ∈ converseTests r))) ∨
      (∃ n vs k j ar, Verbalization.Obj.values n vs ∈ objs ∧ vs ≠ [] ∧ agreed (valsOf objs) n vs = true ∧
        (k, j, ar) ∈ playedAr objs n ∧ t = valTest (valKey n) k j ar) ∨
      (∃ rk r m k pq, Verbalization.Obj.ring rk r ∈ objs ∧ r.mids = [m] ∧ m.2.2 = r.head ∧
        Join.resolve objs r = some (k, pq) ∧ t ∈ ringTests k rk) ∨
      (∃ h x cs ks, Verbalization.Obj.choice h x cs ∈ objs ∧ clausesOf objs x cs = some ks ∧
        t ∈ choiceTests h ks (orRoles (shortHeads objs) (ks.map (·.ft)) (played objs x))) ∨
      (∃ e x as cs, Verbalization.Obj.disj e x as ∈ objs ∧ jointRoles (Join.resolve objs) e x as = some cs ∧
        t ∈ (orRoles (shortHeads objs) (cs.map (·.1)) (played objs x)).map (disjTest cs)) ∨
      (∃ h x as cs, Verbalization.Obj.choiceOf h [] x as ∈ objs ∧ disjRoles (Join.resolve objs) false x as = some cs ∧
        t ∈ roleChoiceTests h cs (orRoles (shortHeads objs) (cs.map (·.1)) (played objs x))) ∨
      (∃ a as b r, Verbalization.Obj.impossible false (a :: as) ∈ objs ∧
        (a :: as).all Verbalization.unquantified = true ∧ Join.jruleOf objs (conjRule a as) = some (b, r) ∧
          factLegs r = true ∧ Join.safeB (conjTest r) = true ∧ t = conjTest r) ∨
      ∃ o ∈ objs, t ∈ comparisonsOf objs [] o := by
  show t ∈ objs.flatMap (testsOf objs) ++ valTestsOfV (playedAr objs) (valsOf objs) ++
    (objs.flatMap (ringOf objs)).eraseDups ++ objs.flatMap (choiceOf objs) ++ objs.flatMap (conjTestsOf objs false) ++
    (objs.flatMap (comparisonsOf objs [])).eraseDups ↔ _
  rw [List.mem_append, List.mem_append, List.mem_append, List.mem_append, List.mem_append, mem_testsOf, mem_valTestsOfV,
    List.mem_eraseDups, mem_ringOf, mem_choiceOf, mem_conjTestsOf, List.mem_eraseDups, List.mem_flatMap]
  simp only [or_assoc]

/-- The schema's literal facts are the value constraints': one fact of the relation of a compiled value sentence's noun
for each value it lists. -/
theorem mem_lits {objs : List Verbalization.Obj} {f : Fact} :
    f ∈ (schemaOf objs).lits ↔ ∃ n vs v, Verbalization.Obj.values n vs ∈ objs ∧
      agreed (valsOf objs) n vs = true ∧ v ∈ vs ∧ f = (valKey n, [v]) :=
  mem_litsOfV

/-! ### The deontic schema

Halpin's deontic constraint is an alethic constraint's sentence under the obligatory modality: `It is obligatory that`
and the sentence. Its violations are the alethic constraint's, and it warns of them and commits (Definition 6), so it is
compiled as the sentence said alone is, over the same declarations, into a schema of its own that the app's create does
not read (deonticOf). An obligation derives nothing, so that schema holds no rule, and an obliged rule is its test
whether its consequent is declared asserted or derived (obligedTestsOf); an obliged value sentence is not compiled, and
gives it no test and no literal relation. -/

/-- The constraint a sentence obliges: the sentence said after `It is obligatory that`. -/
def obliged : Verbalization.Obj → List Verbalization.Obj
  | .deontic .obligatory o => [o]
  | _ => []

theorem mem_obliged {objs : List Verbalization.Obj} {o : Verbalization.Obj} :
    o ∈ objs.flatMap obliged ↔ Verbalization.Obj.deontic .obligatory o ∈ objs := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, ho⟩
    cases d with
    | deontic m o' => cases m <;> simp_all [obliged]
    | _ => simp [obliged] at ho
  · intro h
    exact ⟨_, h, by simp [obliged]⟩

theorem mem_flatMap_obliged {β : Type} {objs : List Verbalization.Obj} {f : Verbalization.Obj → List β} {b : β} :
    b ∈ (objs.flatMap obliged).flatMap f ↔
      ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ b ∈ f o := by
  rw [List.mem_flatMap]
  exact exists_congr fun _ => and_congr_left' mem_obliged

/-- The deontic schema the objects give: each obliged constraint compiled as the sentence said alone is, over the
objects' declarations, an obliged rule as its test. -/
def deonticOf (objs : List Verbalization.Obj) : CSchema :=
  let os := objs.flatMap obliged
  { ucs := os.flatMap (ucOf objs), mcs := os.flatMap (mcOf objs), rules := [],
    tests := os.flatMap (obligedTestsOf objs) ++ (os.flatMap (ringOf objs)).eraseDups ++ os.flatMap (choiceOf objs) ++
      objs.flatMap (conjTestsOf objs true) ++
      (os.flatMap (comparisonsOf objs obligatory)).eraseDups,
    xucs := os.flatMap (xucOf objs), subs := os.flatMap (subOf objs) }

/-- The deontic schema's uniqueness constraints are those its obliged sentences give said alone. -/
theorem mem_deonticUcs {objs : List Verbalization.Obj} {u : String × List Nat} :
    u ∈ (deonticOf objs).ucs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ u ∈ ucOf objs o :=
  mem_flatMap_obliged

/-- The deontic schema's mandatory constraints are those its obliged sentences give said alone. -/
theorem mem_deonticMcs {objs : List Verbalization.Obj} {m : List (String × Nat) × String × Nat} :
    m ∈ (deonticOf objs).mcs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ m ∈ mcOf objs o :=
  mem_flatMap_obliged

/-- The deontic schema's external uniqueness constraints are those its obliged sentences give said alone. -/
theorem mem_deonticXucs {objs : List Verbalization.Obj} {x : Join.JRule} :
    x ∈ (deonticOf objs).xucs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ x ∈ xucOf objs o :=
  mem_flatMap_obliged

/-- The deontic schema's join subsets are those its obliged sentences give said alone. -/
theorem mem_deonticSubs {objs : List Verbalization.Obj} {s : Join.JRule × Join.JRule} :
    s ∈ (deonticOf objs).subs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ s ∈ subOf objs o :=
  mem_flatMap_obliged

/-- The deontic schema's membership tests are those its obliged sentences give, a rule's, whatever its consequent's
declaration, or an equality's, and a ring constraint's and a choice's, as said alone, and those of its prohibitions,
facts said together under "It is forbidden that". -/
theorem mem_deonticTests {objs : List Verbalization.Obj} {t : Join.JRule} :
    t ∈ (deonticOf objs).tests ↔ (∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧
      (t ∈ obligedTestsOf objs o ∨ t ∈ ringOf objs o ∨ t ∈ choiceOf objs o ∨ t ∈ comparisonsOf objs obligatory o)) ∨
      ∃ a as b r, Verbalization.Obj.impossible true (a :: as) ∈ objs ∧
        (a :: as).all Verbalization.unquantified = true ∧ Join.jruleOf objs (conjRule a as) = some (b, r) ∧
          factLegs r = true ∧ Join.safeB (conjTest r) = true ∧ t = conjTest r := by
  show t ∈ (objs.flatMap obliged).flatMap (obligedTestsOf objs) ++
    ((objs.flatMap obliged).flatMap (ringOf objs)).eraseDups ++ (objs.flatMap obliged).flatMap (choiceOf objs) ++
      objs.flatMap (conjTestsOf objs true) ++
      ((objs.flatMap obliged).flatMap (comparisonsOf objs obligatory)).eraseDups ↔ _
  rw [List.mem_append, List.mem_append, mem_conjTestsOf, or_right_comm]
  simp only [List.mem_append, List.mem_eraseDups, mem_flatMap_obliged]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro (((⟨o, ho, h⟩ | ⟨o, ho, h⟩) | ⟨o, ho, h⟩) | ⟨o, ho, h⟩)
    · exact ⟨o, ho, .inl h⟩
    · exact ⟨o, ho, .inr (.inl h)⟩
    · exact ⟨o, ho, .inr (.inr (.inl h))⟩
    · exact ⟨o, ho, .inr (.inr (.inr h))⟩
  · rintro ⟨o, ho, h | h | h | h⟩
    · exact .inl (.inl (.inl ⟨o, ho, h⟩))
    · exact .inl (.inl (.inr ⟨o, ho, h⟩))
    · exact .inl (.inr ⟨o, ho, h⟩)
    · exact .inr ⟨o, ho, h⟩

/-- An obligation derives nothing, and states no literal relation. -/
theorem deonticOf_rules_lits (objs : List Verbalization.Obj) :
    (deonticOf objs).rules = [] ∧ (deonticOf objs).lits = [] := ⟨rfl, rfl⟩

/-! ### The schema computed once over the corpus

schemaOf says what the schema is; computed as written, every quantified sentence finds the roles its noun plays by
naming every declared reading again, so its cost is cubic in the corpus. schemaOfFast lists the declared readings, the
alternates, the declarations and the roles each noun plays once, and every sentence reads those lists; it is the same
schema (schemaOfFast_eq). A rule bound to its variables is compiled by Join.jruleOfIn over the subtype pairs and the
resolver computed once, which is Join.jruleOf. -/

theorem findSome?_of_all {α β : Type} {f : α → Option β} {l : List α} {x : α} {v : β} (hx : x ∈ l)
    (hfx : f x = some v) (hall : ∀ y ∈ l, f y = none ∨ f y = some v) : l.findSome? f = some v := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.findSome?_cons]
    rcases hall y (List.mem_cons_self ..) with h | h
    · rw [h]
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hfx] at h
          cases h
        · exact hx'
      exact ih hx' fun z hz => hall z (List.mem_cons_of_mem _ hz)
    · rw [h]

/-- An alternate declared in no sentence of its own, and an alternate of one declared reading only, names that
reading's fact type with the placement its nouns give, wherever they place its roles. -/
theorem resolve_of_alt {objs : List Verbalization.Obj} {prim alt : BReading} {as : List BReading} {d : Bool}
    (ho : Verbalization.Obj.readings prim as d ∈ objs) (ha : alt ∈ as) (hn : ftKey objs alt = none)
    (hone : ∀ prim' as' d', Verbalization.Obj.readings prim' as' d' ∈ objs → alt ∈ as' → prim' = prim)
    {pq : List Nat × List Nat} (hp : Join.permOf prim alt = some pq) :
    ∃ k, ftKey objs prim = some k ∧ Join.resolve objs alt = some (k, some pq) := by
  have hd : prim ∈ declared objs := List.mem_filterMap.mpr ⟨_, ho, rfl⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hd)
  have hk : ftKey objs prim = some (ftName (objectified objs) (declared objs) prim i) := by simp [ftKey, hi]
  have hk' : ftKeyIn (namedOf objs) prim = some (ftName (objectified objs) (declared objs) prim i) := by
    rw [← ftKey_eq]; exact hk
  refine ⟨_, hk, ?_⟩
  rw [resolve_eq]
  unfold resolveIn
  rw [← ftKey_eq, hn]
  simp only
  apply findSome?_of_all (x := (prim, alt))
  · exact List.mem_flatMap.mpr ⟨_, ho, List.mem_map.mpr ⟨alt, ha, rfl⟩⟩
  · simp [hk', hp]
  · intro pa hpa
    obtain ⟨o, ho', hpa'⟩ := List.mem_flatMap.mp hpa
    match o, ho', hpa' with
    | .readings prim' as' d', ho', hpa' =>
      obtain ⟨alt', ha', rfl⟩ := List.mem_map.mp hpa'
      by_cases he : alt' = alt
      · subst he
        have := hone prim' as' d' ho' ha'
        subst this
        right
        simp [hk', hp]
      · left
        simp [he]

/-- The roles the binary fact type declared in the reading r gives its two nouns, as (noun, fact type, position);
roleTable asks it of an asserted one. -/
def roleRows (ds : Named) (r : BReading) : List (Words × String × Nat) :=
  match r.mids, ftKeyIn ds r with
  | [m], some k => [(r.head, k, 0), (m.2.2, k, 1)]
  | _, _ => []

/-- The roles each declared asserted binary fact type gives its two nouns. -/
def roleTable (ds : Named) (objs : List Verbalization.Obj) : List (Words × String × Nat) :=
  objs.flatMap fun o => match o with
    | .factType r false => roleRows ds r
    | .readings r _ false => roleRows ds r
    | _ => []

/-- The roles a noun plays, read from the role table. -/
def playedIn (rt : List (Words × String × Nat)) (a : Words) : List (String × Nat) :=
  rt.filterMap fun t => if t.1 = a then some t.2 else none

theorem rolesOfR_eq (objs : List Verbalization.Obj) (a : Words) (r : BReading) :
    rolesOfR objs a r = (roleRows (namedOf objs) r).filterMap fun t => if t.1 = a then some t.2 else none := by
  simp only [rolesOfR, roleRows, ← ftKey_eq]
  split <;> (try split) <;> simp_all [List.filterMap_cons] <;> split <;> split <;> simp_all

theorem played_eq (objs : List Verbalization.Obj) (a : Words) :
    played objs a = playedIn (roleTable (namedOf objs) objs) a := by
  simp only [played, playedIn, roleTable, List.filterMap_flatMap]
  congr 1
  funext o
  cases o with
  | factType r d =>
    cases d with
    | true => rfl
    | false => exact rolesOfR_eq objs a r
  | readings r as d =>
    cases d with
    | true => rfl
    | false => exact rolesOfR_eq objs a r
  | _ => rfl

def ucOfD (ds : Named) (as : List (BReading × BReading)) :
    Verbalization.Obj → List (String × List Nat)
  | .quantified q a p adj b t =>
    if uniqQ q then (firstRole (resolveIn ds as (qReading a p adj b t))).toList.map fun kj => (kj.1, [kj.2]) else []
  | .combination ns r =>
    match r.mids, resolveIn ds as r with
    | [m], some (k, _) => if ns == [r.head, m.2.2] || ns == [m.2.2, r.head] then [(k, [0, 1])] else []
    | _ :: _ :: _, o => (combOf ns r o).toList
    | _, _ => []
  | .forEach _ _ a =>
    match spanOf a with
    | some (i, b) => if uniqB b then (roleAt (resolveIn ds as a.r) i).toList.map fun kj => (kj.1, [kj.2]) else []
    | none =>
      match freeOf a with
      | some (i, b) =>
        if uniqB b then
          (roleAt (resolveIn ds as a.r) i).toList.map fun kj => (kj.1, butOne (a.r.mids.length + 1) kj.2)
        else []
      | none => []
  | _ => []

/-- The roles each fact type declared asserted gives its nouns, of any arity, as (the nouns a role's noun is or is a
subtype of, through the subtype pairs ps, fact type, position); playedAllIn reads a noun's off it. -/
def roleRowsAll (ps : List (Words × Words)) (ds : Named) (r : BReading) :
    List (List Words × String × Nat) :=
  match ftKeyIn ds r with
  | some k => (List.range (Join.nounsOf r).length).map fun j => (upsOf ps ps.length (nounAt r j), k, j)
  | none => []

/-- roleRowsAll of each fact type declared asserted. -/
def roleTableAll (ps : List (Words × Words)) (ds : Named) (objs : List Verbalization.Obj) :
    List (List Words × String × Nat) :=
  objs.flatMap fun o => match o with
    | .factType r false => roleRowsAll ps ds r
    | .readings r _ false => roleRowsAll ps ds r
    | _ => []

/-- The roles a noun or one of its subtypes plays, read from the role table. -/
def playedAllIn (rt : List (List Words × String × Nat)) (a : Words) : List (String × Nat) :=
  rt.filterMap fun t => if a ∈ t.1 then some t.2 else none

/-- The roles each fact type declared asserted gives its nouns, as roleRowsAll gives them, each with the fact type's
arity; playedArIn reads a noun's off them. -/
def roleRowsAr (ps : List (Words × Words)) (ds : Named) (r : BReading) :
    List (List Words × String × Nat × Nat) :=
  (roleRowsAll ps ds r).map fun t => (t.1, t.2.1, t.2.2, (Join.nounsOf r).length)

/-- roleRowsAr of each fact type declared asserted. -/
def roleTableAr (ps : List (Words × Words)) (ds : Named) (objs : List Verbalization.Obj) :
    List (List Words × String × Nat × Nat) :=
  objs.flatMap fun o => match o with
    | .factType r false => roleRowsAr ps ds r
    | .readings r _ false => roleRowsAr ps ds r
    | _ => []

/-- The roles a noun's population is read from, with their fact types' arities, read from the role table. -/
def playedArIn (rt : List (List Words × String × Nat × Nat)) (a : Words) : List (String × Nat × Nat) :=
  rt.filterMap fun t => if a ∈ t.1 then some t.2 else none

theorem rolesAllR_eq (objs : List Verbalization.Obj) (a : Words) (r : BReading) :
    rolesAllR (Join.subPairs objs) objs a r = (roleRowsAll (Join.subPairs objs) (namedOf objs) r).filterMap
      fun t => if a ∈ t.1 then some t.2 else none := by
  cases hk : ftKey objs r with
  | none => simp [rolesAllR, roleRowsAll, ← ftKey_eq, hk]
  | some k =>
    simp only [rolesAllR, roleRowsAll, ← ftKey_eq, hk, List.filterMap_map]
    congr 1
    funext j
    simp [mem_upsOf]

theorem playedAll_eq (objs : List Verbalization.Obj) (a : Words) :
    playedAll objs a = playedAllIn (roleTableAll (Join.subPairs objs) (namedOf objs) objs) a := by
  simp only [playedAll, playedAllIn, roleTableAll, List.filterMap_flatMap]
  congr 1
  funext o
  cases o with
  | factType r d =>
    cases d with
    | true => rfl
    | false => exact rolesAllR_eq objs a r
  | readings r as d =>
    cases d with
    | true => rfl
    | false => exact rolesAllR_eq objs a r
  | _ => rfl

def mcOfD (ds : Named) (as : List (BReading × BReading)) (pl : Words → List (String × Nat)) :=
  mcOfIn (resolveIn ds as) pl

/-- declsOf over the declared readings listed once. -/
def declsIn (ds : Named) (objs : List Verbalization.Obj) : List (String × Bool) :=
  objs.filterMap fun o => match o with
    | .factType r d => (ftKeyIn ds r).map (·, d)
    | .readings r _ d => (ftKeyIn ds r).map (·, d)
    | _ => none

/-- The places a store keeps, over the declared readings named and the declarations: each declared reading's fact
type with the number of its roles, less a fact type declared derived only, whose facts are computed and never kept;
each place listed once. -/
def placesIn (ds : Named) (dk : List (String × Bool)) : List (String × Nat) :=
  (ds.list.filterMap fun p => (ftKeyIn ds p.1).bind fun k =>
    if derivedOnlyIn dk k then none else some (k, p.1.mids.length + 1)).eraseDups

/-- placesIn, the declarations asked and the repeats erased by an index. -/
def placesInFast (ds : Named) (dk : List (String × Bool)) : List (String × Nat) :=
  let said := Std.HashSet.ofList dk
  eraseDupsH (ds.list.filterMap fun p => (ftKeyIn ds p.1).bind fun k =>
    if said.contains (k, true) && !said.contains (k, false) then none else some (k, p.1.mids.length + 1))

@[csimp] theorem placesIn_eq_placesInFast : @placesIn = @placesInFast := by
  funext ds dk
  simp only [placesIn, placesInFast, derivedOnlyIn, eraseDupsH_eq, Std.HashSet.contains_ofList]
  rfl

/-- derivedOnly over the declared readings, the alternates and the declarations, each listed once. -/
def derivedOnlyD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (c : BReading) : Bool :=
  match resolveIn ds as c with
  | some (k, _) => derivedOnlyIn dk k
  | none => false

/-- derived over the declared readings, the alternates and the declarations, each listed once. -/
def derivedD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (c : BReading) : Bool :=
  match resolveIn ds as c with
  | some (k, _) => derivedIn dk k
  | none => false

/-- chainRule over the declared readings, the alternates and the declarations, each listed once. -/
def chainRuleIn (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (c p q : BReading) : List Join.JRule :=
  match resolveIn ds as c, resolveIn ds as p, resolveIn ds as q with
  | some (kc, pc), some (kp, pp), some (kq, pq) =>
    if derivedIn dk kc then
      if chain c p q then [chainA kp pp kq pq kc pc] else if chain c q p then [chainA kq pq kp pp kc pc] else []
    else []
  | _, _, _ => []

/-- druleOf over the declared readings, the alternates, the declarations and the subtype pairs sp, each listed once,
the value types vt, the patterns a noun's population is read from given by pr, its join compiled by jr. -/
def druleOfD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (vt : Words → Bool) (pr : Words → List Join.Leg)
    (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (i : Bool) (c : Verbalization.Atom)
    (ants : List (Bool × Verbalization.Atom)) : List Join.JRule :=
  match jr (.drule i c ants) with
  | some (_, r) =>
    if derivedD ds as dk c.r && roundJoin r && grounded r then
      bindPop (varNounIn sp (c :: ants.map (·.2))) pr (withGiven (valueVarIn sp vt (c :: ants.map (·.2))) r)
    else []
  | none => []

/-- ruleOf over the declared readings, the alternates, the declarations and the subtype pairs sp, each listed once, the
patterns a noun's population is read from given by pr, its bound rules compiled by jr. -/
def ruleOfD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (vt : Words → Bool) (pr : Words → List Join.Leg)
    (jr : Verbalization.Obj → Option (Bool × Join.JRule)) : Verbalization.Obj → List Join.JRule
  | .rule i c ants =>
    match ants with
    | [(false, p), (false, q)] =>
      let ch := chainRuleIn ds as dk c p q
      if ch.isEmpty then druleOfD ds as dk sp vt pr jr i (bareAtom c) [(false, bareAtom p), (false, bareAtom q)] else ch
    | _ => druleOfD ds as dk sp vt pr jr i (bareAtom c) (ants.map fun a => (a.1, bareAtom a.2))
  | .drule i c ants => druleOfD ds as dk sp vt pr jr i c ants
  | _ => []

/-- consKey over the declared readings and the alternates, each listed once. -/
def consKeyIn (ds : Named) (as : List (BReading × BReading)) : Verbalization.Obj → Option String
  | .rule _ c _ => (resolveIn ds as c).map (·.1)
  | .drule _ c _ => (resolveIn ds as c.r).map (·.1)
  | _ => none

/-- ruledKey over the declared readings and the alternates, each listed once. -/
def ruledKeyIn (ds : Named) (as : List (BReading × BReading)) : Verbalization.Obj → Option String
  | .agg _ c .. => (resolveIn ds as c.r).map (·.1)
  | o => consKeyIn ds as o

/-- failedOf over the declared readings, the alternates, the declarations and the subtype pairs sp, each listed once,
the patterns a noun's population is read from given by pr, its bound rules compiled by jr, the values its rules
calculate given by cr and the positions the mandatory constraints read by B. -/
def failedIn (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (sp : List (Words × Words)) (vt : Words → Bool) (pr : Words → List Join.Leg)
    (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (cr : Verbalization.Obj → Option Agg.ARule)
    (B : List (String × Nat)) (objs : List Verbalization.Obj) : List String :=
  objs.filterMap fun o =>
    if (ruleOfD ds as dk sp vt pr jr o).isEmpty && (aggCandsIn jr sp (derivedOnlyD ds as dk) cr B [o]).isEmpty then
      ruledKeyIn ds as o
    else none

/-- assertedOnly over the declared readings, the alternates and the declarations, each listed once. -/
def assertedOnlyD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (c : BReading) : Bool :=
  match resolveIn ds as c with
  | some (k, _) => assertedOnlyIn dk k
  | none => false

/-- testsOf over the declared readings, the alternates and the declarations, each listed once, its bound rules compiled
by jr. -/
def testsOfD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool))
    (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (o : Verbalization.Obj) : List Join.JRule :=
  match boundOf o with
  | o@(.drule i c _) =>
    match jr o with
    | some (_, r) =>
      if (assertedOnlyD ds as dk c.r || !grounded r) && factLegs r then
        (if testable r then [testOfJ r] else []) ++ (if i then converseTests r else [])
      else []
    | none => []
  | _ => []

/-- What the sentences say of calculated values: their value types, the fact types a function calculates and the
decimals their nouns are held to. -/
structure CalcSaid where
  vals : List Words
  fns : List FnType
  scales : List (Words × String)

/-- Each list read off the sentences once, over the declared readings and the uniqueness constraints ucs. A compile
makes it before it asks any sentence: made again for each of n sentences, it is n passes over the n of them. -/
def calcSaidD (ds : Named) (ucs : List (String × List Nat)) (objs : List Verbalization.Obj) : CalcSaid :=
  { vals := valueNouns objs, fns := fnTypesIn (ftKeyIn ds) (declared objs) ucs objs ++ namesFns (objectified objs), scales := scalesOf objs }

/-- calcOf over the declared readings, the alternates, the declarations, the subtype pairs sp and what the sentences say
of calculated values, each listed once, its bound rules compiled by jr. -/
def calcOfD (ds : Named) (as : List (BReading × BReading)) (dk : List (String × Bool)) (sp : List (Words × Words))
    (jr : Verbalization.Obj → Option (Bool × Join.JRule)) (cs : CalcSaid) : Verbalization.Obj → Option Agg.ARule :=
  calcOfIn jr sp (resolveIn ds as) cs.vals.contains cs.fns cs.scales (derivedOnlyD ds as dk)

/-- ringOf over the declared readings and the alternates, each listed once. -/
def ringOfD (ds : Named) (as : List (BReading × BReading)) : Verbalization.Obj → List Join.JRule
  | .ring rk r =>
    match r.mids, resolveIn ds as r with
    | [m], some (k, _) => if m.2.2 == r.head then ringTests k rk else []
    | _, _ => []
  | _ => []

theorem ringOfD_eq (objs : List Verbalization.Obj) :
    ringOfD (namedOf objs) (altsOf objs) = ringOf objs := by
  funext o
  cases o <;> (try simp only [ringOfD, ← resolve_eq]) <;> rfl

/-- The schema the objects parsed say and the fact types its rules derive short (shortHeads), with the declared readings
named, the alternates, the declarations, the role tables, the subtype pairs, the mandatory constraints and the rules
each computed once, and the bound rules compiled over them (Join.jruleOfIn). -/
def compileFast (objs : List Verbalization.Obj) : CSchema × List String :=
  let ds := namedOf objs
  let as := altsOf objs
  let dk := declsIn ds objs
  let rt := roleTable ds objs
  let ps := Join.subPairs objs
  let vt := (valueNouns objs).contains
  let jr := Join.jruleOfIn ps vt (resolveIn ds as)
  let pr := playedArIn (roleTableAr ps ds objs)
  let po := popIn ps (resolveIn ds as) vt pr
  let ms := objs.flatMap (mcOfD ds as (playedAllIn (roleTableAll ps ds objs)))
  let U := unfixedIn dk (objs.filterMap (ruledKeyIn ds as))
    (yieldedIn (fun r => (resolveIn ds as r).map (·.1)) (declared objs ++ as.map (·.2)) objs)
  let us := objs.flatMap (ucOfD ds as)
  let cs := calcSaidD ds us objs
  let cr := calcOfD ds as dk ps jr cs
  let B := mcPosOf ms
  let A := aggCandsIn jr ps (derivedOnlyD ds as dk) cr B objs
  let F := failedIn ds as dk ps vt po jr cr B objs
  let C := objs.flatMap (ruleOfD ds as dk ps vt po jr)
  let kept := keptOf B U F C A
  let sh := shortWith U F C A kept
  ({ ucs := us, mcs := ms, rules := kept.1,
     tests := objs.flatMap (testsOfD ds as dk jr) ++ valTestsOfV pr (valsOf objs) ++
       (objs.flatMap (ringOfD ds as)).eraseDups ++ objs.flatMap (choiceOfIn ps vt (resolveIn ds as) sh (playedIn rt)) ++
       objs.flatMap (conjTestsIn jr false) ++
       (objs.flatMap (comparisonsIn ps (resolveIn ds as) (valueNouns objs).contains [])).eraseDups,
     lits := litsOfV (valsOf objs), xucs := objs.flatMap (xucOfIn (resolveIn ds as)),
     subs := objs.flatMap (Join.jsubOfIn ps vt (resolveIn ds as)),
     aggs := kept.2 }, sh)

/-- The schema compileFast gives. -/
def schemaOfFast (objs : List Verbalization.Obj) : CSchema := (compileFast objs).1

theorem ucOfD_eq (objs : List Verbalization.Obj) : ucOfD (namedOf objs) (altsOf objs) = ucOf objs := by
  funext o
  cases o <;> simp only [ucOfD, ucOf, ← resolve_eq]

theorem playedIn_eq (objs : List Verbalization.Obj) :
    playedIn (roleTable (namedOf objs) objs) = played objs :=
  funext fun a => (played_eq objs a).symm

theorem playedAllIn_eq (objs : List Verbalization.Obj) :
    playedAllIn (roleTableAll (Join.subPairs objs) (namedOf objs) objs) = playedAll objs :=
  funext fun a => (playedAll_eq objs a).symm

theorem rolesArR_eq (objs : List Verbalization.Obj) (a : Words) (r : BReading) :
    rolesArR (Join.subPairs objs) objs a r = (roleRowsAr (Join.subPairs objs) (namedOf objs) r).filterMap
      fun t => if a ∈ t.1 then some t.2 else none := by
  rw [rolesArR, rolesAllR_eq, roleRowsAr, List.filterMap_map, List.map_filterMap]
  congr 1
  funext t
  by_cases h : a ∈ t.1 <;> simp [h]

theorem playedArIn_eq (objs : List Verbalization.Obj) :
    playedArIn (roleTableAr (Join.subPairs objs) (namedOf objs) objs) = playedAr objs := by
  funext a
  simp only [playedAr, playedArIn, roleTableAr, List.filterMap_flatMap]
  congr 1
  funext o
  cases o with
  | factType r d =>
    cases d with
    | true => rfl
    | false => exact (rolesArR_eq objs a r).symm
  | readings r as d =>
    cases d with
    | true => rfl
    | false => exact (rolesArR_eq objs a r).symm
  | _ => rfl

theorem mcOfD_eq (objs : List Verbalization.Obj) :
    mcOfD (namedOf objs) (altsOf objs) (playedAll objs) = mcOf objs := by
  unfold mcOfD mcOf
  congr 1
  funext r
  exact (resolve_eq objs r).symm

theorem declsIn_eq (objs : List Verbalization.Obj) : declsIn (namedOf objs) objs = declsOf objs := by
  unfold declsIn declsOf
  simp only [ftKey_eq]

theorem jruleOfIn_eq (objs : List Verbalization.Obj) :
    Join.jruleOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn (namedOf objs) (altsOf objs)) = Join.jruleOf objs := by
  have hres : resolveIn (namedOf objs) (altsOf objs) = Join.resolve objs :=
    funext fun r => (resolve_eq objs r).symm
  rw [hres]
  rfl

theorem jsubOfIn_eq (objs : List Verbalization.Obj) :
    Join.jsubOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn (namedOf objs) (altsOf objs)) = subOf objs := by
  have hres : resolveIn (namedOf objs) (altsOf objs) = Join.resolve objs :=
    funext fun r => (resolve_eq objs r).symm
  rw [hres]
  rfl

theorem comparisonsIn_eq (objs : List Verbalization.Obj) (modal : List Verbalization.Tok) :
    comparisonsIn (Join.subPairs objs) (resolveIn (namedOf objs) (altsOf objs)) (valueNouns objs).contains modal =
      comparisonsOf objs modal := by
  have hres : resolveIn (namedOf objs) (altsOf objs) = Join.resolve objs :=
    funext fun r => (resolve_eq objs r).symm
  rw [hres]
  rfl

theorem ruleOfD_eq (objs : List Verbalization.Obj) :
    ruleOfD (namedOf objs) (altsOf objs) (declsOf objs) (Join.subPairs objs)
      (valueNouns objs).contains (popOf objs)
      (Join.jruleOf objs) = ruleOf objs := by
  have hd : ∀ i c ants, druleOfD (namedOf objs) (altsOf objs) (declsOf objs) (Join.subPairs objs)
      (valueNouns objs).contains (popOf objs)
      (Join.jruleOf objs) i c ants = druleOf objs i c ants := by
    intro i c ants
    simp only [druleOfD, druleOf, derivedD, ← resolve_eq]
    rfl
  funext o
  cases o
  case rule i c ants =>
    by_cases hch : ∃ p q, ants = [(false, p), (false, q)]
    · obtain ⟨p, q, rfl⟩ := hch
      simp only [ruleOfD, ruleOf, hd]
      simp only [chainRuleIn, ← resolve_eq]
      rfl
    · have hne : ∀ p q, ants ≠ [(false, p), (false, q)] := fun p q h => hch ⟨p, q, h⟩
      rw [ruleOf_plain hne, ← hd]
      simp only [ruleOfD]
  case drule i c ants => exact hd i c ants
  all_goals rfl

theorem popIn_eq (objs : List Verbalization.Obj) :
    popIn (Join.subPairs objs) (resolveIn (namedOf objs) (altsOf objs)) (valueNouns objs).contains (playedAr objs) =
      popOf objs := by
  rw [show resolveIn (namedOf objs) (altsOf objs) = Join.resolve objs from
    funext fun r => (resolve_eq objs r).symm]
  rfl

theorem derivedOnlyD_eq (objs : List Verbalization.Obj) :
    derivedOnlyD (namedOf objs) (altsOf objs) (declsOf objs) = derivedOnly objs := by
  funext c
  simp only [derivedOnlyD, derivedOnly, ← resolve_eq]

theorem calcOfD_eq (objs : List Verbalization.Obj) :
    calcOfD (namedOf objs) (altsOf objs) (declsOf objs) (Join.subPairs objs) (Join.jruleOf objs)
      (calcSaidD (namedOf objs) (objs.flatMap (ucOf objs)) objs) = calcOf objs := by
  have hres : resolveIn (namedOf objs) (altsOf objs) = Join.resolve objs :=
    funext fun r => (resolve_eq objs r).symm
  have hkey : ftKeyIn (namedOf objs) = ftKey objs := funext fun r => (ftKey_eq objs r).symm
  rw [calcOfD, calcSaidD, hres, hkey, derivedOnlyD_eq]
  rfl

theorem ruledKeyIn_eq (objs : List Verbalization.Obj) :
    ruledKeyIn (namedOf objs) (altsOf objs) = ruledKey objs := by
  funext o
  cases o <;> (try simp only [ruledKeyIn, ruledKey, consKeyIn, consKey, ← resolve_eq])

theorem failedIn_eq (objs : List Verbalization.Obj) :
    failedIn (namedOf objs) (altsOf objs) (declsOf objs) (Join.subPairs objs)
      (valueNouns objs).contains (popOf objs)
      (Join.jruleOf objs) (calcOf objs) (mcPosOf (objs.flatMap (mcOf objs))) objs = failedOf objs := by
  simp only [failedIn, failedOf, ruleOfD_eq, derivedOnlyD_eq, ruledKeyIn_eq]

theorem ruledIn_eq (objs : List Verbalization.Obj) :
    objs.filterMap (ruledKeyIn (namedOf objs) (altsOf objs)) = ruledOf objs := by
  rw [ruledKeyIn_eq, ruledOf]

theorem yieldedIn_eq (objs : List Verbalization.Obj) :
    yieldedIn (fun r => (resolveIn (namedOf objs) (altsOf objs) r).map (·.1))
      (declared objs ++ (altsOf objs).map (·.2)) objs = yieldedOf objs := by
  simp only [yieldedOf, ← resolve_eq]

theorem testsOfD_eq (objs : List Verbalization.Obj) :
    testsOfD (namedOf objs) (altsOf objs) (declsOf objs) (Join.jruleOf objs) = testsOf objs := by
  funext o
  cases o <;> (try simp only [testsOfD, assertedOnlyD, ← resolve_eq]) <;> rfl

theorem xucOfIn_eq (objs : List Verbalization.Obj) :
    xucOfIn (resolveIn (namedOf objs) (altsOf objs)) = xucOf objs := by
  unfold xucOf
  congr 1
  funext r
  exact (resolve_eq objs r).symm

theorem choiceOfIn_eq (objs : List Verbalization.Obj) :
    choiceOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn (namedOf objs) (altsOf objs))
      (shortHeads objs) (played objs) = choiceOf objs := by
  unfold choiceOf
  congr 1
  funext r
  exact (resolve_eq objs r).symm

theorem compileFast_eq (objs : List Verbalization.Obj) : compileFast objs = (schemaOf objs, shortHeads objs) := by
  have hc := choiceOfIn_eq objs
  rw [shortHeads, keptBy, aggsSaid] at hc
  simp only [compileFast, schemaOf, shortHeads, keptBy, aggsSaid, declsIn_eq, jruleOfIn_eq, jsubOfIn_eq, playedIn_eq, playedAllIn_eq,
    playedArIn_eq, popIn_eq, ucOfD_eq, mcOfD_eq, ruleOfD_eq, calcOfD_eq, failedIn_eq, ruledIn_eq, yieldedIn_eq, testsOfD_eq,
    xucOfIn_eq, hc, ringOfD_eq, derivedOnlyD_eq, conjTestsOf, comparisonsIn_eq]

theorem schemaOfFast_eq (objs : List Verbalization.Obj) : schemaOfFast objs = schemaOf objs := by
  rw [schemaOfFast, compileFast_eq]

section

-- The middle role of a ternary grant and a unary role of a subtype
-- both range over the Permission values. Other roles remain unrestricted.
private def permissionExample : List Verbalization.Obj :=
  [.values ["Permission"] ["read", "create"],
   .factType ⟨["User"], [(["is", "authorized", "for"], [], ["Permission"]),
     (["on"], [], ["Function"])], []⟩ false,
   .subtype ["Privilege"] ["Permission"],
   .factType ⟨["Privilege"], [], ["is", "active"]⟩ false]

#guard enumerationsOK (permissionExample ++ [.values ["Permission"] ["create", "read", "read"]])
#guard !enumerationsOK (permissionExample ++ [.values ["Permission"] ["create"]])
#guard !enumerationsOK [.values ["Permission"] []]
#guard !enumerationsOK [.values [] ["read"]]
#guard validSpec (schemaOfFast permissionExample)
  [("UserIsAuthorizedForPermissionOnFunction", ["Ada", "read", "Box"]), ("PrivilegeIsActive", ["create"])]
#guard !validSpec (schemaOfFast permissionExample)
  [("UserIsAuthorizedForPermissionOnFunction", ["read", "other", "create"]), ("VC Permission", ["other"])]
#guard !validSpec (schemaOfFast permissionExample) [("PrivilegeIsActive", ["other"])]

end

/-- The deontic schema over the declared readings, alternates, fact types derived short, roles played and rule compiler
computed once: the census computes them for the schema, and reads the deontic schema off the same. -/
def deonticOfIn (ds : Named) (as : List (BReading × BReading)) (sh : List String)
    (pl pa : Words → List (String × Nat)) (jr : Verbalization.Obj → Option (Bool × Join.JRule))
    (objs : List Verbalization.Obj) : CSchema :=
  let os := objs.flatMap obliged
  { ucs := os.flatMap (ucOfD ds as), mcs := os.flatMap (mcOfD ds as pa), rules := [],
    tests := os.flatMap (obligedTestsIn jr) ++ (os.flatMap (ringOfD ds as)).eraseDups ++
      os.flatMap (choiceOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn ds as) sh pl) ++
      objs.flatMap (conjTestsIn jr true) ++
      (os.flatMap (comparisonsIn (Join.subPairs objs) (resolveIn ds as) (valueNouns objs).contains
        obligatory)).eraseDups,
    xucs := os.flatMap (xucOfIn (resolveIn ds as)),
    subs := os.flatMap (Join.jsubOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn ds as)) }

/-- The deontic schema computed once over the corpus. -/
def deonticOfFast (objs : List Verbalization.Obj) : CSchema :=
  let ds := namedOf objs
  deonticOfIn ds (altsOf objs) (compileFast objs).2 (playedIn (roleTable ds objs))
    (playedAllIn (roleTableAll (Join.subPairs objs) ds objs))
    (Join.jruleOfIn (Join.subPairs objs) (valueNouns objs).contains (resolveIn ds (altsOf objs))) objs

/-! ### A comparison nothing says

A comparison is said in a constraint's consequent, or in a clause of a rule, of an aggregate or of facts said together.
Where the sentence it is in gives none of these, the comparison would be read and never asked, so the reader refuses the
sentence and says why (comparisonFaultIn). -/

/-- The atoms of a sentence, under any modality. -/
def sentenceAtoms : Verbalization.Obj → List Verbalization.Atom
  | .deontic _ o => sentenceAtoms o
  | .impossible _ as | .choiceOf _ _ _ as | .disj _ _ as => as
  | .forEach _ _ a => [a]
  | .agg _ c _ _ _ as => c :: as.map (·.2)
  | .possible cs => cs.map (·.2)
  | .quantified _ a p adj b t => [bareAtom (qReading a p adj b t)]
  | o => atomsOf (boundOf o)

/-- The consequent's atoms of a sentence that says "if" or "if and only if". -/
def concluded : Verbalization.Obj → List Verbalization.Atom
  | .drule _ c _ => [c]
  | .jrule _ cs _ => cs
  | _ => []

/-- The comparisons a constraint's sentence concludes. -/
def concludedComparisons (sp : List (Words × Words))
    (res : BReading → Option (String × Option (List Nat × List Nat))) (o : Verbalization.Obj) :
    List Verbalization.Atom :=
  (concluded (boundOf o)).filter fun a => (Join.cmpAtomIn sp res a).isSome

/-- A sentence under its modality, where it has one, and the constraint it says of it. -/
def underModal : Verbalization.Obj → Option Verbalization.Deon × Verbalization.Obj
  | .deontic d c => (some d, c)
  | c => (none, c)

/-- The atoms of a sentence that compare two values, each with its operator. -/
def saidComparisons (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (o : Verbalization.Obj) : List (Verbalization.Atom × Join.Op) :=
  (sentenceAtoms o).filterMap fun a => (Join.cmpAtomIn sp res a).map (a, ·)

/-- A noun a sentence may not compare, where it does: an entity type in a comparison by size that its constraint
concludes, or one whose equality with a value is asked. Two entities are compared by which they are. -/
def entityCompared (sp : List (Words × Words)) (vt : Words → Bool) (heads : List Verbalization.Atom)
    (said : List (Verbalization.Atom × Join.Op)) : Option Words :=
  said.findSome? fun (a, op) =>
    if op.not == .ne || op.not == .eq || op.not == .other || op.not == .same then
      if (Join.nounsOf a.r).any (Join.valueIn sp vt) then (Join.nounsOf a.r).find? (!Join.valueIn sp vt ·) else none
    else if heads.contains a then (Join.nounsOf a.r).find? (!Join.valueIn sp vt ·) else none

/-- Why the comparisons of a sentence are asked of nothing, where they are: none of a constraint with a check for each
of the comparisons it concludes, and none of any other sentence that gives a rule or a check. -/
def uncheckedWhy (d : Option Verbalization.Deon) (concludes checks : Nat) (gives : Bool) : Option String :=
  if concludes = 0 then if gives then none else
    some ("it compares values but derives and checks nothing: each of its other clauses says a declared fact type, " ++
      "and they bind the values it compares")
  else if d = some .forbidden then
    some ("it forbids a comparison said with \"if\": say what is obligatory, or the facts and the comparison " ++
      "with \"and\"")
  else if checks = concludes then none
  else some ("its comparison is not checked: it is said with \"if\" over facts of declared fact types that bind " ++
    "both of the values it compares")

theorem uncheckedWhy_none {d : Option Verbalization.Deon} {concludes checks : Nat} {gives : Bool}
    (h : uncheckedWhy d concludes checks gives = none) (hc : concludes ≠ 0) : checks = concludes := by
  unfold uncheckedWhy at h
  rw [ite_eq_right hc] at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- Why a sentence that compares is refused, where it is: none for a sentence that compares nothing, for a constraint
each of whose comparisons is checked (comparisonsIn), and for any other sentence that gives a rule or a check (gives).
Values are compared, so a constraint compares no entities, and neither does any sentence that asks whether two things
are equal: numerals are equal by what they count, and two entities are one only by their identity. -/
def comparisonFaultIn (sp : List (Words × Words)) (res : BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Words → Bool) (gives : Verbalization.Obj → Bool) (o : Verbalization.Obj) : Option String :=
  if saidComparisons sp res o = [] then none else
  match entityCompared sp vt (concludedComparisons sp res (underModal o).2) (saidComparisons sp res o) with
  | some n => some (s!"it compares {" ".intercalate n}, which is no value type: a comparison is of two values, " ++
      "and how many there are of an entity is said with a count or a uniqueness")
  | none => uncheckedWhy (underModal o).1 (concludedComparisons sp res (underModal o).2).length
      (comparisonsIn sp res vt [] (underModal o).2).length (gives o)

/-- A constraint's sentence that is not refused has a check for each comparison it concludes. -/
theorem comparison_checked {sp : List (Words × Words)}
    {res : BReading → Option (String × Option (List Nat × List Nat))} {vt : Words → Bool}
    {gives : Verbalization.Obj → Bool} {o c : Verbalization.Obj} (ho : o = c ∨ o = .deontic .obligatory c)
    (hc : ∀ d c', c ≠ .deontic d c') (h : comparisonFaultIn sp res vt gives o = none)
    (hh : concludedComparisons sp res c ≠ []) :
    (comparisonsIn sp res vt [] c).length = (concludedComparisons sp res c).length := by
  have hu : (underModal o).2 = c := by
    rcases ho with rfl | rfl
    · cases o <;> first | rfl | exact absurd rfl (hc _ _)
    · rfl
  have hs : saidComparisons sp res o ≠ [] := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hh
    obtain ⟨ha, hv⟩ := List.mem_filter.mp ha
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp hv
    refine List.ne_nil_of_mem (a := (a, op)) (List.mem_filterMap.mpr ⟨a, ?_, by simp [hop]⟩)
    have hm : a ∈ sentenceAtoms c := by
      cases c <;> simp only [boundOf, concluded, List.mem_singleton, List.not_mem_nil] at ha <;>
        simp [sentenceAtoms, atomsOf, boundOf, ha]
    rcases ho with rfl | rfl
    · exact hm
    · simpa [sentenceAtoms] using hm
  unfold comparisonFaultIn at h
  rw [ite_eq_right hs, hu] at h
  split at h
  · cases h
  · exact uncheckedWhy_none h fun e => hh (List.length_eq_zero_iff.mp e)

/-- The sentences refused for a comparison, each with why, over the readings, the declarations and the rule compiler
computed once. -/
def comparisonFaults (objs : List Verbalization.Obj) : List (Verbalization.Obj × String) :=
  let ds := namedOf objs
  let as := altsOf objs
  let dk := declsIn ds objs
  let sp := Join.subPairs objs
  let res := resolveIn ds as
  let vt := (valueNouns objs).contains
  let jr := Join.jruleOfIn sp vt res
  let cs := calcSaidD ds (objs.flatMap (ucOfD ds as)) objs
  let cr := calcOfD ds as dk sp jr cs
  let po := popIn sp res vt (playedArIn (roleTableAr sp ds objs))
  let gives : Verbalization.Obj → Bool := fun o => match o with
    | .deontic .obligatory o => !(obligedTestsIn jr o).isEmpty || !(Join.jsubOfIn sp vt res o).isEmpty
    | .deontic .forbidden _ => false
    | .impossible d _ => !(conjTestsIn jr d o).isEmpty
    | o => !(ruleOfD ds as dk sp vt po jr o).isEmpty || !(testsOfD ds as dk jr o).isEmpty ||
        !(Join.jsubOfIn sp vt res o).isEmpty || !(aggCandsIn jr sp (derivedOnlyD ds as dk) cr [] [o]).isEmpty
  objs.filterMap fun o => (comparisonFaultIn sp res vt gives o).map (o, ·)

/-- The value comparisons whose two value types have data types of two groups, each with the data types: a number and a
date, say. A data type is the noun's own or its nearest supertype's, and its group is the one the facts put it in, itself
where they say none. -/
def mixedComparisons (objs : List Verbalization.Obj) : List (Verbalization.Obj × String) :=
  let sp := Join.subPairs objs
  let res := resolveIn (namedOf objs) (altsOf objs)
  let types : List (Words × String) := objs.filterMap fun o => match o with
    | .dataType n t => some (n, t)
    | _ => none
  let groups : List (String × String) := objs.filterMap fun o => match o with
    | .fact ⟨["Conceptual", "Data", "Type"], [(["is", "in"], [], ["Data", "Type", "Group"])], []⟩ [t, g] => some (t, g)
    | _ => none
  let typeOf := fun (n : Words) => (n :: Join.ancestorsIn sp sp.length [n]).findSome? fun m => types.lookup m
  let groupOf := fun (t : String) => (groups.lookup t).getD t
  objs.flatMap fun o =>
    (concludedComparisons sp res (underModal o).2).filterMap fun a =>
      match (Join.nounsOf a.r).filterMap fun n => (typeOf n).map (n, ·) with
      | [(m, s), (n, t)] =>
        if groupOf s == groupOf t then none
        else some (o, s!"{" ".intercalate m} is {s} and {" ".intercalate n} is {t}")
      | _ => none

theorem deonticOfFast_eq (objs : List Verbalization.Obj) : deonticOfFast objs = deonticOf objs := by
  simp only [deonticOfFast, deonticOfIn, deonticOf, compileFast_eq, jruleOfIn_eq, jsubOfIn_eq, playedIn_eq,
    playedAllIn_eq,
    ucOfD_eq, mcOfD_eq, obligedTestsOf, xucOfIn_eq, choiceOfIn_eq, ringOfD_eq, conjTestsOf, comparisonsIn_eq]

/-- The schema is well formed: each rule and each aggregate derives a value at each position a mandatory constraint
reads of the fact type it derives, as keptOf and aggKeep keep them. -/
theorem schemaOf_WF (objs : List Verbalization.Obj) : WF (schemaOf objs) := by
  refine ⟨fun _ hr => (mem_keptOf_rules hr).2, fun a ha => ?_⟩
  obtain ⟨hw, _, hk, _⟩ := aggs_shape ha
  refine ⟨hw, fun p hb => ?_⟩
  simp only [aggKeep, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hk
  rcases hk.2 _ hb with h | h
  · exact absurd rfl h
  · exact h

/-- The schema's rules and tests list their said legs first, and each test's said legs bind what it reads: a chained
rule's legs are said, a bound rule's joins list theirs said first (bindPop_saidFirst), and each test is said first with
its said and its denied legs (testOfJ_saidFirst, converse_saidFirst, valTest_saidFirst, roleChoiceTests_testWF,
conjTest_saidFirst, comparisonsOf_testWF). -/
theorem schemaOf_joins (objs : List Verbalization.Obj) : JoinsWF (schemaOf objs) := by
  refine ⟨fun r hr => ?_, fun q hq => ?_, fun x hx => Join.saidFirst_said (xucs_shape hx).1,
    fun s hs => ⟨(subs_shape hs).2.2.2.2.1, (subs_shape hs).2.2.2.2.2⟩, fun a ha => ?_⟩
  · rcases mem_ruleOf.mp (mem_keptOf_rules hr).1 with ⟨_, _, _, _, _, hc⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hb⟩
    · exact Join.saidFirst_said (chainRule_said hc)
    · exact bindPop_saidFirst hb
  · rcases mem_tests.mp hq with ⟨_, _, _, _, r, _, hj, _, _, ⟨ht, rfl⟩ | ⟨_, hm⟩⟩ | ⟨_, _, k, j, ar, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hm⟩ | ⟨_, _, _, _, _, _, hm⟩ | ⟨_, _, _, _, _, _, hm⟩ |
      ⟨_, _, _, _, _, hd, hm⟩ | ⟨_, _, _, _, _, _, hj', _, hs, rfl⟩ | ⟨_, _, hm⟩
    · exact saidFirst_testWF (testOfJ_saidFirst (jruleOf_saidFirst hj) ht)
    · obtain ⟨_, _, h⟩ := converse_saidFirst hm
      exact saidFirst_testWF h
    · exact saidFirst_testWF (valTest_saidFirst _ k j ar)
    · exact ringTests_testWF hm
    · exact choiceTests_testWF hm
    · exact disjTests_testWF hm
    · exact roleChoiceTests_testWF (disjRoles_lt hd) hm
    · exact saidFirst_testWF (conjTest_saidFirst (conjRule_said hj') hs)
    · exact comparisonsOf_testWF hm
  · obtain ⟨_, hh, _, _, _, _, _, r, hr, hl⟩ := aggs_shape ha
    rw [hl]
    exact ⟨jruleOf_saidFirst hr, hh⟩

/-- The deontic schema is well formed: it holds no rule and no aggregate. -/
theorem deonticOf_WF (objs : List Verbalization.Obj) : WF (deonticOf objs) :=
  ⟨fun r hr => by simp [deonticOf] at hr, fun a ha => by simp [deonticOf] at ha⟩

/-- The deontic schema's tests and external uniqueness constraints read as the alethic sentences' do: said legs first,
and each test's said legs binding what it reads. -/
theorem deonticOf_joins (objs : List Verbalization.Obj) : JoinsWF (deonticOf objs) := by
  refine ⟨fun r hr => by simp [deonticOf] at hr, fun q hq => ?_, fun x hx => ?_, fun s hs => ?_,
    fun a ha => by simp [deonticOf] at ha⟩
  · simp only [deonticOf, List.mem_append, List.mem_eraseDups] at hq
    rcases hq with (((hq | hq) | hq) | hq) | hq
    · rcases mem_obligedTestsOf.mp hq with ⟨_, _, _, _, r, _, hj, _, ⟨ht, rfl⟩ | ⟨_, hm⟩⟩
      · exact saidFirst_testWF (testOfJ_saidFirst (jruleOf_saidFirst hj) ht)
      · obtain ⟨_, _, h⟩ := converse_saidFirst hm
        exact saidFirst_testWF h
    · obtain ⟨_, _, _, _, _, _, _, _, _, hm⟩ := mem_ringOf.mp hq
      exact ringTests_testWF hm
    · exact choiceOf_testWF hq
    · exact conjTests_testWF hq
    · obtain ⟨_, -, hq⟩ := List.mem_flatMap.mp hq
      exact comparisonsOf_testWF hq
  · obtain ⟨o, -, hx⟩ := mem_deonticXucs.mp hx
    exact Join.saidFirst_said (xucOfIn_shape hx).1
  · obtain ⟨o, -, hs⟩ := mem_deonticSubs.mp hs
    have h := Join.jsubOfIn_shape (show s ∈ Join.jsubOfIn (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) o from hs)
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The objects' schema population is accepted, and read back as their schema. -/
theorem readC?_schemaOf (objs : List Verbalization.Obj) :
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) :=
  readC?_describeC _ (schemaOf_WF objs) (schemaOf_joins objs) (schemaOf_lv_strat objs)

/-- Each parsed object is what its primary reading parses to (Proposition 1's round trip). -/
theorem parse_primary (S : Segmenter) {t : List Verbalization.Tok} {o : Verbalization.Obj}
    (h : Verbalization.parse S t = some o) : Verbalization.parse S (Verbalization.verbalize o) = some o := by
  have := Verbalization.roundTrip S t o h
  simpa using this

/-- Sentences, parsed one by one, and their primary readings parse to the same objects. -/
theorem mapM_primary (S : Segmenter) :
    ∀ (ts : List (List Verbalization.Tok)) (objs : List Verbalization.Obj),
      ts.mapM (Verbalization.parse S) = some objs →
      (objs.map Verbalization.verbalize).mapM (Verbalization.parse S) = some objs
  | [], objs, h => by simp at h; subst h; rfl
  | t :: ts, objs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o, ho, os, hos, rfl⟩ := h
    simp only [List.map_cons, List.mapM_cons, parse_primary S ho, mapM_primary S ts os hos,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Core
