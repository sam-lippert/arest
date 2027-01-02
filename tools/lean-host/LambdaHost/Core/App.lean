import LambdaHost.Core.Readings
import LambdaHost.Core.InFull
import LambdaHost.Core.Cycles
import LambdaHost.Core.Named
import LambdaHost.Core.Denied
import LambdaHost.Core.Wording
import LambdaHost.Core.Bounds
import LambdaHost.Core.Bootstrap
import LambdaHost.Core.Represent
import LambdaHost.Core.Controls
import LambdaHost.Core.Tenant
import LambdaHost.Core.AST
import LambdaHost.Core.Hypotheses
import LambdaHost.Core.StratQuery
import LambdaHost.Core.Hierarchy
import LambdaHost.Core.Rmap
import LambdaHost.VerbalizationIndependence
import LambdaHost.Core.Participation
import LambdaHost.Core.Csdp
import LambdaHost.Core.LiteralComparison
import LambdaHost.Core.Families
import LambdaHost.Core.Contribution
import LambdaHost.Core.Local
import LambdaHost.Core.Judge
import LambdaHost.Core.Check
import LambdaHost.Core.World
import LambdaHost.Core.Query
import LambdaHost.Core.Storage
import LambdaHost.Core.Ground
import LambdaHost.Steps
import LambdaHost.Locality
import LambdaHost.Core.MuCost
import LambdaHost.Core.PrimCost
import LambdaHost.Core.BuildCost
import LambdaHost.Core.KeyedCost
import LambdaHost.Core.Answering
import LambdaHost.Core.WriteBounds
import LambdaHost.Core.Filing
import LambdaHost.Core.Retry
import LambdaHost.Core.SubjectReads
import LambdaHost.Core.ComparisonCost
import LambdaHost.Core.NavMap
import LambdaHost.Core.NavGrant
import LambdaHost.Core.Presentation
import LambdaHost.Core.TheoremReadings
import LambdaHost.Core.KernelReadings
import LambdaHost.Core.DomainMeaning
import LambdaHost.Core.Microkernel
import LambdaHost.AlgebraLambda
import LambdaHost.Core.DefaultExact
import LambdaHost.Core.Entering
import LambdaHost.Core.Apart
import LambdaHost.Core.Assumption
import LambdaHost.Core.Audit
import LambdaHost.Core.Install
import LambdaHost.Core.Served
import LambdaHost.Rules
import LambdaHost.Core.Sql
import LambdaHost.Core.TableView
import LambdaHost.Boundary
import LambdaHost.Deployed
import LambdaHost.Core.Residual
import LambdaHost.Instances
/-
AN APPLICATION IS GENERATED FROM FACTS. The central theorem, app_from_facts, and the statements of the paper's results
it gathers.

The application is the paper's AREST system (Definition 1): Backus's applicative state transition system, AST, whose
FILE cell holds a population of a schema and whose definition cells, DEFS, hold the FFP objects compiled from the
schema's readings together with those the runtime registers. A schema is facts: a population of the metaschema's fact
types is accepted as a schema where readC? reads one off it, which it does only where the population holds facts of
those fact types alone, each holding what that schema's description (describeC) holds, the schema is well formed, and
its rules are stratified, none denying a fact type it depends on (Core.Strata). The implementation's FFP language is
lambda: its meaning function is the mu (LambdaHost.Mu), its named definitions are DEFs, and lambda/base holds the
definitions every app shares. The app is what an accepted schema compiles to: forms of the core (Core.Form) as lambda
objects (Form.toV), run by the mu over lambda/base's definitions (Algebra.Den over Core.dedupTable). Core.Emit writes
each form as lambda text, the census (Census.lean, run over a corpus of readings) writes the app's create as the DEF
app:create, and the engine is the DEFs a host serves a store by (store:closed_from, store:step_put and main:owned_write
among them). Nothing of the app is given but facts, short of the mu, lambda/base's definitions, the engine and the
functions a host registers: its schema is read off facts, and its command is compiled from what was read.

The words for what the app does. Create is Definition 5's command, short of the representation the paper's create also
returns: it closes a population and an input by the rules and commits the closed population where it validates. A write
is the engine's step on a store: store:closed_from closes the store and the input and moves the statuses the input's
events move, and main:ec_answer validates what the moves leave; it is stated as a create and, beside what create
commits, the moves of its events, so the model validates before the moves, where the engine validates after them
(Core.Controls). A move is one entity's status moved by one event (Core.moveSpec). A label names an operation a caller
may ask of an entity (Definition 8): a state transition, which the engine and the core name by its event
(Core.Controls), or a relational peer, child or collection operation. A transition control is a label, and a relational
control names its fact type, the role the entity plays and its kind (Admissibility.Nav). Theorem 2's transition controls
are stated against the paper's command semantics, which LambdaHost.Admissibility models with commands of its own, each a
label entered for an entity by a caller, and a create of its own, which is not the app's (Core.Controls): a command
entered for an entity, in this file, is Admissibility's.

The central theorem is stated in four parts, each a proposition of its own, with Table 1 beside them, after what the
paper builds the app from: two procedures of the ORM book it cites, the conceptual schema design procedure (CSDP), which
the paper does not name, and the relational mapping procedure (RMAP), which it names once (Section 3); AST; and its own
theorem on generated controls (HATEOAS):
  CSDP (DesignedByCSDP): the app is designed as readings, and its design is facts. The procedure writes an app as
    readings, each an elementary fact, and the metamodel runs it as the machine CSDP (metamodel/csdp.md), which is not
    stated here; the checks closing its steps are decided over the readings and the facts they say (CSDPChecks,
    Core.Csdp). The examples it starts from are read as facts typed on the readings' fact types, or listed unread; the
    arity check decides Halpin's n-1 rule, a fact type it fails splitting over every population the schema admits, so it
    is not elementary; the app booted from the readings answers the population check, the examples consistent with the
    readings, as its first step's output; the examples of a derived fact type follow from the others exactly where the
    app keeps them; and of AREST's additions to the procedure, an objectification without a spanning uniqueness is not
    atomic; a state machine, as its facts define it, is decided not to loop, and its forecast holds of any estimate on
    its transitions (ProcessForecast); and "follows from" and "is consistent with" are Explain's relations over the
    rules read as ground clauses, so its abduction and induction are of the app (Explanation). The parser parses the
    readings into sentences, each read back from its primary reading as itself, and the schema the sentences give
    (schemaOf), written as the metaschema's facts, is accepted as itself: each alethic sentence of the families
    Core.Readings compiles gives it the constraint, rule or test it says on the roles its nouns name, or of a frequency
    the uniqueness or mandatory Core.Readings says it implies, and of a value constraint the literal relation it states
    of its noun, short of the cases ReadingsCanonical names, and the schema holds only what the sentences give it
    (Proposition 1, ReadingsCanonical). A schema is facts, and every well-formed one whose joins are as a reader reads
    them (JoinsWF) and whose rules are stratified is accepted as itself (SchemaIsFacts). Definition 2's two families, a
    count against declared bounds and a membership test, polarity the only parameter between a subset and an exclusion,
    are stated with Definition 6's violations of each, and the schema's uniqueness and mandatory constraints are counts,
    each offended at exactly the keys of the violations the app's check of it answers, and the app's validation is that
    no count is offended and no membership test's join answers a binding over the population beside the schema's literal
    relations (ConstraintFamilies). Of Lemma 1's hypotheses of the rules, stratification is decided as the paper's
    reachability query decides it, and the others hold by construction (Corollary 1, HypothesesQueried). And a change,
    the procedure run again over a running app, is an extension, which admission checks and, admitted, is an accepted
    schema again (Corollary 6, ExtensionClosed): the metamodel's CSDP is how a schema changes as well as how it comes to
    be (metamodel/csdp.md), so the corollary is stated here.
  RMAP (MappedByRMAP): each entity its own cell, the row of facts depending on its key, and the app's functional fact
    types, the map's foreign keys, rank its entity types. Halpin's procedure, which the metamodel runs as the machine
    Rmap (metamodel/csdp.md), absorbs each subtype identified through its supertype into its top supertype, maps each
    fact type whose uniqueness constraints are compound to a separate table, and groups the fact types with functional
    roles attached to one object type into its table, keyed on its identifier. Of any grouping that keeps those rules,
    Halpin's default among them, each fact of a population that is of a declared fact type and has as many values as its
    reading has nouns is in exactly one cell of the store the map makes of the population, a sequence of distinct cells
    holding the population's facts alone; over every population the app commits, a cell holds at most one fact of each
    fact type, a row; a subtype with a reference scheme of its own has its own table, and an absorbed subtype whose
    chain ends is in its supertype's; and the column a binary fact type gives a table holds the other role's player, the
    view hierarchy's child relation (RmapCells). Each uniqueness the schema holds is a key of the table its fact type
    maps to, so every dependency the schema declares has a key on its left, and under the arity check a separate table
    has one column outside its key at most (RmapKeys). Each fact type the readings make functional maps an entity to at
    most one value over every population the app commits, and the references the map's columns make rank the entity
    types the readings declare (Corollary 3, ViewHierarchy). The paper derives the corollary from Theorem 2, and the
    views generated from the ranking are HATEOAS's, but what is stated of it is the map's structure, so it is stated
    here. A schema change is installed in storage by creating the tables the old map lacks and adding the columns its
    tables lack, which leaves each table of the new map holding its columns and those it held and every other table as
    it was, so an extension whose map keeps the old map's tables is installed exactly; what a table asks depends only on
    the old map's entry of it, and the change costs a host its cost for each table created and each column added
    (RmapExtension). An independent object type can have instances playing none of its fact roles. Where it needs
    a separate reference table, the type's identifier alone supplies each row (RmapIndependence).
  AST (RunByAST): the app runs as an applicative state transition system, each create one application of the mu to the
    population and the input. Create closes their entered facts, those of a fact type no rule or aggregate derives and
    those a machine's step writes (stepHeads), stratum by stratum, each stratum adding its aggregates' facts by Backus's
    insert over folds the mu's primitives answer and then its rules' in finitely many rounds, and commits the closed
    population where it validates (Lemma 1, DerivationFinite; Theorem 1, StateTransfer). An entity's status is a fact,
    the one the population stores or the status the machine starts at; create keeps every status the population stores,
    and a move takes an entity to the
    status Admissibility's command for its event gives it, wherever that command commits (Proposition 2,
    SingleTransition). Every component of the representation, a rate limit, a transformation and a subscription are
    applications of the app's forms, and Corollary 4's authorization and who may read are stated of their specifications
    (Proposition 3, RepresentationDerived; Corollary 4, PolicyRepresentable; Corollary 5, SubscriptionRepresented). The
    state is a store of cells, a cell may hold a whole store, and the app's step at a tenant, a cell holding a whole
    store, writes the tenant's FILE cell and no other: every cell off the tenant's path is as it was, at any depth, and
    so is every other cell of the tenant's own store (Proposition 4, TenantIsolated), as the paper proves it from the
    store's addressing. A host's registered functions are consulted only at an atom that neither a definition, apply nor
    a primitive resolves; over definitions that carry their origin, compiled or registered, an evaluation that fails
    reaches one that is not compiled, and logic that reaches only compiled definitions answers alike on every host
    (Corollary 7, HostBoundary). A deontic constraint warns and commits: an obligation's constraint is compiled into a
    deontic schema create does not read, and its violations over a population are what the mu answers for one form
    (Definition 6, DeonticWarns). Definition 3 reads the app's facts three-valued: a fact is true where stored, false
    where explicitly negated or absent from a fact type read under the closed world, and unknown otherwise; a denied
    leg's minus is Definition 3's "not" exactly over a closed-world fact type, a reported deontic violation is genuine,
    and over an open world none reported guarantees nothing (OpenWorldRead). Beside the paper's claims, which are
    semantic: the Lean host's runner, given a budget of steps, answers create as the mu does (CreateRuns), and what a
    uniqueness constraint's forms cost in the core's count of applications, linear in the population for validation's
    verdict and quadratic in the fact type's facts for the violations the representation lists (VerdictCost), and over
    its fact type's relation, where one write's check costs the same whatever the relation's size (RelationChecks); a
    write over a store that validates is answered by loading the facts of the fact types it reaches (LocalWrite), and a
    write is judged by the violations it adds to those its loaded facts have under the rules, refused naming them, which
    is the local create's verdict where the store validates, and is judged over a store closed under the rules by
    closing only what the rules that read a fact type the write changes derive (JudgedWrite), and a write over a store
    held as a table is judged from what it adds, closing only from the facts it adds and listing each constraint's
    violations from those facts and the rows they reach, which agrees with the judged create over the table's facts,
    and behind a check that each fact fits a place the store keeps asks nothing of the input (DeltaWrite), and a store
    holds the model of what was entered, an entered value in the place of the default a rule gives, and what was entered
    is told again from the store and the rules, and a write over it is judged as closing the model anew would judge it
    wherever no fact it adds stops a rule deriving a fact the store holds, none is one an aggregate reads that the store
    lacks, and it breaks no key of a fact type with a default, all three of which the judged write answers with it
    (DeltaExact); and a store at rest is checked by finding each fact type's rows,
    and what a constraint compares them with, by key, which lists each constraint's violations over the facts it holds
    (WholeCheck); and a change to the facts or to the rules, of rules that deny nothing, is installed incrementally:
    DRed over the closure before it gives exactly the closure after it, and examines only what the change reaches, and
    an insertion costs at most its writes and the ground clauses that read what it writes and adds, its writes alone
    where no rule reads them (IncrementalInstall); with denied legs and aggregates, a change is installed stratum by
    stratum: the schema's model is Incremental's stratified install of its strata read as ground rules, each stratum
    reading the facts it denies and those it folds as the final store holds them, and DRed from the install before a
    change gives exactly the changed schema's model, wherever each aggregate folds a group's values to one answer in any
    order, as a count does (StratifiedInstall). A query, a recipe over the app's fact types, is answered by its
    meaning over the stored population, which over a closed world is Definition 3's three-valued answer, every row
    decided; over what is known, the three-valued answer brackets the meaning in every completion of it, gains only as
    more is read, decides a row whose facts are covered, and answers derived fact types defined in terms of themselves
    by Fitting's fixpoint (QueriesKnown). The app is built and run by the code proved: what Lean's compiler runs in
    place of the stratification an app's lambda is emitted by, and of lambda's value equality, answers as the
    definition does, and the proofs' objects are lambda's values (CompiledAsProved). An app served with no evolution
    of its domain can be compiled against its schema once: the program reads no cell of the schema's, so a store of the
    business cells alone answers it, and its runs of writes, as the full store does (DeployedNeedsNoMetamodel). An app
    whose domain evolves holds its definition, and between two extensions the rules and constraints it runs on a write
    can have the definition worked into them, with the same model and the same verdict (Residual). An
    instance is an object that plays a role of its type:
    the core judges a mandatory over those instances, which a filing of instances can miss, and a write that only adds
    facts leaves no violation but one before it or one on an object it names (InstancesPlayed). A change
    followed from the changed facts alone leaves the model of what is given after it (WriteBounds), and what a command
    costs is what it asks (CostsWhatItAsks). UEFI dispatch costs are checked under explicit workload and board bounds.
  HATEOAS (ServedByHATEOAS): the controls read off what the app commits are exactly Definition 8's admissible controls,
    as LambdaHost.Admissibility models them. For every machine whose stored status, transition event and transition
    target the schema declares unique, as the metamodel does, and every population and input whose model validates, the
    transition controls read off the population the app commits are, for every entity and caller, exactly the labels
    whose transitions the caller may take on the entity, authorization as Core.Grant models it included, and exactly
    those whose commands, as Admissibility runs them, commit and fire (Theorem 2, for the transition controls,
    TransitionControls). The relational controls are those the multiplicity of a binary fact type the readings declare
    gives at a role the entity's types play, which is the uniqueness the app validates; a relational control has no
    command in Admissibility, so its admissibility is Definition 8 (ii)'s condition as stated (Theorem 2, for the
    relational controls, RelationalControls). So a control map written apart from the model that offers exactly the
    admissible controls repeats them (Corollary 2, ControlMapNonredundant, and over both kinds RelationalControls). A
    caller an operation's grant names is offered its transitions though the caller may not read, and a screen offers
    that caller nothing (GrantedLinks). No form of the app computes these controls, so the representation its forms emit
    does not carry them; the engine's links offer the transition controls (main:links_for), as Core.Controls models
    them, and that the engine's definitions answer as the model does is not proved.
Table 1 (Symbolic execution of the declaration, SymbolicExecution) is the paper's declaration run as an app: the schema
written for it is read back off its description as facts, the app's create commits each command's facts in turn and the
write stores their moves, and after each, the status and the transition controls read off the population the write
leaves are the table's, each control labeled by its event.

What each result is stated of. Proposition 1 is stated of the parser as LambdaHost.Verbalization models it, and
SchemaIsFacts and Corollary 1 of every schema and its description, and ConstraintFamilies of every population, count and
join. Most results are stated of the schema S read off any accepted schema population and of the app S compiles to.
Proposition 2 and Corollary 2 are stated of the machine read off any population, so they hold of every population an app
commits. Corollary 3 and the relational controls are stated of the schema any readings give (schemaOf), which is read
off the readings' schema population (ReadingsCanonical), so the results stated of S hold of it too. Table 1's app is the
paper's declaration's, whose schema is read back off its description: one such app as well. An extension the app admits
is an accepted schema again (Corollary 6), so every result stated of S holds of the extended app, and Corollary 3 and
the relational controls hold of it where its schema is one that readings give.

Where each part is proved. CSDP: the parser, LambdaHost.Verbalization, and the readings' schema, Core.Readings; a schema
as facts, Core.Root; Definition 2's two families, Core.Families; the admission checks, Core.Hypotheses; a rule as a
join, Core.Join and Core.JoinCore; an extension's admission, Core.Represent (admitB, admitExt); the procedure's checks,
Core.Csdp, run over Halpin's examples by Core.CsdpTests. RMAP: the map and its cells, Core.Rmap; the uniqueness
structure, Core.Hierarchy; the keys of its tables, Core.Csdp; and the ranking, LambdaHost.Admissibility (ranks,
viewHierarchy). AST: lambda's mu, LambdaHost.Mu, and Backus's algebra of programs over it, LambdaHost.Algebra, held of
lambda's definitions as written by LambdaHost.AlgebraLambda, with the runner given a budget of steps, LambdaHost.Steps;
the forms, Core.FP, Core.Compare, Core.Derive and Core.JoinForm, run under the mu by Core.Bridge and written as lambda
by Core.Emit; create, Core.Create, Core.Close and Core.Fixpoint, with Lemma 1 in LambdaHost.Finiteness; validation,
Core.UCv and Core.Dedup with Core.DedupSort and Core.DedupRuns, counted by Core.Cost, and create as the mu answers it,
Core.KeyedRuns (createW_lambda), and as the budgeted runner does, LambdaHost.Steps (runs_of_Den); the machine and its
move, Core.Controls, with the live machine and reconstruction, LambdaHost.Admissibility (live, machine, enter_live); the
representation, a policy and a subscription, Core.Represent, with who may read, Core.Grant; stores, cells and tenants,
LambdaHost.Tenancy and Core.Tenant. HATEOAS: the controls, LambdaHost.Admissibility and Core.Controls, and the
relational controls by multiplicity, Core.Hierarchy; who may read and who may fire, Core.Grant.

What the app answers is stated of the mu's answer: create, which closes the entered facts of the population and the
input stratum by stratum, each stratum's aggregates by Backus's insert and its rules by lambda's WHILE (createWV, which
the census writes as the DEF app:create; Theorem 1, Corollaries 5 and 6, and the commit Theorem 2 starts from),
validation, each component of the representation and what a rule derives (Proposition 3), a rate limit and a
transformation (Corollary 4), and the one-stratum condition over a schema's description (Corollary 1). That the text
Core.Emit writes reads back as the forms' objects, and that the other hosts evaluate as the mu does, is held by
generated tests (Core.Emit), not proved. Validation asks each uniqueness constraint's verdict, in applications linear in
the population in Core.Cost's count, which counts a dedup as one application (Core.UCv), and each external uniqueness's,
that verdict over its join's rows, linear in those rows in the same count; each verdict applies lambda/base's
theta:dedup, which answers as the core's dedup does on every list of fewer than 2^63 - 1 members and answers nothing on
a list of 2^63 - 1 members or more (Core.DedupRuns): so what the mu answers of create and validation is stated where
each fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts of the population validated and each
external uniqueness's join fewer rows than that over it (VerdictsFit), and that of create where each aggregate's fold
answers on each of its groups (answersSpec). A closing round adds each derived fact the population lacks once, however
many ways the rules derive it, so with no aggregate the model holds the population's facts and at most one more for each
of Lemma 1's candidates it lacks (Core.Close: stratSpec_length), where n rounds hold a derived fact once for each way
each round derives it, a count that multiplies through the joins. The rest is stated of the specifications those answers
are proved equal to: Lemma 1 of the rounds, each stratum's closure and the strata closed in order (iterSpec, closeSpec,
stratSpec, modelSpec), and Corollary 4's authorization and who may read of what a rule derives and of the grants
(Join.derive, mayRead, linksSpec). Theorem 2's labels are LambdaHost.Admissibility's, read off the population the app
commits.

The schemas the core compiles are those of fact types of any arity, uniqueness constraints over fact types of any arity,
external uniqueness constraints over binary fact types joined on one role, mandatory constraints, each on a role and
counting the players of roles of any arity, derivation rules, each a join of said and denied legs and comparisons
between values that derives facts of its consequent's arity, with a value at each position a mandatory constraint reads,
membership tests, joins over fact types of any arity that derive nothing, read over the population beside the literal
relations the schema states, and aggregates, each the count of the rows of a join that share their first positions, the
sum of one position of them, or a value calculated within each row (Core.Aggregate). Core.Readings says which sentences
give them; an aggregate is the count or the sum a sentence says its consequent's value is, folded over the join its
antecedents compile to as a bound rule's, or the value a rule sentence calculates by the functions its antecedents'
predicates carry (Function has Implementation: Core.Fn), over the join of its other antecedents (mem_aggs, calcOf). In
CSDP's terms, those are part of what its first six steps give: elementary fact types of two roles and derived ones of
any arity, internal uniqueness constraints of any arity, external uniqueness constraints over binary fact types joined
on their head noun's role and simple mandatory constraints, logical derivations of the shapes Core.Readings lists, and
the subset and equality constraints of those shapes whose consequent's fact type is declared asserted only. Step 3's
arithmetic derivations, short of an aggregate's and of the functions predicates carry, external uniqueness constraints
of other shapes and disjunctive mandatory constraints are outside the fragment, as are object types, value types' data
types and reference schemes, fact types of other than two roles, short of what a test reads, a uniqueness constraint
spans and a mandatory constraint counts, and an objectification, short of the name it gives the fact type it
objectifies (nameOf), and state machines, which the app reads off the population, and so are step 6's exclusion and
subtype constraints and a subtype's definition, short of the subtype it declares, its value constraints, short of the
literal relation each states and the test of each role of an asserted binary fact type its noun plays, where a noun's
value sentences list a value and all list the same values, and step 7, short of the uniqueness or mandatory
Core.Readings says a frequency constraint implies. A deontic constraint of the shapes above is compiled as its
sentence said alone is, an obliged rule, which fills nothing, as its test whatever its consequent's declaration, into
a deontic schema of its own that create does not read (Core.Readings: deonticOf). Those schemas' rules meet the second
and third of Lemma 1's hypotheses by construction: they compare values, a total operation, and introduce none, so
closing stays among Lemma 1's candidates. An aggregate introduces the value its fold computes, so a schema with one is
outside that bound, and its folds are given primitives of the mu, whose arithmetic the core takes as the mu answers
it. The first hypothesis, stratification, is decided by each rule's level, the least the rules' dependency graph
allows, which is exactly the paper's reachability query over that graph (Core.Strata: stratB_iff_stratified); an
aggregate stands in that graph as a rule that denies each leg of its join (CSchema.lv). Create closes the strata, the
rules and aggregates of each level, in order, so a denial and an aggregate read the closed population of the strata
below them, while a membership test, checked on the model, may deny any derived fact type. The reader, readC?, refuses
a schema population whose rules and aggregates are not stratified, admission refuses an extension whose extended ones
are not, and schemaOf keeps only stratified rules, and aggregates where they and the rules are stratified (Corollary
1). So, with no aggregate, the strata closed in order are Lemma 1's stratified least model of the rules above the
population. Where no rule derives a fact type a rule denies (Join.DeniedFixed), the rules are one stratum, a condition
a restriction over the schema population's facts decides, which the mu answers.

What is stated here of a result is not always all of it:
  CSDP's machine, the metamodel's, is not stated past its process check, nor the judgments of its steps 3 and 5, whether
    two entity types are one and whether a fact type is derivable: the part is stated of the readings the procedure
    writes and the facts they say, as the parser reads them, and of the checks Core.Csdp decides, of which the arity
    check is Halpin's sufficient condition for a split, not a necessary one.
  Proposition 1 is stated of the parser as LambdaHost.Verbalization models it, an admitted sentence being an object's
    primary reading. LambdaHost.Verbalization lists what its proof does not cover, which rests on the paper's claim
    alone: the lexer, value comparison, a rule's numbered variables, a hyphen-bound adjective on some roles, a clause
    whose subject is not its first role, and a rule said antecedents first one of whose readings says the word "then";
    and a sentence outside the families the core compiles gives the schema nothing, as an obligation does, whose
    constraint the deontic schema holds (Core.Readings).
  A fact type declared asserted and derived, as a semi-derived one is, has its rules compiled, and create derives it
    anew from the facts of the fact types no rule derives, so what was entered of it is not kept. The local create keeps
    what it loads of it, closing the loaded facts and the input (Local.create_local). The verbs an app is served by keep
    an entered value in the place of the default the rules give, and tell what was entered from the store and the rules
    (DeltaExact).
  Definition 2's two families are stated of any population, with Definition 6's violations of each (ConstraintFamilies),
    and the uniqueness constraints, an external one over the rows of its join, and the mandatory constraints are shown
    to be counts; that every other constraint of Definition 2 is one of them, the paper's claim, is not stated. Some are
    not one test of the shapes stated: a range of decimal values has no finite literal relation, and an acyclic ring
    constraint is one of the derived pairs its facts lead between. A denied leg reads a
    fact's absence as its falsity, which is Definition 3's "not" over a fact type read under the closed world and the misreading
    LambdaHost.OpenWorld exhibits over an open one (OpenWorldRead). The schema the readings give holds as tests the
    subset and equality constraints of the shapes Core.Readings lists whose consequent's fact type is declared asserted
    only, and the value constraints' tests of asserted roles at any arity, including subtypes, where the value sentences
    list a value and agree, the tests of the irreflexive, asymmetric, symmetric, intransitive, transitive and reflexive
    ring constraints said in a binary reading of one noun that names a fact type, which answer no fact exactly where the
    constraint holds as Halpin states it (mem_ringTests, ringHolds_iff, ringViol_inverse), the tests of the exclusions
    and inclusive-ors a choice says over unary fact types and subtypes of its noun, which answer no fact exactly where the choice
    holds as Halpin states it (mem_choiceTests, choiceHolds_iff), the tests of a disjunctive mandatory over roles of its
    noun, a simple mandatory on a role of a reading of any arity being one of one clause, which answer no fact exactly
    where it holds as Halpin states it (mem_disjTests, disjHolds_iff), the tests of the exclusions and inclusive-ors a
    choice says over roles one noun plays, which answer no fact exactly where the choice holds as Halpin states it
    (mem_roleChoiceTests, roleChoiceHolds_iff), the test of facts said together under "It is impossible that", which
    answers each binding under which every one of them holds (mem_conjTest), and no other membership test a sentence
    states (schemaOf, mem_tests), and a schema's create checks its tests over the population beside the literal
    relations its value constraints state, the population's facts of those relations' fact types not read (mem_lits,
    mem_valTest, withLits); no other count is checked. Definition 6's deontic reading is stated of the deontic schema an
    app's obligations compile to: its violations are what the mu answers for one form over a population, none exactly
    where the population holds its constraints read as alethic, and create does not read them, so they warn and the
    write commits (DeonticWarns); the warnings are answered beside create's verdict, over the population it commits, and
    a prohibition, facts said together under "It is forbidden that", warns of each binding under which every one of them
    holds (mem_conjTest), while a constraint said under the forbidden modality is not compiled.
  Corollary 1's reachability query and the one-stratum condition are forms the mu answers over the facts describing a
    schema (stratV, deniedFixedF), the first where its aggregates' heads are their joins'; the reader and admission
    decide stratification by the rules' levels (stratB), which the query answers, and are functions of the schema, not
    forms the mu answers.
  Corollary 6 is stated of an extension Δ that is any schema, not one compiled from parsed readings, admitted where the
    extended schema is well formed, its joins are as a reader reads them, its rules and aggregates are stratified, each
    schema's tests read, of the literal facts the other states, only those it states itself, the facts of the
    designation fact type are pairs of values, every fact holds a value at each position the extended schema's mandatory
    constraints read, and the population it closes validates within VerdictsFit, each aggregate's fold answering
    (admitB); the extended schema's test violations are stated as a set, the schema's and the extension's together, and
    that a step of it changes only DEFS and the schema facts describing it is not stated.
  RMAP covers Halpin's steps 0 through 3 over the readings parsed here. A subtype with a reference scheme of its own
    is separated, and so is one whose supertype's table would be too wide with it (place), and every other is absorbed.
    Step 3 covers reference tables with a free name and their identifiers
    from the typed population. The proofs leave open third normal form past each column depending on the key, whether
    every referenced type has a table of its own, step 4's unpacking of composite identifiers, and step 5, which the core
    holds as the schema's constraints, rules and tests over facts. Other gaps include the choice of derived fact types
    to store, an objectified fact type's table, and the names, data types and nullability of tables and
    columns. The core holds a population as facts: the store as cells is the map of that population (cellsOf), which no
    form of the app computes. A change that moves a column, regrouping a fact type or absorbing a type into another,
    leaves the column where it was: removing it is a migration, which is not stated, as Corollary 6 claims no removal.
  Corollary 3 is stated of the readings, whose nouns name the entity types the ranking orders, and of a uniqueness said
    in any of a fact type's readings, the one it is declared in or an alternate, on the role that reading's first role
    is, whose noun is the reading's first (Core.Readings). The views the ranking generates, HATEOAS's, are not stated.
  Definition 1's system function is stated as Backus's (Core.AST): a state of cells, read and written by his list
    functions, the transition rule, RESET and DEFS (SystemRules), and the app's program a cell of the state, SYSTEM,
    whose step on an input typed on the state's fact types is create at FILE, the output create's verdict, and on any
    other input the error (ASTSystem). REST operations as its applications (eq:sys), its routing of an operation to the
    entity addressed, and the schema's constraints and rules as facts of the state are not stated: they are the
    program's parameter, the fact types alone a cell of the state.
  Lemma 1 is stated of the rules the core compiles, each comparing values, introducing none and deriving facts of its
    consequent's arity, stratified (DerivationFinite). Of a schema with aggregates, the model is stated above the
    population, left as it is by a round of the rules and holding each aggregate's facts over it, not least among such
    sets, and Lemma 1's candidates do not bound it. The localized write is stated of rules in one stratum and no
    aggregate (LocalWrite), the incremental install of aggregates that each fold a group's values to one answer in any
    order (StratifiedInstall), its cost of rules that deny nothing (IncrementalInstall), and the explanations of rules
    that deny nothing, of a schema with no aggregate (Explanation).
  Create: the paper's create also returns the representation; the core's create answers the population it commits and
    the verdict, and the representation is Proposition 3's form run over that population (Corollary 5). It has no
    allocator, an entity's identifier given by the input, and reads no deontic constraint, whose warnings a form of
    their own answers over the population it commits (DeonticWarns). Its violations are the bindings that offend a
    constraint, not Definition 6's message, the constraint's primary reading; and its population is a list of facts:
    it reads none as explicitly negated or unknown, which Definition 3 states of the app's facts apart from it
    (OpenWorldRead).
  Proposition 2 is stated of the machine the app reads off a population, which reads an entity's status as a fact, and
    of the move the engine's write stores beside what create commits (store:step_put, Core.moveSpec), as
    SingleTransition says. Neither of its sentences is stated as written: no form of the app computes a move or
    reconstruction, so the live step is not stated as the mu's transition. The write selects events by typed role
    from its inputs, with times supplied separately. Reconstruction over stored occurrence facts remains open.
  Proposition 3's links are the representation's: where the caller may read, the fact types of the facts that mention
    the entity (Core.linksSpec), not the paper's links_c(e), which are Theorem 2's controls.
  Corollary 4's authentication assertion is not stated: the forms take the caller as given.
  Corollary 5 is stated of the facts entered as the next command's input: a subscription a host registers, and a store
    operation, are not stated.
  Proposition 4 is stated of the app's create run by the mu at a tenant's FILE cell (Core.Tenant), which is
    Definition 5's create wherever the mu answers create, over LambdaHost.Tenancy's model of stores, with no allocator,
    every tenant inheriting its parent's definitions, and of a tenant that is a cell holding a whole state, with
    definitions, fact types and a SYSTEM of its own, whose step changes that cell alone (ASTSystem). A step that creates
    a tenant's cell is not stated.
  Corollary 7 is stated of the mu, where a host's registered functions are consulted only at an atom that neither DEFS,
    apply nor a primitive resolves, so a registration cannot shadow a definition or a primitive, and of the app's create
    and validation, which answer without registrations. The restriction of DEFS to its registered definitions by their
    origin (Definition 10, equation eq:boundary) is stated of LambdaHost.Boundary's definitions, each compiled or
    registered, not of the mu's, where a registration lies outside DEFS; the shadowing the paper allows a certified
    registration is not stated, and a host that runs its own code in place of a definition answers as the mu does by
    generated tests, not by proof.
  Theorem 2 is stated of the transition controls, Definition 8 (i), one machine at a time, where the schema declares the
    uniqueness of an entity's stored status, of a transition's event and of its target, as the metamodel does, and where
    the population the schema closes validates; elsewhere it states nothing of them. It is stated of the relational
    controls, Definition 8 (ii), of the binary fact types the readings declare, over the entities a population holds an
    instance fact of (RelationalControls); a unary or n-ary fact type's controls are not stated. Admissibility's
    commands are transitions, so a relational control's admissibility is Definition 8 (ii)'s condition, which the links
    compute; and the controls follow an entity's types, not its facts, so a peer control may name no entity, and what a
    control navigates to is not modeled. The command semantics it is stated against is Admissibility's, whose create is
    not the app's: the app's create refuses an input that breaks a constraint, which Admissibility's create does not
    ask, and the engine's write gate, which grants by the population before the input, is not modeled (Core.Controls).
    Admissibility offers an event's label for every entity of a type its machine is for: the paper's condition that the
    trigger fact has a role the entity plays, its other roles supplied by the request or bound uniquely, is not modeled.
    A grant is a fact of two roles, a caller and an operation, of a fact type a designation names (Core.Grant): the
    paper's grants by function, by access role and by organization, short of a rule that derives the designated fact
    type, and its grant to any user, are not modeled. No form of the app computes either kind, so the representation the
    app's forms emit does not carry them: its links are Proposition 3's. The engine's links offer the transition
    controls (main:links_for) as Core.Controls models them, which is not proved of the engine's definitions; its
    relational links (nav:peers) are the representation's (Core.linksSpec), as a set, one for each fact type holding a
    fact that mentions the entity, of any arity and of no kind, and the engine's classification of a fact type's
    controls (system:nav_kind) is not stated: the classification here is the paper's.
  Corollary 2 is stated of the transition controls, with admissibility as the app's machine reads a population
    (ControlMapNonredundant), and of both kinds of control, over the entities a population holds an instance fact of
    (RelationalControls).
  Table 1 is stated of each command written in turn, the app's create committing its facts and the write storing their
    moves, with the status and the transition controls read off the population the write leaves (SymbolicExecution). Its
    schema is written for the declaration (orderSchema), not read from the listing's sentences; the declaration departs
    from the listing twice, defining each transition in the machine and triggering place by the fact type the listing
    declares; the listing's entity types and reference schemes are not facts; and a control is labeled by its event, so
    the table's place and ship are offered as the fact types that trigger them, `Order is placed by Customer` and
    `Customer ships Order`. The representation the app emits lists its links by fact type (Core.linksSpec), not these
    controls.
-/
namespace Core
open Mu Algebra
open Verbalization (Segmenter)

/-! ## The paper's results, stated of an app generated from facts -/

/-! ### CSDP: the app is designed as readings, and its design is facts -/

/-- Proposition 1 (Canonicalization of admitted readings), under a segmentation Sg that splits a well-formed reading
back into its nouns and its predicate text, a noun followed by text back into the two, and text, if any, followed by
words that open with a noun back into that text and those words (Segmenter's reading_split, text_split, pair_text and
pair_split). That is this proof's hypothesis: the paper's name condition, the lexical condition of Definition 4, is what
lets a lexer make each keyword phrase one token, and the lexer is not modeled here, a sentence being a list of tokens.
Every admitted sentence (the primary reading of a well-formed object) parses, and nf, verbalize after parse, is the
identity on it; wherever nf is defined it is idempotent, with nf(r) equivalent to r; and distinct well-formed objects
have distinct primary readings. A fact type is said in any of its readings: in a schema whose readings each render to a
reading the segmentation reads back, no two alike, and whose fact types have distinct names and each a reading
(wfSchema), every reading parses to its fact type, any two readings of one fact type are equivalent, nf sends each to
the fact type's primary reading, and the round trip holds over them; and a reading whose template has a text after each
role but the first names its roles' players in its order (render_nouns). A well-formed binary rule `a q b if a p b`,
said in the subset wording, is equivalent to its primary wording, where the segmentation splits a p and a q back
(pairOK), nf sending it to that wording; and a well-formed rule bound to its variables, said antecedents first with its
first antecedent said and opening with "some" and no reading saying the word "then", is equivalent to its primary
wording, consequent first, where it is not the subset wording (ifThen_equiv), and so is a well-formed join subset, its
consequent's atoms said after "then" with "and" between each two (ifThenJ_equiv), and so is a rule said as NORMA says a
constraint over a path, `For each A, if that A` and the rest of it (forEachIf_equiv). An irreflexive ring said of its noun,
`No A p itself`, and an acyclic one, `No A may cycle back to itself via one or more traversals through` its reading, as
Halpin and NORMA verbalize them, are each equivalent to the ring's primary wording (itselfForm_equiv, cycleForm_equiv),
and so is a symmetric, asymmetric, transitive or intransitive one said with subscripts, its antecedents first,
`If A1 R A2 then it is impossible that A2 R A1` and the rest, where its reading says no "then" (ifRingForm_equiv); and
NORMA's wording of a uniqueness over a combination of roles, `In each population of` its reading, `each`, the nouns and
`combination occurs at most once`, is equivalent to Halpin's (inEachForm_equiv).
A restricted constraint, Halpin's `Each A that P Q`, is the rule said antecedents first, `If some A P then that A Q`, a
"some" the lexer reads as a quantifier read as the one that binds its noun (parseRestricted_ifThen). It never ends
between a noun and its value or its subscript (parseRestricted_ofNoun), so
`Each Request Context that has Country 'United States' has some Edge Distance Miles` restricts by the value. Where its
restriction ends, the nouns do not tell and the declared readings do: it is read as its one reading, among each place
after its "that" the restriction may end, whose every atom says a reading a sentence declares or lists as an alternate,
and not read where there is none or more than one (restrictedIn_spec, restrictedIn_unique); what it is read as is well
formed (wf_of_restricted). A relative clause, FORML's `… some B that P` as NORMA verbalizes a join path through its back
reference, is two clauses, the atom before the "that" and `that B P`, B the noun that atom ends with (relAtoms_that); a
clause with no relative "that" is the one atom the parser reads (relAtoms_plain); a rule, or facts said together, whose
clauses say one is read so where it is well formed (wf_of_relative). A comparison with a literal, FORML's
`Item Count >= 5` or `Item Count is at least 5`, is the atom `Item Count >= Item Count 5` says, the literal a value of
the noun compared, where the short clause is no atom as it is said (clauseInFull_short), and in a relative clause, as in
`some Item Count that is at least 5`, of the noun before the "that" (clauseInFull_that). A rule with antecedents said so
is read as the rule its primary wording is (withLiterals_rule); what a sentence with such clauses is read as is well
formed (wf_of_withLiterals). A subtype's definition, Halpin's
`Each A is a B that P` said derived, declares the subtype A of B (definedSubtype_eq), and is read as that declaration
where it is well formed (definedSubtypeOf_eq). A compound reference scheme, Halpin's
`Line(.Hexagram, .Position) is an entity type.`, is read as the sentences it abbreviates that the corpus does not say
(mem_withCompounds, mem_compoundOf): the value type of each part no sentence names, `Line has Hexagram` of each part
with no reading declared, its one declared reading otherwise (partReading_none, partReading_one), each part's uniqueness
and mandatory said in that reading (partSents_first), and the external uniqueness over the parts, Line's preferred
identifier, where every part's reading reads Line first. An objectification, Halpin's
`Teaching objectifies "Academic teaches Subject".`, is read as the sentences it abbreviates ("Objectification and
Atomicity", 2020): of each role that no sentence gives a link, the link `Teaching involves Academic`, that each Teaching
has exactly one, and the rule that gives it from the fact the Teaching names (Nested.mem_linkObjs), which is the fact
whose values, in the order of its roles, joined with a dot are the Teaching's name (namesFn_mem). A part more than one declared reading gives has none of them, and
the readings are refused by its name unless a sentence says itself which facts identify a Line (unsettledParts); so each
part of an accepted scheme that no sentence says has its reading (settled_parts). The core places a fact said in an
alternate reading in the primary's order: the values said name
exactly one fact of the fact type, and saying that fact in the alternate gives them back. A reading a sentence declares
names its fact type, its first role the fact type's first (resolve_declared); a reading has a name only where a sentence
declares it, and no two readings share one (ftKey_some); and a reading names a fact type only as one a sentence declares
or as an alternate a sentence lists that no sentence declares, placed from the reading it is listed with, so a reading
neither declared nor listed names none (resolve_some). An alternate whose nouns are the declared reading's, in the same
order or another, is placed in a fact type of at most two roles or of distinct nouns (permOf_complete): by noun where
the nouns are distinct, and in a ring, a binary fact type of one noun, as the inverse reading, as a ring's alternate is
to be said (one said in the same order is read as the inverse too); where a noun repeats in a fact type of more than two
roles, its nouns do not say which role is which, and no placement is made (permOf_unsettled). An alternate declared in
no sentence of its own, and an alternate of one declared reading only, names that reading's fact type wherever it is
placed (resolve_of_alt). A sentence said in any reading of a binary fact type constrains one of the fact type's two
roles, the one with its first noun, the other role having its second (firstRole_lt, firstRole_nouns), and said in a
ring's alternate, the declared reading's second (firstRole_ring); a rule's reading names a declared fact type of as many
roles and places at each role the term it says with that role's noun (placed_nouns); a rule over bare nouns whose
readings name fact types, its consequent's declared derived, compiles to the chained rule, its consequent of two
arguments (chainRule_out), where its nouns chain, in either order of its antecedents, and where they do not,
as the bound rule it says, each noun one variable (chainRule_of, mem_ruleOf), nouns chaining where the three readings are binary, the consequent and the first antecedent have one
first noun, the first antecedent's second noun is the second's first, and the second antecedent's last noun is the
consequent's (chain_iff), and derives the join of the two fact types it chains, each fact said in its reading's order
placed in its fact type's (chainRule_derive), which over the readings the fact types are declared in is the join of
their facts (chainA_primary, Join.chain_derive); and a rule bound to its variables compiles, where each of its atoms
says a fact type, is a subtype atom or, an antecedent, compares two values, to the join its atoms say
(Join.jruleOf_spec): its head the consequent's leg; its legs the antecedents' apart from comparisons and identities
already witnessed by a said role of the more specific noun (Join.witnessedIdentityIn), each once, said or
denied as the antecedent is, the said ones first; and its comparisons the
antecedents' that compare values, each between its two terms' arguments, a denied one its complement, which holds
exactly where the comparison does not (Join.holds_not). A leg is its reading's fact type with the arguments placed in
that fact type's order, or else a subtype atom's instance in the more specific noun's population (Join.atomLeg_spec); an
antecedent's leg is, where it is said and says one instance is another, its instance's membership in the more specific
noun's population as the fact that says it (Join.isLeg_some), and else its leg, said or denied as it is
(Join.anteLeg_spec). That fact is, of a noun whose members the readings say, one of the fact type that says them, the
instance at both its roles: `Message is Case`, declared of the nearest of Case's supertypes it is declared of
(Join.saidMembers, Join.isReading, Join.ancestorsIn, Join.mem_supersIn, Join.mem_ancestorsIn); and else one of
`Object Type Instance is instance of Object Type` (Join.memberLeg_some, Join.instOfReading), which files the instances
of each type but a value type (Join.valueIn), so that a clause over a value type's population has no such leg.
Before it compiles, each clause is read in full: one in a declared reading is as it is said (InFull.raise_said); one
said of a subtype where the readings declare it of a supertype is said of an instance of that supertype, which another
clause says the subtype's instance is (InFull.raisedNouns_spec, InFull.raiseAtom_spec), a subtype playing every role of
its supertypes, and every instance those of Object Type Instance, `Order is currently in Status 'Placed'`; one that says an entity type's reference mode, `Customer has Email Address`, says what identifies the
instance; and one that says an instance of one type is one of a sibling type says both are one instance of a type above
the two. A subtype's definition says who its instances are, `* Each Case is a Message that is a first mail` by the rule
`Message is Case if that Message is a first mail` (InFull.definedRule_eq): Halpin's derived subtype; and said with "+",
his semi-derived one, those filed under it are its instances besides, and those of its own subtypes with members said
but not drawn from it (InFull.drawnFrom), as they are of each other supertype it has (InFull.mem_memberObjs,
InFull.memberObjs_declares). An acyclic ring
constraint is read as what it says, that no object leads back to itself: its fact type has a derived one beside it, of
the pairs one or more of its facts lead between, given by two rules, and the constraint is the irreflexive one over that
(Cycles.restated_acyclic, Cycles.mem_traversed, Cycles.acyclic_traversed); and that at most one of several facts of the
same objects holds is that no two of them do (Cycles.atMostOne_pairs). A clause that says "not" of a fact type declared
without it is the denial of that one, and a clause in a declared reading is itself (Denied.affirm_said,
Denied.affirm_spec); and a sentence with its denials, its consequent among them, says of whichever clauses hold what the
sentence says (Denied.denials_says). A clause that says several predicates of one subject, `that Person is retired and owns
some Car`, is a clause for each, where no declared reading says it whole, and one that says only that an instance is
there, or what it is, the identity it says; the sentence says what it said (Conjoined.says_read). An object that a rule concludes and only a
comparison names, `Gender = 'M'`, has the value it names wherever the rule says the object, and the rule concludes what it
concluded (Named.concludes_named); one with a value that nothing names concludes nothing (derive_unbound). A constraint said in other words, as NORMA and Halpin say it in several, is read as
what the other form of it says with the same words, where every way the sentence fits the one says the same in the other
(Wording.fits_said, Wording.asRead_spec); and that the same objects are never in facts with more than one other is the
uniqueness over them, in whatever order the sentence says its roles (Wording.once_gives, Wording.once_unique). How
often an object plays a role, and how many objects a population has, is a bound on a count: a derived fact type gives
each combination of objects that occurs the number of others it occurs with (Counts.mem_counted), and the tests that no
count is less than the least or greater than the most find nothing exactly where the constraint holds
(Counts.counted_tests). Which values are possible, where a sentence says a range, is that no fact has a value of which one
comparison of each fails (Bounds.has_outside), and those tests find nothing exactly where every value at the role is a
possible one (Bounds.possible_tests). An
argument is its term's value where the term has one, and else the term's variable (Join.argsOf_getElem?); and two terms
share a variable exactly
where their keys are the same once taken through the rule's subtype links (Join.argsOf_var), and where no atom says one
instance is another, a term's variable is its key (Join.varKey_links_nil). A term's key is its atom's noun at its role,
the reading's head for the first and each middle's noun after, set apart where the term is said "no", so that a denied
antecedent opening "no" holds where no value of that term makes its atom a fact, and its subscript (Join.keyOf_eq,
Join.nounAt_zero, Join.nounAt_succ), and its variable is that key taken along the first link from it, then the first
from where that leads, through at most as many links as the rule has (Join.varKey_eq, Join.follow_zero,
Join.follow_succ). A rule's links are one for each of its subtype atoms of two terms, neither a value, from its second
term's key to its first's, in
the order the atoms are said, the consequent first (Join.links_eq, Join.linkOf_some). An atom read `h is n` is a subtype
atom where h is n, or a subtype of n through at most as many pairs as the subtype sentences (`A is a subtype of B`)
declare, in the order they are said, or n is the object type every instance is one of, Object Type Instance, its
instance then in h's population, and else where n is such a subtype of h, or h is that object type, its instance then in
n's; and an atom read `h is identified by n` is one, its instance in h's population; and no other atom is one
(Join.subAtom_some, Join.subPairs_eq, Join.subPairOf_some, Join.isSubOf_zero,
Join.isSubOf_succ, Join.instanceNoun_eq); and an antecedent compares two values exactly where its reading, a noun, a
verb and a noun, names no fact type, the atom is no subtype atom and says two terms, and its verb is one of those that
say a comparison (Join.cmpAtom_some, Join.cmpVerb_some). The executable a sentence denotes is the app its schema
compiles to: sentences parsed are read again from their primary readings as the same objects; the schema any objects
give (schemaOf) holds a uniqueness constraint for each uniqueness sentence, its quantifier at most one, exactly one or a
frequency of at most one, or of at least zero or one and at most one (uniqQ_iff), whose reading names a fact type, on
the role its reading's first role is, for each combination sentence whose binary reading names a fact type and whose
nouns are the reading's, on both roles, and whose reading of three roles or more names one, on the roles its nouns name,
each one role of the reading (combOf), and for each For-each sentence with such a quantifier whose reading names a fact
type, over a binary reading on the role of it whose noun the sentence says after "that" (roleAt), and over a reading of
three roles or more on every role but the one it says with the quantifier (freeOf, butOne), an external uniqueness for
each For-each sentence with such a quantifier on its reading's first role whose reading names no fact type and splits at
each "and" into binary readings that each name one, that role the first of each, or the second of a clause
`and that C s that A` (splitAnd, xucLegs), the join of those fact types on that role, which holds exactly where no two
of its rows that agree on every joined value differ in the object they join (mem_xucs, xucs_shape, xuc_holds), and a
mandatory for each mandatory sentence, its quantifier exactly one, at least one, some or a
frequency whose least is one or more (mandQ_iff), whose reading names a fact type and whose noun or one of its subtypes
plays a role of a fact type declared asserted, of any arity, on the role its reading's first role is, and for each
For-each sentence with such a quantifier, or "some", over a binary reading that names a fact type, whose noun said after
"that" or one of its subtypes plays one, on that noun's role, each obliging each object that plays a role such fact
types give its noun or one of its subtypes, including single clauses with multiple existential binders and
the role an instance plays in instance-of (mem_ucs, mem_mcs, mem_playedAll); of the rules the sentences compile to,
a chained rule for each rule over bare nouns of two antecedents as above and the joins of each bound rule, and of each
other rule over bare nouns read as the rule bound to its variables it says, that compiles, whose consequent's fact type
is declared derived, in full or in part, a sentence declaring it declaring it derived (derived_iff,
derivedIn_iff), and whose join the core's round runs, no leg over an object type's population (roundJoin_iff,
mem_ruleOf), and whose consequent names nothing its antecedents do not (grounded), each variable of its consequent and its comparisons that no said leg binds given its value by an equality
that says it equal to a value or to a variable the said legs or other equalities give, where its noun is a value type's
(givenOf_shape, givenOf_all, mem_given_derive), a value being its own identity, and else bound by a said leg over its
noun's population (bindPop, popOf): the fact type that says its members, where the readings declare one, instance-of at
that noun, where they declare that, or a join for each role the
noun or one of its subtypes plays in a fact type declared asserted, of any arity (mem_playedAr), the two alike where
instance-of holds of the noun just the values those roles hold (popOf_roles), so that its said legs bind every variable
its consequent and its comparisons read (bindPop_bound, popOf_binds), and the joins derive together its consequent under
each assignment that makes its said legs facts, puts each such variable in its noun's population, some fact matching
such a leg with it at the variable the leg binds, passes its comparisons and makes no denied leg a fact under an
assignment agreeing on its said legs' variables and those (mem_bindPop_derive, mem_freeVars), it holds those none of
whose denied fact types a compiled rule derives or a sentence declares derived, save one that no sentence says a rule
for and that is declared semi-derived, whose facts are those entered, or that some Function yields (yieldedOf), whose
facts are those its answers gave, and each deriving a value at each position a mandatory
constraint reads of its consequent's fact type (mem_rules, mem_unfixed); no rule and no aggregate it holds denies a fact
type declared derived that it derives short of what the sentences say (schemaOf_denied), one that nothing derives, that
a sentence left out says a rule for, or that is derived from one that is short (Short, mem_shortHeads); of each bound
rule that compiles, a rule over
bare nouns read as the bound rule it says, each noun one variable (boundOf), whose consequent's fact type is declared
asserted only, a sentence declaring it declaring it asserted and none derived (assertedOnly_iff, assertedOnlyIn_iff),
or whose consequent names what no antecedent does, which makes it a constraint and no rule (grounded),
and neither whose consequent nor any of
whose legs is over an object type's population (factLegs_iff), it holds the test where the core checks it, each variable
of its comparisons one a said leg binds and no two of the legs the test denies, the rule's denied legs and its
consequent (deniedLegs), sharing a variable no said leg binds (testable_iff, mem_saidVars); the test, of a join that
lists its said legs first as a bound rule's does (jruleOf_saidFirst), answers each binding of its said legs' variables
under which its said antecedents are facts, no assignment agreeing with it makes a denied antecedent or the consequent a
fact, and its comparisons hold (mem_testOfJ); and of an equality it holds its converse's tests besides, where no two
legs share a variable the consequent does not hold and every variable of its comparisons is the consequent's, the
consequent said with each leg in the opposite polarity and with each comparison's complement (mem_converseTests,
mem_tests); of each value constraint that lists a value and whose noun's value sentences all list the same values
(agreed_iff) it holds a literal relation named by the noun, one fact of it for each value (valKey, mem_lits), and a test
of each role an asserted fact type gives the noun or a subtype. It returns every row of that fact type whose
value at the role is no fact of the relation (mem_valTest, mem_playedAr); of each irreflexive, asymmetric, symmetric,
intransitive, transitive or reflexive ring sentence said in a binary reading that has one noun at both roles and names a
fact type, it holds the tests of its kind over that fact type (mem_tests), which answer the facts at issue the kind
says, each a fact it forbids, which holds, or one it requires, which does not (ringViol, mem_ringTests), none exactly
where the constraint holds as Halpin states it (ringHolds, ringHolds_iff), and the same constraint where it is said in
the inverse reading, whose placement reads a fact's two values swapped (ringViol_inverse, inverseOf_alt); of an acyclic
one, which no join over its fact type tests, it holds no test (ringTests_untested), having been read as an irreflexive one over its traversals; of each choice whose every clause,
said after its noun, is a unary reading of the noun naming a fact type, or names a subtype of the noun, whose member the
object then is as a rule's leg says it (clausesOf, clauseIn_some), it holds the choice's tests over those clauses
(mem_tests): of an exclusion, at most one or exactly one of the following holding, a test of each two of them, and of an inclusive-or, at least one or exactly one, a test of each role an asserted binary fact type gives the
noun, where the rules derive none of the fact types short (orRoles), which answer the facts at issue (choiceViol,
mem_choiceTests), none exactly where the choice holds as Halpin states it, no two of the clauses holding of one object
and one of them holding of each object that plays such a role (choiceHolds, choiceHolds_iff); of each disjunctive mandatory
whose every clause names a role of its noun and says each other role with "some" (disjRoles), a test of each role an
asserted binary fact type gives the noun, where the rules derive none of the clauses' fact types short, which
answer the facts at issue (disjViol, mem_disjTests), none exactly where each object that plays such a role plays one of
the clauses' roles (disjHolds, disjHolds_iff); of each choice over the roles one noun plays whose every clause names a
role of its noun, said "that", and says each other role "some" (disjRoles), its tests over those roles (mem_tests): of
an exclusion, a test of each two of the roles, which answers the objects that play both (roleExclTest), and of an
inclusive-or, the disjunctive mandatory's test of each role it tests, which answer the facts at issue (roleChoiceViol,
mem_roleChoiceTests), none exactly where the choice holds as Halpin states it, no object playing two of the roles and
each object that plays such a role playing one of them (roleChoiceHolds, roleChoiceHolds_iff); of each sentence of facts
said together under "It is impossible that", each role said bare, "some" or "that", whose facts compile as a bound
rule's join with the first fact its consequent (conjRule), every leg of which is said (conjRule_said), and which reads
no object type's population and binds each value a comparison reads, the test of that join (conjTest, mem_tests), which
answers each binding under which the facts all hold and the comparisons do, as the first fact (mem_conjTest); of each
join subset, Halpin's subset between two join paths, its atoms compiled as a bound rule's antecedents are, a pair of
joins, its antecedents' join and their join with its consequent's atoms, each reporting the values its said
antecedents bind, every row of the first a row of the second exactly where the population holds the subset, and of a
join equality the converse pair besides, and of one whose consequent compares two values, NORMA's value comparison,
the join of the path its other atoms and its antecedents say and that join under the comparison (mem_schemaSubs,
subs_shape, Core.subViol_nil); and it
holds nothing else. It is written as a schema population accepted as that schema, and is the schema computed once over
the corpus (schemaOfFast), the one the census writes app:create from, so the results below hold of the app it compiles
to. -/
def ReadingsCanonical (Sg : Segmenter) : Prop :=
  (∀ r : List Verbalization.Tok, Verbalization.Admitted Sg r →
    (Verbalization.parse Sg r).isSome ∧
      Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize r = some r) ∧
  (∀ r r' : List Verbalization.Tok,
    Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize r = some r' →
      Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize r' = some r' ∧
        Verbalization.Equiv (Verbalization.parse Sg) id r' r) ∧
  (∀ o o' : Verbalization.Obj, Verbalization.wf Sg o = true → Verbalization.wf Sg o' = true →
    Verbalization.verbalize o = Verbalization.verbalize o' → o = o') ∧
  (∀ sch : List Verbalization.FactType, Verbalization.wfSchema Sg sch →
    Verbalization.RoundTrip (Verbalization.parseFT Sg sch) Prod.fst (Verbalization.primary sch) ∧
    ∀ F ∈ sch, ∀ (i j : Nat) (hi : i < F.readings.length) (hj : j < F.readings.length),
      Verbalization.parseFT Sg sch (Verbalization.render F F.readings[i]).words = some (F.name, i) ∧
      Verbalization.Equiv (Verbalization.parseFT Sg sch) Prod.fst (Verbalization.render F F.readings[i]).words
        (Verbalization.render F F.readings[j]).words ∧
      Verbalization.nf (Verbalization.parseFT Sg sch) Prod.fst (Verbalization.primary sch)
        (Verbalization.render F F.readings[i]).words = some (Verbalization.primary sch F.name)) ∧
  (∀ (F : Verbalization.FactType) (R : Verbalization.Template), R.texts.length = R.order.tail.length →
    (Verbalization.render F R).head = F.player (R.order.headD 0) ∧
      (Verbalization.render F R).mids.map Prod.snd = R.order.tail.map F.player) ∧
  (∀ a p b q : Verbalization.Words, Sg.pairOK a p = true → Sg.pairOK a q = true →
    Verbalization.wf Sg (.rule false (Verbalization.bin a q b) [(false, Verbalization.bin a p b)]) = true →
    Verbalization.nf (Verbalization.parse Sg) id Verbalization.verbalize (Verbalization.subsetForm a p b q) =
      some (Verbalization.verbalize (.rule false (Verbalization.bin a q b) [(false, Verbalization.bin a p b)])) ∧
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.subsetForm a p b q)
      (Verbalization.verbalize (.rule false (Verbalization.bin a q b) [(false, Verbalization.bin a p b)]))) ∧
  (∀ (c a : Verbalization.Atom) (as : List (Bool × Verbalization.Atom)), (a.ts.headD {}).q = .some →
    (∀ b ∈ (false, a) :: as, .word "then" ∉ Verbalization.atomToks b.2) →
    Verbalization.parseSubset Sg (Verbalization.ifThenRest c ((false, a) :: as)) = none →
    Verbalization.wf Sg (.drule false c ((false, a) :: as)) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.ifThenToks c ((false, a) :: as))
      (Verbalization.verbalize (.drule false c ((false, a) :: as)))) ∧
  (∀ (c a : Verbalization.Atom) (cs : List Verbalization.Atom) (as : List (Bool × Verbalization.Atom)),
    (a.ts.headD {}).q = .some → (∀ b ∈ (false, a) :: as, .word "then" ∉ Verbalization.atomToks b.2) →
    Verbalization.parseSubset Sg (Verbalization.ifThenRestJ c cs ((false, a) :: as)) = none →
    Verbalization.wf Sg (.jrule false (c :: cs) ((false, a) :: as)) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.ifThenToksJ c cs ((false, a) :: as))
      (Verbalization.verbalize (.jrule false (c :: cs) ((false, a) :: as)))) ∧
  (∀ (c a : Verbalization.Atom) (as : List (Bool × Verbalization.Atom)), (a.ts.headD {}).q = .some →
    (∀ b ∈ (false, a) :: as, .word "then" ∉ Verbalization.atomToks b.2) →
    Verbalization.wf Sg (.drule false c ((false, a) :: as)) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.forEachIfToks c ((false, a) :: as))
      (Verbalization.verbalize (.drule false c ((false, a) :: as)))) ∧
  (∀ a p : Verbalization.Words, Sg.pairOK a p = true →
    Verbalization.wf Sg (.ring .irreflexive (Verbalization.bin a p a)) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.itselfForm a p)
      (Verbalization.verbalize (.ring .irreflexive (Verbalization.bin a p a)))) ∧
  (∀ r : Verbalization.BReading, Verbalization.wf Sg (.ring .acyclic r) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.cycleForm r)
      (Verbalization.verbalize (.ring .acyclic r))) ∧
  (∀ (a p : Verbalization.Words) (ante : List (Nat × Nat)) (imp : Bool) (c : Nat × Nat) (k : Verbalization.Ring),
    Verbalization.ringOfPattern ante imp c = some k → "then" ∉ a ++ p →
    Verbalization.wf Sg (.ring k (Verbalization.bin a p a)) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.ifRingForm a p ante imp c)
      (Verbalization.verbalize (.ring k (Verbalization.bin a p a)))) ∧
  (∀ (ns : List Verbalization.Words) (r : Verbalization.BReading), Verbalization.wf Sg (.combination ns r) = true →
    Verbalization.Equiv (Verbalization.parse Sg) id (Verbalization.inEachForm ns r)
      (Verbalization.verbalize (.combination ns r))) ∧
  (∀ (a : Verbalization.Words) (p q : List Verbalization.Tok),
    (q.head?.map Verbalization.ofNoun).getD false = false →
    Verbalization.parseRestricted Sg p.length (.kw .each :: Verbalization.ws a ++ .kw .that :: p ++ q) =
      Verbalization.parseIfThen Sg (Verbalization.ws a ++ p.map Verbalization.someOf ++
        .kw .thenThat :: Verbalization.ws a ++ q.map Verbalization.someOf)) ∧
  (∀ (a : Verbalization.Words) (p q : List Verbalization.Tok),
    (q.head?.map Verbalization.ofNoun).getD false = true →
    Verbalization.parseRestricted Sg p.length (.kw .each :: Verbalization.ws a ++ .kw .that :: p ++ q) = none) ∧
  (∀ (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (ts : List Verbalization.Tok)
      (o : Verbalization.Obj), restrictedIn Sg res ts = some o →
    ((∃ k, 0 < k ∧ k ≤ ts.length ∧ Verbalization.restricted Sg k ts = some o) ∧
      ∀ a ∈ atomsOf o, (res a.r).isSome = true) ∧
    ∀ k o', 0 < k → k ≤ ts.length → Verbalization.restricted Sg k ts = some o' →
      (∀ a ∈ atomsOf o', (res a.r).isSome = true) → o' = o) ∧
  (∀ (k : Nat) (ts : List Verbalization.Tok) (o : Verbalization.Obj), Verbalization.restricted Sg k ts = some o →
    Verbalization.wf Sg o = true) ∧
  (∀ (s0 s1 nt : List Verbalization.Tok) (a : Verbalization.Atom), Verbalization.relSegs s0 = [s0] →
    Verbalization.parseAtom Sg s0 = some a → Verbalization.lastNoun a = some nt →
    (s0.getLast?.map Verbalization.relAfter).getD false = true → s1.head? ≠ some (.kw .that) →
    Verbalization.relAtoms Sg (s0 ++ .kw .that :: s1) =
      (Verbalization.relAtoms Sg (.kw .that :: nt ++ s1)).map (a :: ·)) ∧
  (∀ c : List Verbalization.Tok, Verbalization.relSegs c = [c] →
    Verbalization.relAtoms Sg c = (Verbalization.parseAtom Sg c).map ([·])) ∧
  (∀ (ts : List Verbalization.Tok) (o : Verbalization.Obj), Verbalization.relative Sg ts = some o →
    Verbalization.wf Sg o = true) ∧
  (∀ (t : Verbalization.Term) (h v : Verbalization.Words) (x : String) (c : List Verbalization.Tok),
    SaidShort t h v x c → (Join.cmpVerb v).isSome = true → Verbalization.atomOK Sg (comparison t h v x) = true →
    Verbalization.parseAtom Sg c = none →
      clauseInFull Sg c = Verbalization.atomToks (comparison t h v x) ∧
      Verbalization.parseAtom Sg (clauseInFull Sg c) = some (comparison t h v x)) ∧
  (∀ (s0 s1 nt : List Verbalization.Tok) (a : Verbalization.Atom) (t : Verbalization.Term) (h v : Verbalization.Words)
    (x : String), Verbalization.relSegs s0 = [s0] → Verbalization.parseAtom Sg s0 = some a →
    Verbalization.lastNoun a = some nt → (s0.getLast?.map Verbalization.relAfter).getD false = true →
    Verbalization.qToks t.q ++ (Verbalization.ws h ++ Verbalization.afterToks t) = .kw .that :: nt →
    SaidEnd v x s1 → (Join.cmpVerb v).isSome = true → Verbalization.atomOK Sg (comparison t h v x) = true →
    Verbalization.parseAtom Sg (s0 ++ .kw .that :: s1) = none →
    Verbalization.parseAtom Sg (.kw .that :: nt ++ s1) = none →
      clauseInFull Sg (s0 ++ .kw .that :: s1) =
        s0 ++ .kw .that :: (Verbalization.ws v ++ (Verbalization.ws h ++ [.lit x])) ∧
      Verbalization.relAtoms Sg (clauseInFull Sg (s0 ++ .kw .that :: s1)) = some [a, comparison t h v x]) ∧
  (∀ (i : Bool) (c : Verbalization.Atom) (as : List (Bool × Verbalization.Atom)) (cs : List (List Verbalization.Tok)),
    SaidAntes Sg as cs → Verbalization.wf Sg (.drule i c as) = true →
    Verbalization.atomToks c ++ .kw (if i then .iff else .ifKw) :: Verbalization.sepBy (.kw .andKw) cs ≠
      Verbalization.verbalize (.drule i c as) →
    withLiterals Sg (Verbalization.atomToks c ++ .kw (if i then .iff else .ifKw) ::
        Verbalization.sepBy (.kw .andKw) cs) = some (.drule i c as) ∧
      Verbalization.parse Sg (Verbalization.verbalize (.drule i c as)) = some (.drule i c as)) ∧
  (∀ (ts : List Verbalization.Tok) (o : Verbalization.Obj), withLiterals Sg ts = some o →
    Verbalization.wf Sg o = true ∧ saysClauses o = true) ∧
  (∀ (a b : Verbalization.Words) (art : String) (p : List Verbalization.Tok), "is" ∉ a → (art = "a" ∨ art = "an") →
    a ≠ [] → b ≠ [] →
    Verbalization.definedSubtype (.kw .each :: Verbalization.ws (a ++ "is" :: art :: b) ++ .kw .that :: p) =
      some (a, b, p)) ∧
  (∀ (ts : List Verbalization.Tok) (o : Verbalization.Obj), Verbalization.definedSubtypeOf Sg ts = some o →
    ∃ a b body, Verbalization.definedSubtype ts = some (a, b, body) ∧ o = .subtype a b ∧
      Verbalization.wf Sg o = true) ∧
  (∀ (prim alt : Verbalization.BReading) (p q : List Nat), Join.permOf prim alt = some (p, q) →
    ∀ (β : Type) [Inhabited β] (vs : List β), vs.length = (Join.nounsOf prim).length →
      Join.toAlt p (Join.toPrim q vs) = vs ∧ (Join.toPrim q vs).length = (Join.nounsOf prim).length ∧
        ∀ f : List β, f.length = (Join.nounsOf prim).length → Join.toAlt p f = vs → f = Join.toPrim q vs) ∧
  (∀ (objs : List Verbalization.Obj) (r : Verbalization.BReading),
    ((∃ d, Verbalization.Obj.factType r d ∈ objs) ∨ ∃ as d, Verbalization.Obj.readings r as d ∈ objs) →
      ∃ k, ftKey objs r = some k ∧ Join.resolve objs r = some (k, none) ∧
        firstRole (Join.resolve objs r) = some (k, 0)) ∧
  (∀ (objs : List Verbalization.Obj) (r : Verbalization.BReading) (k : String), ftKey objs r = some k →
    ((∃ d, Verbalization.Obj.factType r d ∈ objs) ∨ ∃ as d, Verbalization.Obj.readings r as d ∈ objs) ∧
      ∀ r', ftKey objs r' = some k → r' = r) ∧
  (∀ (objs : List Verbalization.Obj) (r : Verbalization.BReading) (k : String) (pq : Option (List Nat × List Nat)),
    Join.resolve objs r = some (k, pq) → (pq = none ∧ ftKey objs r = some k) ∨
      (ftKey objs r = none ∧ ∃ prim as d p, Verbalization.Obj.readings prim as d ∈ objs ∧ r ∈ as ∧
        ftKey objs prim = some k ∧ Join.permOf prim r = some p ∧ pq = some p)) ∧
  (∀ (objs : List Verbalization.Obj) (prim alt : Verbalization.BReading) (as : List Verbalization.BReading) (d : Bool)
      (pq : List Nat × List Nat),
    Verbalization.Obj.readings prim as d ∈ objs → alt ∈ as → ftKey objs alt = none →
      (∀ prim' as' d', Verbalization.Obj.readings prim' as' d' ∈ objs → alt ∈ as' → prim' = prim) →
      Join.permOf prim alt = some pq → ∃ k, ftKey objs prim = some k ∧ Join.resolve objs alt = some (k, some pq)) ∧
  (∀ prim alt : Verbalization.BReading, 2 < (Join.nounsOf prim).length → ¬ (Join.nounsOf prim).Nodup →
    Join.permOf prim alt = none) ∧
  (∀ prim alt : Verbalization.BReading, (Join.nounsOf alt).Perm (Join.nounsOf prim) →
    (Join.nounsOf prim).length ≤ 2 ∨ (Join.nounsOf prim).Nodup → ∃ pq, Join.permOf prim alt = some pq) ∧
  (∀ (objs : List Verbalization.Obj) (r : Verbalization.BReading) (k : String) (j : Nat) (a b : Verbalization.Words),
    firstRole (Join.resolve objs r) = some (k, j) → Join.nounsOf r = [a, b] →
      j < 2 ∧ (∃ prim, ftKey objs prim = some k ∧ Join.nounsOf prim = atRole j a b) ∧
        ∀ pq, Join.resolve objs r = some (k, some pq) → a = b → j = 1) ∧
  (∀ (objs : List Verbalization.Obj) (r : Verbalization.BReading) (k : String) (pq : Option (List Nat × List Nat)),
    Join.resolve objs r = some (k, pq) →
      ∃ prim, ftKey objs prim = some k ∧ (Join.nounsOf prim).length = (Join.nounsOf r).length ∧
        ∀ args : List Join.Arg, args.length = (Join.nounsOf r).length → ∀ j < (Join.nounsOf prim).length,
          ∃ i : Nat, (Join.nounsOf r)[i]? = (Join.nounsOf prim)[j]? ∧ (Join.placed pq args)[j]? = args[i]?) ∧
  (∀ (P : List Fact) (kp kq kc : String), Binary P kp → Binary P kq → ∀ f : Fact,
    f ∈ Join.derive P (chainA kp none kq none kc none) ↔ f ∈ (joinSpec P kp kq).map fun ac => (kc, [ac.1, ac.2])) ∧
  (∀ (objs : List Verbalization.Obj) (c p q : Verbalization.BReading), ∀ r ∈ chainRule objs c p q,
    r.out.length = 2 ∧
    ∃ (x y : Verbalization.BReading) (kx ky kc : String) (px py pc : Option (List Nat × List Nat)),
      ((x = p ∧ y = q) ∨ (x = q ∧ y = p)) ∧ chain c x y = true ∧
      Join.resolve objs x = some (kx, px) ∧ Join.resolve objs y = some (ky, py) ∧
      Join.resolve objs c = some (kc, pc) ∧ derivedIn (declsOf objs) kc = true ∧
      ∀ (P : List Fact) (f : Fact), f ∈ Join.derive P r ↔
        ∃ a b d, (kx, placedV px [a, b]) ∈ P ∧ (ky, placedV py [b, d]) ∈ P ∧ f = (kc, placedV pc [a, d])) ∧
  (∀ (objs : List Verbalization.Obj) (c p q : Verbalization.BReading) (kc kp kq : String)
      (pc pp pq : Option (List Nat × List Nat)),
    Join.resolve objs c = some (kc, pc) → Join.resolve objs p = some (kp, pp) → Join.resolve objs q = some (kq, pq) →
      derivedIn (declsOf objs) kc = true →
        chainRule objs c p q = if chain c p q then [chainA kp pp kq pq kc pc]
          else if chain c q p then [chainA kq pq kp pp kc pc] else []) ∧
  (∀ (objs : List Verbalization.Obj) (i : Bool) (c : Verbalization.Atom) (as : List (Bool × Verbalization.Atom))
      (b : Bool) (r : Join.JRule),
    let atoms := c :: as.map (·.2)
    let al := Join.links objs atoms
    let ks := Join.keysOf al atoms
    (Join.jruleOf objs (.drule i c as) = some (b, r) ↔
      b = i ∧ Join.atomLeg objs al ks c = some (r.head, r.out) ∧
      (∃ legs, (as.filter fun na => (Join.cmpAtom objs na.2).isNone &&
          !Join.witnessedIdentityIn (Join.subPairs objs) (Join.resolve objs) al ks as na).mapM
          (Join.anteLeg objs al ks) = some legs ∧
        r.legs = Join.saidFirst legs.eraseDups) ∧
      r.cmps = as.filterMap fun na => (Join.cmpAtom objs na.2).map fun op =>
        let args := Join.argsOf al ks na.2
        ({ op := Join.opIn (Join.subPairs objs) (valueNouns objs).contains na.2 (if na.1 then op.not else op)
           a := args.headD (.var 0), b := (args.drop 1).headD (.var 0) } :
          Join.Comp))) ∧
  (∀ (objs : List Verbalization.Obj)
      (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (ks : List (Verbalization.Words × Option Nat)) (a : Verbalization.Atom) (ft : String) (args : List Join.Arg),
    Join.atomLeg objs al ks a = some (ft, args) ↔
      (∃ pq, Join.resolve objs a.r = some (ft, pq) ∧ args = Join.placed pq (Join.argsOf al ks a)) ∨
      (Join.resolve objs a.r = none ∧ ∃ h n, Join.subAtom objs a = some (h, n) ∧ ft = Join.typeKey n ∧
        args = (Join.argsOf al ks a).take 1)) ∧
  (∀ (objs : List Verbalization.Obj)
      (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (ks : List (Verbalization.Words × Option Nat)) (na : Bool × Verbalization.Atom) (l : Join.Leg),
    Join.anteLeg objs al ks na = some l ↔ Join.isLeg objs al ks na = some l ∨ (Join.isLeg objs al ks na = none ∧
      ∃ ft args, Join.atomLeg objs al ks na.2 = some (ft, args) ∧ l = { ft := ft, args := args, neg := na.1 })) ∧
  (∀ (objs : List Verbalization.Obj)
      (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (ks : List (Verbalization.Words × Option Nat)) (na : Bool × Verbalization.Atom) (e : Join.Leg),
    Join.isLeg objs al ks na = some e ↔ na.1 = false ∧ (∀ t ∈ na.2.ts, t.val = none) ∧
      ∃ h n, Join.subAtom objs na.2 = some (h, n) ∧
        Join.memberLeg objs n ((Join.argsOf al ks na.2).headD (.var 0)) = some e) ∧
  (∀ (objs : List Verbalization.Obj) (n : Verbalization.Words),
    Join.saidMembers objs n = (Join.ancestorsIn (Join.subPairs objs) (Join.subPairs objs).length [n]).findSome?
      fun b => Join.resolve objs (Join.isReading b n)) ∧
  (∀ b s : Verbalization.Words, Join.isReading b s = ⟨b, [(["is"], [], s)], []⟩) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (k : Nat) (ns : List Verbalization.Words),
    Join.ancestorsIn sp 0 ns = [] ∧
      Join.ancestorsIn sp (k + 1) ns =
        ns.flatMap (Join.supersIn sp) ++ Join.ancestorsIn sp k (ns.flatMap (Join.supersIn sp))) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (n a : Verbalization.Words),
    a ∈ Join.supersIn sp n ↔ (n, a) ∈ sp) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (k : Nat) (ns : List Verbalization.Words)
      (a : Verbalization.Words), a ∈ Join.ancestorsIn sp k ns → ∃ n ∈ ns, Join.isSubOf sp k n a = true) ∧
  (∀ (objs : List Verbalization.Obj) (n : Verbalization.Words) (x : Join.Arg) (e : Join.Leg),
    Join.memberLeg objs n x = some e ↔
      (∃ kp, Join.saidMembers objs n = some kp ∧ e = { ft := kp.1, args := Join.placed kp.2 [x, x] }) ∨
      (Join.saidMembers objs n = none ∧ Join.valueIn (Join.subPairs objs) (valueNouns objs).contains n = false ∧
        n ≠ Join.instanceNoun ∧ ∃ kp, Join.resolve objs Join.instOfReading = some kp ∧
          e = { ft := kp.1, args := Join.placed kp.2 [x, .val (" ".intercalate n)] })) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (vt : Verbalization.Words → Bool)
      (n : Verbalization.Words),
    Join.valueIn sp vt n = (vt n || (Join.ancestorsIn sp sp.length [n]).any vt)) ∧
  Join.instOfReading = ⟨["Object", "Type", "Instance"], [(["is", "instance", "of"], [], ["Object", "Type"])], []⟩ ∧
  (∀ (sp refs : List (Verbalization.Words × Verbalization.Words))
      (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (i : Bool)
      (c : Verbalization.Atom) (as : List (Bool × Verbalization.Atom)),
    (res c.r).isSome = true → (∀ na ∈ as, (res na.2.r).isSome = true) →
      (∀ a ∈ c :: as.map (·.2), InFull.saysSame sp a = none) →
        InFull.raise sp refs res (.drule i c as) = .drule i c as) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words))
      (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (r : Verbalization.BReading)
      (ns : List Verbalization.Words), InFull.raisedNouns sp res r = some ns →
    res r = none ∧ (res (InFull.withNouns r ns)).isSome = true ∧ ns.length = (Join.nounsOf r).length ∧
      ∀ (j : Nat) (n m : Verbalization.Words), (Join.nounsOf r)[j]? = some n → ns[j]? = some m →
        Join.isSubOf sp sp.length n m = true ∨ m = Join.instanceNoun) ∧
  (∀ (sp refs : List (Verbalization.Words × Verbalization.Words))
      (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (others : List Verbalization.Atom)
      (k : Nat) (na : Bool × Verbalization.Atom),
    InFull.raiseAtom sp refs res others k na = (na.2, []) ∨
      (∃ a, InFull.identifiedBy sp refs na.2 = some a ∧ InFull.raiseAtom sp refs res others k na = (a, [])) ∨
      (∃ a b, InFull.siblings sp k na.2 = some (a, b) ∧ InFull.raiseAtom sp refs res others k na = (a, [b])) ∨
      ∃ ns, InFull.raisedNouns sp res na.2.r = some ns ∧
        InFull.raiseAtom sp refs res others k na = InFull.raiseTo na.2 ns k ∧
        (InFull.raiseTo na.2 ns k).1.r = InFull.withNouns na.2.r ns ∧
        ∀ i ∈ (InFull.raiseTo na.2 ns k).2, ∃ n s m k', i = InFull.sameAs n s m k') ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (ds : List InFull.Said) (o : Verbalization.Obj),
    o ∈ InFull.memberObjs sp ds ↔ ∃ d ∈ InFull.saidOf sp ds, o = .factType (Join.isReading d.sup d.sub) true ∨
      (d.some = true ∧ (o = InFull.filedRule d ∨ ∃ e ∈ InFull.saidOf sp ds, (e.sub ≠ d.sub ∧
        Join.isSubOf sp sp.length e.sub d.sub = true) ∧ InFull.drawnFrom sp ds e.sub d.sub = false ∧
        o = InFull.upRule d e.sub))) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (ds : List InFull.Said), ∀ d ∈ ds,
    ∃ b, Verbalization.Obj.factType (Join.isReading b d.sub) true ∈ InFull.memberObjs sp ds) ∧
  (∀ (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (r : Verbalization.BReading)
      (m : Verbalization.Words × Verbalization.Words × Verbalization.Words),
    r.mids = [m] → m.2.2 = r.head → (res r).isSome = true →
      Cycles.restated res (.ring .acyclic r) = [.ring .irreflexive (Cycles.traversal r)]) ∧
  (∀ (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (o : Verbalization.Obj),
    Cycles.acyclicSaid res o = none → Cycles.traversed res o = o) ∧
  (∀ (P : List Fact) (k c : String), (∀ vs, (c, vs) ∉ P) →
    (∀ x y, (c, [x, y]) ∈ closeSpec (Cycles.traversalRules k c) P ↔ Relation.TransGen (ringRel P k) x y) ∧
      ((∀ f, ¬ ringViol (closeSpec (Cycles.traversalRules k c) P) c .irreflexive f) ↔ ringHolds P k .acyclic)) ∧
  (∀ (Q : Verbalization.Atom → Prop) (as : List Verbalization.Atom),
    (∀ p ∈ pairsOf as, ¬ (Q p.1 ∧ Q p.2)) ↔ as.Pairwise fun a b => ¬ (Q a ∧ Q b)) ∧
  (∀ (known : Verbalization.BReading → Bool) (k : Nat) (a : Verbalization.Atom), known a.r = true →
    Denied.affirm known k a = none) ∧
  (∀ (known : Verbalization.BReading → Bool) (k : Nat) (a b : Verbalization.Atom), Denied.affirm known k a = some b →
    known a.r = false ∧ known b.r = true ∧ b ∈ Denied.candidates k a) ∧
  (∀ (known : Verbalization.BReading → Bool) (Q : Verbalization.Atom → Prop),
    (∀ k a b, Denied.affirm known k a = some b → (Q a ↔ ¬ Q b)) → (∀ a b, Denied.mandatory a = some b → (Q b ↔ Q a)) →
      ∀ o : Verbalization.Obj, Denied.Says Q (Denied.denials known o) ↔ Denied.Says Q o) ∧
  (∀ (declared : Verbalization.BReading → Bool) (known : Verbalization.Atom → Bool) (filed : Verbalization.Words → Bool)
      (Q : Verbalization.Atom → Prop), (∀ a, declared a.r = true → known a = true) →
    (∀ a, declared a.r = false → ∀ p ∈ Conjoined.cuts a, (Q a ↔ Q p.1 ∧ Q p.2)) →
      (∀ a, Q (Conjoined.same declared filed a) ↔ Q a) →
        ∀ o : Verbalization.Obj, Denied.Says Q (Conjoined.read declared known filed o) ↔ Denied.Says Q o) ∧
  (∀ (β : Type) (Q : (Named.Key → String) → Verbalization.Atom → Prop) (C : (Named.Key → String) → Verbalization.Atom → β),
    (∀ σ k a, Q σ (Named.give k (σ k) a) ↔ Q σ a) →
    (∀ σ k x a, Named.says k a = false → (Q (fun j => if j = k then x else σ j) a ↔ Q σ a)) →
    (∀ σ k a, C σ (Named.give k (σ k) a) = C σ a) →
    (∀ σ k x a, Named.says k a = false → C (fun j => if j = k then x else σ j) a = C σ a) →
    (∀ σ p k x, Named.value? p = some (k, x) → (Denied.Holds (Q σ) p ↔ σ k = x)) →
    ∀ (held : Named.Key → List (Bool × Verbalization.Atom) → Bool) (n : Nat) (cs : List Verbalization.Atom)
      (as : List (Bool × Verbalization.Atom)) (f : List β),
      Named.Concludes Q C (Named.all held n cs as).1 (Named.all held n cs as).2 f ↔ Named.Concludes Q C cs as f) ∧
  (∀ (P : List Fact) (r : Join.JRule), Join.saidFirst r.legs = r.legs → bound r = false → Join.derive P r = []) ∧
  (∀ (noun : Verbalization.Words → Bool) (form : List Wording.Part) (s : List Wording.Item) (θ : Wording.Meant),
    θ ∈ Wording.fits noun form s → (Wording.said θ form).length = s.length ∧
      ∀ p ∈ (Wording.said θ form).zip s, Wording.same p.1 p.2 = true) ∧
  (∀ (noun : Verbalization.Words → Bool) (rows : List Wording.Reads)
      (read : List Wording.Item → Option (List Verbalization.Obj)) (s : List Wording.Item) (os : List Verbalization.Obj),
    Wording.asRead noun rows read s = some os → ∃ w ∈ rows,
      (∃ θ ∈ Wording.fits noun w.form s, (w.as.mapM fun f => read (Wording.said θ f)).map List.flatten = some os) ∧
      ∀ θ ∈ Wording.fits noun w.form s, ∀ os',
        (w.as.mapM fun f => read (Wording.said θ f)).map List.flatten = some os' → os' = os) ∧
  (∀ (objs : List Verbalization.Obj) (a : Verbalization.Atom) (o : Verbalization.Obj) (k : String),
    Wording.once (.impossible false [a]) = some o → Join.resolve objs a.r = some (k, none) →
      ∃ i, a.ts[i]?.map (·.q) = some .moreThanOne ∧ ucOf objs o = [(k, butOne a.ts.length i)]) ∧
  (∀ (P : List Fact) (k : String) (js : List Nat),
    (¬ ∃ a b, (k, a) ∈ P ∧ (k, b) ∈ P ∧ (∀ i ∈ js, ∃ v, a[i]? = some v ∧ b[i]? = some v) ∧ a ≠ b) ↔
      ConstraintMeaning.unique P k js) ∧
  (∀ (P : List Fact) (k c : String) (n j : Nat) (js : List Nat),
    (∀ v, (k, v) ∈ P → v.length = n) → (∀ i ∈ js, i < n) → j < n → (∀ v, (c, v) ∉ P) → P.length < 10 ^ 18 →
      ∀ bound < 10 ^ 18,
        ((∀ f, f ∉ Join.derive (P ++ (Counts.countRule c k n js j).derive P) (Counts.countTest c js.length .lt bound)) ↔
          ∀ v, (k, v) ∈ P → bound ≤ Counts.times P k js j (Counts.valuesAt js v)) ∧
        ((∀ f, f ∉ Join.derive (P ++ (Counts.countRule c k n js j).derive P) (Counts.countTest c js.length .gt bound)) ↔
          ∀ v, (k, v) ∈ P → Counts.times P k js j (Counts.valuesAt js v) ≤ bound)) ∧
  (∀ op, Join.cmpVerb (Bounds.says op) = some op) ∧
  (∀ (P : List Fact) (k : String) (n j : Nat) (vs : List Bounds.Values), (∀ v, (k, v) ∈ P → v.length = n) → j < n →
    ((∀ o ∈ Bounds.outside vs, ∀ f, f ∉ Join.derive P (Bounds.boundTest k n j o)) ↔
      ∀ v, (k, v) ∈ P → ∃ w ∈ vs, Bounds.Values.has w (v.getD j "") = true)) ∧
  (∀ (a b : Verbalization.Words) (art : String) (p : List Verbalization.Tok), "is" ∉ a → (art = "a" ∨ art = "an") →
    a ≠ [] → b ≠ [] →
    InFull.definedRule (.kw .each :: Verbalization.ws (a ++ "is" :: art :: b) ++ .kw .that :: p) =
      some (Verbalization.ws (b ++ "is" :: a) ++ .kw .ifKw :: .kw .that :: Verbalization.ws b ++
        (InFull.goingOn b p).map Verbalization.someOf)) ∧
  (∀ (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (ks : List (Verbalization.Words × Option Nat)) (a : Verbalization.Atom) (j : Nat),
    (Join.argsOf al ks a)[j]? = a.ts[j]?.map fun t =>
      (t.val.map Join.Arg.val).getD (Join.Arg.var (ks.idxOf (Join.varKey al a j t)))) ∧
  (∀ (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (atoms : List Verbalization.Atom) (a a' : Verbalization.Atom) (j j' : Nat) (t t' : Verbalization.Term),
    a ∈ atoms → a' ∈ atoms → a.ts[j]? = some t → a'.ts[j']? = some t' → t.val = none → t'.val = none →
      ((Join.argsOf al (Join.keysOf al atoms) a)[j]? = (Join.argsOf al (Join.keysOf al atoms) a')[j']? ↔
        Join.varKey al a j t = Join.varKey al a' j' t')) ∧
  (∀ (objs : List Verbalization.Obj) (atoms : List Verbalization.Atom), (∀ a ∈ atoms, Join.subAtom objs a = none) →
    ∀ a j t, Join.varKey (Join.links objs atoms) a j t = Join.keyOf a j t) ∧
  (∀ (op : Join.Op) (x y : String), Join.holds op.not x y = !Join.holds op x y) ∧
  (∀ (r : Verbalization.BReading) (k : Nat),
    Join.nounAt r 0 = r.head ∧ Join.nounAt r (k + 1) = (r.mids[k]?.map (·.2.2)).getD []) ∧
  (∀ (a : Verbalization.Atom) (j : Nat) (t : Verbalization.Term),
    Join.keyOf a j t = (if t.q = .no then "" :: Join.nounAt a.r j else Join.nounAt a.r j, t.sub)) ∧
  (∀ (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (a : Verbalization.Atom) (j : Nat) (t : Verbalization.Term),
    Join.varKey al a j t = Join.follow al al.length (Join.keyOf a j t)) ∧
  (∀ (al : List ((Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)))
      (k : Verbalization.Words × Option Nat),
    Join.follow al 0 k = k ∧ ∀ n, Join.follow al (n + 1) k = ((al.lookup k).map (Join.follow al n)).getD k) ∧
  (∀ (objs : List Verbalization.Obj) (atoms : List Verbalization.Atom),
    Join.links objs atoms = atoms.filterMap (Join.linkOf objs)) ∧
  (∀ (objs : List Verbalization.Obj) (a : Verbalization.Atom)
      (l : (Verbalization.Words × Option Nat) × (Verbalization.Words × Option Nat)),
    Join.linkOf objs a = some l ↔ ∃ t0 t1, (Join.subAtom objs a).isSome ∧ a.ts = [t0, t1] ∧
      t0.val = none ∧ t1.val = none ∧ l = (Join.keyOf a 1 t1, Join.keyOf a 0 t0)) ∧
  (∀ objs : List Verbalization.Obj, Join.subPairs objs = objs.filterMap Join.subPairOf) ∧
  (∀ (o : Verbalization.Obj) (p : Verbalization.Words × Verbalization.Words),
    Join.subPairOf o = some p ↔ o = .subtype p.1 p.2) ∧
  Join.instanceNoun = ["Object", "Type", "Instance"] ∧
  (∀ (ps : List (Verbalization.Words × Verbalization.Words)) (a b : Verbalization.Words),
    Join.isSubOf ps 0 a b = (a == b) ∧
      ∀ n, Join.isSubOf ps (n + 1) a b = (a == b || ps.any fun p => p.1 == a && Join.isSubOf ps n p.2 b)) ∧
  (∀ (objs : List Verbalization.Obj) (a : Verbalization.Atom) (p : Verbalization.Words × Verbalization.Words),
    let ps := Join.subPairs objs
    Join.subAtom objs a = some p ↔ (∃ h n, a.r = ⟨h, [(["is"], [], n)], []⟩ ∧
      (((Join.isSubOf ps ps.length h n = true ∨ n = Join.instanceNoun) ∧ p = (h, h)) ∨
       (¬(Join.isSubOf ps ps.length h n = true ∨ n = Join.instanceNoun) ∧
        (Join.isSubOf ps ps.length n h = true ∨ h = Join.instanceNoun) ∧ p = (h, n)))) ∨
      ∃ h n, a.r = ⟨h, [(["is", "identified", "by"], [], n)], []⟩ ∧ p = (h, h)) ∧
  (∀ (v : List String) (op : Join.Op), Join.cmpVerb v = some op ↔ (v, op) ∈ [
      (["<"], .lt), (["is", "less", "than"], .lt), (["is", "before"], .lt), (["is", "earlier", "than"], .lt),
      (["is", "fewer", "than"], .lt),
      (["<="], .le), (["is", "at", "most"], .le), (["is", "less", "than", "or", "equal", "to"], .le),
      (["is", "no", "later", "than"], .le), (["is", "no", "more", "than"], .le),
      ([">"], .gt), (["is", "greater", "than"], .gt), (["is", "more", "than"], .gt), (["exceeds"], .gt),
      (["is", "after"], .gt), (["is", "later", "than"], .gt),
      ([">="], .ge), (["is", "at", "least"], .ge), (["is", "greater", "than", "or", "equal", "to"], .ge),
      (["is", "no", "earlier", "than"], .ge), (["is", "no", "less", "than"], .ge),
      (["="], .eq), (["is", "equal", "to"], .eq), (["<>"], .ne), (["is", "not", "equal", "to"], .ne),
      (["is", "the", "same", "as"], .same), (["is", "different", "from"], .other),
      (["is", "of", "data", "type"], .typed), (["is", "not", "of", "data", "type"], .untyped)]) ∧
  (∀ (objs : List Verbalization.Obj) (a : Verbalization.Atom) (op : Join.Op),
    Join.cmpAtom objs a = some op ↔ ∃ h v n, a.r = ⟨h, [(v, [], n)], []⟩ ∧ (Join.resolve objs a.r).isNone ∧
      (Join.subAtom objs a).isNone ∧ a.ts.length = 2 ∧ Join.cmpVerb v = some op) ∧
  (∀ (ts : List (List Verbalization.Tok)) (objs : List Verbalization.Obj),
    ts.mapM (Verbalization.parse Sg) = some objs →
      (objs.map Verbalization.verbalize).mapM (Verbalization.parse Sg) = some objs) ∧
  (∀ q : Verbalization.Quant, uniqQ q = true ↔
    q = .atMostOne ∨ q = .exactlyOne ∨ q = .atMost 1 ∨ q = .between 0 1 ∨ q = .between 1 1) ∧
  (∀ q : Verbalization.Quant, mandQ q = true ↔ q = .exactlyOne ∨ q = .atLeastOne ∨ q = .some ∨
    (∃ n, q = .atLeast n ∧ 1 ≤ n) ∨ ∃ n m, q = .between n m ∧ 1 ≤ n) ∧
  (∀ c p q : Verbalization.BReading, chain c p q = true ↔ ∃ mc mp mq, c.mids = [mc] ∧ p.mids = [mp] ∧
    q.mids = [mq] ∧ c.head = p.head ∧ mp.2.2 = q.head ∧ mq.2.2 = mc.2.2) ∧
  (∀ r : Join.JRule, roundJoin r = true ↔ ∀ l ∈ r.legs, ∀ n, l.ft ≠ Join.typeKey n) ∧
  (∀ (r : Join.JRule) (i : Nat), i ∈ saidVars r ↔ ∃ l ∈ r.legs, l.neg = false ∧ i ∈ Join.vars l.args) ∧
  (∀ (r : Join.JRule) (n : Bool), consLeg r n = { ft := r.head, args := r.out, neg := n }) ∧
  (∀ r : Join.JRule, deniedLegs r = r.legs.filter (·.neg) ++ [consLeg r true]) ∧
  (∀ r : Join.JRule, factLegs r = true ↔ (∀ n, r.head ≠ Join.typeKey n) ∧ ∀ l ∈ r.legs, ∀ n, l.ft ≠ Join.typeKey n) ∧
  (∀ r : Join.JRule, testable r = true ↔ factLegs r = true ∧
    (∀ c ∈ r.cmps, ∀ i ∈ Join.vars [c.a, c.b], i ∈ saidVars r) ∧
    (deniedLegs r).Pairwise fun l₁ l₂ => ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ saidVars r) ∧
  (∀ (P : List Fact) (r : Join.JRule), Join.saidFirst r.legs = r.legs → testable r = true → ∀ f : Fact,
    f ∈ Join.derive P (testOfJ r) ↔ ∃ σ : Nat → String,
      (∀ l ∈ r.legs, l.neg = false → (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
      (∀ τ : Nat → String, (∀ i ∈ saidVars r, τ i = σ i) →
        (∀ l ∈ r.legs, l.neg = true → (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧ (r.head, r.out.map (Join.ev τ)) ∉ P) ∧
      (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (r.head, (saidVars r).eraseDups.map fun i => σ i)) ∧
  (∀ r t : Join.JRule, t ∈ converseTests r ↔
    (r.legs.Pairwise fun l₁ l₂ => ∀ i ∈ Join.vars l₁.args, i ∈ Join.vars l₂.args → i ∈ Join.vars r.out) ∧
    (∀ c ∈ r.cmps, ∀ i ∈ Join.vars [c.a, c.b], i ∈ Join.vars r.out) ∧
    ((∃ l ∈ r.legs, t =
        { head := r.head, out := (Join.vars r.out).eraseDups.map .var,
          legs := [consLeg r false, { l with neg := !l.neg }] }) ∨
      ∃ c ∈ r.cmps, t =
        { head := r.head, out := (Join.vars r.out).eraseDups.map .var, legs := [consLeg r false],
          cmps := [{ c with op := c.op.not }] })) ∧
  (∀ (P lits : List Fact) (key k : String) (j ar : Nat), j < ar → ∀ f : Fact,
    f ∈ denialViol P lits (valTest key k j ar) ↔
      ∃ (row : List String) (v : String), row.length = ar ∧ row[j]? = some v ∧ (k, row) ∈ withLits lits P ∧
        (key, [v]) ∉ withLits lits P ∧ f = (k, row)) ∧
  (∀ (P lits : List Fact) (k : String) (rk : Verbalization.Ring), ringTested rk = true → ∀ f : Fact,
    (∃ q ∈ ringTests k rk, f ∈ denialViol P lits q) ↔ ringViol (withLits lits P) k rk f) ∧
  (∀ (k : String) (rk : Verbalization.Ring), ringTested rk = false → ringTests k rk = []) ∧
  (∀ (P : List Fact) (k : String) (rk : Verbalization.Ring), (∀ f, ¬ ringViol P k rk f) ↔ ringHolds P k rk) ∧
  (∀ (P : List Fact) (k : String) (rk : Verbalization.Ring) (f : Fact),
    ringViol (P.map (inverseOf k)) k rk f ↔ ringViol P k rk (inverseOf k f)) ∧
  (∀ (prim alt : Verbalization.BReading) (a : Verbalization.Words) (p q : List Nat), Join.nounsOf alt = [a, a] →
    Join.permOf prim alt = some (p, q) → ∀ k x y, inverseOf k (k, [x, y]) = (k, Join.toAlt p [x, y])) ∧
  (∀ (objs : List Verbalization.Obj) (x c : Verbalization.Words) (k : Clause),
    clauseIn (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) x c = some k ↔
      (∃ pq, Join.resolve objs ⟨x, [], c⟩ = some (k.ft, pq) ∧ k.after = []) ∨
      (Join.resolve objs ⟨x, [], c⟩ = none ∧ ∃ n, subtypeSaid (Join.subPairs objs) x c = some n ∧
        Join.memberLegIn (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) n (.var 0) =
          some k.leg)) ∧
  (∀ (P lits : List Fact) (h : Verbalization.Holds) (ks : List Clause) (pl : List (String × Nat)) (f : Fact),
    (∃ q ∈ choiceTests h ks pl, f ∈ denialViol P lits q) ↔ choiceViol (withLits lits P) h ks pl f) ∧
  (∀ (P : List Fact) (h : Verbalization.Holds) (ks : List Clause) (pl : List (String × Nat)),
    (∀ f, ¬ choiceViol P h ks pl f) ↔ choiceHolds P h ks pl) ∧
  (∀ (P lits : List Fact) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)), (∀ c ∈ cs, c.2.2 < c.2.1) →
    ∀ f : Fact, (∃ q ∈ pl.map (disjTest cs), f ∈ denialViol P lits q) ↔ disjViol (withLits lits P) cs pl f) ∧
  (∀ (P : List Fact) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)),
    (∀ f, ¬ disjViol P cs pl f) ↔ disjHolds P cs pl) ∧
  (∀ (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat))) (e : Bool)
    (x : Verbalization.Words) (as : List Verbalization.Atom) (cs : List (String × Nat × Nat)),
    disjRoles res e x as = some cs → ∀ c ∈ cs, c.2.2 < c.2.1) ∧
  (∀ (P lits : List Fact) (h : Verbalization.Holds) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)),
    (∀ c ∈ cs, c.2.2 < c.2.1) → ∀ f : Fact,
      (∃ q ∈ roleChoiceTests h cs pl, f ∈ denialViol P lits q) ↔ roleChoiceViol (withLits lits P) h cs pl f) ∧
  (∀ (P : List Fact) (h : Verbalization.Holds) (cs : List (String × Nat × Nat)) (pl : List (String × Nat)),
    (∀ f, ¬ roleChoiceViol P h cs pl f) ↔ roleChoiceHolds P h cs pl) ∧
  (∀ (P : List Fact) (r : Join.JRule), (∀ l ∈ r.legs, l.neg = false) → Join.safeB (conjTest r) = true →
    ∀ f : Fact, f ∈ Join.derive P (conjTest r) ↔ ∃ σ : Nat → String, (r.head, r.out.map (Join.ev σ)) ∈ P ∧
      (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
      (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (r.head, r.out.map (Join.ev σ))) ∧
  (∀ (objs : List Verbalization.Obj) (a : Verbalization.Atom) (as : List Verbalization.Atom) (b : Bool)
    (r : Join.JRule), Join.jruleOf objs (conjRule a as) = some (b, r) → ∀ l ∈ r.legs, l.neg = false) ∧
  (∀ (objs : List Verbalization.Obj) (o : Verbalization.Obj),
    o ∈ withCompounds objs ↔ o ∈ objs ∨ ∃ e ∈ objs, o ∈ compoundOf objs e) ∧
  (∀ (nests : List (Verbalization.BReading × Verbalization.Words)) (objs : List Verbalization.Obj) (o : Verbalization.Obj),
    o ∈ Nested.linkObjs nests objs ↔ ∃ r n i, (r, n) ∈ nests ∧ (∀ p ∈ Nested.players r, p.2 ≠ n) ∧
      i < (Nested.players r).length ∧ Nested.involves n r i ∉ declared objs ∧ o ∈ Nested.linkOf n r i) ∧
  (∀ (objs : List Verbalization.Obj) (r : Verbalization.BReading) (n : Verbalization.Words),
    (r, n) ∈ objectified objs →
    ∃ f ∈ fnTypes objs, f.r = Nested.names n r ∧ f.result = some 0 ∧
      ∀ vs : List String, vs.length = (Nested.players r).length →
        evF f.form (row vs) = some (.a (".".intercalate vs))) ∧
  (∀ (objs : List Verbalization.Obj) (n : Verbalization.Words) (m : String) (o : Verbalization.Obj),
    o ∈ compoundOf objs (.entityType n m) ↔
      ∃ rs, (refParts m).mapM (partReading (declared objs) n) = some rs ∧
        o ∈ ((refParts m).filter (!namedNoun objs ·)).map .valueType ++
          ((refParts m).filter fun c => (partCands (declared objs) n c).isEmpty).map
            (fun c => .factType (hasPartReading n c) false) ++
          ((refParts m).zip rs).flatMap (fun p => partSents n p.1 p.2) ++ schemeXuc n (refParts m) rs) ∧
  (∀ (ds : List Verbalization.BReading) (n c : Verbalization.Words),
    partCands ds n c = [] → partReading ds n c = some (true, hasPartReading n c)) ∧
  (∀ (ds : List Verbalization.BReading) (n c : Verbalization.Words) (rc : Bool × Verbalization.BReading),
    partCands ds n c = [rc] → partReading ds n c = some rc) ∧
  (∀ (objs : List Verbalization.Obj) (n : Verbalization.Words) (m : String),
    unsettledParts objs (.entityType n m) = [] → objs.any (saysScheme n (refParts m)) = false →
      ((refParts m).mapM (partReading (declared objs) n)).isSome = true) ∧
  (∀ n c p a b : Verbalization.Words,
    partSents n c (true, (⟨n, [(p, a, b)], []⟩ : Verbalization.BReading)) =
      [.quantified .atMostOne n p [] c [], .quantified .some n p [] c []]) ∧
  ∀ objs : List Verbalization.Obj,
    readC? (describeC (schemaOf objs)) = some (schemaOf objs) ∧ schemaOfFast objs = schemaOf objs ∧
    (∀ t, t ∈ (schemaOf objs).tests ↔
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
      (∃ h x as cs, Verbalization.Obj.choiceOf h [] x as ∈ objs ∧
        disjRoles (Join.resolve objs) false x as = some cs ∧
          t ∈ roleChoiceTests h cs (orRoles (shortHeads objs) (cs.map (·.1)) (played objs x))) ∨
      (∃ a as b r, Verbalization.Obj.impossible false (a :: as) ∈ objs ∧
        (a :: as).all Verbalization.unquantified = true ∧ Join.jruleOf objs (conjRule a as) = some (b, r) ∧
          factLegs r = true ∧ Join.safeB (conjTest r) = true ∧ t = conjTest r) ∨
      ∃ o ∈ objs, t ∈ comparisonsOf objs [] o) ∧
    (∀ f, f ∈ (schemaOf objs).lits ↔ ∃ n vs v, Verbalization.Obj.values n vs ∈ objs ∧
      agreed (valsOf objs) n vs = true ∧ v ∈ vs ∧ f = (valKey n, [v])) ∧
    (∀ n vs, agreed (valsOf objs) n vs = true ↔
      ∀ vs', Verbalization.Obj.values n vs' ∈ objs → ∀ v, v ∈ vs' ↔ v ∈ vs) ∧
    (∀ i c as b r, Join.jruleOf objs (.drule i c as) = some (b, r) → Join.saidFirst r.legs = r.legs) ∧
    (∀ u, u ∈ (schemaOf objs).ucs ↔
      (∃ q a p adj b t kj, Verbalization.Obj.quantified q a p adj b t ∈ objs ∧ uniqQ q = true ∧
        firstRole (Join.resolve objs (qReading a p adj b t)) = some kj ∧ u = (kj.1, [kj.2])) ∨
      (∃ ns r m k pq, Verbalization.Obj.combination ns r ∈ objs ∧ r.mids = [m] ∧ Join.resolve objs r = some (k, pq) ∧
        (ns = [r.head, m.2.2] ∨ ns = [m.2.2, r.head]) ∧ u = (k, [0, 1])) ∨
      (∃ ns r, Verbalization.Obj.combination ns r ∈ objs ∧ 2 ≤ r.mids.length ∧
        combOf ns r (Join.resolve objs r) = some u) ∨
      (∃ xs x a i b kj, Verbalization.Obj.forEach xs x a ∈ objs ∧ spanOf a = some (i, b) ∧ uniqB b = true ∧
        roleAt (Join.resolve objs a.r) i = some kj ∧ u = (kj.1, [kj.2])) ∨
      ∃ xs x a i b kj, Verbalization.Obj.forEach xs x a ∈ objs ∧ freeOf a = some (i, b) ∧ uniqB b = true ∧
        roleAt (Join.resolve objs a.r) i = some kj ∧ u = (kj.1, butOne (a.r.mids.length + 1) kj.2)) ∧
    (∀ x, x ∈ (schemaOf objs).xucs ↔ ∃ xs n a b bs legs, Verbalization.Obj.forEach xs n a ∈ objs ∧
      freeOf a = some (0, b) ∧ uniqB b = true ∧ Join.resolve objs a.r = none ∧ splitAnd a.r = some bs ∧
        xucLegs (Join.resolve objs) bs 1 = some legs ∧ x = xucJoin a.r legs) ∧
    (∀ x ∈ (schemaOf objs).xucs, ∀ P : List Fact, (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty = true ↔
      ∀ σ τ : Nat → String, (∀ l ∈ x.legs, (l.ft, l.args.map (Join.ev σ)) ∈ P) →
        (∀ l ∈ x.legs, (l.ft, l.args.map (Join.ev τ)) ∈ P) → (∀ i, 1 ≤ i → i ≤ x.legs.length → σ i = τ i) →
          σ 0 = τ 0) ∧
    (∀ s, s ∈ (schemaOf objs).subs ↔
      ∃ i cs as, Verbalization.Obj.jrule i cs as ∈ objs ∧ s ∈ subOf objs (.jrule i cs as)) ∧
    (∀ s ∈ (schemaOf objs).subs, s.1.head = s.2.head ∧ s.1.out = s.2.out ∧ (∀ l ∈ s.1.legs, l ∈ s.2.legs) ∧
      (∀ x ∈ s.1.cmps, x ∈ s.2.cmps) ∧ Join.saidFirst s.1.legs = s.1.legs ∧ Join.saidFirst s.2.legs = s.2.legs) ∧
    (∀ s ∈ (schemaOf objs).subs, ∀ P : List Fact,
      (subViol P s).isEmpty = true ↔ ∀ f ∈ Join.derive P s.1, f ∈ Join.derive P s.2) ∧
    (∀ m, m ∈ (schemaOf objs).mcs ↔ (∃ q a p adj b t kj, Verbalization.Obj.quantified q a p adj b t ∈ objs ∧
      mandQ q = true ∧ (playedAll objs a).isEmpty = false ∧
        firstRole (Join.resolve objs (qReading a p adj b t)) = some kj ∧
          m = (playedAll objs a, kj.1, kj.2)) ∨
      (∃ xs x a i b kj, Verbalization.Obj.forEach xs x a ∈ objs ∧ spanOf a = some (i, b) ∧ mandB b = true ∧
        (playedAll objs (nounAt a.r i)).isEmpty = false ∧ roleAt (Join.resolve objs a.r) i = some kj ∧
          m = (playedAll objs (nounAt a.r i), kj.1, kj.2)) ∨
      (∃ e x as k n j, Verbalization.Obj.disj e x as ∈ objs ∧
        disjRoles (Join.resolve objs) e x as = some [(k, n, j)] ∧ (playedAll objs x).isEmpty = false ∧
          m = (playedAll objs x, k, j))) ∧
    (∀ (a : Verbalization.Words) (k : String) (j : Nat), (k, j) ∈ played objs a ↔
      ∃ r m, (Verbalization.Obj.factType r false ∈ objs ∨ ∃ as, Verbalization.Obj.readings r as false ∈ objs) ∧
        r.mids = [m] ∧ ftKey objs r = some k ∧ (j = 0 ∧ r.head = a ∨ j = 1 ∧ m.2.2 = a)) ∧
    (∀ (a : Verbalization.Words) (k : String) (j : Nat), (k, j) ∈ playedAll objs a ↔
      ∃ r, (Verbalization.Obj.factType r false ∈ objs ∨ ∃ as, Verbalization.Obj.readings r as false ∈ objs) ∧
        ftKey objs r = some k ∧ j < (Join.nounsOf r).length ∧
          Join.isSubOf (Join.subPairs objs) (Join.subPairs objs).length (nounAt r j) a = true) ∧
    (∀ (a : Verbalization.Words) (k : String) (j n : Nat), (k, j, n) ∈ playedAr objs a ↔
      ∃ r, (Verbalization.Obj.factType r false ∈ objs ∨ ∃ as, Verbalization.Obj.readings r as false ∈ objs) ∧
        ftKey objs r = some k ∧ j < (Join.nounsOf r).length ∧
          Join.isSubOf (Join.subPairs objs) (Join.subPairs objs).length (nounAt r j) a = true ∧
            n = (Join.nounsOf r).length) ∧
    (∀ a kjn, kjn ∈ playedAr objs a → kjn.2.1 < kjn.2.2) ∧
    (∀ a p, p ∈ popOf objs a → 0 ∈ Join.vars p.args) ∧
    (∀ (a : Verbalization.Words) (P : List Fact) (x : String),
      (∀ l, extentPat (Join.subPairs objs) (Join.resolve objs) (valueNouns objs).contains a = some l →
        ((∃ τ : Nat → String, τ 0 = x ∧ (l.ft, l.args.map (Join.ev τ)) ∈ P) ↔
          ∃ kjn ∈ playedAr objs a, ∃ vs, (kjn.1, vs) ∈ P ∧ vs.length = kjn.2.2 ∧ vs[kjn.2.1]? = some x)) →
      ((∃ p ∈ popOf objs a, ∃ τ : Nat → String, τ 0 = x ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P) ↔
        ∃ kjn ∈ playedAr objs a, ∃ vs, (kjn.1, vs) ∈ P ∧ vs.length = kjn.2.2 ∧ vs[kjn.2.1]? = some x)) ∧
    (∀ r, (r ∈ (schemaOf objs).rules → r ∈ objs.flatMap (ruleOf objs) ∧
        ∀ p, (r.head, p) ∈ (schemaOf objs).mcPos → p < r.out.length) ∧
      (r ∈ objs.flatMap (ruleOf objs) →
        (∀ l ∈ r.legs, l.neg = true → l.ft ∉ unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs) ∧
          ∀ r' ∈ objs.flatMap (ruleOf objs), r'.head ≠ l.ft) →
        (∀ p, (r.head, p) ∈ (schemaOf objs).mcPos → p < r.out.length) → r ∈ (schemaOf objs).rules)) ∧
    stratB (schemaOf objs).rules = true ∧
    (∀ a ∈ (schemaOf objs).aggs,
      ((∃ i c v f x as b r, Verbalization.Obj.agg i c v f x as ∈ objs ∧ derivedOnly objs c.r = true ∧
          Join.jruleOf objs (.drule i (foldAtom c v (freshSub (c :: as.map (·.2)))) as) = some (b, r) ∧
          ∃ al ks c' vn, aggOfJ al ks c' vn f x as r = some a) ∨ ∃ o ∈ objs, calcOf objs o = some a) ∧
        aggKeep (mcPosOf (objs.flatMap (mcOf objs))) a = true) ∧
    (∀ a ∈ (schemaOf objs).aggs, a.op.single = true → ∃ ss k, ∀ (r : List String) (o : Option String),
      r.length = a.jr.out.length → Fn.answer ss k (r.drop a.nkey) = some o →
        a.rowFact? r = o.map fun s => (a.head, a.place (r.take a.nkey) s)) ∧
    (∀ r ∈ declared objs, ∀ name text, ftKey objs r = some name → implFact name text ∈ objs → Fn.writes text = true →
      ∃ f ∈ fnTypes objs, ftKey objs f.r = some name ∧ f.form = Fn.formOf text) ∧
    stratB (schemaOf objs).lv = true ∧
    (∀ l : Join.Leg, l.neg = true → l.ft ∈ unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs) →
      ((∃ r ∈ (schemaOf objs).rules, l ∈ r.legs) ∨ ∃ a ∈ (schemaOf objs).aggs, l ∈ a.jr.legs) →
        l.ft ∉ shortHeads objs) ∧
    (∀ k, k ∈ shortHeads objs ↔ Short (unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs))
      (failedOf objs ++ ((withAggs (objs.flatMap (ruleOf objs)) (aggsSaid objs)).filter
        fun r => !(schemaOf objs).lv.contains r).map (·.head))
      (withAggs (objs.flatMap (ruleOf objs)) (aggsSaid objs)) k) ∧
    (∀ r, r ∈ objs.flatMap (ruleOf objs) ↔
      (∃ i c p q, Verbalization.Obj.rule i c [(false, p), (false, q)] ∈ objs ∧ r ∈ chainRule objs c p q) ∨
      (∃ i c as b r0, (Verbalization.Obj.drule i c as ∈ objs ∨ ∃ c' as', Verbalization.Obj.rule i c' as' ∈ objs ∧
          (∀ p q, as' = [(false, p), (false, q)] → chainRule objs c' p q = []) ∧ c = bareAtom c' ∧
          as = as'.map fun a => (a.1, bareAtom a.2)) ∧
        Join.jruleOf objs (.drule i c as) = some (b, r0) ∧ derived objs c.r = true ∧ roundJoin r0 = true ∧
        grounded r0 = true ∧
        r ∈ bindPop (varNounIn (Join.subPairs objs) (c :: as.map (·.2))) (popOf objs)
          (withGiven (valueVarIn (Join.subPairs objs) (valueNouns objs).contains (c :: as.map (·.2))) r0))) ∧
    (∀ (sp : List (Verbalization.Words × Verbalization.Words)) (vt : Verbalization.Words → Bool)
      (atoms : List Verbalization.Atom) (i : Nat),
      valueVarIn sp vt atoms i = Join.valueIn sp vt (varNounIn sp atoms i)) ∧
    (∀ (ok : Nat → Bool) (r : Join.JRule) (i : Nat) (a : Join.Arg), (givenOf ok r).lookup i = some a →
      ok i = true ∧ i ∈ freeVars r ∧ ∀ j, a = .var j → j ∈ saidVars r) ∧
    (∀ (ok : Nat → Bool) (r : Join.JRule) (c : Join.Comp) (i : Nat) (y : Join.Arg), c ∈ r.cmps → c.op = .eq →
      ok i = true → i ∉ saidVars r → ((c.a = .var i ∧ c.b = y) ∨ (c.b = .var i ∧ c.a = y)) →
        (∀ j, y = .var j → j ∈ saidVars r ∨ ((givenOf ok r).lookup j).isSome = true) →
          ((givenOf ok r).lookup i).isSome = true) ∧
    (∀ (nf : Nat → Verbalization.Words) (pr : Verbalization.Words → List Join.Leg),
      (∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) → ∀ (ok : Nat → Bool) (P : List Fact) (r : Join.JRule)
        (said denied : List Join.Leg), r.legs = said ++ denied → (∀ l ∈ said, l.neg = false) →
          (∀ l ∈ denied, l.neg = true) → ∀ f : Fact,
          ((∃ r' ∈ bindPop nf pr (withGiven ok r), f ∈ Join.derive P r') ↔
            ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
              (∀ i ∈ freeVars r, match (givenOf ok r).lookup i with
                | some a => σ i = Join.ev σ a
                | none => ∃ p ∈ pr (nf i), ∃ τ : Nat → String, τ 0 = σ i ∧ (p.ft, p.args.map (Join.ev τ)) ∈ P) ∧
              (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
                (∀ i ∈ freeVars r, τ i = σ i) → (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧
              (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
              f = (r.head, r.out.map (Join.ev σ)))) ∧
    (∀ (nf : Nat → Verbalization.Words) (pr : Verbalization.Words → List Join.Leg),
      (∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) → ∀ r r', r' ∈ bindPop nf pr r → freeVars r' = []) ∧
    (∀ (r : Join.JRule) (i : Nat), i ∈ freeVars r ↔
      (i ∈ Join.vars r.out ∨ ∃ c ∈ r.cmps, i ∈ Join.vars [c.a, c.b]) ∧ i ∉ saidVars r) ∧
    (∀ (nf : Nat → Verbalization.Words) (pr : Verbalization.Words → List Join.Leg),
      (∀ a p, p ∈ pr a → 0 ∈ Join.vars p.args) → ∀ (P : List Fact) (r : Join.JRule) (said denied : List Join.Leg),
        r.legs = said ++ denied → (∀ l ∈ said, l.neg = false) → (∀ l ∈ denied, l.neg = true) → ∀ f : Fact,
          ((∃ r' ∈ bindPop nf pr r, f ∈ Join.derive P r') ↔
            ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ P) ∧
              (∀ i ∈ freeVars r, ∃ p ∈ pr (nf i), ∃ τ : Nat → String, τ 0 = σ i ∧
                (p.ft, p.args.map (Join.ev τ)) ∈ P) ∧
              (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
                (∀ i ∈ freeVars r, τ i = σ i) → (l.ft, l.args.map (Join.ev τ)) ∉ P) ∧
              (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
              f = (r.head, r.out.map (Join.ev σ)))) ∧
    (∀ k, k ∈ unfixedIn (declsOf objs) (ruledOf objs) (yieldedOf objs) ↔
      (∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs)) ∧
      ((∃ o ∈ objs, ruledKey objs o = some k) ∨
        (¬ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r false ∈ objs ∨
          ∃ as, Verbalization.Obj.readings r as false ∈ objs)) ∧ k ∉ yieldedOf objs)) ∧
    (∀ k, derivedOnlyIn (declsOf objs) k = true ↔
      (∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs)) ∧
      ¬ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r false ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as false ∈ objs)) ∧
    (∀ c, derivedOnly objs c = true ↔
      ∃ k pq, Join.resolve objs c = some (k, pq) ∧ derivedOnlyIn (declsOf objs) k = true) ∧
    (∀ k, derivedIn (declsOf objs) k = true ↔ ∃ r, ftKey objs r = some k ∧
      (Verbalization.Obj.factType r true ∈ objs ∨ ∃ as, Verbalization.Obj.readings r as true ∈ objs)) ∧
    (∀ c, derived objs c = true ↔ ∃ k pq, Join.resolve objs c = some (k, pq) ∧ derivedIn (declsOf objs) k = true) ∧
    (∀ k, assertedOnlyIn (declsOf objs) k = true ↔
      (∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r false ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as false ∈ objs)) ∧
      ¬ ∃ r, ftKey objs r = some k ∧ (Verbalization.Obj.factType r true ∈ objs ∨
        ∃ as, Verbalization.Obj.readings r as true ∈ objs)) ∧
    ∀ c, assertedOnly objs c = true ↔
      ∃ k pq, Join.resolve objs c = some (k, pq) ∧ assertedOnlyIn (declsOf objs) k = true

/-- A schema is facts. A population accepted as a schema S holds facts of the metaschema's fact types only, each fact
type holding what S's description holds, and S is well formed, its rules, tests and aggregates listing their said legs
first and each test's said legs binding every variable its consequent or a comparison reads (JoinsWF); and the
description of every well-formed schema of such joins whose rules and aggregates are stratified is accepted as that
schema, so no app of such a schema is out of reach of facts. The metaschema is facts too, and describes itself
(Core.Seed, over the seed's metaschema of fact types, roles, players, positions and uniqueness constraints): describing
the schema read off its description gives the description (seed_fixed), and the description satisfies the metaschema's
own uniqueness constraints, each applied by ρ, which applies a sequence by the paper's eq. (1), Backus's metacomposition
(seed_valid, rho_meta). The reconstruction verdict is invariant under any permutation of its input,
and every permutation of the seed reconstructs the same metaschema (bootstrap_perm, seed_boot).
This also holds for the structural model and its verbalization templates, from the stored
declarations, readings, role positions, spans and identification paths (Bootstrap.rebuild_perm).
Every published metamodel package reopens from those facts and its numbered paths
as exactly the schema of the source readings (Bootstrap.fromReadings_replay).
-/
def SchemaIsFacts : Prop :=
  (∀ (Q : List Fact) (S : CSchema), readC? Q = some S →
    (∀ f ∈ Q, f.1 ∈ metaFTs) ∧ (∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) ∧ WF S ∧
      JoinsWF S) ∧
  (∀ S : CSchema, WF S → JoinsWF S → stratB S.lv = true → readC? (describeC S) = some S) ∧
  Core.describe (Core.reflect Core.seed) = Core.seed ∧
  Core.validate Core.metaSchema Core.seed = Core.metaSchema.ucs.map (fun _ => some (.q [])) ∧
  (∀ P Q : List Fact, P.Perm Q → Core.bootstrap P = Core.bootstrap Q) ∧
  (∀ P : List Fact, P.Perm Core.seed → Core.bootstrap P = some Core.metaSchema) ∧
  (∀ P Q : List Fact, P.Perm Q → Bootstrap.rebuild P = Bootstrap.rebuild Q) ∧
  (∀ P Q : List Fact, P.Perm Q → Bootstrap.replay P = Bootstrap.replay Q) ∧
  (∀ (objs : List Verbalization.Obj) (stored : List Verbalization.BReading) (before : Option (List Fact))
    (b : Bootstrap.Result), Bootstrap.fromReadings objs (compileFast objs) stored before = .ok (some b) →
    ∀ p : List Fact, p.Perm (Bootstrap.declarations b.facts) →
      Bootstrap.replay p = .ok (b.model, Bootstrap.withParticipation objs (schemaOf objs, shortHeads objs)) ∧
      b.program = Bootstrap.withParticipation objs (schemaOf objs, shortHeads objs) ∧
      readC? (describeC b.program) = some (Bootstrap.withParticipation objs (schemaOf objs, shortHeads objs)) ∧
      b.model.duties = Bootstrap.withDuties objs (shortHeads objs) (deonticOf objs)) ∧
  (∀ r : Join.JRule, Bootstrap.representable r = true → ∀ p : List Fact,
    evF (Bootstrap.missingF r) (popObj p) = some (popObj []) ↔ Join.derive p (testOfJ r) = []) ∧
  ∀ (d : Core.D) (n : String) (rest : List Obj) (y : Obj),
    Core.rho d (.q (.a n :: rest)) y = Core.rho d (.a n) (.q [.q (.a n :: rest), y])

/-- Corollary 1 (The graph hypotheses are queries). The rules compare values, a total operation, and introduce none:
closing them stratum by stratum stays among Lemma 1's candidates, the population's facts and each rule's head over as
many of the values the population's facts and the rules' consequents hold as its consequent has arguments. Their
negation is stratified exactly where each rule's level, the least the rules' dependency graph allows, is at least each
leg's, and one more than a denied leg's (stratB, Core.Strata), which is the paper's reachability query over that graph
(Finiteness.stratifiedB): no denied edge lies on a cycle. An aggregate stands in this graph as a rule that denies each
leg of its join (CSchema.lv), so it is levelled above every fact type it folds. The query is one the mu answers over the
facts describing the schema (stratV, Core.StratQuery): a restriction reads the graph's edges off the rule and aggregate
facts, the mu closes over them, as it closes every derivation, rules that say which fact types reach which and which are
on a negative cycle, and the query answers whether none is, which is the stratification of the rules and aggregates of a
schema whose aggregates' heads are their joins', over every population whose facts of each fact type of the metaschema
are those of its description, in any order, and under any registered functions. The strata are the rules of each level
in order, each closed by create in turn. Where no rule derives a fact type a rule denies (Join.DeniedFixed), the rules
are one stratum, a stricter condition that a restriction over the facts describing the schema decides (deniedFixedF),
which the mu answers over the same populations. The reader refuses a schema population whose rules and aggregates are
not stratified (readC?), and admission an extension whose extended rules and aggregates are not (admitExt). -/
def HypothesesQueried (reg : Reg) : Prop :=
  (∀ (R : List Join.JRule) (P : List Fact), Finiteness.Sub (stratSpec R P) (cand R P)) ∧
  (∀ R : List Join.JRule,
    stratB R = true ↔ Finiteness.stratifiedB (depNodes R) (depEdges R) (negEdges R) = true) ∧
  (∀ R : List Join.JRule, stratB R = true ↔ Stratified R) ∧
  (∀ R : List Join.JRule, Join.DeniedFixed R → stratB R = true ∧ strata R = [R]) ∧
  (∀ (S : CSchema) (Q : List Fact), (∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) →
    Den dedupTable reg deniedFixedF.toV (popObj Q).toV = some (tv (Join.deniedFixedB S.rules)).toV) ∧
  (∀ (S : CSchema) (Q : List Fact), (∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) →
    (∀ g ∈ S.aggs, g.jr.head = g.head) → Den dedupTable reg stratV (popObj Q).toV = some (tv (stratB S.lv)).toV) ∧
  (∀ R : List Join.JRule, Join.deniedFixedB R = true ↔ Join.DeniedFixed R) ∧
  (∀ (Q : List Fact) (S : CSchema), readC? Q = some S → stratB S.lv = true) ∧
  ∀ (S Δ S' : CSchema) (P I : List Fact), admitExt S Δ P I = some S' → stratB S'.lv = true

/-- Corollary 6 (Closure under admitted extension). An extension Δ of the schema, where each schema's tests read, of the
literal facts the other states, only those it states itself (LitsApart), has as its violations the schema's and its own,
its uniqueness violations each as often, an external uniqueness's after the others, and its tests' bindings as a set;
admission refuses it exactly where its check fails; and an admitted one is the extended schema, well formed and so is
the extension, whose rules and aggregates are stratified, whose joins are as a reader reads them, the two schemas' tests
each reading, of the other's literal facts, only those it states itself (LitsApart), and whose description is accepted
as it: an accepted schema again, so every result here holds of it at every later step (app_from_facts at that
description). Its command, run by the mu, commits the population it closes stratum by stratum from the entered facts of
the population and the input (admission checks that VerdictsFit holds of it and that each aggregate's fold answers),
which holds those facts, is left as it is by a round, and holds every aggregate's facts over it; where neither schema
has an aggregate it lies below every set above them that a round leaves as it is and that holds, of each fact type an
extended rule denies, no fact it lacks: their stratified least model. That population has no violation of either schema,
and the extended schema's representation form with no further round answers on it; where the extended rules are one
stratum, neither schema has an aggregate, neither schema's rules derive the designation fact type (NoDesign, which
noDesignB decides) and the extension's derive no fact type of a fact the schema enters, every link a caller has over the
population the schema closes from the entered facts, it has over this one; and where no extended rule or aggregate
derives the designation fact type or a fact type the population and the input designate (GrantsAsserted), the
designation, the grants and who may read are those of the population and the input. -/
def ExtensionClosed (reg : Reg) (S : CSchema) : Prop :=
  ∀ Δ : CSchema,
    (noDesignB S.rules = true ↔ NoDesign S.rules) ∧ (noDesignB Δ.rules = true ↔ NoDesign Δ.rules) ∧
    (LitsApart S Δ → ∀ X : List Fact, (ucViol (extend S Δ) X).Perm (ucViol S X ++ ucViol Δ X) ∧
      mcViol (extend S Δ) X = mcViol S X ++ mcViol Δ X ∧
      ∀ f, f ∈ testViol (extend S Δ) X ↔ f ∈ testViol S X ++ testViol Δ X) ∧
    ∀ (P I : List Fact), (admitExt S Δ P I = none ↔ admitB S Δ P I = false) ∧
      ∀ S' : CSchema, admitExt S Δ P I = some S' →
        S' = extend S Δ ∧ WF Δ ∧ WF S' ∧ stratB S'.lv = true ∧ JoinsWF S' ∧ LitsApart S Δ ∧
          readC? (describeC S') = some S' ∧
          Den dedupTable reg (createWV S') (Obj.q [popObj P, popObj I]).toV =
            some (Obj.q [popObj (extPop S Δ P I), T]).toV ∧
          Finiteness.Sub (entered S'.lv (P ++ I)) (extPop S Δ P I) ∧
          (S'.aggs = [] → ∀ Q', Finiteness.Sub (entered S'.rules (P ++ I)) Q' →
            Join.DeniedIn S'.rules (extPop S Δ P I) Q' →
            Finiteness.Sub (stepSpec S'.rules Q') Q' → Finiteness.Sub (extPop S Δ P I) Q') ∧
          Finiteness.Sub (stepSpec S'.rules (extPop S Δ P I)) (extPop S Δ P I) ∧
          (∀ a ∈ S'.aggs, Finiteness.Sub (a.derive (extPop S Δ P I)) (extPop S Δ P I)) ∧
          validSpec S (extPop S Δ P I) = true ∧ validSpec Δ (extPop S Δ P I) = true ∧
          ucViol S' (extPop S Δ P I) = [] ∧ mcViol S' (extPop S Δ P I) = [] ∧
          testViol S' (extPop S Δ P I) = [] ∧
          (∀ e c, Den dedupTable reg (reprF S' 0 e c).toV (popObj (extPop S Δ P I)).toV =
            some (reprSpec S' 0 e c (extPop S Δ P I)).toV) ∧
          (Join.DeniedFixed S'.rules → S'.aggs = [] → NoDesign S.rules → NoDesign Δ.rules →
            (∀ r ∈ Δ.rules, ∀ f ∈ entered S.rules (P ++ I), r.head ≠ f.1) →
            ∀ e c t, t ∈ linksSpec c (modelSpec S (entered S.lv (P ++ I))) e →
              t ∈ linksSpec c (extPop S Δ P I) e) ∧
          (GrantsAsserted S'.lv (P ++ I) →
            designRows (extPop S Δ P I) = designRows (P ++ I) ∧
            grantRows (extPop S Δ P I) = grantRows (P ++ I) ∧
            ∀ c, mayRead c (extPop S Δ P I) = mayRead c (P ++ I))

/-- Definition 2's two families, read by Definition 6: a count against declared bounds and a membership test, polarity
the only parameter between a subset and an exclusion. A fact's key is its values at the counted positions, and a key's
count is, summed over the count's source role sequences, the number of distinct facts of each that hold the key there
(Core.countOf_spec). A count's keys are those its source's facts hold and the players of the roles it names
(Core.mem_keysCounted), and its violations are the keys whose count lies outside its bounds (Core.mem_countViol). A
uniqueness constraint is the count of at most one over the keys its fact type's facts hold, offended at the key of each
pair of facts the app's check of it answers, and a mandatory constraint the count of at least one over the players of
the roles its noun plays, offended at each player the check answers (Core.ucs_viol, Core.mcs_viol), though no fact files
the player as one of the noun's instances: where p1 plays a role of Person that no fact files it under, the mandatory
that each Person was born in some Country is offended at p1 (Core.mandatory_over_players). A membership test's
violations, over the population beside the literal relations the schema states, are the bindings of its join, its said
legs first and every variable of its consequent and comparisons occurring in a said one: those under which its said legs
are facts, no assignment agreeing on their variables makes a denied leg a fact, and its comparisons hold
(Core.mem_denialViol). Projecting an implication's test onto its consequent yields exactly the facts a round
with the rule adds (Core.mem_newSpec_testOfJ). Where the said legs come first and bind every output variable,
the check passes exactly when the rule would add nothing (Core.testOfJ_nil_iff_newSpec_nil).
The test of a target and the test of the opposite polarity together leave exactly the source's
bindings (Core.polarity_split), as a subset and an exclusion do. An external uniqueness is the count of at most one over
the rows of its join, each the object it joins and the values it joins it to, keyed by those values. The app's
validation is the two families': no count is offended, an external uniqueness's over its join's rows, no membership
test's join answers a binding over the population beside the schema's literal relations, and no join subset's first
join answers a row its second does not (Core.validSpec_families, Core.withLits, Core.subViol_nil). Every test of a
schema whose joins are as a reader reads them (JoinsWF), so of every schema a population
is accepted as or admission admits, lists its said legs first and binds in them every variable it reads
(Core.joinsWF_saidFirst), and a said-first test answers the same bindings whatever the order of its said legs and of its
denied legs (Core.derive_perm). -/
def ConstraintFamilies : Prop :=
  (∀ (ks : List Nat) (v : List String), keyAt ks v = ks.mapM fun k => v[k]?) ∧
  (∀ (P : List Fact) (src : List (String × List Nat)) (k : List String),
    ∃ L : String × List Nat → List (List String),
      (∀ s, (L s).Nodup ∧ ∀ v, v ∈ L s ↔ (s.1, v) ∈ P ∧ keyAt s.2 v = some k) ∧
      countOf P src k = (src.map fun s => (L s).length).sum) ∧
  (∀ (P : List Fact) (c : Count) (k : List String), k ∈ keysCounted P c ↔
    (∃ s ∈ c.src, ∃ v, (s.1, v) ∈ P ∧ keyAt s.2 v = some k) ∨
      ∃ r ∈ c.over, ∃ v x, (r.1, v) ∈ P ∧ v[r.2]? = some x ∧ k = [x]) ∧
  (∀ (P : List Fact) (c : Count) (k : List String), k ∈ countViol P c ↔ k ∈ keysCounted P c ∧
    ¬(c.lo ≤ countOf P c.src k ∧ ∀ h, c.hi = some h → countOf P c.src k ≤ h)) ∧
  (∀ u : String × List Nat, ucCount u = { src := [(u.1, u.2)], lo := 0, hi := some 1 }) ∧
  (∀ m : List (String × Nat) × String × Nat,
    mcCount m = { src := [(m.2.1, [m.2.2])], lo := 1, hi := none, over := m.1 }) ∧
  (∀ (P : List Fact) (u : String × List Nat) (k : List String),
    k ∈ countViol P (ucCount u) ↔ ∃ x y, (x, y) ∈ ucSpec P u.1 u.2 ∧ keyAt u.2 x = some k) ∧
  (∀ (P : List Fact) (m : List (String × Nat) × String × Nat) (k : List String),
    k ∈ countViol P (mcCount m) ↔ ∃ x, k = [x] ∧ x ∈ mcSpec P m.1 m.2.1 m.2.2) ∧
  (∀ k : List String, k ∈ countViol [("Person has Name", ["p1", "Ann"])]
    (mcCount ([("Person has Name", 0)], "Person was born in Country", 0)) ↔ k = ["p1"]) ∧
  (∀ (S : CSchema) (P : List Fact),
    validSpec S P = (((S.ucs.map ucCount ++ S.mcs.map mcCount).all fun c => (countViol P c).isEmpty) &&
      (S.tests.all fun q => (denialViol P S.lits q).isEmpty) &&
        (S.xucs.all fun x => (countViol (Join.derive P x) (ucCount (x.head, xucKs x))).isEmpty) &&
          S.subs.all fun s => (subViol P s).isEmpty)) ∧
  (∀ (P lits : List Fact) (q : Join.JRule) (said denied : List Join.Leg), SaidFirst q said denied → ∀ f,
    f ∈ denialViol P lits q ↔ ∃ σ : Nat → String, (∀ l ∈ said, (l.ft, l.args.map (Join.ev σ)) ∈ withLits lits P) ∧
      (∀ l ∈ denied, ∀ τ : Nat → String, (∀ l' ∈ said, ∀ i ∈ Join.vars l'.args, τ i = σ i) →
        (l.ft, l.args.map (Join.ev τ)) ∉ withLits lits P) ∧
      (∀ c ∈ q.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
      f = (q.head, q.out.map (Join.ev σ))) ∧
  (∀ S : CSchema, JoinsWF S → ∀ q ∈ S.tests, SaidFirst q (q.legs.filter (!·.neg)) (q.legs.filter (·.neg))) ∧
  (∀ (P : List Fact) (q q' : Join.JRule) (s d s' d' : List Join.Leg), SaidFirst q s d → SaidFirst q' s' d' →
    s.Perm s' → d.Perm d' → q.head = q'.head → q.out = q'.out → q.cmps = q'.cmps → ∀ f,
      f ∈ Join.derive P q ↔ f ∈ Join.derive P q') ∧
  (∀ (P : List Fact) (r : Join.JRule) (f : Fact),
    f ∈ newSpec [r] P ↔ f ∈ Join.derive P { testOfJ r with out := r.out }) ∧
  (∀ (P : List Fact) (r : Join.JRule), Join.saidFirst r.legs = r.legs → testable r = true →
    (∀ i ∈ Join.vars r.out, i ∈ saidVars r) →
    (Join.derive P (testOfJ r) = [] ↔ newSpec [r] P = [])) ∧
  ∀ (P : List Fact) (q : Join.JRule) (said : List Join.Leg) (t : Join.Leg), (∀ l ∈ said, l.neg = false) →
    Join.Safe { q with legs := said } → ∀ f,
      (f ∈ Join.derive P { q with legs := said ++ [{ t with neg := true }] } ∨
        f ∈ Join.derive P { q with legs := said ++ [{ t with neg := false }] }) ↔
        f ∈ Join.derive P { q with legs := said }

/-- **The value comparison constraint.** NORMA's constraint between two roles, `For each Project, if that Project has
some Start Date and that Project has some End Date then that Start Date is before that End Date`, is a sentence of the
rule's family whose consequent compares (comparisonsOf): each comparison of its consequent gives a test over the path
the rest of the sentence says, where both nouns are value types and a said clause binds each value it compares, however
the sentence is worded, and the sentence is refused where one of them gives none (comparison_checked). A test is named by
the constraint's sentence in the wording above, which the grammar reads as the same constraint: read again it compiles
to the test, its name and all (comparison_named).

What it says of a population: every row of the path, an assignment that makes each said clause a fact and no denied one,
has its two values compare as the sentence says, and the test answers the rows whose values do not (Join.Row,
mem_comparisonTest, comparisonTest_nil). A value nobody has stated makes no row, so it breaks nothing. Values compare
as numbers where both are numerals and as text elsewhere, and "is equal to" and "is not equal to" as the other four do.
It is what the program checks: a population the schema's checks pass has no such row, whose verdict create commits by
(validSpec, RunByAST).

What it costs a write: the test is joined from the facts the write adds, from each said clause in turn, its other
clauses read by the values already bound. The rows compared are at most the added facts of that clause's fact type times
the most rows each other clause adds to one, and one row for each added fact where every other clause is read by a role a
uniqueness spans, whatever the store holds (Join.comparison_rows).

It is stored as a constraint of the two roles it compares, whose operator is one of the metamodel's six names and reads
back as the operator the sentence says (Bootstrap.opNamed_opText). -/
def ValueComparisons : Prop :=
  (∀ (objs : List Verbalization.Obj) (modal : List Verbalization.Tok) (o : Verbalization.Obj) (t : Join.JRule),
    t ∈ comparisonsOf objs modal o ↔
      ∃ c ∈ (saidIf (boundOf o)).1, Join.compares (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) c =
        true ∧ Join.comparisonOf (Join.subPairs objs) (valueNouns objs).contains (Join.resolve objs) modal
          (Join.comparisonPath (Join.subPairs objs) (Join.resolve objs) (saidIf (boundOf o)).1 (saidIf (boundOf o)).2)
          c = some t ∧ comparable t = true) ∧
  (∀ (Sg : Segmenter) (objs : List Verbalization.Obj) (o : Verbalization.Obj) (t : Join.JRule),
    t ∈ comparisonsOf objs [] o →
    (∀ a ∈ (saidIf (boundOf o)).1, Verbalization.atomOK Sg a = true ∧ Verbalization.unquantified a = true ∧
      ¬Join.Says "then" a.r) →
    (∀ na ∈ (saidIf (boundOf o)).2, Verbalization.atomOK Sg na.2 = true ∧ Verbalization.anteOK na = true ∧
      ¬Join.Says "then" na.2.r) → (saidIf (boundOf o)).2 ≠ [] →
    ∃ ts o', t.head = Join.sentenceText ts ∧ Verbalization.parse Sg ts = some o' ∧ comparisonsOf objs [] o' = [t]) ∧
  (∀ (objs : List Verbalization.Obj) (modal : List Verbalization.Tok) (o : Verbalization.Obj) (t : Join.JRule),
    t ∈ comparisonsOf objs modal o → ∃ (p : List Join.Leg × List Join.Comp) (op : Join.Op) (a b : Join.Arg),
      t = Join.comparisonTest t.head p op a b ∧ ∀ P : List Fact,
        (Join.derive P t = [] ↔ ∀ σ : Nat → String, Join.Row P p σ →
          Join.holds op (Join.ev σ a) (Join.ev σ b) = true) ∧
        ∀ f : Fact, f ∈ Join.derive P t ↔ ∃ σ : Nat → String, Join.Row P p σ ∧
          Join.holds op (Join.ev σ a) (Join.ev σ b) = false ∧ f = (t.head, (Join.saidOut p.1).map (Join.ev σ))) ∧
  (∀ (objs : List Verbalization.Obj) (P : List Fact), validSpec (schemaOf objs) P = true →
    ∀ o ∈ objs, ∀ t ∈ comparisonsOf objs [] o, Join.derive (withLits (schemaOf objs).lits P) t = []) ∧
  (∀ (Q A : List Fact) (r : Join.JRule), Join.deriveFrom Q A r = (Join.joinedFrom Q A r).filterMap fun e =>
    if Join.cmpsOk e r.cmps then (r.out.mapM (Join.inst e)).map (r.head, ·) else none) ∧
  (∀ (Q A : List Fact) (name : String) (p : List Join.Leg × List Join.Comp) (op : Join.Op) (a b : Join.Arg)
    (l : Join.Leg), l ∈ saidOf (Join.comparisonTest name p op a b) →
      let r := fromLeg (Join.comparisonTest name p op a b) l
      (∀ ns, Join.Fans Q (· ∈ Join.vars l.args) (r.legs.drop 1) ns →
        (Join.joinedFrom Q A r).length ≤ (ofType A l.ft).length * Join.product ns) ∧
      (Join.OnKeys Q (· ∈ Join.vars l.args) (r.legs.drop 1) →
        (Join.joinedFrom Q A r).length ≤ (ofType A l.ft).length)) ∧
  (∀ (sp : List (Verbalization.Words × Verbalization.Words))
    (res : Verbalization.BReading → Option (String × Option (List Nat × List Nat)))
    (vt : Verbalization.Words → Bool) (gives : Verbalization.Obj → Bool) (o c : Verbalization.Obj),
    (o = c ∨ o = .deontic .obligatory c) → (∀ d c', c ≠ .deontic d c') → comparisonFaultIn sp res vt gives o = none →
      concludedComparisons sp res c ≠ [] →
        (comparisonsIn sp res vt [] c).length = (concludedComparisons sp res c).length) ∧
  ∀ op : Join.Op, Bootstrap.opNamed (Bootstrap.opText op) = some op

theorem valueComparisons : ValueComparisons :=
  ⟨fun _ _ _ _ => mem_comparisonsOf, fun S _ _ _ h hc ha hn => comparison_named S h hc ha hn, fun objs modal o t h => by
      obtain ⟨p, op, a, b, ht, hs⟩ := comparisonsOf_test h
      refine ⟨p, op, a, b, ht, fun P => ?_⟩
      rw [ht] at hs
      constructor
      · rw [ht]; exact Join.comparisonTest_nil hs
      · intro f; rw [ht]; exact Join.mem_comparisonTest hs f,
    fun objs P hv o ho t ht => by
      have h := (validSpec_families (schemaOf objs) P).symm.trans hv
      simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
      exact h.1.1.2 t (mem_tests.mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨o, ho, ht⟩)))))))),
    Join.deriveFrom_joined, Join.comparison_rows, fun _ _ _ _ _ _ ho hc h hh => comparison_checked ho hc h hh,
    Bootstrap.opNamed_opText⟩

/-- AREST's addition of process modeling, its forecast (Forecast), over a process that does not loop: for any weight on
its transitions, an estimate of cost or of latency such as the metamodel gives each Transition, a status's forecast is
the largest, over the transitions leaving it, of the transition's weight plus its target's forecast. That rule
introduces a value and reads itself along leads-to, so Lemma 1's hypothesis does not cover it; it holds all the same,
because its recursion descends along leads-to, which no status is reached again along. The rule has exactly one fixed
point, the forecast, reached within as many rounds as the machine has statuses, and it lies below every assignment the
rule cannot raise (forecast_fixed, fixed_unique, forecast_least): the rounds rise, and each value a round gives a status
is the weight of a path from it, one of finitely many (rounds_rise, rounds_mem_cands). The forecast is the weight of the
heaviest path to a status no transition leaves: some such path weighs exactly that, no path weighs more, and it is the
least bound on those paths' weights (forecast_eq_heaviest, forecast_attained, path_le_forecast, forecast_least_bound);
and Lemma 1's least model of the facts that a path from a status weighs a value holds exactly the weights of the paths,
the forecast the largest it holds of the status (weighs_iff, forecast_eq_weighs). So a run each of whose transitions
costs or takes at most its estimate totals at most the forecast from where it starts (run_sound); a path's weight and
the forecast where it ends total at most the forecast where it starts (through), so a run totals at most what it has
spent plus the forecast where it stands (run_through); and forecasts compose, a status's stay in its sub-machine weighed
as the sub-machine's forecast (nested_sound). -/
def ProcessForecast (N : Forecast.Machine String) : Prop :=
  ∀ w : Forecast.Trans String → Nat,
    (∀ s, Forecast.step N w (Forecast.forecast N w) s = Forecast.forecast N w s) ∧
    (∀ g : String → Nat, (∀ s, Forecast.step N w g s = g s) → ∀ s, g s = Forecast.forecast N w s) ∧
    (∀ g : String → Nat, (∀ s, Forecast.step N w g s ≤ g s) → ∀ s, Forecast.forecast N w s ≤ g s) ∧
    (∀ n s, Forecast.rounds N w n s ≤ Forecast.rounds N w (n + 1) s) ∧
    (∀ n, ∀ s ∈ N.statuses, (s, Forecast.rounds N w n s) ∈ Forecast.cands N w) ∧
    (∀ s, Forecast.forecast N w s = Forecast.heaviest N w s) ∧
    (∀ s, ∃ ts, Forecast.IsPath N s ts ∧ Forecast.outs N (Forecast.endOf s ts) = [] ∧
      Forecast.total w ts = Forecast.forecast N w s) ∧
    (∀ s ts, Forecast.IsPath N s ts → Forecast.total w ts ≤ Forecast.forecast N w s) ∧
    (∀ s b, (∀ ts, Forecast.IsPath N s ts → Forecast.outs N (Forecast.endOf s ts) = [] → Forecast.total w ts ≤ b) →
      Forecast.forecast N w s ≤ b) ∧
    (∀ s v, (s, v) ∈ Forecast.weighs N w ↔ s ∈ N.statuses ∧ ∃ ts, Forecast.IsPath N s ts ∧ Forecast.total w ts = v) ∧
    (∀ s ∈ N.statuses,
      Forecast.forecast N w s = Forecast.maxBy Prod.snd ((Forecast.weighs N w).filter fun x => decide (x.1 = s))) ∧
    (∀ s (r : Forecast.Run String), Forecast.IsPath N s (r.map Prod.fst) → Forecast.Within w r →
      Forecast.spent r ≤ Forecast.forecast N w s) ∧
    (∀ s p, Forecast.IsPath N s p →
      Forecast.total w p + Forecast.forecast N w (Forecast.endOf s p) ≤ Forecast.forecast N w s) ∧
    (∀ s (r₁ r₂ : Forecast.Run String), Forecast.IsPath N s ((r₁ ++ r₂).map Prod.fst) → Forecast.Within w (r₁ ++ r₂) →
      Forecast.spent (r₁ ++ r₂) ≤ Forecast.spent r₁ + Forecast.forecast N w (Forecast.endOf s (r₁.map Prod.fst))) ∧
    ∀ (sub : String → Forecast.Machine String × String) (v : Forecast.Trans String → Nat),
      (∀ u, Forecast.Closed (sub u).1 ∧ Forecast.Acyclic (sub u).1) →
      ∀ s (r₀ : Forecast.Run String) (r : Forecast.NestedRun String String),
        Forecast.IsPath (sub s).1 (sub s).2 (r₀.map Prod.fst) → Forecast.Within v r₀ →
        Forecast.IsPath N s (r.map Prod.fst) →
        (∀ x ∈ r, x.2.1 ≤ w x.1 ∧ Forecast.IsPath (sub x.1.dst).1 (sub x.1.dst).2 (x.2.2.map Prod.fst) ∧
          Forecast.Within v x.2.2) →
        Forecast.spent r₀ + Forecast.nestedSpent r ≤
          Forecast.subStay sub v s + Forecast.forecast N (Forecast.withStay w (Forecast.subStay sub v)) s

/-- CSDP's checks (Core.Csdp), decided over the readings and the facts they say. Step 1: each fact the readings say is
read, in the fact type its reading names and the order of the reading the fact type is declared in, or listed unread,
the facts read are typed on the readings' fact types, and a fact is read the same over the declared readings named once
for every fact (instanceOfIn), as the census reads them. Step 4: the arity check decides Halpin's n-1 rule: a
uniqueness spanning fewer than n-1 of a fact type's n roles splits every population of it on which it holds into the
join of its projections on two smaller role sets, and where the check fails over a schema, every typed population that
validates splits a fact type of it. The checks the app's step needs of the signature are decided: that it declares a
role at each position the mandatory constraints read, and that the rules derive facts of each fact type's arity. Steps 3
and 5: where the examples are consistent with the readings, they follow from the facts they enter, as AREST says it,
exactly where the app keeps every one; an example of a fact type no rule derives follows from them always, so only an
example of a derived fact type can fail to. Of AREST's additions, an objectification without a spanning uniqueness,
which Halpin's 2020 note rules out, is not atomic: every fact type attached to it, functional on it and populated as
NORMA populates it, splits, and where each uniqueness on it spans its roles, every such fact type passes the arity
check, so the restriction is exactly the arity check over the fact types attached; and the process check decides that a
state machine, as its facts define it, does not loop, so every run of it ends within as many transitions as it has
statuses, less one, and its forecast holds for any weight on its transitions (ProcessForecast); where a machine loops
along transitions of any positive weight, no assignment of values to its statuses is one the forecast's rule cannot
raise, which is what the check rules out (Forecast.no_closed_on_cycle). Step 2: booted from the readings with FILE
empty, the app's first step on the facts they say answers T exactly where the population check passes, where the facts
meet Theorem 1's hypotheses, and the next state runs the app again. -/
def CSDPChecks (reg : Reg) : Prop :=
  (∀ objs : List Verbalization.Obj, TypedOn (signatureOf objs) (factsOf objs) ∧
    ∀ r vs, Verbalization.Obj.fact r vs ∈ objs →
      (∃ f, instanceOf objs (.fact r vs) = some f ∧ f ∈ factsOf objs) ∨ Verbalization.Obj.fact r vs ∈ unreadOf objs) ∧
  (∀ (objs : List Verbalization.Obj) o,
    (instanceOfIn (Reader.of (namedOf objs) (altsOf objs) (subtypePairs objs)) o).map Prod.fst = instanceOf objs o) ∧
  (∀ (n : Nat) (K : List Nat), (∀ i ∈ K, i < n) → shortKey n K = true →
    ∃ A B : List Nat, (∃ j < n, j ∉ A) ∧ (∃ i < n, i ∉ B) ∧
      ∀ R : List (List String), (∀ x ∈ R, x.length = n) → UniqueOn K R → SplitsOn n R A B) ∧
  (∀ (fts : List FactType) (S : CSchema), keysInB fts S = true → arityB fts S = false →
    ∃ u ∈ S.ucs, ∃ ft, sigOf fts u.1 = some ft ∧ ∃ A B : List Nat, (∃ j < ft.arity, j ∉ A) ∧
      (∃ i < ft.arity, i ∉ B) ∧ ∀ P, TypedOn fts P → validSpec S P = true → SplitsOn ft.arity (ofType P u.1) A B) ∧
  (∀ (fts : List FactType) (B : List (String × Nat)), coversB fts B = true ↔ Covers fts B) ∧
  (∀ (fts : List FactType) (R : List Join.JRule), rulesTypedB fts R = true ↔ RulesTyped fts R) ∧
  (∀ (S : CSchema) (B : List Fact), consistentWith S B = true →
    (Finiteness.Sub B (AST.committedOf S [] B) ↔ followsFrom S B B = true)) ∧
  (∀ (S : CSchema) (B : List Fact) (f : Fact), f ∈ B → (∀ r ∈ S.lv, r.head ≠ f.1) →
    f ∈ modelSpec S (entered S.lv B)) ∧
  (∀ (fts : List FactType) (S : CSchema) (k : String) (ft : FactType), keysInB fts S = true → sigOf fts k = some ft →
    spanningB fts S k = false →
      ∃ u ∈ S.ucs, u.1 = k ∧ ∃ A B : List Nat, (∃ j < ft.arity + 1, j ∉ A) ∧ (∃ i < ft.arity + 1, i ∉ B) ∧
        ∀ P, TypedOn fts P → validSpec S P = true → ∀ G : List (List String × String),
          (∀ p ∈ G, p.1 ∈ ofType P k) → (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) →
            SplitsOn (ft.arity + 1) (flatObj G) A B) ∧
  (∀ (fts : List FactType) (S : CSchema) (k : String) (ft : FactType), sigOf fts k = some ft →
    spanningB fts S k = true → ∀ u ∈ S.ucs, u.1 = k → shortKey (ft.arity + 1) u.2 = false) ∧
  (∀ (M : Machine) (P : List Fact), (Forecast.acyclicB (processOf M P) = true ↔ Forecast.Acyclic (processOf M P)) ∧
    (Forecast.acyclicB (processOf M P) = true → ∀ s ts, Forecast.IsPath (processOf M P) s ts → ts ≠ [] →
      ts.length < (processOf M P).statuses.length) ∧
    (Forecast.acyclicB (processOf M P) = true → ProcessForecast (processOf M P)) ∧
    ∀ (w : Forecast.Trans String → Nat) s ts, Forecast.IsPath (processOf M P) s ts → Forecast.endOf s ts = s →
      0 < Forecast.total w ts → ∀ g : String → Nat, ¬ ∀ s, Forecast.step (processOf M P) w g s ≤ g s) ∧
  ∀ objs : List Verbalization.Obj, coversB (signatureOf objs) (schemaOf objs).mcPos = true →
    VerdictsFit (schemaOf objs) (modelSpec (schemaOf objs) (entered (schemaOf objs).lv ([] ++ factsOf objs))) →
    answersSpec (schemaOf objs) (entered (schemaOf objs).lv ([] ++ factsOf objs)) = true →
    ∃ l, AST.step reg (.q (AST.appCells (schemaOf objs) (signatureOf objs) []).toArray) (popObj (factsOf objs)).toV =
      ((if popCheck objs then T else F).toV, .q l.toArray) ∧ AST.Runs (schemaOf objs) (signatureOf objs) l

/-- AREST's inference verbalization over a schema with no aggregate whose rules deny nothing, the rules read as ground
clauses over any candidates U holding those of the facts in question (Core.Ground): "follows from" and "is consistent
with", as AREST says them of the schema (Core.Csdp), are Explain's relations over the rules' clauses, the check being
the schema's validation (followsFrom_ground, consistentWith_ground), so the explanations Explain decides are the app's.
Facts posited by abduction, and rules that deny nothing posited by induction, that explain the observations over a
background make every observation follow, in a closure the schema's validation passes (explainsF_ground,
explainsR_ground); positing more facts, or adopting more rules, takes no conclusion away (follows_mono_posits,
follows_mono_rules); the background, the population without the observations' facts, lies in the population and holds
no observed fact (background_sub, background_excludes); a fact follows from a background with facts supposed exactly
where working back from it through the rules, over what the background alone derives, reaches some of those facts and no
others, so every least set of facts it follows from is reached so (follows_iff_backward); and of candidate clauses, the
one selected explains, costs no more than any candidate that explains, by the facts of the target it derives that were
not observed, and once adopted makes the observations follow by deduction; none is selected exactly when none explains;
and one that explains at no cost derives of the target exactly what was observed (select_sound, select_minimal,
learned_follows, select_none, exact_of_cost_zero). An inference is a rule's clause whose body's facts are in the model,
so the body, the clause and the head are asserted together, "p, therefore q": what it concludes is in the model, every
fact of the model is a base fact or what an inference concludes, and a clause alone asserts nothing, the model over base
facts that lack a fact of its body being those facts (inference_concludes, base_or_inferred,
implication_asserts_nothing). -/
def Explanation (S : CSchema) : Prop :=
  S.aggs = [] → (∀ r ∈ S.rules, Join.Positive r) → ∀ U : List Fact,
    (∀ B O, Finiteness.Sub (cand S.rules (entered S.rules B)) U →
      followsFrom S B O = Explain.followsFrom U (groundOn U S.rules) (entered S.rules B) O ∧
      consistentWith S B = Explain.consistentWith U (validSpec S) (groundOn U S.rules) (entered S.rules B)) ∧
    (∀ B H O, Finiteness.Sub (cand S.rules (B ++ H)) U →
      Explain.explainsF U (validSpec S) (groundOn U S.rules) B H O = true →
      Finiteness.Sub O (closeSpec S.rules (B ++ H)) ∧ validSpec S (closeSpec S.rules (B ++ H)) = true) ∧
    (∀ (C : List Join.JRule) B O, (∀ r ∈ C, Join.Positive r) → Finiteness.Sub (cand (S.rules ++ C) B) U →
      Explain.explainsR U (validSpec S) (groundOn U S.rules) B (groundOn U C) O = true →
      Finiteness.Sub O (closeSpec (S.rules ++ C) B) ∧ validSpec S (closeSpec (S.rules ++ C) B) = true) ∧
    (∀ B H H' O, Finiteness.Sub (B ++ H') U → Finiteness.Sub H H' →
      Explain.followsFrom U (groundOn U S.rules) (B ++ H) O = true →
      Explain.followsFrom U (groundOn U S.rules) (B ++ H') O = true) ∧
    (∀ (C : List Join.JRule) B O, Finiteness.Sub B U → Explain.followsFrom U (groundOn U S.rules) B O = true →
      Explain.followsFrom U (groundOn U (S.rules ++ C)) B O = true) ∧
    (∀ P O : List Fact, Finiteness.Sub (Explain.background P O) P ∧ ∀ o ∈ O, o ∉ Explain.background P O) ∧
    (∀ B H (w : Fact), Finiteness.Sub (cand S.rules (B ++ H)) U →
      (w ∈ closeSpec S.rules (B ++ H) ↔ ∃ H', Finiteness.Sub H' H ∧
        Explain.Backward U (groundOn U S.rules) (Incremental.model U (groundOn U S.rules) B) w H')) ∧
    (∀ B (target : Fact → Bool) O (cands : List (List (Incremental.Clause Fact))),
      (∀ C, Explain.select U (validSpec S) (groundOn U S.rules) B target O cands = some C →
        C ∈ cands ∧ Explain.explainsR U (validSpec S) (groundOn U S.rules) B C O = true ∧
        (∀ C' ∈ cands, Explain.explainsR U (validSpec S) (groundOn U S.rules) B C' O = true →
          Explain.cost U (groundOn U S.rules) B target O C ≤ Explain.cost U (groundOn U S.rules) B target O C') ∧
        Explain.followsFrom U (groundOn U S.rules ++ C) B O = true) ∧
      (Explain.select U (validSpec S) (groundOn U S.rules) B target O cands = none ↔
        ∀ C ∈ cands, Explain.explainsR U (validSpec S) (groundOn U S.rules) B C O = false) ∧
      ∀ C, Explain.explainsR U (validSpec S) (groundOn U S.rules) B C O = true →
        Explain.cost U (groundOn U S.rules) B target O C = 0 →
        Finiteness.Sub O (Incremental.model U (groundOn U S.rules ++ C) B) ∧
        ∀ x ∈ Incremental.model U (groundOn U S.rules ++ C) B, target x = true → x ∈ O) ∧
    ∀ B, Finiteness.Sub B U →
      (∀ c, Explain.Inference U (groundOn U S.rules) B c → c.head ∈ Incremental.model U (groundOn U S.rules) B) ∧
      (∀ x ∈ Incremental.model U (groundOn U S.rules) B,
        x ∈ B ∨ ∃ c, Explain.Inference U (groundOn U S.rules) B c ∧ c.head = x) ∧
      ∀ c : Incremental.Clause Fact, (∃ b ∈ c.body, b ∉ B) → Finiteness.Sub (Incremental.model U [c] B) B

/-- CSDP: the app is designed as readings, and its design is facts. The conceptual schema design procedure writes an app
as readings, each an elementary fact, and the metamodel runs it as the machine CSDP, which is not stated here; the
checks closing its steps are stated, decided over the readings and the facts they say (CSDPChecks). The parser parses
the readings into sentences, each read back from its primary reading as itself, and the schema the sentences give is
accepted as itself (Proposition 1). The census reads with the vocabulary's segmentation, its declared nouns matched
longest first (Verbalization's Part C), which meets a segmentation's laws, so this holds of the readings as the census
reads them. Each alethic uniqueness, mandatory and combination sentence and each alethic rule bound to its variables or
over bare nouns whose two said antecedents chain, said in readings that name fact types, a bound rule's antecedents
comparing values besides, and constraining a binary one or deriving one, gives the schema the constraint or rule it says
on the roles its nouns name, or of a frequency the uniqueness or mandatory Core.Readings says it implies. The exceptions
are a mandatory whose noun and its subtypes play no role of a fact type declared asserted,
a combination whose nouns are not its reading's, and a rule whose consequent is not
declared derived only, whose join the core's round does not run, that denies a fact type a sentence declares derived, or
that derives no value at a position a mandatory constraint reads of its fact type. A bound rule whose consequent's fact
type is declared asserted only gives the schema its test instead, and an equality its converse's tests besides, where
the core checks them, and a value sentence that lists a value, where its noun's value sentences agree, the literal
relation it states and a test of each role of an asserted binary fact type its noun plays, and a ring sentence of a kind
a join tests, said in a binary reading of one noun that names a fact type, its kind's tests of that fact type; and the
schema holds only the constraints, rules, tests and literal relations the sentences give it, the sentences Core.Readings
lists as not compiled giving it nothing. A schema is facts, and every well-formed one whose rules are stratified is
accepted as itself. Definition 2's two families are stated with their violations, the schema's uniqueness and mandatory
constraints among the counts, and the value comparison constraint with its meaning, its sentence and its cost
(ValueComparisons). Of Lemma 1's hypotheses of the rules, stratification is decided as the paper's
reachability query decides it, and the others hold by construction (Corollary 1). A change, the procedure run again over
a running app, is an extension, which admission checks and, admitted, is an accepted schema again (Corollary 6). Of
AREST's additions, "follows from" and "is consistent with" are Explain's relations over the schema's rules read as
ground clauses, so its abduction and induction are of the app (Explanation). Every constraint, rule and aggregate the schema or
the deontic schema holds is given by one of the sentences, and a compile names each constraint or rule that gives
nothing (Contribution). It names, too, each uniqueness and each objectified fact type that fails the checks of the
design (Audit). -/
def DesignedByCSDP (reg : Reg) : Prop :=
  (∀ Sg, ReadingsCanonical Sg) ∧ (∀ V, ReadingsCanonical (Verbalization.vocabulary V)) ∧ SchemaIsFacts ∧
    ConstraintFamilies ∧ ValueComparisons ∧ HypothesesQueried reg ∧
    (∀ (Q : List Fact) (S : CSchema), readC? Q = some S → ExtensionClosed reg S ∧ Explanation S) ∧ CSDPChecks reg ∧
      Contribution.Given ∧ Contribution.Fast ∧ Audit.Given ∧ Apart.Introduces

/-! ### RMAP: each entity its own cell, and the app's functional fact types rank its entity types -/

/-- Corollary 3 (The view hierarchy), of the app the readings compile to (schemaOf). A sentence
`Each f pred at most one g`, or `For each f, at most one g pred that f`, a uniqueness constraint spanning the role f
plays in a binary fact type alone, said in any reading that names the fact type, the one it is declared in or an
alternate, makes f a child of g (child_of_sentence, child_of_forEach, childOfR). The schema holds that constraint, on
one of the fact type's two roles (functional_uc, functional_lt), whose noun is f, the other's being g, as the fact type
is declared (functional_nouns), so over every population that validates, as every population the app commits does, the
fact type maps each f to at most one g (functional_one); on a fact type's first role, whose facts are pairs, that one is
the value second reads off it, as the app's machine reads an entity's stored status and a transition's event and target.
Conversely every uniqueness constraint the schema holds on one role alone is such a sentence's (uc_functional). Iterated
removal of parentless entity types (Admissibility.ranks) ranks every entity type the readings declare within as many
rounds as there are such types, a type's parent ranked below it, or both at the rank where removal stalls on a cycle of
the child relation. -/
def ViewHierarchy : Prop :=
  ∀ objs : List Verbalization.Obj,
    (∀ (q : Verbalization.Quant) (a p adj b t : Verbalization.Words) (k : String) (pq : Option (List Nat × List Nat)),
      Verbalization.Obj.quantified q a p adj b t ∈ objs → uniqQ q = true →
        Join.resolve objs (qReading a p adj b t) = some (k, pq) →
          ∃ j, firstRole (Join.resolve objs (qReading a p adj b t)) = some (k, j) ∧ (k, j, a, b) ∈ functionalsOf objs ∧
            childOfR objs a b = true) ∧
    (∀ (xs : List Verbalization.Words) (x : Verbalization.Words) (a : Verbalization.Atom) (i : Nat)
      (b : Verbalization.Q) (k : String) (pq : Option (List Nat × List Nat)),
      Verbalization.Obj.forEach xs x a ∈ objs → spanOf a = some (i, b) → uniqB b = true →
        Join.resolve objs a.r = some (k, pq) →
          ∃ j, roleAt (Join.resolve objs a.r) i = some (k, j) ∧
            (k, j, nounAt a.r i, nounAt a.r (1 - i)) ∈ functionalsOf objs ∧
              childOfR objs (nounAt a.r i) (nounAt a.r (1 - i)) = true) ∧
    (∀ (k : String) (j : Nat) (a b : Verbalization.Words), (k, j, a, b) ∈ functionalsOf objs →
      (k, [j]) ∈ (schemaOf objs).ucs ∧ j < 2 ∧ (∃ prim, ftKey objs prim = some k ∧ Join.nounsOf prim = atRole j a b) ∧
        ∀ M : List Fact, validSpec (schemaOf objs) M = true →
          (∀ x y y', atRole j x y ∈ ofType M k → atRole j x y' ∈ ofType M k → y' = y) ∧
          (j = 0 → Binary M k → ∀ x y, [x, y] ∈ ofType M k → second M k x = some y)) ∧
    (∀ (k : String) (j : Nat), (k, [j]) ∈ (schemaOf objs).ucs → ∃ a b, (k, j, a, b) ∈ functionalsOf objs) ∧
    (∀ t ∈ entityTypesOf objs, ∃ kt st,
      (t, kt, st) ∈ Admissibility.ranks (childOfR objs) (entityTypesOf objs).length 0 (entityTypesOf objs)) ∧
    ∀ t kt st, (t, kt, st) ∈ Admissibility.ranks (childOfR objs) (entityTypesOf objs).length 0 (entityTypesOf objs) →
      ∀ g ∈ entityTypesOf objs, childOfR objs t g = true → ∀ kg sg,
        (g, kg, sg) ∈ Admissibility.ranks (childOfR objs) (entityTypesOf objs).length 0 (entityTypesOf objs) →
          kg < kt ∨ (kg = kt ∧ st = true ∧ sg = true)

/-- The relational map, Halpin's Rmap steps 0 to 2 (Core.Rmap), of any grouping of the declared fact types that keeps
rules 1 and 2, Halpin's default among them (halpin_admissible). A type declared with a reference scheme of its own has
its own table, and an absorbed subtype whose chain ends is in its supertype's table. A fact has a cell exactly where its
fact type is declared and it has as many values as the reading has nouns, so a population of declared fact types is
typed on the readings' fact types (signatureOf) exactly where each of its facts has a cell; a fact of a unary, or of a
binary with one functional role, is in its entity's cell, the fact's value at that role; a cell of an object type's
table is keyed by one entity, the fact's value at the role it is grouped on, in the table of the top of that role's
noun; and a binary fact type grouped on a role gives that role's table a column for the other's player, the view
hierarchy's child relation. The store the map makes of a population holds each cell once, every such fact of the
population in exactly one cell, and facts of the population alone; and over every population that validates, as every
population the app commits does, a cell holds at most one fact of each fact type: it is one row. Where a platform
bounds a table's columns, the map keeps each object type's table within them (place): it follows the subtype pairs it is
given, short of those that would make a table wider, whose subtypes have tables of their own, it follows each pair the
readings say is absorbed, and no object type's table takes more. Where any subtype may be separated, separating them
(narrow) leaves a table within the bound, but for the fact types of its own type alone. A grouping kept within them (capped) groups a fact type
where the grouping it keeps does, or gives it a table of its own. -/
def RmapCells : Prop :=
  ∀ objs : List Verbalization.Obj,
    Admissible objs (halpinGrouping objs) ∧
    (∀ t ∈ schemedTypesOf objs, topOf objs t = t) ∧
    (∀ a b, (absorbPairs objs).lookup a = some b → (absorbPairs objs).lookup (topOf objs a) = none →
      topOf objs a = topOf objs b) ∧
    (∀ (w : Nat) (g : Grouping) (fts : List (String × List Verbalization.Words)),
      (∀ k ns j, capped w (topOf objs) g fts k ns = some j → g k ns = some j) ∧
      ∀ T, ((placedIn (topOf objs) (capped w (topOf objs) g fts) fts).filter (·.1 == T)).length ≤ w) ∧
    (∀ (w : Nat) (U : List (String × List Nat)) (Mn : List (String × Nat))
      (fts : List (String × List Verbalization.Words)) (kept sps : List (Verbalization.Words × Verbalization.Words)),
      (∀ p, (p ∈ (place w U Mn fts kept sps).parents → p ∈ sps) ∧
        (p ∈ sps → p ∈ kept → p ∈ (place w U Mn fts kept sps).parents)) ∧
      ∀ T, let p := place w U Mn fts kept sps
        ((placedIn p.top (p.group U Mn) fts).filter (·.1 == T)).length ≤ w) ∧
    (∀ (w : Nat) (own : Verbalization.Words → Nat) (free : Verbalization.Words → Bool), (∀ a, free a = true) →
      ∀ (kids : Verbalization.Words → List Verbalization.Words) (n : Nat) (t : Verbalization.Words),
        (narrow w own free kids n t).1 ≤ max w (own t)) ∧
    ∀ g, Admissible objs g →
      (∀ prim ∈ declared objs, ∀ f : Fact, ftKey objs prim = some f.1 →
        f.2.length = (Join.nounsOf prim).length → (cellOf objs g f).isSome = true) ∧
      (∀ f c, cellOf objs g f = some c →
        ∃ prim ∈ declared objs, ftKey objs prim = some f.1 ∧ f.2.length = (Join.nounsOf prim).length) ∧
      (∀ M : List Fact, (∀ f ∈ M, ∃ prim ∈ declared objs, ftKey objs prim = some f.1) →
        (TypedOn (signatureOf objs) M ↔ ∀ f ∈ M, (cellOf objs g f).isSome = true)) ∧
      (∀ prim ∈ declared objs, ∀ (f : Fact) (j : Nat), ftKey objs prim = some f.1 →
        f.2.length = (Join.nounsOf prim).length → (Join.nounsOf prim).length ≤ 2 →
          functional (schemaOf objs).ucs f.1 (Join.nounsOf prim) j = true →
            (∀ i, functional (schemaOf objs).ucs f.1 (Join.nounsOf prim) i = true → i = j) →
              ∃ n e, (Join.nounsOf prim)[j]? = some n ∧ f.2[j]? = some e ∧
                cellOf objs g f = some (.object (topOf objs n), [e])) ∧
      (∀ f t ks, cellOf objs g f = some (.object t, ks) → ∃ prim j n e, prim ∈ declared objs ∧
        ftKey objs prim = some f.1 ∧ g f.1 (Join.nounsOf prim) = some j ∧ (Join.nounsOf prim)[j]? = some n ∧
          t = topOf objs n ∧ f.2[j]? = some e ∧ ks = [e]) ∧
      (∀ prim k a b j, ftKey objs prim = some k → Join.nounsOf prim = [a, b] → g k [a, b] = some j →
        ∃ c d, [a, b] = atRole j c d ∧ childOfR objs c d = true) ∧
      ∀ M : List Fact, ((cellsOf objs g M).map (·.1)).Nodup ∧
        (∀ f ∈ M, ∀ c, cellOf objs g f = some c → ∃ x ∈ cellsOf objs g M, x.1 = c ∧ f ∈ x.2) ∧
        (∀ x ∈ cellsOf objs g M, ∀ f ∈ x.2, f ∈ M ∧ cellOf objs g f = some x.1) ∧
        (∀ x ∈ cellsOf objs g M, ∀ y ∈ cellsOf objs g M, ∀ f, f ∈ x.2 → f ∈ y.2 → x = y) ∧
        (validSpec (schemaOf objs) M = true →
          ∀ x ∈ cellsOf objs g M, ∀ f ∈ x.2, ∀ f' ∈ x.2, f.1 = f'.1 → f = f')

/-- The relational map's tables read with the schema's uniqueness constraints, the dependencies it declares (Core.Csdp).
Over every population that validates, as every population the app commits does, each uniqueness the schema holds on
roles its fact type has is a key of the table the fact type maps to: two rows holding facts of the fact type that agree
on its roles are one row, so every dependency the schema declares has a key of its table on its left. Under the arity
check, a separate table's key spans all of its fact type's roles but one at most, so no column outside it depends on
another. Halpin's map of elementary fact types is in fifth normal form; that the fact types are elementary is the
modeler's, past the arity check, and a dependency the schema does not declare is not seen. -/
def RmapKeys : Prop :=
  (∀ (objs : List Verbalization.Obj) (g : Grouping) (M : List Fact), validSpec (schemaOf objs) M = true →
    keysInB (signatureOf objs) (schemaOf objs) = true → ∀ u ∈ (schemaOf objs).ucs,
      ∀ x ∈ cellsOf objs g M, ∀ y ∈ cellsOf objs g M, ∀ f ∈ x.2, ∀ f' ∈ y.2, f.1 = u.1 → f'.1 = u.1 →
        Agree u.2 f.2 f'.2 → x = y) ∧
  ∀ (fts : List FactType) (S : CSchema), arityB fts S = true → ∀ k ft, sigOf fts k = some ft →
    ∀ ks, ownKey S.ucs k ft.arity = some ks → ((List.range ft.arity).filter fun i => !ks.contains i).length ≤ 1

/-- What a schema change asks of storage (Core.Storage, LambdaHost.RmapCost). The relational map's tables are listed
once each, with their columns, and a fact's cell is in the table its fact type's entry names, which the map lists with
every column of the entry: grouped on a role, one column of the table of the top of that role's noun, the fact type at
that role; grouped on none, a table of the fact type's own, a column for each role. A change of schema is installed by
creating the tables the old map lacks and adding the columns its tables lack: applied to storage holding the old map's
tables, that leaves each table of the new map holding exactly its columns and those it held, and every other table as
it was, so an extension whose map keeps each of the old map's tables with its columns is installed exactly, and one that
moves a column leaves it where it was, for a migration to remove. What a table asks depends only on the old map's entry
of its name, a table the old map holds with every column asks nothing, and the change costs a host its cost for each
table created and each column added. Exhibited over a scenario at the grain of fact types and the roles their
uniqueness spans, two entity types each with two functional fact types and then a many-to-many fact type between them:
the five operations it asks, declaring the second entity type asking the same whether or not the first was declared,
and a host's runtime, its time per application times the applications plus those operations at its cost and the
declaration rows the reader writes. -/
def RmapExtension : Prop :=
  (∀ (objs : List Verbalization.Obj) (g : Grouping), ((tablesOf objs g).map (·.1)).Nodup) ∧
  (∀ (objs : List Verbalization.Obj) (g : Grouping) (f : Fact) (c : Table × List String), cellOf objs g f = some c →
    ∃ prim ∈ declared objs, ftKey objs prim = some f.1 ∧ ∃ cs, entryOf objs g f.1 (Join.nounsOf prim) = some (c.1, cs) ∧
      ∃ cols, (c.1, cols) ∈ tablesOf objs g ∧ ∀ x ∈ cs, x ∈ cols) ∧
  (∀ (objs objs' : List Verbalization.Obj) (g g' : Grouping),
    (∀ p ∈ tablesOf objs' g', ∃ cs, RmapCost.lookup ((RmapCost.ops (tablesOf objs g) (tablesOf objs' g')).foldl
        RmapCost.applyOp (tablesOf objs g)) p.1 = some cs ∧
      ∀ c, c ∈ cs ↔ c ∈ p.2 ∨ ∃ oc, RmapCost.lookup (tablesOf objs g) p.1 = some oc ∧ c ∈ oc) ∧
    ∀ t, t ∉ (tablesOf objs' g').map (·.1) → RmapCost.lookup ((RmapCost.ops (tablesOf objs g)
      (tablesOf objs' g')).foldl RmapCost.applyOp (tablesOf objs g)) t = RmapCost.lookup (tablesOf objs g) t) ∧
  (∀ (objs objs' : List Verbalization.Obj) (g g' : Grouping),
    (∀ p ∈ tablesOf objs g, ∃ cs, (p.1, cs) ∈ tablesOf objs' g' ∧ ∀ c ∈ p.2, c ∈ cs) → ∀ t : Table,
      (RmapCost.lookup (tablesOf objs' g') t = none → RmapCost.lookup ((RmapCost.ops (tablesOf objs g)
        (tablesOf objs' g')).foldl RmapCost.applyOp (tablesOf objs g)) t = none) ∧
      ∀ cs', RmapCost.lookup (tablesOf objs' g') t = some cs' → ∃ cs, RmapCost.lookup ((RmapCost.ops
        (tablesOf objs g) (tablesOf objs' g')).foldl RmapCost.applyOp (tablesOf objs g)) t = some cs ∧
        ∀ c, c ∈ cs ↔ c ∈ cs') ∧
  (∀ old old' new : List (Table × List (String × Nat)),
    (∀ p ∈ new, RmapCost.lookup old p.1 = RmapCost.lookup old' p.1) → RmapCost.ops old new = RmapCost.ops old' new) ∧
  (∀ (old : List (Table × List (String × Nat))) (p : Table × List (String × Nat)) (oc : List (String × Nat)),
    RmapCost.lookup old p.1 = some oc → (∀ c ∈ p.2, c ∈ oc) → RmapCost.relOps old p = []) ∧
  (∀ (cCreate : Nat → Nat) (cPlace : Nat) (old new : List (Table × List (String × Nat))),
    ((RmapCost.ops old new).map (RmapCost.opCost cCreate cPlace)).sum =
      (new.map (RmapCost.relCost cCreate cPlace old)).sum) ∧
  (RmapCost.scenarioOps = [.createRelation "A" ["id", "a1"], .addPlace "A" "a2", .createRelation "B" ["id", "b1"],
      .addPlace "B" "b2", .createRelation "AB" ["A", "B"]] ∧
    RmapCost.ops (RmapCost.rmap RmapCost.s2) (RmapCost.rmap RmapCost.s3) =
      RmapCost.ops (RmapCost.rmap RmapCost.s0)
        (RmapCost.rmap (RmapCost.declare RmapCost.s0 "B" (RmapCost.has "B" "b1"))) ∧
    RmapCost.ops (RmapCost.rmap RmapCost.s3) (RmapCost.rmap RmapCost.s4) =
      RmapCost.ops (RmapCost.rmap (RmapCost.declare RmapCost.s0 "B" (RmapCost.has "B" "b1")))
        (RmapCost.rmap
          (RmapCost.addFact (RmapCost.declare RmapCost.s0 "B" (RmapCost.has "B" "b1")) (RmapCost.has "B" "b2"))) ∧
    ∀ (y x : Nat) (cCreate : Nat → Nat) (cPlace cRow kE kF : Nat),
      RmapCost.runtime y x cCreate cPlace cRow kE kF = y * x + 3 * cCreate 2 + 2 * cPlace + (2 * kE + 5 * kF) * cRow)

/-- The store as SQLite holds it (Core.Sql). Under a grouping that groups only unaries and binaries, as Halpin's
default does, each fact of a declared fact type puts a value in a cell of an object type's table, at the row its key
names and its fact type's column, or a row of its fact type's own table, and each fact type's statements read, put and
drop facts as those cells and rows. Read back from the puts of a population, a fact type's rows are the population's;
putting a write's facts, each in turn, over the store of a population whose puts and theirs are apart, as they are where
the population and those facts validate under a grouping that keeps the rules, leaves the store of both; and dropping
facts leaves the store of the population's other facts. Of instance-of the population stored holds only the types that
play a thing's roles and those a sentence states: what follows from these rows by the subtype links (Core.Membership) is
read back as it is of the population, closed under the links, and nothing less is. -/
def RmapStore : Prop :=
  (∀ (objs : List Verbalization.Obj) k ns j, halpinGrouping objs k ns = some j → ns.length ≤ 2) ∧
  (∀ (objs : List Verbalization.Obj) (g : Grouping), (∀ k ns j, g k ns = some j → ns.length ≤ 2) →
    ∀ M : List Fact, (∀ f ∈ M, (Sql.putOf objs g f).isSome) →
      ∀ k row, row ∈ Sql.readOf objs g k (Sql.storeOf objs g M) ↔ (k, row) ∈ M) ∧
  (∀ (objs : List Verbalization.Obj) (g : Grouping) (M A : List Fact), Sql.Apart (Sql.storeOf objs g (M ++ A)) →
    ∀ x, x ∈ (Sql.storeOf objs g A).foldl Sql.apply (Sql.storeOf objs g M) ↔ x ∈ Sql.storeOf objs g (M ++ A)) ∧
  (∀ (objs : List Verbalization.Obj) (g : Grouping), (∀ k ns j, g k ns = some j → ns.length ≤ 2) →
    ∀ (M R : List Fact) x, x ∈ (Sql.storeOf objs g R).foldl Sql.dropP (Sql.storeOf objs g M) ↔
      x ∈ Sql.storeOf objs g (M.filter fun f => !decide (f ∈ R))) ∧
  (∀ (objs : List Verbalization.Obj) (g : Grouping), (∀ k ns j, g k ns = some j → ns.length ≤ 2) →
    ∀ M : List Fact, (∀ f ∈ M, (Sql.putOf objs g f).isSome) →
      ∀ (ik : String) (up : Membership.Links), up.whole = true → (∀ f ∈ sliceOf M ik, f.2.length = 2) →
        let answered := fun x u =>
          (ik, [x, u]) ∈ Membership.follow ik ik up ((Sql.readOf objs g ik (Sql.storeOf objs g M)).map (ik, ·))
        (∀ x u, answered x u ↔ ∃ t, (ik, [x, t]) ∈ M ∧ (u = t ∨ u ∈ Membership.above up t)) ∧
        (∀ x u, answered x u → ∀ v ∈ Membership.above up u, answered x v) ∧
        ∀ Q : String → String → Prop, (∀ x t, (ik, [x, t]) ∈ M → Q x t) →
          (∀ x t, Q x t → ∀ u ∈ Membership.above up t, Q x u) → ∀ x u, answered x u → Q x u) ∧
  ∀ (objs : List Verbalization.Obj) (g : Grouping), Admissible objs g → ∀ M : List Fact,
    validSpec (schemaOf objs) M = true → Sql.Apart (Sql.storeOf objs g M)

open Verbalization (independence independentFact independentOf primitiveNouns withoutIndependence) in
/-- Step 3 distinguishes a declaration of collective optionality from a requirement to play some role.
Both spellings of independence select the same object type, regardless of the order of declarations.
Resolve these declarations before grouping, so a declaration cannot supply a functional role of its own.
Each additional reference table contains one row per instance of its type, including instances with no other facts, and
those that are an instance of it because they are one of a subtype (Core.Membership.follow).
Where a disjunctive mandatory applies, its test passes exactly when every typed instance is filed under a selected
direct subtype or plays a selected fact role. -/
def RmapIndependence : Prop :=
  (∀ controls primaries asserted mandatory,
    let ps := Bootstrap.participation controls primaries asserted mandatory
    let candidates := Bootstrap.participationCandidates controls primaries asserted mandatory
    ps.explicit = candidates.explicit ∧
    ∀ n rs subs, (n, rs, subs) ∈ ps.implied ↔
      (n, rs, subs) ∈ candidates.implied ∧ (Bootstrap.independent, [n]) ∉ controls) ∧
  (∀ S n, Verbalization.wf S (independence n) = true →
    Verbalization.parse S (Verbalization.ws (n ++ ["is", "independent"])) = some (independence n)) ∧
  (∀ source : List Verbalization.Obj,
    let types := independentOf source
    let objs := withoutIndependence source
    (∀ n, n ∈ types ↔ n ∈ primitiveNouns source ∧
      ((n ≠ ["Object", "Type"] ∧ independence n ∈ source) ∨ independentFact n ∈ source)) ∧
    (∀ other, source.Perm other → ∀ n, n ∈ types ↔ n ∈ independentOf other) ∧
    withoutIndependence objs = objs ∧
    ∀ g, Admissible objs g →
      let top := topOf objs
      let fts := factTypesOf objs
      let refs := independentIn top g fts types
      refs.Nodup ∧
      (∀ t, t ∈ refs ↔ t ∈ types.map top ∧ String.join t ∉ groupedNamesIn top g fts ∧
        String.join t ∉ fts.map Prod.fst) ∧
      (∀ t ∈ types, String.join (top t) ∉ fts.map Prod.fst →
        (∀ k ns, (k, ns) ∈ fts → ∀ j n, ns[j]? = some n → functional (schemaOf objs).ucs k ns j = true →
          String.join (top n) ≠ String.join (top t)) → top t ∈ refs) ∧
      (∀ t ∈ refs, ∀ f ks, cellOf objs g f ≠ some (.object t, ks)) ∧
      ∀ ik own up P, (Membership.referenceRowsIn own up refs P).Nodup ∧
        ((∀ f ∈ sliceOf P own, f.2.length = 2) → ∀ t x, (t, x) ∈ Membership.referenceRowsIn own up refs P ↔
          t ∈ refs ∧ (ik, [x, " ".intercalate t]) ∈ Membership.follow ik own up P)) ∧
  ∀ ik noun cs subs,
    let q := participationTest ik noun cs subs
    (Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) }) ∧
    ∀ P, (∀ c ∈ cs, c.2.2 < c.2.1) → ((∀ f, f ∉ Join.derive P q) ↔ participationHolds P ik noun cs subs)

/-- RMAP: each entity its own cell, the row of facts depending on its key, and the app's functional fact types, the
map's foreign keys, rank its entity types. Halpin's relational mapping procedure, which the metamodel runs as the
machine Rmap, absorbs each subtype identified through its supertype into its top supertype, maps each fact type whose
uniqueness constraints are compound to a separate table, and groups the fact types with functional roles attached to one
object type into its table, keyed on its identifier; of any grouping that keeps those rules, each fact of a declared
fact type with as many values as its reading has nouns is in one cell, and a cell of a population the app commits is one
row (RmapCells); each uniqueness the schema holds is a key of the table its fact type maps to, and under the arity check
a separate table has one column outside its key at most (RmapKeys). Each fact type the readings make functional maps an
entity to at most one value over every population the app commits, and the references the map's columns make rank the
entity types the readings declare (Corollary 3). A schema change is installed in storage by creating the tables the old
map lacks and adding the columns its tables lack, which installs exactly an extension whose map keeps each of the old
map's tables with its columns (RmapExtension). The store's statements put, read and drop each fact as its cell or row,
and a population is read back whole from what they put (RmapStore). An independent type's reference table
retains its typed identifiers even when they play no fact roles (RmapIndependence). An instance is kept under the type
that plays its role, and its supertypes follow from the subtype links (Membership.Correct); a store with a row for each
supertype holds the same facts, so questions, checks, rules and defaults answer the same over both (RowsCorrect). The
schema that is answered for a database to make has the tables of the map, with their columns and their keys. -/
def MappedByRMAP : Prop :=
  RmapCells ∧ ViewHierarchy ∧ RmapKeys ∧ RmapExtension ∧ RmapStore ∧ RmapIndependence ∧ Membership.Correct ∧
    Serve.RowsCorrect ∧ ∀ (T : TableView.Types) (M : TableView.Map),
      (TableView.tables T M).map (fun t => (t.name, t.columns.map (·.name), t.key)) =
        Sql.tablesIn M.top M.own M.group M.keys M.fts ++ Bootstrap.referenceTables M.extra

/-! ### AST: the app runs as an applicative state transition system -/

/-- Lemma 1 (Finiteness), for the rules of an accepted schema, which are stratified (Corollary 1), over any population
P. The strata are in order: no rule of a stratum reads a fact type a later stratum's rule derives, and no stratum's
rules derive a fact type one of them denies; every rule is in one. Where every rule that derives facts of some fact
types derives pairs and P's facts of them are pairs, so are those of every round and of the strata closed in order; and
where every rule derives a value at each of some positions of the fact type it derives and P's facts hold one at each,
so do those. Of each stratum, every number n of rounds derives a set above P that lies below every set above P that a
round leaves as it is and that holds, of each fact type a rule of the stratum denies, only P's facts; and from the bound
the lemma counts from P's facts on (rounds), a round adds nothing to it. Closing the stratum, rounds until one adds
nothing (closeSpec), is above P, a round adds nothing to it, it lies below every such set, and it holds, of each fact
type a rule of the stratum denies, only P's facts, so it is one of those sets itself and the least; from the bound on,
it holds exactly the facts the rounds derive. That is Lemma 1 itself, of the stratum's round read as its operator over
the candidates (stepAtOp: a round that reads each denied fact type from P, inflationary, monotone, and kept among the
candidates): the closure is, as a set, the operator's least fixed point above P (Finiteness.lfp, by
Finiteness.lfp_spec), which |U| iterations reach as each round that adds a fact adds a candidate; the operator adds
nothing to it, and it lies below every set above P the operator adds nothing to. The rounds are fixed from the bound on
by the same count (iterSpec_fixed). The closure stays among the candidates (closeSpec_cand), which is why |U| rounds
bound it, and it is P followed by the facts it derives (closeN_prefix). Read as one rule over the candidates, each
denied fact type read from P (roundIn), the stratum's rules are also subset constraints, the paper's one sentence read
two ways: the closure violates none of them, and it lies below every population above P that violates none
(Finiteness.lfp_satisfies_subset and lfp_least_satisfying, over ruleOp, Finiteness.ofRule's operator of that rule, which
takes the round's steps from P on). Read as ground clauses over the candidates, each deriving a fact from a set of
candidates a rule derives it from, each denied fact type read from P (Core.Ground), the stratum's rules have the closure
as their least model above P, which their full install holds exactly (groundAt_isModel, model_groundAt), so
Incremental's results of a least model hold of it. The strata closed in order (stratSpec, each stratum closing what the
one before it leaves) are above P, a round of all the rules adds nothing to them, and they lie below every set above P
that a round leaves as it is and that holds, of each fact type a rule denies, no fact they lack: Lemma 1's stratified
least model of the rules above P. Each fact they hold is P's or of a fact type some rule derives (stratSpec_heads). An
aggregate stands in the strata as a rule that denies each leg of its join (CSchema.lv), so it lies above every fact type
it folds: the strata with their aggregates are in order, each stratum's rules and aggregates reading no fact type a
later stratum derives and its aggregates none its own rules derive (strataA, StrataAOK), and every rule and aggregate is
in one. Closing them in order, each stratum adding its aggregates' facts over what the strata below it closed and then
closing its rules (modelSpec), is above P, a round of the rules adds nothing to it, and it holds each aggregate's facts
over it; where the rules and aggregates derive pairs of some fact types and P's facts of them are pairs, so are its, and
where they derive a value at each of some positions and P's facts hold one at each, so do its; and with no aggregate it
is the stratified least model of the rules. An aggregate's fact holds the value its fold computes, which P need not
hold, so Lemma 1's candidates bound only a schema with no aggregate. -/
def DerivationFinite (S : CSchema) : Prop :=
  StrataOK (strata S.rules) ∧ (∀ r, r ∈ S.rules ↔ ∃ Rk ∈ strata S.rules, r ∈ Rk) ∧
  StrataAOK (strataA S) ∧ (∀ r, r ∈ S.rules ↔ ∃ p ∈ strataA S, r ∈ p.1) ∧
  (∀ a, a ∈ S.aggs ↔ ∃ p ∈ strataA S, a ∈ p.2) ∧
  ∀ P : List Fact,
    (∀ B : List String, RulesOn B S.rules → BinOn B P →
      (∀ n, BinOn B (iterSpec S.rules n P)) ∧ BinOn B (stratSpec S.rules P)) ∧
    (∀ B : List (String × Nat), RulesPos B S.rules → PosOn B P →
      (∀ n, PosOn B (iterSpec S.rules n P)) ∧ PosOn B (stratSpec S.rules P)) ∧
    (∀ Rk ∈ strata S.rules, Join.DeniedFixed Rk ∧
      (∀ n, Finiteness.Sub P (iterSpec Rk n P) ∧
        (∀ Q, Finiteness.Sub P Q → Join.DeniedIn Rk P Q → Finiteness.Sub (stepSpec Rk Q) Q →
          Finiteness.Sub (iterSpec Rk n P) Q) ∧
        (rounds Rk P ≤ n → Finiteness.Sub (stepSpec Rk (iterSpec Rk n P)) (iterSpec Rk n P))) ∧
      Finiteness.Sub P (closeSpec Rk P) ∧
      Finiteness.Sub (stepSpec Rk (closeSpec Rk P)) (closeSpec Rk P) ∧
      (∀ Q, Finiteness.Sub P Q → Join.DeniedIn Rk P Q → Finiteness.Sub (stepSpec Rk Q) Q →
        Finiteness.Sub (closeSpec Rk P) Q) ∧
      Join.DeniedIn Rk P (closeSpec Rk P) ∧
      (∀ n, rounds Rk P ≤ n → Same (closeSpec Rk P) (iterSpec Rk n P)) ∧
      Same (closeSpec Rk P) (Finiteness.lfp (stepAtOp Rk P) P) ∧
      Finiteness.Fixed (stepAtOp Rk P) (closeSpec Rk P) ∧
      (∀ Q, Finiteness.Sub P Q → Finiteness.Fixed (stepAtOp Rk P) Q → Finiteness.Sub (closeSpec Rk P) Q) ∧
      Finiteness.Sub (closeSpec Rk P) (cand Rk P) ∧ (∃ B, closeSpec Rk P = P ++ B) ∧
      Finiteness.subsetViolations (roundIn Rk P) (closeSpec Rk P) = [] ∧
      (∀ Q, Finiteness.Sub P Q → Finiteness.subsetViolations (roundIn Rk P) Q = [] →
        Finiteness.Sub (closeSpec Rk P) Q) ∧
      Incremental.IsModel (cand Rk P) (groundAt Rk P) P (closeSpec Rk P) ∧
      Incremental.Same (Incremental.model (cand Rk P) (groundAt Rk P) P) (closeSpec Rk P)) ∧
    stratSpec S.rules P = closeStrata (strata S.rules) P ∧
    (∀ x ∈ stratSpec S.rules P, x ∈ P ∨ ∃ r ∈ S.rules, x.1 = r.head) ∧
    Finiteness.Sub P (stratSpec S.rules P) ∧
    Finiteness.Sub (stepSpec S.rules (stratSpec S.rules P)) (stratSpec S.rules P) ∧
    (∀ Q, Finiteness.Sub P Q → Join.DeniedIn S.rules (stratSpec S.rules P) Q → Finiteness.Sub (stepSpec S.rules Q) Q →
      Finiteness.Sub (stratSpec S.rules P) Q) ∧
    modelSpec S P = closeStrataA (strataA S) P ∧
    Finiteness.Sub P (modelSpec S P) ∧
    Finiteness.Sub (stepSpec S.rules (modelSpec S P)) (modelSpec S P) ∧
    (∀ a ∈ S.aggs, Finiteness.Sub (a.derive (modelSpec S P)) (modelSpec S P)) ∧
    (∀ B : List String, RulesOn B S.rules → AggsOn B S.aggs → BinOn B P → BinOn B (modelSpec S P)) ∧
    (∀ B : List (String × Nat), RulesPos B S.rules → AggsPos B S.aggs → PosOn B P → PosOn B (modelSpec S P)) ∧
    (S.aggs = [] → modelSpec S P = stratSpec S.rules P)

/-- Theorem 1 (State-transfer semantics), over a population P and an input I whose facts hold a value at each position
the schema's mandatory constraints read. The app's create closes the entered facts of P and I, those of a fact type no
rule or aggregate derives and those a machine's step writes (stepHeads), stratum by stratum, each stratum's aggregates
by Backus's insert over a fold the mu's primitives answer and its rules by lambda's WHILE (createWV): a derived fact
type's facts are its rules' rows and its aggregates' groups, and storing them decides only when they are derived
(Halpin), so a fact a denial or a retraction falsifies is not kept. Run by lambda's own mu, create answers wherever each
fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts of the model and each external uniqueness's join
fewer rows than that over it (VerdictsFit), and each aggregate's fold answers on each of its groups (answersSpec): that
model with T where it validates, and P as it was with F otherwise. The model is Lemma 1's (DerivationFinite). With no
aggregate every fold answers, the model is the rules' stratified least model, and it holds the entered facts and at most
one more for each of Lemma 1's candidates they lack, so the bound on each fact type holds wherever those facts and the
candidates number fewer than 2^63 - 1 together, and VerdictsFit where each external uniqueness's join answers fewer rows
than that over the model as well (verdictsFit_strat). Where no rule derives a fact type a rule denies either, the rules
are one stratum and the model is their closure, which holds exactly the facts n rounds of the rules do from Lemma 1's
bound on, so it validates exactly where they do; and where P is the closure of its entered facts, as create commits it,
and I holds no fact of a fact type a rule derives or denies, closing the entered facts is closing P and I
(close_entered): such a write only adds. An aggregate reads every fact of the fact types it folds, so a write under one
may change what it derived. The core's create answers no representation: Proposition 3's form over the population it
commits is Corollary 5's (SubscriptionRepresented). Validation is the mu's answer too, wherever VerdictsFit holds of the
population, and a population is valid exactly where no uniqueness or mandatory constraint has a violation and no
membership test's join answers a binding. -/
def StateTransfer (reg : Reg) (S : CSchema) : Prop :=
  (∀ (P I : List Fact), PosOn S.mcPos (P ++ I) →
    let E := entered S.lv (P ++ I)
    (VerdictsFit S (modelSpec S E) → answersSpec S E = true →
      Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV) ∧
      createWSpec S P I = (if validSpec S (modelSpec S E) then
        Obj.q [popObj (modelSpec S E), T] else Obj.q [popObj P, F]) ∧
      (S.aggs = [] → answersSpec S E = true ∧ modelSpec S E = stratSpec S.rules E ∧ E = entered S.rules (P ++ I) ∧
        (stratSpec S.rules E).length ≤ E.length + ((cand S.rules E).filter fun f => f ∉ E).length ∧
        (E.length + rounds S.rules E < 2 ^ 63 - 1 →
          (∀ x ∈ S.xucs, (Join.derive (stratSpec S.rules E) x).length < 2 ^ 63 - 1) →
          VerdictsFit S (stratSpec S.rules E)) ∧
        (Join.DeniedFixed S.rules → stratSpec S.rules E = closeSpec S.rules E ∧
          (∀ n, rounds S.rules E ≤ n → validSpec S (stratSpec S.rules E) = validSpec S (iterSpec S.rules n E)) ∧
          (Finiteness.Sub P (stratSpec S.rules (entered S.rules P)) →
            (∀ x ∈ I, ∀ r ∈ S.rules, r.head ≠ x.1) →
            (∀ x ∈ I, ∀ r ∈ S.rules, ∀ l ∈ r.legs, l.neg = true → l.ft ≠ x.1) →
            Same (stratSpec S.rules E) (stratSpec S.rules (P ++ I)))))) ∧
  (∀ P : List Fact, PosOn S.mcPos P → VerdictsFit S P →
    Den dedupTable reg (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV) ∧
  ∀ P : List Fact, validSpec S P = true ↔ ucViol S P = [] ∧ mcViol S P = [] ∧ testViol S P = []

/-- Proposition 2 (Single transition), of the machine the app reads off a population, as TransitionControls reads it
(admSchema, admPop); the statement names no schema. An entity's status is a fact, the one the population stores for it
or the status the machine starts at. Where no rule or aggregate derives the status fact type, or it is the one a
machine's step writes (stepHeads), as the metamodel's is, the app's create keeps every status the population stores, one
for each entity, whatever the input asserts (stored_status_kept), and where no rule or aggregate derives a fact type the
machine is read from and the input holds none, it reads the same transitions and every entity's status as the population
did (commit_keeps_machine); an entity that stores no status takes one the input asserts for it, where the engine takes
no POST or PUT of the stored status, a fact type derived and stored (main:owned_write), and the app's create refuses
such an input only where what it commits does not validate. So the proposition's first sentence, that the live step is
the mu's transition, is not stated here. The live step for an event of a fact type and an entity of a type the machine
is for is the move a write stores (moveSpec, as the engine's write stores it beside what the app's create commits,
store:step_put), where the statuses the population stores are a fact type of their own. A move reads one population, as
the proof's step reads D, frozen throughout: the entity's status after it is its status after the command of
Admissibility's model that Theorem 2's links are stated against, wherever that command commits (move_command, through
Admissibility.create_step), and a command whose caller is not authorized for the event's label does not commit and
leaves the entities the population holds as they were (Admissibility.unauthorized_is_refused, Theorem 1's commit rule
for the command); every other entity's status is as it was, and so are the transitions. A write moves over the
subsequence of input facts that bind the entity in the machine's trigger role (writeMoves_eq_movesSpec).
At fixed starting population an unrelated input anywhere in the sequence leaves that fold unchanged, even if
it names the entity in another role (writeMoves_ignore). For an entity the population
holds, events moved in the order they arrive, each move reading what the moves before it leave, take it from its status
to the live machine's state over them (moves_live), the status the commands entered one per event give it where the
caller is authorized for each event's label (Admissibility.enter_live); and wherever they arrived in time order, they
take it to reconstruction's (Admissibility.machine, the same transition folded over the events in the order of their
times). Reconstruction is the live machine's state over the events sorted by time, and where no two events share a time
it does not depend on the order they arrived in. Occurrence times are supplied separately. Reconstruction as a
ρ-application over stored event facts remains open, and no form of the app computes a move or reconstruction. -/
def SingleTransition : Prop :=
  (∀ (S : CSchema) (N : Machine) (P I : List Fact) (e s : String),
    (N.current ∈ stepHeads ∨ ∀ r ∈ S.lv, r.head ≠ N.current) →
    (ucSpec P N.current [0]).isEmpty = true → Binary P N.current → [e, s] ∈ ofType P N.current →
    (admPop N (modelSpec S (entered S.lv (P ++ I)))).status e = some s) ∧
  (∀ (S : CSchema) (N : Machine) (du : Bool) (P I : List Fact),
    (∀ r ∈ S.lv, r.head ∉ machFTs N) → (∀ f ∈ I, f.1 ∉ machFTs N) →
    admSchema N du (modelSpec S (entered S.lv (P ++ I))) = admSchema N du P ∧
      ∀ e, (admPop N (modelSpec S (entered S.lv (P ++ I)))).status e = (admPop N P).status e) ∧
  (∀ (N : Machine) (R : TriggerRoles) (D I : List Fact) (e : String) (stamp : Fact → Nat),
    writeMoves N R D I e = movesSpec N D e (triggerEvents N R D I e stamp)) ∧
  (∀ (N : Machine) (R : TriggerRoles) (D pre post : List Fact) (e : String) (f : Fact),
    triggerPlayer? N R D f ≠ some e →
      writeMoves N R D (pre ++ f :: post) e = writeMoves N R D (pre ++ post) e) ∧
  ∀ (N : Machine) (du : Bool) (D : List Fact), N.current ∉ readFTs N →
    (∀ l e c : String, (Admissibility.create (admSchema N du D) (admPop N D) ⟨l, e, c⟩).commits = true →
      (admPop N (moveSpec N D l e)).status e =
        (Admissibility.create (admSchema N du D) (admPop N D) ⟨l, e, c⟩).after.status e) ∧
    (∀ l e c : String, Admissibility.authorized (admSchema N du D) (admPop N D) c l = false →
      (Admissibility.create (admSchema N du D) (admPop N D) ⟨l, e, c⟩).commits = false ∧
        (Admissibility.create (admSchema N du D) (admPop N D) ⟨l, e, c⟩).after.holds = (admPop N D).holds) ∧
    (∀ l e e' : String, e' ≠ e → (admPop N (moveSpec N D l e)).status e' = (admPop N D).status e') ∧
    (∀ l e : String, admSchema N du (moveSpec N D l e) = admSchema N du D) ∧
    (∀ (e s0 : String) (E : List Admissibility.Event), e ∈ (admPop N D).holds → (admPop N D).status e = some s0 →
      (admPop N (movesSpec N D e E)).status e = some (Admissibility.live (admSchema N du D) s0 E) ∧
      (∀ c : String, (∀ ev ∈ E, Admissibility.authorized (admSchema N du D) (admPop N D) c ev.label = true) →
        (admPop N (movesSpec N D e E)).status e =
          (Admissibility.enter (admSchema N du D) c e (admPop N D) E).status e) ∧
      (E.Pairwise (fun x y => x.time ≤ y.time) →
        (admPop N (movesSpec N D e E)).status e = some (Admissibility.machine (admSchema N du D) s0 E))) ∧
    (∀ (s0 : String) (E E' : List Admissibility.Event), E.Perm E' → (E.map Admissibility.Event.time).Nodup →
      Admissibility.machine (admSchema N du D) s0 E = Admissibility.machine (admSchema N du D) s0 E') ∧
    ∀ (s0 : String) (E : List Admissibility.Event),
      Admissibility.machine (admSchema N du D) s0 E =
        Admissibility.live (admSchema N du D) s0 (Admissibility.sortByTime E)

/-- Proposition 3 (Derivability). Every component of an entity's representation for a caller (the facts that mention it,
the population after n rounds of the rules, each uniqueness and mandatory violation, the bindings each membership test's
join answers, and the caller's links, which are the representation's navigation: where the caller may read, the fact
types of the facts that mention the entity; the transition links are TransitionControls') is the mu's answer for one
form of the schema, n, the entity and the caller, the same form over every population whose facts of the designation
fact type are pairs and whose facts hold a value at each position the schema's mandatory constraints read (ReprOn); so,
as the paper states it, for each n, entity and caller there is a form whose application to every such population is the
representation (derivability_exists); and the facts each rule derives are the mu's answer for the rule's form over every
population. -/
def RepresentationDerived (reg : Reg) (S : CSchema) : Prop :=
  (∀ (n : Nat) (e c : String) (M : List Fact), ReprOn S M →
    Den dedupTable reg (reprF S n e c).toV (popObj M).toV = some (reprSpec S n e c M).toV) ∧
  (∀ (n : Nat) (e c : String), ∃ f : Form, ∀ M : List Fact, ReprOn S M →
    Den dedupTable reg f.toV (popObj M).toV = some (reprSpec S n e c M).toV) ∧
  ∀ r ∈ S.rules, ∀ M : List Fact,
    Den dedupTable reg (JoinForm.compileJR r).toV (popObj M).toV = some (Obj.q ((Join.derive M r).map Fact.obj)).toV

/-- Corollary 4 (Application-policy representability): authorization, validation, rate limits and transformations. An
authorization is a rule: what it derives is exactly its consequent under each assignment that satisfies its legs and its
comparisons, where every leg is said and every variable of the consequent and of a comparison occurs in a leg
(Join.Positive, Join.Safe), and lies within a round's facts. Who may read is facts: a caller who may not read has no
link (the fact types among a caller's links for an entity are exactly those of the facts that mention it, where the
caller may read: linksSpec_mem); where the population designates no authorization fact type every caller has every
mentioning fact's type as a link; the engine, which reads the first designation, reads who may read and the grants as
these do where every designation designates what the first does, and the grants as the same list where there is at most
one; and where no rule or aggregate derives the designation fact type or a fact type the population designates
(GrantsAsserted), closing leaves the designation, the grants and who may read as the population has them. Validation is
Theorem 1's (StateTransfer). A rate limit over a caller's requests in a window, over a population whose request facts
are pairs, is the mu's answer for a form: whether the caller's requests in the window number more than k; and where no
rule or aggregate derives the request fact type, the requests counted in the closed population are the population's,
distinct where it holds none twice. A transformation of the representation, over a population whose facts of the
designation fact type are pairs and whose facts hold a value at each position the schema's mandatory constraints read
(ReprOn), by a form that answers on the representation and applies dedup on it only to lists of fewer than 2^63 - 1
members (Fits; so does any form that applies none), is the mu's answer for that form composed with the representation's.
-/
def PolicyRepresentable (reg : Reg) (S : CSchema) : Prop :=
  (∀ r ∈ S.rules, ∀ M : List Fact,
    (Join.Positive r → Join.Safe r → ∀ f, f ∈ Join.derive M r ↔
      ∃ σ : Nat → String, (∀ l ∈ r.legs, (l.ft, l.args.map (Join.ev σ)) ∈ M) ∧
        (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧
        f = (r.head, r.out.map (Join.ev σ))) ∧
    Finiteness.Sub (Join.derive M r) (stepSpec S.rules M)) ∧
  (∀ (c : String) (M : List Fact) (e : String), mayRead c M = false → linksSpec c M e = []) ∧
  (∀ (c : String) (M : List Fact) (e t : String),
    t ∈ linksSpec c M e ↔ mayRead c M = true ∧ ∃ vs, (t, vs) ∈ M ∧ e ∈ vs) ∧
  (∀ (c : String) (M : List Fact) (e : String), designRows M = [] →
    linksSpec c M e = (mentioning M e).map (·.1)) ∧
  (∀ M : List Fact, OneDesign M →
    (∀ c, mayRead c M = mayReadFirst c M) ∧ ∀ x, x ∈ grantRows M ↔ x ∈ grantRowsFirst M) ∧
  (∀ M : List Fact, (designRows M).length ≤ 1 → grantRows M = grantRowsFirst M) ∧
  (∀ P : List Fact, GrantsAsserted S.lv P →
    designRows (modelSpec S P) = designRows P ∧ grantRows (modelSpec S P) = grantRows P ∧
      ∀ c, mayRead c (modelSpec S P) = mayRead c P) ∧
  (∀ (M : List Fact) (req c : String) (W : List String) (k : Nat), Binary M req →
    Den dedupTable reg (rateF req c W k).toV (popObj M).toV =
      some (tv (decide (k < (byCallerIn M req c W).length))).toV) ∧
  (∀ (P : List Fact) (req c : String) (W : List String), (∀ r ∈ S.lv, r.head ≠ req) →
    byCallerIn (modelSpec S P) req c W = byCallerIn P req c W ∧
      ((ofType P req).Nodup → (byCallerIn (modelSpec S P) req c W).Nodup)) ∧
  ∀ (n : Nat) (e c : String) (M : List Fact), ReprOn S M → ∀ t : Form, Fits t (reprSpec S n e c M) →
    ∀ w, evF t (reprSpec S n e c M) = some w →
      Den dedupTable reg (Form.comp t (reprF S n e c)).toV (popObj M).toV = some w.toV

/-- Corollary 5 (Subscription representation), over a population M and facts entered whose facts of the designation fact
type are pairs, as are those its rules and aggregates derive of it, and whose facts hold a value at each position the
schema's mandatory constraints read (ReprOn). Facts entered are what the next command takes as its input, which closes
the entered facts of M and them and which the mu runs wherever VerdictsFit holds of the closed population and each
aggregate's fold answers (as in Theorem 1): it commits that population where it validates, and the representation's form
with no further round answers on that population as Proposition 3 says; otherwise it leaves M as it was. -/
def SubscriptionRepresented (reg : Reg) (S : CSchema) : Prop :=
  RulesOn [designFT] S.rules → AggsOn [designFT] S.aggs → ∀ (M xs : List Fact), ReprOn S M → ReprOn S xs →
    let C := modelSpec S (entered S.lv (M ++ xs))
    (VerdictsFit S C → answersSpec S (entered S.lv (M ++ xs)) = true →
      Den dedupTable reg (createWV S) (Obj.q [popObj M, popObj xs]).toV = some (createWSpec S M xs).toV) ∧
      (validSpec S C = true →
        createWSpec S M xs = Obj.q [popObj C, T] ∧
        ∀ e c, Den dedupTable reg (reprF S 0 e c).toV (popObj C).toV = some (reprSpec S 0 e c C).toV) ∧
      (validSpec S C = false → createWSpec S M xs = Obj.q [popObj M, F])

/-- Proposition 4 (Store-relative tenant isolation), of the app's step. A tenant is a cell holding a whole store, and
the app's step at a tenant is the mu's create over the population the tenant's FILE cell holds and the input
(tenantCreate). After the step, every cell on a path that diverges from the tenant's is as it was, at any depth: a
sibling tenant, its sub-tenants and the parent's other cells; so is every cell of the tenant's own store but FILE, its
sub-tenants among them; and what the tenant's store holds depends on that store alone. As the paper states it, of
sibling tenant cells: the step at a top-level tenant leaves every cell of a sibling's store as it was, and the
containment recurses, so the step at a sub-tenant leaves every cell of a sibling sub-tenant of the same parent as it
was; and what any expression reads relative to a tenant's store, at any path below it, depends on that store alone, so
no read relative to it sees a sibling's cell (Tenancy.tenant_read). Those hold by where the step writes, whatever the
schema and the registered functions. And the step is Definition 5's create, Theorem 1 at the tenant: where FILE holds a
population whose facts and the input's hold a value at each position the schema's mandatory constraints read,
VerdictsFit holds of the model of their entered facts and each aggregate's fold answers, the step stores that model in
FILE where it validates and leaves the store as it was where it does not, D[FILE ↦ P''] and D. -/
def TenantIsolated (reg : Reg) (S : CSchema) : Prop :=
  ∀ (root : Tenancy.Val) (t : List String) (I : List Fact),
    (∀ q, Tenancy.Diverge t q → Tenancy.fetch (tenantCreate reg S root t I) q = Tenancy.fetch root q) ∧
    (∀ a b q, t = [a] → a ≠ b →
      Tenancy.fetch (tenantCreate reg S root t I) (b :: q) = Tenancy.fetch root (b :: q)) ∧
    (∀ pre x y q, t = pre ++ [x] → x ≠ y →
      Tenancy.fetch (tenantCreate reg S root t I) (pre ++ y :: q) = Tenancy.fetch root (pre ++ y :: q)) ∧
    (∀ root' rel, Tenancy.fetch root t = Tenancy.fetch root' t →
      Tenancy.fetch root (t ++ rel) = Tenancy.fetch root' (t ++ rel)) ∧
    (∀ c rest, c ≠ fileCell →
      Tenancy.fetch (tenantCreate reg S root t I) (t ++ c :: rest) = Tenancy.fetch root (t ++ c :: rest)) ∧
    (∀ root', Tenancy.fetch root t = Tenancy.fetch root' t →
      Tenancy.fetch (tenantCreate reg S root t I) t = Tenancy.fetch (tenantCreate reg S root' t I) t) ∧
    ∀ P, Tenancy.fetch root (t ++ [fileCell]) = some (popVal P) → PosOn S.mcPos (P ++ I) →
      VerdictsFit S (modelSpec S (entered S.lv (P ++ I))) → answersSpec S (entered S.lv (P ++ I)) = true →
      tenantCreate reg S root t I = if validSpec S (modelSpec S (entered S.lv (P ++ I))) then
        Tenancy.update root (t ++ [fileCell]) (popVal (modelSpec S (entered S.lv (P ++ I)))) else root

/-- Corollary 7 (Enumerable host boundary), of the mu and of the app. In the mu an atom resolves through DEFS, then
apply, then Backus's primitives, and only then the host's registered functions (Mu.ev), so the host's functions are
consulted only at an atom none of those resolves, and a registration cannot shadow a definition or a primitive: what the
mu answers without registered functions it answers under every table of them, whatever DEFS holds (Den_reg). The app's
create and validation answer without registered functions what their specifications say (createWSpec, validSpec), over a
population and an input whose facts hold a value at each position the schema's mandatory constraints read (the
population alone, for validation), wherever each fact type a uniqueness constraint spans holds fewer than 2^63 - 1 facts
of the population validated, the closed one for create, and each external uniqueness's join fewer rows than that over it
(VerdictsFit), where for create each aggregate's fold answers on each of its groups (answersSpec): those two conjuncts
are Theorem 1's (StateTransfer) at the empty table, and with the first they give it at every table, so no registered
function bears on what the mu answers of them. Definition 10 has a compiled definition total where the base operations
it depends on are total, and the mu's integers stop at 2^63 - 1, as each host's do: so the base operation dedup,
lambda/base's theta:dedup, answers nothing on a list of 2^63 members or more under any registered functions
(Den_dedup_over), while on every list of fewer than 2^63 - 1 it answers the core's dedup (dedup_lambda); and no table that defines
theta:dedup as lambda/base does answers the core's dedup at every length (not_dedup_unbounded), so the bound is the mu's
on every host. Create and validation apply it, so they are stated where VerdictsFit holds, and so is this corollary of
them; that they answer nothing past the bound, as their forms apply dedup strictly, is not stated, only that theta:dedup
does. Definition 10's origin field is not the mu's, where a registration lies outside DEFS; it is LambdaHost.Boundary's,
whose definitions are each compiled, with a rank its body's calls of compiled definitions lie below, or registered, host
code that may answer nothing, evaluated within fuel as each host's mu is. There an evaluation that answers within some
fuel answers the same within more (eval_mono_le); an expression whose calls go to compiled definitions of rank below r,
all of whose reachable definitions are compiled, answers within fuel r, so it is total (compiled_total); one that
answers nothing at every fuel reaches, through compiled bodies, a definition that is not compiled, one the boundary
filter over DEFS selects (eq:boundary, Boundary.boundary) or one DEFS lacks (failure_at_boundary); a DEFS of compiled
definitions alone has an empty boundary (boundary_empty); and DEFS composed with a host's registrations, its own
definitions first, answers an expression as it does composed with another host's wherever the two agree on every
definition the expression reaches (hosts_agree), and as DEFS alone wherever all the expression reaches is DEFS's own
compiled definitions (platform_independent). A host that runs its own code in place of a definition, the shadowing the
paper allows a certified registration, is outside this statement. -/
def HostBoundary (S : CSchema) : Prop :=
  (∀ (defs : Defs) (reg : Reg) (f x v : V), Den defs (fun _ => none) f x = some v → Den defs reg f x = some v) ∧
  (∀ P I : List Fact, PosOn S.mcPos (P ++ I) → VerdictsFit S (modelSpec S (entered S.lv (P ++ I))) →
    answersSpec S (entered S.lv (P ++ I)) = true →
    Den dedupTable (fun _ => none) (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV) ∧
  (∀ P : List Fact, PosOn S.mcPos P → VerdictsFit S P →
    Den dedupTable (fun _ => none) (validF S).toV (popObj P).toV = some (tv (validSpec S P)).toV) ∧
  (∀ (reg : Reg) (xs : List Obj), xs.length < 2 ^ 63 - 1 →
    Den dedupTable reg (.s "theta:dedup") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV) ∧
  (∀ (defs : Defs) (reg : Reg), DedupDefs defs →
    ¬ ∀ xs : List Obj, Den defs reg (.s "theta:dedup") (Obj.q xs).toV = some (Obj.q (dedupL xs)).toV) ∧
  (∀ (reg : Reg) (xs : List Obj), 2 ^ 63 ≤ xs.length →
    Den dedupTable reg (.s "theta:dedup") (Obj.q xs).toV = none) ∧
  (∀ (D : Boundary.Defs) (n n' : Nat), n ≤ n' → ∀ e x w, Boundary.eval D n e x = some w →
    Boundary.eval D n' e x = some w) ∧
  (∀ D : Boundary.Defs, Boundary.Admitted D → ∀ r e, Boundary.Below D r e → Boundary.AllCompiled D e →
    ∀ x, ∃ v, Boundary.eval D r e x = some v) ∧
  (∀ D : Boundary.Defs, Boundary.Admitted D → ∀ e x, (∀ n, Boundary.eval D n e x = none) →
    ∃ f, Boundary.Reaches D e f ∧ ∀ k body, Boundary.find D f ≠ some (.compiled k body)) ∧
  (∀ D : Boundary.Defs, (∀ d ∈ D, ∃ k body, d.2 = .compiled k body) → Boundary.boundary D = []) ∧
  (∀ (D : Boundary.Defs) (h₁ h₂ : Boundary.Host) (e : Boundary.Expr),
    Boundary.AgreeOn (Boundary.withHost D h₁) (Boundary.withHost D h₂) e →
    ∀ n x, Boundary.eval (Boundary.withHost D h₁) n e x = Boundary.eval (Boundary.withHost D h₂) n e x) ∧
  ∀ (D : Boundary.Defs) (h : Boundary.Host) (e : Boundary.Expr),
    (∀ f, Boundary.Reaches (Boundary.withHost D h) e f →
      ∃ k body, Boundary.find (Boundary.withHost D h) f = some (.compiled k body)) →
    ∀ n x, Boundary.eval (Boundary.withHost D h) n e x = Boundary.eval D n e x

/-- Beside the paper's results: how a host runs the app's create. Over a population and an input whose facts hold a
value at each position the schema's mandatory constraints read, a run with a budget of steps answers what the mu answers
of create wherever VerdictsFit holds of the closed population and each aggregate's fold answers (Steps.Runs): from some
budget and depth on, every run answers it in the same number of steps, and no run, whatever its budget and depth,
answers another value. Steps.evB is the mu with a budget of steps and a depth, the evaluator Platform.evalSteps runs
with AREST_STEPS, over a count in place of its IO.Ref and with registrations taken as effect-free. The counting mu takes
create the same number of steps, to the same answer, at every fuel at which it answers (Steps.steps_unique). Where the
schema has no aggregate and no rule derives a fact type a rule denies, VerdictsFit holds of the model of every
population whose facts and Lemma 1's candidates over it number fewer than 2^63 - 1 together and over whose model each
external uniqueness's join answers fewer rows than that (verdictsFit_close), so that hypothesis asks only that the
population and those joins' rows be within the mu's integers; create's answer is computed by any number of rounds after
which a round adds nothing, so a host may stop at the first such round (createWSpec_eq); and with no aggregate, create
as lambda is the rules' strata closed in order over the entered facts of the population and the input, paired with the
population, then committed (createWV_nil). No budget is given here as a function of the population; that the other
hosts' runners answer as this one does is held by the generated tests, not proved. -/
def CreateRuns (reg : Reg) (S : CSchema) : Prop :=
  (∀ (P I : List Fact), PosOn S.mcPos (P ++ I) → VerdictsFit S (modelSpec S (entered S.lv (P ++ I))) →
    answersSpec S (entered S.lv (P ++ I)) = true →
    Steps.Runs dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV (createWSpec S P I).toV ∧
    ∀ (n n' k k' : Nat) (v v' : V),
      Steps.run dedupTable reg n (createWV S) (Obj.q [popObj P, popObj I]).toV = .ok (v, k) →
      Steps.run dedupTable reg n' (createWV S) (Obj.q [popObj P, popObj I]).toV = .ok (v', k') → v = v' ∧ k = k') ∧
  (S.aggs = [] → Join.DeniedFixed S.rules → ∀ P : List Fact, P.length + rounds S.rules P < 2 ^ 63 - 1 →
    (∀ x ∈ S.xucs, (Join.derive (modelSpec S P) x).length < 2 ^ 63 - 1) → VerdictsFit S (modelSpec S P)) ∧
  (S.aggs = [] → Join.DeniedFixed S.rules → ∀ (P I : List Fact) (k : Nat),
    (newSpec S.rules (closeN S.rules k (entered S.rules (P ++ I)))).isEmpty = true →
    createWSpec S P I = let C := closeN S.rules k (entered S.rules (P ++ I))
      if validSpec S C then .q [popObj C, T] else .q [popObj P, F]) ∧
  (S.aggs = [] → createWV S = form "COMP" [(commitF S).toV,
    form "CONS" [form "COMP" [closeStrataV (strata S.rules), (inF S.rules).toV], (Form.sel 1).toV]])

/-- Beside the paper's results: what a uniqueness constraint's forms cost, at any arity. Each uniqueness constraint's
verdict over a population P takes 17 + 5|P| + cN + (1 + 4k)M applications of the core's forms in Core.Cost's count,
which counts a dedup and a length as one application each: N the facts of its fact type, M those that hold every
position it spans, without repeats, k the positions it spans, and c one where it spans none and six where it spans some,
for the pass that keeps the facts holding them (ucVF_cost). That is linear in the population, where the form that
answers every violating pair (ucViolF) takes 19 + 10|P| + 2cN + N' + (3 + 12k)N'² (ucViolF_cost), N' the facts that hold
every spanned position, quadratic in those, and the representation runs it for every uniqueness constraint (violUCF,
among reprF's components), so every representation the app shows (Proposition 3) pays that count. What a dedup takes is
the host's: lambda/base's theta:dedup is a fold over theta:member up to 1024 members and a merge sort above that
(Core.UCv). -/
def VerdictCost (S : CSchema) : Prop :=
  ∀ u ∈ S.ucs, ∀ P : List Fact,
    (evC (ucVF u.1 u.2) (popObj P)).map Prod.snd = some (17 + 5 * P.length +
      (if u.2 = [] then 1 else 6) * (ofType P u.1).length +
        (1 + 4 * u.2.length) * (ddS (ofType (keep u.1 u.2 P) u.1)).length) ∧
    (evC (ucViolF u.1 u.2) (popObj P)).map Prod.snd = some (19 + 10 * P.length +
      2 * (if u.2 = [] then 1 else 6) * (ofType P u.1).length + (ofType (keep u.1 u.2 P) u.1).length +
        (3 + 12 * u.2.length) * (ofType (keep u.1 u.2 P) u.1).length ^ 2)

/-- Beside the paper's results: what building the app's model from its facts takes in steps of the mu. Over every table
that extends lambda/base's definitions, as lambda/base writes them, by names the mu cannot otherwise resolve (OnBase),
the mu takes one step for each primitive it runs itself, theta:member 25 and 6 for each member it scans, theta:flatten
20 and one for each sequence, and for the keyed lookups, for keeping a list's facts once (theta:dedup) and for the
definitions the core leaves to it at most what Core.KeyedCost says of each (pkBase, keyedSteps_base). So it builds the
model of every population whose aggregates answer on it (answersSpec) in at most strataCost steps with those
(Core.PrimCost: primSteps_core; Core.BuildCost: closeStrataAV_steps): for each stratum its aggregates' count, and for
each of the rounds its closing takes, which the candidates bound (DerivationFinite), the round's test and the counts
under the mu's charges (muK) of the forms the round applies, at the population it applies them to, with the steps
keeping its derived facts once takes. Each count bounds the mu's steps for its form (ProgramsAlgebra: bridge_steps), so
the build's time on a host is its time per step times this sum, with each primitive's own time. -/
def BuildCost (reg : Reg) (S : CSchema) : Prop :=
  ∀ defs : Defs, OnBase defs → ∀ P : List Fact, answersSpec S P = true →
    ∃ K, Steps.Steps defs reg (closeStrataAV (strataA S)) (popObj P).toV (popObj (modelSpec S P)).toV K ∧
      K ≤ strataCost (psCore pkBase) (strataA S) P

theorem buildCost (reg : Reg) {S : CSchema} (hS : WF S) : BuildCost reg S := fun _ hd P hA =>
  have hk := keyedSteps_base hd reg
  closeStrataAV_steps hd.baseDefs (primSteps_core hd.baseDefs hk) (dedupSteps_core hk) (strataA S) P
    (fun _ hp a ha => (hS.2 a ((mem_strataA hp).2 a ha)).1) hA

/-- Beside the paper's results: a store keeps what is entered of a fact type that rules derive too under a name of its
own (EnteredKept). The schema that does is one like any other, so what is proved of the closing and the verdict of a
write (DeltaExact) holds of it. Lambda's evaluator puts entered facts under those names, gives the entered facts of a
change beside it, tells the others from them, and answers what the names stand for. -/
def EnteredExact (reg : Reg) (S : CSchema) : Prop :=
  EnteredKept S ∧ ∀ (P : List (String × Nat)) (skip : List String), let D := entersOf S (fitPlaces S P) skip
    DeltaExact reg (marked S D) ∧ ∀ I : List Fact,
      Den dedupTable reg (markF D).toV (popObj I).toV = some (popObj (I.map (mark D))).toV ∧
      Den dedupTable reg (entersF D).toV (popObj I).toV =
        some (popObj ((I.filter fun f => hasDefault D f.1).map (mark D))).toV ∧
      Den dedupTable reg (plainF D).toV (popObj I).toV = some (popObj (I.filter fun f => !isMark D f.1)).toV ∧
      Den dedupTable reg (standF D).toV (popObj I).toV =
        some (popObj ((I.filter fun f => isMark D f.1).map (stand D))).toV

theorem enteredExact (reg : Reg) {S : CSchema} (hS : WF S) (hf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hs : Stratified S.lv) : EnteredExact reg S := by
  refine ⟨enteredKept hs, fun P skip => ?_⟩
  have h := entersOf_ok S (fitPlaces S P) skip
  exact ⟨deltaExact reg _ (marked_wf hS) (marked_saidFirst hf) (stratified_marked h.fresh hs), fun I =>
    ⟨bridge_pure dedupTable_core _ (markF_noDedup _) _ _ (markF_correct h.size I),
      bridge_pure dedupTable_core _ (entersF_noDedup _) _ _ (entersF_correct h.size I),
      bridge_pure dedupTable_core _ (plainF_noDedup _) _ _ (plainF_correct h.size I),
      bridge_pure dedupTable_core _ (standF_noDedup _) _ _ (standF_correct h.size I)⟩⟩

/-- Beside the paper's results: a uniqueness constraint over its fact type's relation, as the store holds each fact
type, Codd's relation and RMAP's table. Over the relation of a population's facts of its fact type, each holding every
position it spans and fewer than 2^63 - 1 of them, lambda's mu answers whether the constraint holds of them
(compileUCr_lambda), in 11 + M applications for a key of one role and 11 + (1 + 4k)M for k roles, M the relation's facts
without repeats (compileUCr_cost); a write of one fact that holds every spanned position, to a relation the constraint
holds of, is answered under the mu by whether the relation with the fact added still satisfies it (incUC_mu), in 7
applications where the relation holds the fact and 14 + keyCost otherwise, whatever the size of the relation
(incUC_cost); and the key index both read is the key form applied to each fact (keyIndex_eq), so one index serves the
verdict and every write's check. Each count is besides the dedups, lengths and member lookups, which are the host's. -/
def RelationChecks (reg : Reg) (S : CSchema) : Prop :=
  ∀ u ∈ S.ucs,
    (∀ P : List Fact, (∀ r ∈ ofType P u.1, ∀ k ∈ u.2, k < r.length) → (ofType P u.1).length < 2 ^ 63 - 1 →
      Den dedupTable reg (compileUCr u.2).toV (relObj (ofType P u.1)).toV =
        some (tv (ucSpec P u.1 u.2).isEmpty).toV) ∧
    (∀ R : List (List String), (∀ r ∈ R, ∀ k ∈ u.2, k < r.length) →
      (evC (compileUCr u.2) (relObj R)).map Prod.snd = some (11 + keyCost u.2 * (ddS R).length) ∧
        evF (.alpha (keyForm u.2)) (relObj R) = some (keyIndex u.2 R)) ∧
    ∀ (x : List String) (R : List (List String)), InjOn (key u.2) R → (∀ k ∈ u.2, k < x.length) →
      (∃ b, Den dedupTable reg (incUC u.2).toV (incObj u.2 x R).toV = some (tv b).toV ∧
        (b = true ↔ InjOn (key u.2) (x :: R))) ∧
      (evC (incUC u.2) (incObj u.2 x R)).map Prod.snd = some (if x ∈ R then 7 else 14 + keyCost u.2)

theorem relationChecks (reg : Reg) (S : CSchema) : RelationChecks reg S := fun u _ =>
  ⟨fun P h hR => compileUCr_lambda reg P u.1 u.2 h hR, fun R h => ⟨compileUCr_cost u.2 R h, keyIndex_eq u.2 R h⟩,
    fun x R h hx => ⟨incUC_mu dedupTable_core u.2 x R h hx, incUC_cost u.2 x R hx⟩⟩

/-- **Definition 6 (Violation), its deontic reading.** Each sentence `It is obligatory that` and a constraint's sentence
says gives the deontic schema the constraint the sentence said alone gives the schema, over the same declarations, and
nothing else: its uniqueness, external uniqueness and mandatory constraints, its join subsets and its membership tests
are those of the obliged sentences, an obliged rule, which fills nothing, giving its test whether its consequent is
declared asserted or derived, and it holds no rule and no literal fact; and each prohibition, facts said together under
"It is forbidden that", gives it the test the same facts said under "It is impossible that" give the schema (conjTest).
It is well formed as the schema is, and the census's form of it is it. Over any population whose facts hold a value at
each position its mandatory constraints read, the mu answers its violations, the warnings, for one form applied to the
population, with no dedup, and they are none exactly where the population holds the deontic constraints read as alethic.
Create's verdict reads the app's schema alone (createWSpec), so a deontic constraint's violation warns and the write
commits. -/
def DeonticWarns (reg : Reg) : Prop :=
  ∀ objs : List Verbalization.Obj,
    (∀ u, u ∈ (deonticOf objs).ucs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ u ∈ ucOf objs o) ∧
    (∀ m, m ∈ (deonticOf objs).mcs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ m ∈ mcOf objs o) ∧
    (∀ x, x ∈ (deonticOf objs).xucs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ x ∈ xucOf objs o) ∧
    (∀ s, s ∈ (deonticOf objs).subs ↔ ∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧ s ∈ subOf objs o) ∧
    (∀ t, t ∈ (deonticOf objs).tests ↔ (∃ o, Verbalization.Obj.deontic .obligatory o ∈ objs ∧
      (t ∈ obligedTestsOf objs o ∨ t ∈ ringOf objs o ∨ t ∈ choiceOf objs o ∨ t ∈ comparisonsOf objs obligatory o)) ∨
      ∃ a as b r, Verbalization.Obj.impossible true (a :: as) ∈ objs ∧
        (a :: as).all Verbalization.unquantified = true ∧ Join.jruleOf objs (conjRule a as) = some (b, r) ∧
          factLegs r = true ∧ Join.safeB (conjTest r) = true ∧ t = conjTest r) ∧
    (deonticOf objs).rules = [] ∧ (deonticOf objs).lits = [] ∧ WF (deonticOf objs) ∧ JoinsWF (deonticOf objs) ∧
    deonticOfFast objs = deonticOf objs ∧
    ∀ P : List Fact, PosOn (deonticOf objs).mcPos P →
      Den dedupTable reg (warnF (deonticOf objs)).toV (popObj P).toV = some (warnSpec (deonticOf objs) P).toV ∧
        (warnSpec (deonticOf objs) P = .q [.q [], .q [], .q []] ↔ validSpec (deonticOf objs) P = true)

theorem deonticWarns (reg : Reg) : DeonticWarns reg := fun objs =>
  ⟨fun _ => mem_deonticUcs, fun _ => mem_deonticMcs, fun _ => mem_deonticXucs, fun _ => mem_deonticSubs,
    fun _ => mem_deonticTests, (deonticOf_rules_lits objs).1, (deonticOf_rules_lits objs).2, deonticOf_WF objs,
    deonticOf_joins objs, deonticOfFast_eq objs, fun P h => warn_mu reg (deonticOf objs) P h⟩

/-- Backus's system, section 14 (Core.AST), whatever the definitions a state holds. A step takes an input other than a
RESET as 14.3.1 says, where the mu's meaning of SYSTEM:x under D is a pair <o, d>, the output o and the next state d,
and where it is anything else, the error output and D as it was; the runner's step at any fuel, where it answers a pair,
answers the system's. <RESET, y> is a normal input y where SYSTEM is defined and puts y first in D where it is not
(14.3.2), and where SYSTEM is not defined, <RESET, <CELL, SYSTEM, s>> defines it: the next state's SYSTEM cell holds s
and SYSTEM:x means s:x there, while an ordinary input, where no registration of the host's is named SYSTEM, means ⊥, so
the output is the error and the state is as it was. The runner at a fuel at which SYSTEM:x answers nothing answers the
error output and D as it was. DEFS answers D where no cell of D is so named (14.3.3); none of the mu's primitives is
named SYSTEM or DEFS, so each is resolved through the state. The cells are read and written by Backus's list functions:
↑n after ↓n of x is x, and after purge n nothing, while ↑m of another name is as it was after ↓n, pop n and purge n
(AST.fetch_store, AST.fetch_store_ne, AST.fetch_pop, AST.fetch_purge, AST.fetch_purge_ne). -/
def SystemRules (reg : Reg) : Prop :=
  (∀ D x, AST.resetOf? x = none → AST.step reg D x = AST.transit reg D x) ∧
  (∀ D x o d, AST.sysAt reg D x = some (.q #[o, d]) → AST.transit reg D x = (o, d)) ∧
  (∀ D x, AST.pairOf? (AST.sysAt reg D x) = none → AST.transit reg D x = (AST.errorOut, D)) ∧
  (∀ n D x od, AST.pairOf? (AST.sysAtFuel reg n D x) = some od → AST.transit reg D x = od) ∧
  (∀ D y, AST.sysDefined D = true → AST.step reg D (.q #[.s "RESET", y]) = AST.transit reg D y) ∧
  (∀ a y, AST.sysDefined (.q a) = false →
    AST.step reg (.q a) (.q #[.s "RESET", y]) = (AST.resetOut, .q (#[y] ++ a))) ∧
  (∀ (a : Array V) (s : V), AST.sysDefined (.q a) = false →
    let D' := (AST.step reg (.q a) (.q #[.s "RESET", AST.cell "SYSTEM" s])).2
    AST.fetch "SYSTEM" (AST.cellsIn D') = some s ∧
      ∀ x, AST.sysAt reg D' x = Den (AST.defsAt D') (AST.withDefs D' reg) s x) ∧
  (∀ D x, AST.sysDefined D = false → reg "SYSTEM" = none → AST.resetOf? x = none →
    AST.step reg D x = (AST.errorOut, D)) ∧
  (∀ n D x, AST.sysAtFuel reg n D x = none → AST.transitAt reg n D x = (AST.errorOut, D)) ∧
  (∀ (m n : String) (x : V) (D : List V), AST.fetch n (AST.store n x D) = some x ∧
    (m ≠ n → AST.fetch m (AST.store n x D) = AST.fetch m D) ∧ (m ≠ n → AST.fetch m (AST.pop n D) = AST.fetch m D) ∧
    AST.fetch n (AST.purge n D) = none ∧ (m ≠ n → AST.fetch m (AST.purge n D) = AST.fetch m D)) ∧
  (∀ x, Mu.prim "SYSTEM" x = none ∧ Mu.prim "DEFS" x = none) ∧
  ∀ D x, AST.fetch "DEFS" (AST.cellsIn D) = none →
    Den (AST.defsAt D) (AST.withDefs D reg) (.s "DEFS") x = some D

theorem systemRules (reg : Reg) : SystemRules reg :=
  ⟨fun _ _ h => AST.step_input h, fun _ _ _ _ h => AST.transit_pair h, fun _ _ h => AST.transit_error h,
    fun _ _ _ _ h => AST.transitAt_le h, fun _ y h => AST.step_reset_defined h y,
    fun _ y h => AST.step_reset_undefined h y, fun _ s h => AST.reset_defines h s,
    fun _ _ hs hr hx => AST.step_undefined hs hr hx, fun _ _ _ h => AST.transitAt_out h,
    fun _ n x D => ⟨AST.fetch_store n x D, fun h => AST.fetch_store_ne h x D, fun h => AST.fetch_pop h D,
      AST.fetch_purge n D, fun h => AST.fetch_purge_ne h D⟩,
    fun x => ⟨AST.prim_system x, AST.prim_defs x⟩, fun _ x h => AST.Den_defs h x⟩

/-- Backus's algebra of programs holds of every app's program. Over the definitions the state of a running app holds,
the core's table and the app's accessors and check (AST.Runs), the identities of Backus's 12.2 hold, as does the
expansion of a recursive definition into its infinite expansion (12.4 to 12.6), and lambda's mu departs from Backus's in
two places alone, its condition taking any answer but T to the else branch and its construction of no members being the
constant <> (Algebra.AlgebraHolds); so the app's programs may be transformed by his identities. The meaning they are
stated in, Den, is the limit of the runners' own evaluator: at fuel n, den is Mu.ev over Except with an error read as ⊥
(den_is_ev; an error is ⊥, toOption_throw), the pure mu where nothing is registered (den_is_evPure), and nothing at fuel
0 (den_zero); two fuels that answer answer alike (den_unique), so the limit is well defined, and Den answers nothing
exactly where every fuel answers nothing (Den_eq_none); programs whose runs answer alike at every fuel mean alike
(lim_congr). Backus's order on results, ⊥ below every result (12.2), is a partial order (Le.refl, Le.bot, Le.trans,
Le.antisymm), and of two equivalent programs each is below the other (Equiv.below). Its one mechanism is the paper's eq.
(1), metacomposition: a form headed by a defined atom means that atom's meaning at the pair of the form and the operand
(Den_meta). What the identities assume of CONS, CONST and BU is what lambda/base defines, read from its file
(AlgebraLambda: cons_is_lambdas, const_is_lambdas, bu_is_lambdas, table_base), and lambda's own definitions are
transformed by them as Backus transforms his examples: fp:swap, which lambda/base writes [2, 1] (swap_is_lambdas), twice
is [1, 2] (swap_swap_table) and so, wherever its definition is lambda's, the identity on a pair (swap_swap_pair), and
compile:path joins the texts of a nested sequence with "/" (compile_path_example_table); in steps of the mu fp:swap
takes 11 on a pair and wherever it answers (swap_steps, swap_steps_const), and compile:path 21 + 7·n on texts n
singletons down (compile_path_steps). The mu's steps compose over the combining forms: apply-to-all over n members, each
taking at most M, takes at most 1 + n·M (Steps.alpha_steps_le); a condition at most 1 + p's + M, where M bounds both
branches (Steps.cond_steps_le); insert over n members at most 1 + (n - 1)·M (Steps.insert_steps_le); and a while loop
whose body lowers a measure μ answers in at most 1 + (μ x + 1)·P + μ x·G, its tests taking at most P and its bodies G
(Steps.while_steps_le). Core.Cost's count of applications is a count by charges with each application charged one
(evC_eq_unitK), and charged what the mu takes for each combining form's lambda object over its parts' steps (muK), the
count bounds the mu: where the mu takes at most ps steps for each primitive the core names but dedup (PrimSteps), every
form the core compiles that applies no dedup runs under the mu from its operand to evF's answer in at most its count
(Core.MuCost: bridge_steps), and every run of it answers that in at most its count (steps_le_evK). -/
def ProgramsAlgebra (reg : Reg) : Prop :=
  (∀ (S : CSchema) (fts : List FactType) (l : List V), AST.Runs S fts l → AlgebraHolds (AST.defsOf l) reg) ∧
  (∀ (defs : Defs) (h : String) (args : List V) (x : V), defs.contains h = true →
    Den defs reg (form h args) x = Den defs reg (.s h) (.q #[form h args, x])) ∧
  (∀ (defs : Defs) (n : Nat) (f x : V),
    den defs reg n f x = (ev (m := Except String) defs reg (pure ()) n f x).toOption) ∧
  (∀ (α : Type) (e : String), (throw e : Except String α).toOption = none) ∧
  (∀ (defs : Defs) (n : Nat) (f x : V), den defs (fun _ => none) n f x = (evPure defs n f x).toOption) ∧
  (∀ (defs : Defs) (f x : V), den defs reg 0 f x = none) ∧
  (∀ (defs : Defs) (n m : Nat) (f x v w : V), den defs reg n f x = some v → den defs reg m f x = some w → v = w) ∧
  (∀ (defs : Defs) (f x : V), Den defs reg f x = none ↔ ∀ n, den defs reg n f x = none) ∧
  (∀ (defs defs' : Defs) (reg' : Reg) (f g x y : V), (∀ n, den defs reg n f x = den defs' reg' n g y) →
    Den defs reg f x = Den defs' reg' g y) ∧
  (∀ a b c : Option V, Le a a ∧ Le none a ∧ (Le a b → Le b c → Le a c) ∧ (Le a b → Le b a → a = b)) ∧
  (∀ (defs : Defs) (f g : V), Equiv defs reg f g → Below defs reg f g) ∧
  L.CONS = consBody ∧ L.CONST = constBody ∧ L.BU = buBody ∧ Base AlgebraLambda.table ∧
  L.«fp:swap» = .q #[.s "CONS", .n 2, .n 1] ∧
  Equiv AlgebraLambda.table reg (.q #[.s "COMP", .s "fp:swap", .s "fp:swap"]) (.q #[.s "CONS", .n 1, .n 2]) ∧
  Den AlgebraLambda.table reg (.s "compile:path") (.q #[.q #[.q #[.s "a", .s "b"]]]) = some (.s "a/b") ∧
  (∀ defs : Defs, Base defs → defs["fp:swap"]? = some L.«fp:swap» →
    (∀ a b : V, Den defs reg (.q #[.s "COMP", .s "fp:swap", .s "fp:swap"]) (.q #[a, b]) = some (.q #[a, b])) ∧
    (∀ a b : V, Steps.Steps defs reg (.s "fp:swap") (.q #[a, b]) (.q #[b, a]) 11) ∧
    ∀ (x v : V) (k : Nat), Steps.Steps defs reg (.s "fp:swap") x v k → k = 11) ∧
  (∀ defs : Defs, Base defs → defs["compile:path"]? = some L.«compile:path» → defs["atom"]? = none →
    defs["implode"]? = none → ∀ (a : String) (l : List String) (n : Nat),
      Steps.Steps defs reg (.s "compile:path") (AlgebraLambda.wrap (.q ((a :: l).map V.s).toArray) n)
        (.s ("/".intercalate (a :: l))) (21 + 7 * n)) ∧
  (∀ defs : Defs, defs["ALPHA"]? = none → ∀ (f : V) (xs : Array V) (z : V) (k M : Nat),
    Steps.Steps defs reg (form "ALPHA" [f]) (.q xs) z k →
    (∀ (i : Nat) (hi : i < xs.size) (v : V) (c : Nat), Steps.Steps defs reg f xs[i] v c → c ≤ M) →
    k ≤ 1 + xs.size * M) ∧
  (∀ defs : Defs, defs["COND"]? = none → ∀ (p f g x z : V) (k M : Nat),
    Steps.Steps defs reg (form "COND" [p, f, g]) x z k →
    (∀ (v : V) (c : Nat), Steps.Steps defs reg f x v c → c ≤ M) →
    (∀ (v : V) (c : Nat), Steps.Steps defs reg g x v c → c ≤ M) →
    ∃ b a, Steps.Steps defs reg p x b a ∧ k ≤ 1 + a + M) ∧
  (∀ defs : Defs, defs["INSERT"]? = none → ∀ (f x z : V) (l : List V) (k M : Nat),
    Steps.Steps defs reg (form "INSERT" [f]) (.q (x :: l).toArray) z k →
    (∀ (y w : V) (c : Nat), Steps.Steps defs reg f y w c → c ≤ M) → k ≤ 1 + l.length * M) ∧
  (∀ (defs : Defs) (p g : V) (μ : V → Nat) (P G : Nat), defs["WHILE"]? = none →
    (∀ v : V, ∃ b a, Steps.Steps defs reg p v b a ∧ a ≤ P ∧
      (isT b = true → ∃ w c, Steps.Steps defs reg g v w c ∧ c ≤ G ∧ μ w < μ v)) →
    ∀ x : V, ∃ z k, Steps.Steps defs reg (form "WHILE" [p, g]) x z k ∧ k ≤ 1 + (μ x + 1) * P + μ x * G) ∧
  (∀ (f : Form) (x : Obj), evC f x = evK unitK f x) ∧
  ∀ (defs : Defs) (ps : String → Obj → Nat), BaseDefs defs → PrimSteps defs reg ps →
    ∀ f : Form, f.usesDedup = false → ∀ (x v : Obj) (c : Nat), evK (muK ps) f x = some (v, c) →
      (∃ k, Steps.Steps defs reg f.toV x.toV v.toV k ∧ k ≤ c) ∧
        ∀ (w : V) (k : Nat), Steps.Steps defs reg f.toV x.toV w k → w = v.toV ∧ k ≤ c

theorem programsAlgebra (reg : Reg) : ProgramsAlgebra reg :=
  ⟨fun _ _ _ hl => algebraHolds reg hl.dedupDefs.base hl.dedupDefs.insert hl.dedupDefs.and hl.dedupDefs.not,
    fun defs _ args x hh => Den_meta defs reg hh args x, fun defs n f x => den_is_ev defs reg n f x,
    fun _ e => Algebra.toOption_throw e,
    fun defs n f x => den_is_evPure defs n f x, fun defs f x => den_zero defs reg f x,
    fun defs _ _ _ _ _ _ hv hw => den_unique defs reg hv hw, fun defs _ _ => Den_eq_none defs reg,
    fun _ _ _ _ _ _ _ h => lim_congr h,
    fun _ _ _ => ⟨Le.refl _, Le.bot _, Le.trans, Le.antisymm⟩, fun _ _ _ h => Equiv.below h,
    AlgebraLambda.cons_is_lambdas, AlgebraLambda.const_is_lambdas, AlgebraLambda.bu_is_lambdas,
    AlgebraLambda.table_base, AlgebraLambda.swap_is_lambdas, AlgebraLambda.swap_swap_table reg,
    AlgebraLambda.compile_path_example_table reg,
    fun _ hb hs => ⟨AlgebraLambda.swap_swap_pair hb hs, AlgebraLambda.swap_steps hb hs,
      fun _ _ _ h => AlgebraLambda.swap_steps_const hb hs h⟩,
    fun _ hb hc ha hi => AlgebraLambda.compile_path_steps hb hc ha hi,
    fun _ hd _ _ _ _ _ h hM => Steps.alpha_steps_le hd h hM,
    fun _ hd _ _ _ _ _ _ _ h hf hg => Steps.cond_steps_le hd h hf hg,
    fun _ hi _ _ _ _ _ _ h hM => Steps.insert_steps_le hi h hM,
    fun _ _ _ _ _ _ hw hstep x => Steps.while_steps_le hw hstep x, evC_eq_unitK,
    fun _ _ hd hps f hu x v c h => ⟨bridge_steps hd hps f hu x v c h, fun _ _ hk => steps_le_evK hd hps hu h hk⟩⟩

/-- Backus's formal system finds a definition by its name and applies it (Section 13.3.2), so the definitions a program
does not name have no part in it. Of every command, over any program and any registered functions: where it takes k
steps, at most k definitions are read and at most k questions are asked, of the store among them, and every program
that defines those names alike, over registered functions that answer those questions alike, takes the same k steps to
the same answer. So readings that a command does not reach, and facts that no question of it answers, change neither
what it answers nor what it costs. -/
def CostsWhatItAsks : Prop :=
  ∀ (defs : Defs) (reg : Reg) (f x v : V) (k : Nat), Steps.Steps defs reg f x v k →
    ∃ (N : List String) (Q : List (String × V)), N.length ≤ k ∧ Q.length ≤ k ∧
      ∀ (defs' : Defs) (reg' : Reg), (∀ n ∈ N, defs'[n]? = defs[n]?) →
        (∀ p ∈ Q, (reg' p.1).map (· p.2) = (reg p.1).map (· p.2)) → Steps.Steps defs' reg' f x v k

theorem costsWhatItAsks : CostsWhatItAsks := fun _ _ _ _ _ _ h => Steps.Steps.asked h

/-- And one of n rows by its key costs what halving n does. Over any registered functions, where theta:keyed keys n rows
by their first, theta:at_key finds those of a key in at most 27 steps, those the key's text takes, and 7 for each
halving that leaves one of n, however many it finds: of 343 rows, by a text, 170. -/
def FoundByHalving (reg : Reg) : Prop :=
  ∀ (rows : List Obj) (ix : Obj), keyedP (.q [.n 1, .q rows]) = some ix → ∀ k v : Obj, atKeyP (.q [k, ix]) = some v →
    Within coreTable reg (.s "theta:at_key") (Obj.q [k, ix]).toV v.toV (27 + vtK k + 7 * passes rows.length)

theorem foundByHalving (reg : Reg) : FoundByHalving reg := lookup_steps onBase_core reg

/-- Definition 1, the app as an AST system (Core.AST), over any fact types fts (Core.FactTypes). The pairs hypotheses
the paper's results take are typing: a population, rules and aggregates whose facts of the fact types of B are pairs are
typed on the signature that declares each fact type of B binary, and only those are (binSig). For every population P,
RESETs of the app's cells from the empty state, SYSTEM last, leave a state that runs the app of S over fts (AST.Runs)
with FILE holding P and FACTTYPES the fact types, each an FFP object of the state. At a state that runs the app, an
input not typed on fts is refused: the output is the error and the state is as it was. Where fts declares a role at each
position the schema's mandatory constraints read (Covers) and the schema's rules and aggregates derive facts of each
fact type's arity, at a state that runs the app with FILE holding a typed population P, a typed input I, where P and I
meet Theorem 1's hypotheses, is a step whose output is create's verdict and whose next state has FILE holding the
population create commits, typed, every other cell as it was, and runs the app again. A tenant, a cell t of a state
holding a whole state that runs the app, with its own definitions and fact types, steps by its own state alone: the
output is its state's, the next state its state's stored at t, and every other cell is as it was; and at any state, what
a tenant's step outputs and stores at t depends on the cell t alone (Proposition 4). An extension to any schema S' over
any fact types fts' stores S''s system program in SYSTEM and fts' in FACTTYPES, every other cell as it was, and the
state runs the extended app (Corollary 6: it changes a definition and the schema's fact types alone). -/
def ASTSystem (reg : Reg) (S : CSchema) : Prop :=
  (∀ (B : List String) (P : List Fact), BinOn B P ↔ TypedOn (binSig B) P) ∧
  (∀ (B : List String) (R : List Join.JRule), RulesOn B R ↔ RulesTyped (binSig B) R) ∧
  (∀ (B : List String) (A : List Agg.ARule), AggsOn B A ↔ AggsTyped (binSig B) A) ∧
  ∀ fts : List FactType,
  (∀ P, AST.load reg (.q #[]) (AST.bootCells S fts P) = .q (AST.appCells S fts P).toArray ∧
    AST.Runs S fts (AST.appCells S fts P) ∧ AST.fetch "FILE" (AST.appCells S fts P) = some (popObj P).toV) ∧
  (∀ (l : List V) (I : List Fact), AST.Runs S fts l → typedB fts I = false →
    AST.step reg (.q l.toArray) (popObj I).toV = (AST.errorOut, .q l.toArray)) ∧
  (Covers fts S.mcPos → RulesTyped fts S.rules → AggsTyped fts S.aggs →
    ∀ (l : List V) (P I : List Fact), AST.Runs S fts l → AST.fetch "FILE" l = some (popObj P).toV →
    TypedOn fts P → TypedOn fts I → VerdictsFit S (modelSpec S (entered S.lv (P ++ I))) →
    answersSpec S (entered S.lv (P ++ I)) = true →
    AST.step reg (.q l.toArray) (popObj I).toV =
      ((AST.verdictOf S P I).toV, .q (AST.store "FILE" (popObj (AST.committedOf S P I)).toV l).toArray) ∧
    AST.Runs S fts (AST.store "FILE" (popObj (AST.committedOf S P I)).toV l) ∧
    TypedOn fts (AST.committedOf S P I) ∧
    ∀ k, k ≠ "FILE" → AST.fetch k (AST.store "FILE" (popObj (AST.committedOf S P I)).toV l) = AST.fetch k l) ∧
  (Covers fts S.mcPos → ∀ (t : String) (D lt : List V) (P I : List Fact), AST.fetch t D = some (.q lt.toArray) →
    AST.Runs S fts lt → AST.fetch "FILE" lt = some (popObj P).toV → TypedOn fts P → TypedOn fts I →
    VerdictsFit S (modelSpec S (entered S.lv (P ++ I))) → answersSpec S (entered S.lv (P ++ I)) = true →
    AST.tenantStep reg t D (popObj I).toV = ((AST.verdictOf S P I).toV,
      AST.store t (.q (AST.store "FILE" (popObj (AST.committedOf S P I)).toV lt).toArray) D) ∧
    ∀ k, k ≠ t → AST.fetch k (AST.tenantStep reg t D (popObj I).toV).2 = AST.fetch k D) ∧
  (∀ (t : String) (D D' : List V) (x : V), AST.fetch t D = AST.fetch t D' →
    (AST.tenantStep reg t D x).1 = (AST.tenantStep reg t D' x).1 ∧
      AST.fetch t (AST.tenantStep reg t D x).2 = AST.fetch t (AST.tenantStep reg t D' x).2) ∧
  ∀ (S' : CSchema) (fts' : List FactType) (l : List V), AST.Runs S fts l →
    AST.Runs S' fts' (AST.extendCells S' fts' l) ∧
      ∀ k, k ≠ "SYSTEM" → k ≠ "FACTTYPES" → AST.fetch k (AST.extendCells S' fts' l) = AST.fetch k l

theorem astSystem (reg : Reg) {S : CSchema} (hS : WF S) : ASTSystem reg S := by
  refine ⟨binOn_iff_typedOn, rulesOn_iff_typed, aggsOn_iff_typed, fun fts => ?_⟩
  refine ⟨fun P => ⟨AST.app_boot reg S fts P, AST.appCells_runs S fts P, AST.appCells_file S fts P⟩,
    fun l I hl hI => AST.app_refuse reg hl hI,
    fun hc hRt hAt l P I hl hP hPt hIt hR hA => ⟨AST.app_step reg hS hl hP hc hPt hIt hR hA, hl.store _,
      AST.committedOf_typed hRt hAt hPt hIt, fun k hk => AST.fetch_store_ne hk _ _⟩,
    fun hc t D lt P I hD hl hP hPt hIt hR hA => ⟨(AST.tenantStep_app reg hS hD hl hP hc hPt hIt hR hA).1,
      fun k hk => AST.tenantStep_others reg hk D _⟩,
    fun t D D' x h => AST.tenantStep_local reg h x,
    fun S' fts' l hl => AST.extend_runs hl⟩

/-- Beside the paper's results: the incremental install (Incremental, after Gupta, Mumick and Subrahmanian's DRed) of a
schema whose rules deny nothing, the rules read as ground clauses over any candidates U holding those of the facts in
question (Core.Ground). The closure over facts B is the least model of the rules' clauses over B (groundOn_isModel). So
a write that adds facts is installed from the closure before it by the semi-naive insertion, which gives exactly the
closure after it (insert_ground) and holds the closure before it (Incremental.insert_adds), the closure after it being
what closing again from the closure before it, the inserted facts added, reaches (closeSpec_insert, by
Incremental.lfp_insert). Read as ground clauses with no premise to spare (groundMin: of a rule's clauses, those whose
head no shorter sublist of the body derives), the rules have the same least model (groundMin_isModel, by
Ground.isModel_minAll_iff), over which the semi-naive insertion gives the closure after the write as well
(insert_groundMin); its store is the closure before it, the inserted facts, then exactly the facts its rounds add, which
are what the storage writes, one write each (Ground.insertInc_added, by Incremental.snIter_added); the whole cost, each
write at what it costs and every round's work, the clauses with a premise among the facts the round before made new, is
at most the sum, over the inserted facts and the added ones, of what writing each costs and how many of the clauses read
it (Incremental.installCost_le); and an insertion of facts of fact types no rule's leg says does no work and adds
nothing, costing its own writes alone (Incremental.unread_costs_nothing, deg_groundMin_unread). A write that retracts
facts is installed by DRed, which gives exactly the closure over the facts that remain (delete_correct); a readings
change, to rules R' that deny nothing, by DRed over the closure, which gives exactly the closure under R'
(rules_correct); both at once, likewise (dred_ground); and any change of facts and clauses, by DRed, exactly the least
model after it (applyChange_correct). Where a change only retracts facts and removes rules, rederiving what DRed
overestimates suffices (shrink_rederive_exact); every fact a change loses is in the overestimate
(lost_sub_overestimate); every fact DRed examines is reachable from the change along the clauses (examined_in_cone); and
a fact the change cannot reach is in the closure after it exactly where it is in the closure before it
(full_unchanged_outside_cone). -/
def IncrementalInstall (S : CSchema) : Prop :=
  (∀ r ∈ S.rules, Join.Positive r) → ∀ U : List Fact,
    (∀ B, Finiteness.Sub (cand S.rules B) U → Incremental.IsModel U (groundOn U S.rules) B (closeSpec S.rules B)) ∧
    (∀ B D, Finiteness.Sub (cand S.rules (B ++ D)) U →
      Incremental.Same (Incremental.insertInc U (groundOn U S.rules) (closeSpec S.rules B) D)
        (closeSpec S.rules (B ++ D)) ∧
      Finiteness.Sub (closeSpec S.rules B) (Incremental.insertInc U (groundOn U S.rules) (closeSpec S.rules B) D) ∧
      Finiteness.Sub (closeSpec S.rules B) (closeSpec S.rules (B ++ D)) ∧
      Incremental.Same (closeSpec S.rules (closeSpec S.rules B ++ D)) (closeSpec S.rules (B ++ D))) ∧
    (∀ B (D : List Fact) (w : Fact → Nat), Finiteness.Sub (cand S.rules (B ++ D)) U →
      Incremental.IsModel U (groundMin U S.rules) B (closeSpec S.rules B) ∧
      Incremental.Same (Incremental.insertInc U (groundMin U S.rules) (closeSpec S.rules B) D)
        (closeSpec S.rules (B ++ D)) ∧
      Incremental.insertInc U (groundMin U S.rules) (closeSpec S.rules B) D = closeSpec S.rules B ++ D ++
        Incremental.snAdded U (groundMin U S.rules) (U.length + 1) (closeSpec S.rules B ++ D) D ∧
      Incremental.installCost U (groundMin U S.rules) w (U.length + 1) (closeSpec S.rules B ++ D) D ≤
        ((D ++ Incremental.snAdded U (groundMin U S.rules) (U.length + 1) (closeSpec S.rules B ++ D) D).map
          fun x => w x + Incremental.deg (groundMin U S.rules) x).sum ∧
      ((∀ x ∈ D, ∀ r ∈ S.rules, ∀ l ∈ r.legs, l.ft ≠ x.1) →
        Incremental.snCost U (groundMin U S.rules) (U.length + 1) (closeSpec S.rules B ++ D) D = 0 ∧
        Incremental.insertInc U (groundMin U S.rules) (closeSpec S.rules B) D = closeSpec S.rules B ++ D)) ∧
    (∀ B (D : List Fact), Finiteness.Sub (cand S.rules B) U →
      Incremental.Same
        (Incremental.dred U (groundOn U S.rules) B (closeSpec S.rules B) (groundOn U S.rules) (Ground.without B D))
        (closeSpec S.rules (Ground.without B D))) ∧
    (∀ (R' : List Join.JRule) B, (∀ r ∈ R', Join.Positive r) → Finiteness.Sub (cand S.rules B) U →
      Finiteness.Sub (cand R' B) U →
      Incremental.Same (Incremental.dred U (groundOn U S.rules) B (closeSpec S.rules B) (groundOn U R') B)
        (closeSpec R' B)) ∧
    (∀ (R' : List Join.JRule) B B', (∀ r ∈ R', Join.Positive r) → Finiteness.Sub (cand S.rules B) U →
      Finiteness.Sub (cand R' B') U →
      Incremental.Same (Incremental.dred U (groundOn U S.rules) B (closeSpec S.rules B) (groundOn U R') B')
        (closeSpec R' B')) ∧
    (∀ B (ch : Incremental.Change Fact), Finiteness.Sub (cand S.rules B) U → Finiteness.Sub ch.insFacts U →
      Incremental.Same (Incremental.applyChange U (groundOn U S.rules) B (closeSpec S.rules B) ch)
        (Incremental.model U (ch.prog (groundOn U S.rules)) (ch.base B))) ∧
    (∀ (R' : List Join.JRule) B B', (∀ r ∈ R', r ∈ S.rules) → Finiteness.Sub B' B →
      Finiteness.Sub (cand S.rules B) U → Finiteness.Sub (cand R' B') U →
      Incremental.Same (Incremental.rederive U (groundOn U S.rules) B (closeSpec S.rules B) (groundOn U R') B')
        (closeSpec R' B')) ∧
    ∀ (R' : List Join.JRule) B B', (∀ r ∈ R', Join.Positive r) → Finiteness.Sub (cand S.rules B) U →
      Finiteness.Sub (cand R' B') U →
      (∀ x ∈ closeSpec S.rules B, x ∉ closeSpec R' B' →
        x ∈ Incremental.overestimate U (groundOn U S.rules) B (closeSpec S.rules B) (groundOn U R') B') ∧
      (∀ x ∈ Incremental.examined U (groundOn U S.rules) B (closeSpec S.rules B) (groundOn U R') B',
        Incremental.Reach U (groundOn U S.rules) B (groundOn U R') B' x) ∧
      ∀ x, ¬ Incremental.Reach U (groundOn U S.rules) B (groundOn U R') B' x →
        (x ∈ closeSpec R' B' ↔ x ∈ closeSpec S.rules B)

/-- Beside the paper's results: the incremental install of a schema stratum by stratum, denied legs and aggregates and
all (Incremental, after Gupta, Mumick and Subrahmanian's DRed). Each stratum is read as ground rules with denied
premises over candidates U (Core.Ground.groundStratum): a rule derives a candidate from a sublist of the candidates
wherever the stratum's input holds no candidate of a denied fact type the sublist lacks (groundRules), and an aggregate
from a sublist of the candidates of the fact types it reads wherever the input holds none of those the sublist lacks
(groundAggs), so it folds its whole group. The strata's ground rules, stratum by stratum, are the program Incremental
installs (groundStrata): each ground rule's premises are among the candidates, and its head is a candidate a rule or an
aggregate of its stratum derives from them (of_mem_groundRules, mem_groundAggs, Core.Ground.sub_of_mem_subs). An
aggregate is so read where its fold answers the same over any order of its group's values (Agg.ARule.Sym), as a count's
does (Agg.sym_count), a greatest's and a least's, each the one of the group's values that none of them is above or below
in an order of all values (Agg.sym_max, Agg.sym_min, Agg.fact?_extreme), which is a comparison's where both are numerals
or neither is (Compare.rank_compareVal), and a calculated value's, which reads one row (Agg.sym_calc); of a sum that is the mu's word. Over its input L, the clauses of the ground rules L enables
(Incremental.reduct) have as their least model above L the stratum's closure over L with its aggregates' facts
(groundStratum_isModel); so over candidates holding the facts and, along the closing, each stratum's candidates (CandOK,
which any two schemas over any facts have, candOK_candsA), the schema's model is Incremental's stratified install of its
strata's ground rules (install_model). No ground rule of a stratum denies a fact the stratum or a later one derives, as
Incremental's check finds (negBelow_ground, by Incremental.negBelowB_iff), so each stratum reads the facts it denies and
those it folds from its input as the final store holds them (Incremental.negBelow_reads_final). A fact inserted below a
stratum disables ground rules of the stratum, and one retracted enables them (Incremental.reduct_antitone), so an
insertion can retract facts above a denial, as inserting that a person is matched retracts that the person is unmatched
(insert_retracts_above); a change of facts and of the schema, to one whose strata are in order, is installed stratum by
stratum by DRed from the install before it, which gives exactly the changed schema's model of the changed facts, and in
the candidates' order the same list (incInstall_model, Incremental.incInstall_inOrder); and where the rules deny
nothing, as Join.positiveB decides, and the schema has no aggregate, an insertion only adds (modelSpec_mono, by
Incremental.install_insert_adds). -/
def StratifiedInstall (S : CSchema) : Prop :=
  (∀ (S' : CSchema) (P P' : List Fact), ∃ U : List Fact, Finiteness.Sub P U ∧ Finiteness.Sub P' U ∧
    CandOK U (strataA S) P ∧ CandOK U (strataA S') P') ∧
  (∀ a ∈ S.aggs, a.op = .count ∨ a.op = .max ∨ a.op = .min ∨ a.op.single = true → a.Sym) ∧
  (∀ a ∈ S.aggs, ∀ o : Ordering, (a.op = .max ∧ o = .gt) ∨ (a.op = .min ∧ o = .lt) →
    ∀ (P : List Fact) (k : List String) (f : Fact), a.fact? P k = some f ↔
      ∃ m ∈ a.vals P k, (∀ y ∈ a.vals P k, Compare.rank y m ≠ o) ∧ f = (a.head, a.place k m)) ∧
  (∀ x y : String, (Join.numParts x).isSome = (Join.numParts y).isSome → ∀ o : Ordering, o ≠ .eq →
    Join.compareVal x y = o → Compare.rank x y = o) ∧
  (S.rules.all Join.positiveB = true ↔ ∀ r ∈ S.rules, Join.Positive r) ∧
  (S.aggs = [] → (∀ r ∈ S.rules, Join.Positive r) → ∀ P P' : List Fact, Finiteness.Sub P P' →
    Finiteness.Sub (modelSpec S P) (modelSpec S P')) ∧
  (StrataOK (strata unmatchedRules) ∧
    ¬ ∀ P D : List Fact, Finiteness.Sub (stratSpec unmatchedRules P) (stratSpec unmatchedRules (P ++ D))) ∧
  ∀ U : List Fact,
    (∀ p ∈ strataA S, ∀ g ∈ groundStratum U p,
      Finiteness.Sub g.pos U ∧ g.head ∈ U ∧
        ((∃ r ∈ p.1, g.head ∈ Join.derive g.pos r) ∨ ∃ a ∈ p.2, g.head ∈ a.derive g.pos)) ∧
    Incremental.NegBelow (groundStrata U S) ∧ Incremental.negBelowB (groundStrata U S) = true ∧
    (∀ p ∈ strataA S, ∀ L L' : List Fact, Finiteness.Sub L L' →
      Finiteness.Sub (Incremental.reduct L' (groundStratum U p)) (Incremental.reduct L (groundStratum U p))) ∧
    ((∀ a ∈ S.aggs, a.Sym) → ∀ p ∈ strataA S, ∀ L : List Fact, Finiteness.Sub (cand p.1 (aggStep p.2 L)) U →
      Incremental.IsModel U (Incremental.reduct L (groundStratum U p)) L (closeSpec p.1 (aggStep p.2 L))) ∧
    (∀ P : List Fact, Finiteness.Sub P U → Incremental.ReadsFinal U (groundStrata U S) P) ∧
    ((∀ a ∈ S.aggs, a.Sym) → ∀ P : List Fact, CandOK U (strataA S) P → Finiteness.Sub P U →
      Incremental.Same (Incremental.install U (groundStrata U S) P) (modelSpec S P)) ∧
    ∀ (S' : CSchema) (P P' : List Fact), StrataAOK (strataA S') → (∀ a ∈ S'.aggs, a.Sym) →
      CandOK U (strataA S') P' → Finiteness.Sub P U → Finiteness.Sub P' U →
      Incremental.Same (Incremental.incInstall U (groundStrata U S) (groundStrata U S') P P') (modelSpec S' P') ∧
      Incremental.inOrder U (Incremental.incInstall U (groundStrata U S) (groundStrata U S') P P') =
        Incremental.inOrder U (Incremental.install U (groundStrata U S') P')

/-- Definition 3 (Population), read three-valued over the app's facts (Core.World, LambdaHost.OpenWorld): each fact is
read as the world of its type says, closed, open over the stored population, or open over an external system whose
documents are read entity by entity. A fact not of an external type is true where stored, false where explicitly
negated or absent from a closed-world type, and unknown otherwise (OpenWorld.val3_stored); over a closed-world type
"not" is the anti-join against the stored population (OpenWorld.anti_join_closed), which is how the core reads a denied
leg: one over such a type keeps an assignment exactly where every fact of its type the assignment matches is known
false (World.step_denied_closed), as a said leg joins only facts known true (World.step_said_known); over an open-world
stored type "not" is the explicit negation, never inferred from absence (OpenWorld.negation_open_explicit). A
formula's three-valued answer is its truth under every full truth consistent with what is known, wherever each of its
facts is covered (OpenWorld.complete_on_cover); reading more entities' documents never changes a known answer
(OpenWorld.read_monotone); and a deontic constraint's reported violation is genuine under each such full truth
(OpenWorld.deontic_violation_genuine). Exhibited over a ledger whose Passes are read from each Member's document:
reading unknown as false over a Member not read answers "not" with true where a consistent full truth makes it false
(OpenWorld.closed_world_misreading_unsound), and a deontic constraint over an unread ledger reports no violation while
one consistent full truth keeps it and another breaks it (OpenWorld.deontic_absence_uninformative). Of a schema's rules:
where none denies a fact type read under the open world, and what is derived from one is read so too, whatever the
rules conclude over the store in any number of rounds they conclude over every truth the store allows
(Assumption.sound); and a rule that denies one can conclude what is false (Assumption.unsound). -/
def OpenWorldRead : Prop :=
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (g : Fact), S.kind g ≠ .ext →
    OpenWorld.val3 S K g = if g ∈ K.P then some true else if g ∈ K.N ∨ S.kind g = .cwa then some false else none) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (g : Fact), S.kind g = .cwa →
    OpenWorld.eval3 S K (.not (.atom g)) = some (decide (g ∉ K.P))) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (P : List Fact) (l : Join.Leg)
      (envs : List Join.Env) (e : Join.Env), K.P = P → l.neg = true → (∀ v, S.kind (l.ft, v) = .cwa) →
    (e ∈ Join.step P envs l ↔ e ∈ envs ∧ ∀ v, (Join.matchArgs e l.args v).isSome →
      OpenWorld.eval3 S K (.not (.atom (l.ft, v))) = some true)) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (P : List Fact) (l : Join.Leg)
      (envs : List Join.Env) (e' : Join.Env), K.P = P → l.neg = false → e' ∈ Join.step P envs l →
    ∃ e ∈ envs, ∃ v, Join.matchArgs e l.args v = some e' ∧ OpenWorld.val3 S K (l.ft, v) = some true) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (g : Fact), S.kind g = .owa →
    g ∉ K.P → (OpenWorld.eval3 S K (.not (.atom g)) = some true ↔ g ∈ K.N)) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (T : Fact → Bool),
    OpenWorld.Consistent S K T → ∀ φ : OpenWorld.Form Fact, (∀ g ∈ OpenWorld.atoms φ, OpenWorld.Covered S K g) →
      OpenWorld.eval3 S K φ = some (OpenWorld.eval2 T φ)) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K K' : OpenWorld.Knowledge Fact String) (T : Fact → Bool),
    K'.P = K.P → K'.N = K.N → (∀ e ∈ K.R, e ∈ K'.R) → OpenWorld.Consistent S K T → OpenWorld.Consistent S K' T →
      ∀ (φ : OpenWorld.Form Fact) (b : Bool), OpenWorld.eval3 S K φ = some b → OpenWorld.eval3 S K' φ = some b) ∧
  (∀ (S : OpenWorld.Schema Fact String String) (K : OpenWorld.Knowledge Fact String) (T : Fact → Bool),
    OpenWorld.Consistent S K T → ∀ offending : List (OpenWorld.Form Fact), ∀ φ ∈ OpenWorld.reported S K offending,
      OpenWorld.eval2 T φ = true) ∧
  (∃ (S : OpenWorld.Schema OpenWorld.Fact OpenWorld.Ty Nat) (K : OpenWorld.Knowledge OpenWorld.Fact Nat)
      (g : OpenWorld.Fact) (T : OpenWorld.Fact → Bool),
    S.kind g = .ext ∧ S.ent g ∉ K.R ∧ OpenWorld.Consistent S K T ∧ OpenWorld.eval3 S K (.not (.atom g)) = none ∧
      OpenWorld.misread S K (.not (.atom g)) = true ∧ OpenWorld.eval2 T (.not (.atom g)) = false) ∧
  (∃ (S : OpenWorld.Schema OpenWorld.Fact OpenWorld.Ty Nat) (K : OpenWorld.Knowledge OpenWorld.Fact Nat)
      (offending : List (OpenWorld.Form OpenWorld.Fact)) (T T' : OpenWorld.Fact → Bool),
    OpenWorld.reported S K offending = [] ∧ OpenWorld.Consistent S K T ∧ OpenWorld.Consistent S K T' ∧
      (∀ φ ∈ offending, OpenWorld.eval2 T φ = false) ∧ (∃ φ ∈ offending, OpenWorld.eval2 T' φ = true)) ∧
  (∀ (O : List String) (R : List Join.JRule), R.any (Assumption.infers O) = false → Assumption.closedUnder R O = true →
    ∀ (n : Nat) (P W : List Fact), Assumption.Allows O P W →
      ∀ f ∈ Assumption.rounds R n P, f ∈ Assumption.rounds R n W) ∧
  ∃ (O : List String) (r : Join.JRule) (P W : List Fact), Assumption.infers O r = true ∧ Assumption.Allows O P W ∧
    ∃ f ∈ Join.derive P r, f ∉ Join.derive W r

/-- A query's answer (Core.Query, LambdaHost.OpenWorldEval): the core answers a query, a recipe over the app's fact
types, with the candidate rows its meaning over the stored population holds, the store read as the whole truth, and
over a closed world Definition 3's three-valued answer decides every row as the core's answer does. Over what is known,
the three-valued answer of each form is Kleene's strong logic over rows; it brackets the meaning in every completion of
what is known and only gains as more is read; a row is decided where every fact it rests on is covered, as a walk over
links that reads its dependence set covers it; derived fact types defined in terms of themselves are answered by
Fitting's fixpoint, the least, sound for every model of their rules; and the implementation's set-at-a-time forms keep
the bracket, an aggregate's excepted (Query.Answers, Query.Forms, Query.Coverage, Query.Recursion, Query.Shapes). -/
def QueriesKnown : Prop := Query.Answers ∧ Query.Forms ∧ Query.Coverage ∧ Query.Recursion ∧ Query.Shapes

/-- The app is built and run by the code proved. Lean's compiler runs, in place of a schema's strata, the strata of its
rules and aggregates the emitted forms close in, the decision whether its rules are stratified, the levels and the
rounds of levels these are read from, the tables of the fact types each fact type's write loads and changes, and the
schema's fact types listed once, which the census runs to emit an app's lambda, in place of the closings and the commit
the census's tests are answered by, and in place of lambda's value equality, which the runners' evaluator runs,
implementations each proved to answer as the definition does (`@[csimp]`: strata_eq_strataFast, strataA_eq_strataAFast,
stratB_eq_stratBFast, levels_eq_levelsFast, lvRoundsB0_eq_lvRoundsB0Fast, lvRounds_eq_lvRoundsL, rdTable_eq_rdTableFast,
chTable_eq_chTableFast, allFTs_eq_allFTsFast, closeSpec_eq_closeSpecFast, closeTSpec_eq_closeTSpecFast,
commitDSpec_eq_commitDSpecFast, veq_csimp); the grouping that the census asks through a table of what it gave for the
stored fact types is that grouping (Grouping.through_eq); and the proofs' objects are lambda's values: an
atom is an atom, a number a number, and T and F are lambda's truth values.

The program a host is served is that code's. The census is given the definitions an app is served as, by name, as the
values the theorems are about. It writes each list of functions among them as one construction (Den_listed) and each
form past a size as a definition of its own that the others call by name (Core.Share, rows_mean), and prints them in
lambda's grammar (Text), a statement each. Of whatever it prints so (serve_means): the text of lambda/base it read
beside the hosts and the text it printed are both of that grammar, the second read back as the definitions written,
every character of a text, every number and every sequence as it was (Text.read_written); the table the two make holds
each definition of lambda/base that the theorems are over, and any other name in it is one the mu resolves by its
definition alone, so what is proved over lambda/base holds over that table (OnBase); the table holds the definitions of
the store's driver, whichever is given; and over it each name the app is served under means the value the census was
given for it. Where one of those would fail it prints nothing and says why:
lambda/base past the grammar or not the one the theorems are over, a name given twice, or a number past 64 bits. What a
host then does with the table is Rules.Means, which is the evaluator the theorems are about (Rules.means_iff), and each
host is held to it by the applications LambdaHost/ConformanceTests.lean writes. -/
def CompiledAsProved : Prop :=
  @strata = @strataFast ∧ @strataA = @strataAFast ∧ @stratB = @stratBFast ∧ @levels = @levelsFast ∧
    @lvRoundsB0 = @lvRoundsB0Fast ∧ @lvRounds = @lvRoundsL ∧ @rdTable = @rdTableFast ∧ @chTable = @chTableFast ∧
    @CSchema.allFTs = @CSchema.allFTsFast ∧ @closeSpec = @closeSpecFast ∧
    @closeTSpec = @closeTSpecFast ∧ @commitDSpec = @commitDSpecFast ∧ @Mu.veq = @Mu.veqFast ∧
    (∀ (g : Grouping) (fts : List (String × List Verbalization.Words)), g.through (g.found fts) = g) ∧
    (∀ s, (Obj.a s).toV = .s s) ∧ (∀ k, (Obj.n k).toV = .n k) ∧ Core.T.toV = Mu.T ∧ Core.F.toV = Mu.F ∧
    (∀ (driver : List (String × V)) (reg : Reg) (cut : Nat) (baseText : String) (said : List (String × (Unit → V))) (ds : List (String × V)),
      serve driver cut baseText said = .ok ds →
        ServedAs driver reg baseText (String.join (ds.map fun d => Text.line d.1 d.2)) (said.map fun p => (p.1, p.2 ()))) ∧
    ∀ (defs : Defs) (reg : Reg), Rules.Nameless defs reg →
      ∀ f x v, Rules.Means defs reg f x v ↔ Algebra.Den defs reg f x = some v

/-- A deployed app needs no metamodel (LambdaHost.Deployed). An app served with no domain evolution never writes the
cells that hold its schema, the metamodel's populations, though a program evaluated over the store reads them; compiled
against them once, as the app's forms are emitted from the schema read off its facts with that schema in them, a program
reads none. Over a store of cells, whose programs are expressions over their argument, constants, a cell's contents, an
operation and a condition, the compile against a store replaces each read of a schema cell by that cell's contents
there: the compiled program answers what the program answers over that store (spec_eval) and reads no schema cell
(spec_reads), so a store that agrees with it on the business cells, whatever it holds of the schema's, answers the
compiled program as the full store answers the program (deployed_answers); a run of writes to business cells leaves
every schema cell as it was (run_keeps_meta), and compiled once against the store it starts from and performed over a
store that agrees with that one on the business cells, it leaves every business cell as the full run over the full
store does (deployed_run). -/
def DeployedNeedsNoMetamodel : Prop :=
  ∀ (V : Type) (Meta : String → Bool) (x : V),
    (∀ (s : Deployed.Store V) (e : Deployed.Expr V),
      Deployed.eval s x (Deployed.spec Meta s e) = Deployed.eval s x e) ∧
    (∀ (s : Deployed.Store V) (e : Deployed.Expr V), ∀ n ∈ Deployed.reads (Deployed.spec Meta s e), Meta n = false) ∧
    (∀ s s' : Deployed.Store V, Deployed.AgreeBusiness Meta s s' → ∀ e : Deployed.Expr V,
      Deployed.eval s' x (Deployed.spec Meta s e) = Deployed.eval s x e) ∧
    (∀ (w : List (String × Deployed.Expr V)) (s : Deployed.Store V), (∀ p ∈ w, Meta p.1 = false) →
      Deployed.AgreeMeta Meta s (Deployed.run x s w)) ∧
    ∀ (w : List (String × Deployed.Expr V)) (s s' : Deployed.Store V), (∀ p ∈ w, Meta p.1 = false) →
      Deployed.AgreeBusiness Meta s s' →
      Deployed.AgreeBusiness Meta (Deployed.run x s w)
        (Deployed.run x s' (w.map fun p => (p.1, Deployed.spec Meta s p.2)))

/-- A population's facts as LambdaHost.Instances writes them. -/
def instFacts (P : List Fact) : List Instances.Fact := P.map fun f => ⟨f.1, f.2⟩

/-- What an instance is, and where a mandatory is judged (LambdaHost.Instances). An object is an instance of a type
where it plays one of the type's roles: a fact holds it at a position the type plays. Judged over the objects the roles
say are instances, a mandatory role's violations are exactly the instances that do not play it
(judged_over_played_exact); judged over the objects a filing of instances names, a mandatory can miss them, as some
population holds a violation no such filing finds (filed_misses); and a write that only adds facts leaves no violation
but one before it or one on an object of a fact it adds (write_violations_local), so a write is judged by what it adds
(DeltaWrite). The core's mandatory verdict, over the fact types and positions its player plays (mcSpec), is that
judgment: where the schema's player of a role is the mandatory's type exactly at the roles the verdict lists, an object
is in the verdict exactly where it violates the mandatory over the instances the roles say (mcSpec_instances). -/
def InstancesPlayed : Prop :=
  (∀ (sch : Instances.Schema) (P : List Instances.Fact) (T ft : String) (i : Nat) (x : String),
    Instances.Violation P ft i (Instances.Plays sch P T) x ↔ Instances.Plays sch P T x ∧ ¬ Instances.Has P ft i x) ∧
  (∃ (sch : Instances.Schema) (P : List Instances.Fact) (filed : List (String × String)) (T ft : String) (i : Nat)
      (x : String), Instances.Violation P ft i (Instances.Plays sch P T) x ∧
        ∀ y, ¬ Instances.Violation P ft i (fun y => (y, T) ∈ filed) y) ∧
  (∀ (sch : Instances.Schema) (P W : List Instances.Fact) (T ft : String) (i : Nat) (x : String),
    Instances.Violation (P ++ W) ft i (Instances.Plays sch (P ++ W) T) x →
      Instances.Violation P ft i (Instances.Plays sch P T) x ∨ ∃ f ∈ W, x ∈ f.args) ∧
  ∀ (P : List Fact) (plays : List (String × Nat)) (sch : Instances.Schema) (T ft : String) (k : Nat),
    (∀ f p, (f, p) ∈ plays ↔ sch f p = T) → ∀ x,
      x ∈ mcSpec P plays ft k ↔ Instances.Violation (instFacts P) ft k (Instances.Plays sch (instFacts P) T) x

/-- AST: the app runs as an applicative state transition system, each create one application of the mu to the population
and the input. Create closes their entered facts, those of a fact type no rule or aggregate derives and those a
machine's step writes (stepHeads), stratum by stratum, each stratum adding its aggregates' facts and then its rules' in
finitely many rounds, and commits the closed population where it validates (Lemma 1, Theorem 1). An entity's status is a
fact, the one the population stores or the status the machine starts at; create keeps every status the population
stores, and a move takes an entity to the status
Admissibility's command for its event gives it, wherever that command commits (Proposition 2). Every component of the
representation, a rate limit, a transformation and a subscription are applications of the app's forms, and Corollary 4's
authorization and who may read are stated of their specifications (Proposition 3, Corollaries 4 and 5). The app's step
at a tenant, a cell holding a whole store, writes the tenant's FILE cell and no other (Proposition 4). A host's
registered functions are consulted only at an atom that neither a definition, apply nor a primitive resolves, and over
definitions that carry their origin, an evaluation that fails reaches one that is not compiled, and logic that reaches
only compiled definitions answers alike on every host (Corollary 7). Beside the paper's claims, which are semantic: the
Lean host's runner answers create as the mu does, what a uniqueness constraint's forms cost in applications, over the
population and over its fact type's relation, where one write's check costs the same whatever the relation's size
(RelationChecks), and that a write over a store that validates is answered by loading the facts of the fact types it
reaches (LocalWrite), and a write is judged by the violations it adds to those its loaded facts have under the rules,
refused naming them, which is the local create's verdict where the store validates, and is judged over a store closed
under the rules by closing only what the rules that read a fact type the write changes derive (JudgedWrite), and a write
over a store held as a table is judged from what it adds, which agrees with the judged create over the table's facts,
and behind a check that each fact fits a place the store keeps asks nothing of the input (DeltaWrite), and a store holds
the model of what was entered, an entered value in the place of the default a rule gives, and what was entered is told
again from the store and the rules, and a write over it is judged as closing the model anew would judge it wherever no
fact it adds stops a rule deriving a fact the store holds, none is one an aggregate reads that the store lacks, and it
breaks no key of a fact type with a default, all three of which the judged write answers with it
(DeltaExact); and a store at rest is checked by finding each fact type's rows, and what a constraint
compares them with, by key, which lists each constraint's violations over the facts it holds (WholeCheck); and a change
to the facts or to the rules, of rules that deny nothing, is installed incrementally: DRed
over the closure before it gives exactly the closure after it, and examines only what the change reaches, and an
insertion costs at most its writes and the ground clauses that read what it writes and adds, its writes alone where no
rule reads them (IncrementalInstall); with denied legs and aggregates, a change is installed stratum by stratum: the
schema's model is Incremental's stratified install of its strata read as ground rules, each stratum reading the facts it
denies and those it folds as the final store holds them, and DRed from the install before a change gives exactly the
changed schema's model, wherever each aggregate folds a group's values to one answer in any order, as a count does
(StratifiedInstall). A query, a recipe over the app's fact types, is answered by its meaning over the stored population,
which over a closed world is Definition 3's three-valued answer, every row decided; over what is known, the three-valued
answer brackets the meaning in every completion of it, gains only as more is read, decides a row whose facts are
covered, and answers derived fact types defined in terms of themselves by Fitting's fixpoint (QueriesKnown). An
obligation's constraint warns and commits: its violations over a population are what the mu answers for one form, and
create reads the app's schema alone (DeonticWarns). Definition 3 reads the app's facts three-valued, true where stored,
false where explicitly negated or absent from a fact type read under the closed world, unknown otherwise: a denied leg's
minus is its "not" over a closed-world fact type, and a reported deontic violation is genuine under every full truth
consistent with what is known, while over an open world none reported guarantees nothing (OpenWorldRead). The app is
Backus's AST itself (Definition 1, Core.AST): RESETs start a state whose SYSTEM cell holds the app's program, each typed
input steps it to create's verdict and the state with FILE holding what create commits, a tenant with definitions of its
own steps alone, and an extension changes the SYSTEM and FACTTYPES cells alone (Corollary 6), each step as Backus's
transition rule says (SystemRules, ASTSystem). The fact types are FFP objects of the state, and an input not typed on
them is refused (Core.FactTypes). Backus's algebra of programs holds of the definitions every app's state holds, so its
programs may be transformed by his identities, and lambda's own definitions are transformed and costed by them as they
are written (ProgramsAlgebra). The app is built and run by the code proved (CompiledAsProved). An app served with no
evolution of its domain can be compiled against its schema once: the program reads no cell of the schema's, so a store
of the business cells alone answers it, and its runs of writes, as the full store does (DeployedNeedsNoMetamodel). An
app whose domain evolves holds its definition, and between two extensions the rules and constraints it runs on a write
can have the definition worked into them, with the same model and the same verdict (Residual). The core
judges a mandatory over the objects that play a role of its type, which a filing of instances can miss, and a write that only adds facts leaves no violation but one before
it or one on an object it names (InstancesPlayed). A write follows its change
from the changed facts alone, stratum by stratum, and what that leaves is the model of what is given after it, whatever
else the store holds (WriteBounds, Change.Correct). That is proved of the method: that the forms emitted for it
(Core.ChangeForms) compute its rounds is tested by running them, and not proved here. WriteBounds checks timed runs on
named process paths too. Its guard agreement covers the generated event
filter, the offer under faithful indexed reads, and recorded passages for fixed machines. The board costs, workload
coverage and any bound on the number of dispatches through a loop are deployment obligations. A request the core makes is
tried at most once more than there are pauses, a call that would do more when made twice arrives at most once, and it is
owed still exactly where no attempt may have arrived (Retry), given what the registered fetch says of each attempt.
A store keeps what was entered of a semi-derived fact type under a name of its own, so an entered fact stays when a
rule no longer gives it, and what is proved of a write over any schema is so over that one (EnteredExact).
A compile over a store of the compile before is a change of facts: by the rules both have, either store stands with its
facts of the fact types whose rules changed as entered, and what the next one holds of those is the model of their rules
alone over what they read (Serve.Install.Exact), given that each change is made as the write path is proved to.
What a command costs is what it asks: in k steps it reads at most k definitions and asks at most k questions, and
whatever else the readings declare or the store holds, it takes the same k steps to the same answer (CostsWhatItAsks).
The commands a host calls answer over the store what they say (Serve.Answering): query the rows its recipe means, get
the facts in which its subject plays a role, ask the populations that pass its tests, validate each constraint that the
store violates with what violates it, say a row in each reading of its fact type, and assert, create, replace and
retract the change of the facts their arguments name, which none asks for where a fact names another than the caller in
a role that only the writer fills. resource shows what stands at an address, as far as the store grants it to the
caller, actions offers exactly the Transitions that the store admits and the caller may fire, and submit writes the one
fact of a command offered so, or nothing. The table a compile prints gives each command what it asks
(Publication.Standing), so what is taken as given is what SQLite answers for the statements of the app's mapping. -/
def RunByAST (reg : Reg) : Prop :=
  (∀ (Q : List Fact) (S : CSchema), readC? Q = some S →
    DerivationFinite S ∧ StateTransfer reg S ∧ RepresentationDerived reg S ∧ PolicyRepresentable reg S ∧
      SubscriptionRepresented reg S ∧ TenantIsolated reg S ∧ HostBoundary S ∧ CreateRuns reg S ∧ VerdictCost S ∧
        BuildCost reg S ∧ RelationChecks reg S ∧ LocalWrite reg S ∧ JudgedWrite reg S ∧ DeltaWrite reg S ∧
          DeltaExact reg S ∧ EnteredExact reg S ∧ WholeCheck reg S ∧ IncrementalInstall S ∧ StratifiedInstall S ∧ ASTSystem reg S) ∧
  (∀ (p : List Fact) (m : Bootstrap.Model) (s : CSchema), Bootstrap.replay p = .ok (m, s) →
    DerivationFinite s ∧ StateTransfer reg s ∧ CreateRuns reg s ∧ ASTSystem reg s) ∧
  SingleTransition ∧ DeonticWarns reg ∧ SystemRules reg ∧ ProgramsAlgebra reg ∧ CostsWhatItAsks ∧ FoundByHalving reg ∧ OpenWorldRead ∧
    QueriesKnown ∧ CompiledAsProved ∧ DeployedNeedsNoMetamodel ∧ Residual.Correct ∧ InstancesPlayed ∧ WriteBounds reg ∧
    Retry.Correct ∧ Actor.Signed ∧ Serve.Install.Exact reg ∧ Serve.Answering reg

/-! ### HATEOAS: the controls read off what the app commits are the admissible ones -/

/-- Theorem 2 (Generated-control representation), for the transition controls (Definition 8 (i)), of an app whose schema
declares the uniqueness of an entity's stored status, of a transition's event and of its target, whether or not it
declares a user (du; the engine reads it as whether M holds a designation), over a population P and an input I whose
facts of the instance-of, status, event and target fact types are pairs, as are those the schema's rules and aggregates
derive of them, and whose facts hold a value at each position the schema's mandatory constraints read, where the
population M the schema closes from them validates. Then the mu's create over P and I commits M where VerdictsFit holds
of it and each aggregate's fold answers (as in Theorem 1); an entity's status is the one M stores for it, or where M
stores none and the entity is of a type the machine is for, the status the machine starts at (initialOf), which is a
status M holds initial in the machine, and the one M holds wherever it holds at most one, as the metamodel declares, in
a sentence of a form the core does not compile (Core.Readings); each transition defined in the machine with a source, an
event and a target is read whole, labeled by its event; every link is an event M holds for a transition of the machine,
none is readOp where M holds no event so named, and a link is offered only for an entity of a type the machine is for;
the entities held are exactly those of a type the machine is for, and where at most one of an entity's types has a
machine, the machine is for it exactly where it is for that type; no grant is of the empty caller; where no rule or
aggregate derives the designation fact type or a fact type the population and the input designate (GrantsAsserted), M's
grants are theirs; for every caller, the links for an entity are exactly the operationally admissible labels and exactly
the labels whose commands, as Admissibility's create runs them over the machine read off M, commit and fire; and
navigation (navigate, so defined) offers a caller who may read those links, and one who may not, nothing. -/
def TransitionControls (reg : Reg) (S : CSchema) : Prop :=
  ∀ (P I : List Fact) (N : Machine) (du : Bool),
    BinOn [N.instOf, N.current, N.event, N.to] (P ++ I) → PosOn S.mcPos (P ++ I) →
    RulesOn [N.instOf, N.current, N.event, N.to] S.rules → AggsOn [N.instOf, N.current, N.event, N.to] S.aggs →
    (N.current, [0]) ∈ S.ucs → (N.event, [0]) ∈ S.ucs → (N.to, [0]) ∈ S.ucs →
    let M := modelSpec S (entered S.lv (P ++ I))
    validSpec S M = true →
      (VerdictsFit S M → answersSpec S (entered S.lv (P ++ I)) = true →
        Den dedupTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj M, T]).toV) ∧
      (∀ e s, (admPop N M).status e = some s ↔ (N.current, [e, s]) ∈ M ∨ ((∀ s', (N.current, [e, s']) ∉ M) ∧
        (∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧ initialOf N M = some s)) ∧
      (∀ s, initialOf N M = some s → (N.initial, [s, N.smd]) ∈ M) ∧
      ((∀ s₁ s₂, (N.initial, [s₁, N.smd]) ∈ M → (N.initial, [s₂, N.smd]) ∈ M → s₁ = s₂) →
        ∀ s, (N.initial, [s, N.smd]) ∈ M → initialOf N M = some s) ∧
      (∀ t ev s s', (N.defined, [t, N.smd]) ∈ M → (N.from, [t, s]) ∈ M → (N.event, [t, ev]) ∈ M →
        (N.to, [t, s']) ∈ M → (⟨ev, s, s'⟩ : Admissibility.Transition) ∈ (admSchema N du M).transitions) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        (∃ x, (N.defined, [x, N.smd]) ∈ M ∧ (N.event, [x, l]) ∈ M) ∧
        ((∀ x, (N.event, [x, readOp]) ∉ M) → l ≠ readOp)) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e →
        ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e, e ∈ (admPop N M).holds ↔ ∃ ty, (N.instOf, [e, ty]) ∈ M ∧ (N.forType, [N.smd, ty]) ∈ M) ∧
      (∀ e ty, OneMachineType N M e → (N.instOf, [e, ty]) ∈ M → HasMachine N M ty →
        (ofMachine N M e = true ↔ (N.forType, [N.smd, ty]) ∈ M)) ∧
      (∀ c l, (c, l) ∈ (admPop N M).grants → c ≠ "") ∧
      (GrantsAsserted S.lv (P ++ I) → (admPop N M).grants = (admPop N (P ++ I)).grants) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        Admissibility.Adm (admSchema N du M) (admPop N M) e c l) ∧
      (∀ c e l, l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e ↔
        (Admissibility.create (admSchema N du M) (admPop N M) ⟨l, e, c⟩).fires = true) ∧
      (∀ c e, mayRead c M = true →
        navigate N du M c e = Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
      (∀ c e, mayRead c M = false → navigate N du M c e = [])

/-- Theorem 2 (Generated-control representation), for the relational controls (Definition 8 (ii)), of the app the
readings compile to (schemaOf): its relational controls are given by multiplicity. Every binary fact type the readings
declare is a relation navigation reads (relsOf), with its roles' nouns as the fact type is declared, and only those; at
each of its roles, a uniqueness spans that role alone exactly where the app validates one there, and over every
population that validates, a role with one relates each of its players to at most one of the other's. From a player of a
role the fact type gives the peer control where that role has a uniqueness alone, the children and their collection
where the other role has one, and the collection where neither has (Admissibility.AdmNav): a many-to-one fact type gives
its many side the peer and its one side the children and their collection, a one-to-one fact type gives each side all
three, and a many-to-many fact type gives each side the collection. A relational control is admissible by Definition
8 (ii)'s condition, Admissibility having no command for one, and the controls follow an entity's types, so a peer
control may name no entity. Over any population M and the machine read off it, with the entities M holds an instance
fact of, each with the types M's instance facts give it (appPop, typesIn): the relational links for an entity are
exactly the admissible relational controls; reading, as Admissibility authorizes it, is what the app lets a caller read
(mayRead), wherever the schema declares a user (du) exactly where M designates an authorization fact type; the
transition links over those entities are those TransitionControls states, over the entities of the machine's types; the
links of both kinds are exactly Definition 8's admissible controls, each admissible in one of its two ways; and a
control map H authored apart from the schema that offers a caller, for an entity, every admissible control of either
kind and only such controls offers exactly the links of both kinds (allLinks; Corollary 2, over both kinds), whose
transition links, to a caller who may read, are what the app's navigation offers (ControlMapNonredundant). Unary and
n-ary fact types' controls are not stated. -/
def RelationalControls : Prop :=
  ∀ (objs : List Verbalization.Obj),
    (∀ prim a b, prim ∈ declared objs → Join.nounsOf prim = [a, b] →
      ∃ r ∈ relsOf objs, ftKey objs prim = some r.factType ∧ r.first = nounName a ∧ r.second = nounName b) ∧
    (∀ r ∈ relsOf objs, ∃ prim a b, prim ∈ declared objs ∧ ftKey objs prim = some r.factType ∧
      Join.nounsOf prim = [a, b] ∧ r.first = nounName a ∧ r.second = nounName b) ∧
    (∀ r ∈ relsOf objs, ∀ i < 2, r.unique i = true ↔ (r.factType, [i]) ∈ (schemaOf objs).ucs) ∧
    (∀ M, validSpec (schemaOf objs) M = true → ∀ r ∈ relsOf objs, ∀ i < 2, r.unique i = true →
      ∀ x y y', atRole i x y ∈ ofType M r.factType → atRole i x y' ∈ ofType M r.factType → y' = y) ∧
    ∀ (M : List Fact) (N : Machine) (du : Bool),
      (∀ c e n, n ∈ Admissibility.navLinks (admSchema N du M) (appPop N M) (relsOf objs) (typesIn N.instOf M)
          readOp c e ↔
        Admissibility.AdmNav (admSchema N du M) (appPop N M) (relsOf objs) (typesIn N.instOf M) readOp e c n) ∧
      (du = !(designRows M).isEmpty →
        ∀ c, Admissibility.authorized (admSchema N du M) (appPop N M) c readOp = mayRead c M) ∧
      (∀ c e, Admissibility.links (admSchema N du M) (appPop N M) c e =
        Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
      (∀ c e k, k ∈ Admissibility.allLinks (admSchema N du M) (appPop N M) (relsOf objs) (typesIn N.instOf M)
          readOp c e ↔
        Admissibility.AdmAll (admSchema N du M) (appPop N M) (relsOf objs) (typesIn N.instOf M) readOp e c k) ∧
      ∀ H : String → String → List Admissibility.Control,
        (∀ c e k, k ∈ H c e ↔
          Admissibility.AdmAll (admSchema N du M) (appPop N M) (relsOf objs) (typesIn N.instOf M) readOp e c k) →
        ∀ c e k, k ∈ H c e ↔
          k ∈ Admissibility.allLinks (admSchema N du M) (appPop N M) (relsOf objs) (typesIn N.instOf M) readOp c e

/-- Corollary 2 (Control-map nonredundancy), of the app's transition controls (Definition 8 (i)): over any population M,
with admissibility as the app's machine reads M (Admissibility.Adm over admSchema and admPop, where an entity's status
is the one M stores for it or the status the machine starts at), a control map H authored apart from the schema that
offers a caller, for an entity, every operationally admissible label and only such labels offers exactly the app's
links, and, to a caller who may read M, exactly what the app's navigation offers. Where the schema makes an entity's
stored status and a transition's event and target functional and M validates, as TransitionControls has it, that
admissibility is Definition 8 (i)'s. The statement names no schema: it holds of the machine read off any population. -/
def ControlMapNonredundant : Prop :=
  ∀ (M : List Fact) (N : Machine) (du : Bool) (H : String → String → List String),
    (∀ c e l, l ∈ H c e ↔ Admissibility.Adm (admSchema N du M) (admPop N M) e c l) →
      (∀ c e l, l ∈ H c e ↔ l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e) ∧
      ∀ c e, mayRead c M = true → ∀ l, l ∈ H c e ↔ l ∈ navigate N du M c e

/-- Who may fire beside who may read, over Core.Controls's hand model of an app that designates `User may Operation`:
sal may `Note has Stamp` and holds no grant of reading, and bob holds no grant. The Note machine starts at Draft, and
its transition t1 goes on that event from Draft to Stamped; t2, of another machine, goes on the same event from Draft to
Filed. n1 stands at its stored status Stamped, and n2, of which none is stored, at Draft. Over n2, sal is offered the
event, though sal may not read, and bob and the empty caller are offered nothing; over n1, at Stamped, none of the three
is offered anything; a screen offers sal nothing, since sal may not read; and the move of n2's stamp stores n2 at
Stamped, t1's target, not at Filed, t2's (gate_ops_store). -/
def GrantedLinks : Prop :=
  (admPop gateOpsMachine gateOps).status "n1" = some "Stamped" ∧
    (admPop gateOpsMachine gateOps).status "n2" = some "Draft" ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n2" =
      ["Note has Stamp"] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n2" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n2" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "sal" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "bob" "n1" = [] ∧
    Admissibility.links (admSchema gateOpsMachine true gateOps) (admPop gateOpsMachine gateOps) "" "n1" = [] ∧
    navigate gateOpsMachine true gateOps "sal" "n2" = [] ∧
    (admPop gateOpsMachine (moveSpec gateOpsMachine gateOps "Note has Stamp" "n2")).status "n2" = some "Stamped"

/-- HATEOAS: the controls read off what the app commits are exactly Definition 8's admissible controls, as Admissibility
models them. For every machine whose stored status, transition event and transition target the schema declares unique,
and every population and input whose model validates, the transition controls are, for every entity and caller, exactly
the labels whose transitions the caller may take on the entity, authorization as Core.Grant models it included (Theorem
2, for the transition controls); the relational controls are those the multiplicity of each binary fact type the
readings declare gives at the roles the entity's types play (Theorem 2, for the relational controls); and a control map
written apart from the model that offers exactly the admissible controls repeats them (Corollary 2). A caller an
operation's grant names is offered its transitions though the caller may not read, and a screen offers that caller
nothing (GrantedLinks). The compiled resource resolver matches the advertised navigation map independently of
the population. The subsequent subject probes bind one identifier. Given the corresponding role replies, facts for
other identifiers cannot affect their membership (RouteResolution). For each requested target, looking up grants by
its spellings preserves the permission decision including fallback (GrantProjection). An entity's representation is read
as Theorem 2 has nav(e): at each role its object types play, bound to it, by as many statements as those types and the
schema say, whatever the store holds; every fact of the model in which it plays a role is read so and nothing that
does not name it, and a constraint asked about the entity gives over what it reads from the entity's roles the rows
that hold the entity over the store; and a write that asks whether each object at some roles is an instance finds the
same ones where it asks this only at the roles that do not file who plays them (Core.Subject.Correct). Matching SQL
replies are a host obligation. This does not identify every guard or command in the generated menu with an abstract
transition. -/
def ServedByHATEOAS (reg : Reg) : Prop :=
  (∀ (Q : List Fact) (S : CSchema), readC? Q = some S → TransitionControls reg S) ∧ RelationalControls ∧
    ControlMapNonredundant ∧ GrantedLinks ∧ Serve.Resource.RouteResolution ∧ Serve.NavPolicy.GrantProjection ∧
    Subject.Correct reg

/-! ### Table 1: the paper's declaration, run as an app -/

/-- The paper's declaration (its listing in Section 2) as a population of the metamodel's fact types: the machine Order
is for Order and starts at In Cart; place goes from In Cart to Placed, ship from Placed to Shipped. It departs from the
listing twice. Each transition is defined in the machine, which the listing leaves unsaid and the metamodel asks
(`Each Transition is defined in exactly one State Machine Definition`). And place is triggered by the fact type the
listing declares, `Order is placed by Customer`, where the listing names its trigger by the reading
`Customer places Order`, which it does not declare, so as written the listing triggers place by no fact type it declares
(the engine names an event by the fact type of its reading, main:event_ftid). The listing's entity types and reference
schemes are not facts here: a command's values are the strings it names, o1 an Order by the fact create(o) asserts, and
c1 of no type, since no command asserts one. -/
def orderDecl : List Fact :=
  [("StateMachineDefinitionIsForObjectType", ["Order", "Order"]),
   ("StatusIsInitialInStateMachineDefinition", ["In Cart", "Order"]),
   ("TransitionIsDefinedInStateMachineDefinition", ["place", "Order"]),
   ("TransitionIsFromStatus", ["place", "In Cart"]),
   ("TransitionIsToStatus", ["place", "Placed"]),
   ("TransitionIsTriggeredByEventType", ["place", "OrderIsPlacedByCustomer"]),
   ("TransitionIsDefinedInStateMachineDefinition", ["ship", "Order"]),
   ("TransitionIsFromStatus", ["ship", "Placed"]),
   ("TransitionIsToStatus", ["ship", "Shipped"]),
   ("TransitionIsTriggeredByEventType", ["ship", "CustomerShipsOrder"])]

/-- The machine of the paper's declaration, read through the metamodel's fact types. -/
def orderMachine : Machine :=
  { smd := "Order", forType := "StateMachineDefinitionIsForObjectType",
    instOf := "ObjectTypeInstanceIsInstanceOfObjectType", defined := "TransitionIsDefinedInStateMachineDefinition",
    «from» := "TransitionIsFromStatus", event := "TransitionIsTriggeredByEventType", to := "TransitionIsToStatus",
    initial := "StatusIsInitialInStateMachineDefinition", current := "StateMachineIsCurrentlyInStatus" }

/-- The declaration's schema, written here and not read from the listing's sentences:
`Each Order is placed by at most one Customer`, with the metamodel's uniquenesses TransitionControls asks, of an
entity's stored status, of a transition's event and of its target. -/
def orderSchema : CSchema :=
  ⟨[("OrderIsPlacedByCustomer", [0]), ("StateMachineIsCurrentlyInStatus", [0]),
    ("TransitionIsTriggeredByEventType", [0]), ("TransitionIsToStatus", [0])], [], [], [], [], [], [], []⟩

/-- Table 1's create(o): o1 is an Order. -/
def createOrder : List Fact := [("ObjectTypeInstanceIsInstanceOfObjectType", ["o1", "Order"])]

/-- Table 1's place(c, o): c1 places o1. -/
def placeOrder : List Fact := [("OrderIsPlacedByCustomer", ["o1", "c1"])]

/-- Table 1's ship(c, o): c1 ships o1. -/
def shipOrder : List Fact := [("CustomerShipsOrder", ["c1", "o1"])]

/-- The role players of the declaration's two trigger readings. Order plays role 1 of place
and role 2 of ship. The identifier of a Customer alone cannot move an Order. -/
def orderRoles : TriggerRoles :=
  ⟨"Order", [], fun
    | "OrderIsPlacedByCustomer" => some ["Order", "Customer"]
    | "CustomerShipsOrder" => some ["Customer", "Order"]
    | _ => none⟩

/-- A row of Table 1, the command I written over P: the mu's create commits I as it is, and the write stores the moves
of I's facts for o1 (writeMoves, which no form of the app computes); o1 then stands at st, and the transition controls
offered for it to every caller are ls. -/
def TableRow (reg : Reg) (P I : List Fact) (st : String) (ls : List String) : Prop :=
  Den dedupTable reg (createWV orderSchema) (Obj.q [popObj P, popObj I]).toV = some (Obj.q [popObj (P ++ I), T]).toV ∧
    (admPop orderMachine (writeMoves orderMachine orderRoles (P ++ I) I "o1")).status "o1" = some st ∧
    ∀ c, Admissibility.links (admSchema orderMachine false (writeMoves orderMachine orderRoles (P ++ I) I "o1"))
      (admPop orderMachine (writeMoves orderMachine orderRoles (P ++ I) I "o1")) c "o1" = ls

/-- The state Table 1's create(o) writes. -/
def orderInCart : List Fact := writeMoves orderMachine orderRoles (orderDecl ++ createOrder) createOrder "o1"

/-- The state Table 1's place(c, o) writes. -/
def orderPlaced : List Fact := writeMoves orderMachine orderRoles (orderInCart ++ placeOrder) placeOrder "o1"

/-- Table 1 (Symbolic execution of the declaration), of the app whose schema is written for the paper's declaration
(orderSchema), read back off its description as facts. Each of the table's commands is written in turn over the
declaration: the mu's create commits it, and the write stores the moves of its facts for o1 (writeMoves, as the engine's
write stores them beside what create commits, store:step_put; no form of the app computes them). The first command,
create(o), asserts that o1 is an Order, which puts o1 at the status the machine starts at; place and ship assert no fact
the machine is read from, so create alone moves no status for them (commit_keeps_machine), and their moves do. After
each, o1's status and the transition controls offered for it, as the machine reads them off the population the write
leaves (admPop and Admissibility.links, Theorem 2's links: TransitionControls), are the table's: In Cart and place,
Placed and ship, Shipped and none. A control is labeled by its event (Core.Controls), so place is offered as the fact
type that triggers it, `Order is placed by Customer`, and ship as `Customer ships Order`; the declaration declares no
user, so every caller is offered them. The representation the app emits lists its links by fact type (Core.linksSpec).
Even if a Customer shares an Order's identifier, shipping a different Order leaves the former's fold unchanged. -/
def SymbolicExecution (reg : Reg) : Prop :=
  readC? (describeC orderSchema) = some orderSchema ∧
    TableRow reg orderDecl createOrder "In Cart" ["OrderIsPlacedByCustomer"] ∧
    TableRow reg orderInCart placeOrder "Placed" ["CustomerShipsOrder"] ∧
    TableRow reg orderPlaced shipOrder "Shipped" [] ∧
    ∀ (D pre post : List Fact) (e other : String), other ≠ e →
      writeMoves orderMachine orderRoles D (pre ++ ("CustomerShipsOrder", [e, other]) :: post) e =
        writeMoves orderMachine orderRoles D (pre ++ post) e

/-! ## Each holds of an app generated from facts -/

/-! ### CSDP: the app is designed as readings, and its design is facts -/

theorem readingsCanonical (Sg : Segmenter) : ReadingsCanonical Sg :=
  ⟨fun _ hr => ⟨(Verbalization.canonicalization Sg (r' := []) hr).1, Verbalization.nf_admitted Sg hr⟩,
    fun _ _ h => ⟨Verbalization.nf_idem (Verbalization.roundTrip Sg) h,
      Verbalization.nf_equiv (Verbalization.roundTrip Sg) h⟩,
    fun _ _ h h' e => Verbalization.verbalize_injective Sg h h' e,
    fun sch hs => ⟨Verbalization.roundTripFT Sg sch hs, fun F hF i j hi hj =>
      ⟨Verbalization.parseFT_reading Sg sch hs F hF i hi, Verbalization.readings_equiv Sg sch hs F hF i j hi hj,
        Verbalization.nf_reading Sg sch hs F hF i hi⟩⟩,
    fun F R hlen => Verbalization.render_nouns F R hlen,
    fun a p b q hap haq hw =>
      ⟨Verbalization.nf_subsetForm Sg a p b q hap haq hw, Verbalization.subsetForm_equiv Sg a p b q hap haq hw⟩,
    fun c a as hq ht hs hw => Verbalization.ifThen_equiv Sg c a as hq ht hs hw,
    fun c a cs as hq ht hs hw => Verbalization.ifThenJ_equiv Sg c a cs as hq ht hs hw,
    fun c a as hq ht hw => Verbalization.forEachIf_equiv Sg c a as hq ht hw,
    fun a p hap hw => Verbalization.itselfForm_equiv Sg a p hap hw,
    fun r hw => Verbalization.cycleForm_equiv Sg r hw,
    fun a p ante imp c k hk ht hw => Verbalization.ifRingForm_equiv Sg a p ante imp c k hk ht hw,
    fun ns r hw => Verbalization.inEachForm_equiv Sg ns r hw,
    fun a p q hq => Verbalization.parseRestricted_ifThen Sg a p q hq,
    fun a p q hq => Verbalization.parseRestricted_ofNoun Sg a p q hq,
    fun _ _ _ h => ⟨restrictedIn_spec h, fun _ _ h0 hk hr ha => restrictedIn_unique h h0 hk hr ha⟩,
    fun _ _ _ h => Verbalization.wf_of_restricted Sg h,
    fun _ _ _ _ h0 ha hn hl hs => Verbalization.relAtoms_that Sg h0 ha hn hl hs,
    fun _ h => Verbalization.relAtoms_plain Sg h,
    fun _ _ h => Verbalization.wf_of_relative Sg h,
    fun _ _ _ _ _ hs hv hok hn => ⟨clauseInFull_short hs hv hok hn, by
      rw [clauseInFull_short hs hv hok hn]; exact Verbalization.parseAtom_atomToks Sg _ hok⟩,
    fun _ _ _ _ _ _ _ _ h0 ha hn hl hq hs hv hok hc hp => clauseInFull_that h0 ha hn hl hq hs hv hok hc hp,
    fun _ _ _ _ hs hw hne => ⟨withLiterals_rule hs hw hne, Verbalization.parse_verbalize Sg _ hw⟩,
    fun _ _ h => wf_of_withLiterals h,
    fun a b art p ha hart ha0 hb0 => Verbalization.definedSubtype_eq a b art p ha hart ha0 hb0,
    fun _ _ h => Verbalization.definedSubtypeOf_eq Sg h,
    fun _ _ _ _ hpq _ _ _ hv => Join.alt_fact (Join.permOf_permB hpq) hv,
    fun _ _ h => resolve_declared h, fun _ _ _ h => ftKey_some h, fun _ _ _ _ h => resolve_some h,
    fun _ _ _ _ _ _ ho ha hn hone hp => resolve_of_alt ho ha hn hone hp,
    fun _ _ h2 hd => permOf_unsettled h2 hd,
    fun _ _ hp hs => permOf_complete hp hs,
    fun _ _ _ _ _ b h hr => ⟨by simpa [hr] using firstRole_lt h, firstRole_nouns h hr,
      fun _ hres hab =>
        (Prod.mk.inj (Option.some.inj (h.symm.trans (firstRole_ring hres (a := b) (by rw [hr, hab]))))).2⟩,
    fun _ _ _ _ h => placed_nouns h,
    fun _ _ _ _ hp hq f => by rw [chainA_primary]; exact Join.chain_derive hp hq f,
    fun objs c p q r hr => ⟨chainRule_out objs c p q r hr, chainRule_derive hr⟩,
    fun _ _ _ _ _ _ _ _ _ _ hc hp hq hd => chainRule_of hc hp hq hd,
    fun _ _ _ _ _ _ => Join.jruleOf_spec, fun _ _ _ _ _ _ => Join.atomLeg_spec,
    fun _ _ _ _ _ => Join.anteLeg_spec, fun _ _ _ _ _ => Join.isLeg_some, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Join.mem_supersIn, fun _ _ _ _ h => Join.mem_ancestorsIn h,
    fun _ _ _ _ => Join.memberLeg_some, fun _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => InFull.raise_said,
    fun _ _ _ _ => InFull.raisedNouns_spec, fun _ _ _ _ _ _ => InFull.raiseAtom_spec,
    fun _ _ _ => InFull.mem_memberObjs, fun _ _ _ h => InFull.memberObjs_declares h,
    fun _ _ _ => Cycles.restated_acyclic, fun _ _ => Cycles.traversed_other,
    fun _ _ _ h => ⟨Cycles.mem_traversed h, Cycles.acyclic_traversed h⟩, Cycles.atMostOne_pairs,
    fun _ _ _ h => Denied.affirm_said h, fun _ _ _ _ h => Denied.affirm_spec h,
    fun _ _ hQ hR o => Denied.denials_says hQ hR o,
    fun _ _ _ _ hk hQ hS o => Conjoined.says_read hk hQ hS o,
    fun _ _ _ hg ho hc hd hn _ n cs as f => Named.concludes_named hg ho hc hd hn n cs as f,
    fun _ _ hr h => derive_unbound hr h,
    fun _ _ _ _ h => Wording.fits_said h, fun _ _ _ _ _ h => Wording.asRead_spec h,
    fun _ _ _ _ h hr => Wording.once_gives h hr, Wording.once_unique,
    fun _ _ _ _ _ _ har hjs hj hc few _ hb => Counts.counted_tests har hjs hj hc few hb, Bounds.cmpVerb_says,
    fun _ _ _ _ vs har hj => Bounds.possible_tests har hj vs,
    fun a b art p ha hart ha0 hb0 => InFull.definedRule_eq a b art p ha hart ha0 hb0, Join.argsOf_getElem?,
    fun _ _ _ _ _ _ _ _ ha ha' ht ht' hv hv' => Join.argsOf_var ha ha' ht ht' hv hv',
    fun _ _ h => Join.varKey_links_nil h, Join.holds_not,
    fun r k => ⟨Join.nounAt_zero r, Join.nounAt_succ r k⟩, Join.keyOf_eq, Join.varKey_eq,
    fun al k => ⟨Join.follow_zero al k, fun n => Join.follow_succ al n k⟩, Join.links_eq, fun _ _ _ => Join.linkOf_some,
    Join.subPairs_eq, fun _ _ => Join.subPairOf_some, Join.instanceNoun_eq,
    fun ps a b => ⟨Join.isSubOf_zero ps a b, fun n => Join.isSubOf_succ ps n a b⟩,
    fun _ _ _ => Join.subAtom_some, fun _ _ => Join.cmpVerb_some, fun _ _ _ => Join.cmpAtom_some,
    fun ts objs hp => mapM_primary Sg ts objs hp,
    fun _ => uniqQ_iff, fun _ => mandQ_iff, fun _ _ _ => chain_iff, fun _ => roundJoin_iff,
    fun _ _ => mem_saidVars, fun _ _ => rfl, fun _ => rfl, fun _ => factLegs_iff, fun _ => testable_iff,
    fun _ _ hs ht f => mem_testOfJ hs ht f, fun _ _ => mem_converseTests, fun _ _ _ _ _ _ hj f => mem_valTest hj f,
    fun _ _ _ _ ht f => mem_ringTests ht f, fun _ _ h => ringTests_untested h,
    fun _ _ _ => ringHolds_iff, fun _ _ _ f => ringViol_inverse f, fun _ _ _ _ _ hn h k x y => inverseOf_alt hn h k x y,
    fun _ _ _ _ => clauseIn_some, fun _ _ _ _ _ f => mem_choiceTests f, fun _ _ _ _ => choiceHolds_iff,
    fun _ _ _ _ hcs f => mem_disjTests hcs f, fun _ _ _ => disjHolds_iff, fun _ _ _ _ _ h => disjRoles_lt h,
    fun _ _ _ _ _ hcs f => mem_roleChoiceTests hcs f, fun _ _ _ _ => roleChoiceHolds_iff,
    fun _ _ hp hs f => mem_conjTest hp hs f, fun _ _ _ _ _ h => conjRule_said h,
    fun _ _ => mem_withCompounds, fun _ _ _ => Nested.mem_linkObjs, fun _ _ _ h => namesFn_mem h, fun _ _ _ _ => mem_compoundOf, fun _ _ _ h => partReading_none h,
    fun _ _ _ _ h => partReading_one h, fun _ _ _ h hs => settled_parts h hs, partSents_first,
    fun objs => ⟨readC?_schemaOf objs, schemaOfFast_eq objs, fun _ => mem_tests, fun _ => mem_lits,
      fun _ _ => agreed_iff,
      fun _ _ _ _ _ h => jruleOf_saidFirst h, fun _ => mem_ucs, fun _ => mem_xucs,
      fun _ hx P => let ⟨hp, hs, hc, ho⟩ := xucs_shape hx; xuc_holds hp hs hc ho P, fun _ => mem_schemaSubs,
      fun _ hs => subs_shape hs, fun s _ P => subViol_nil P s, fun _ => mem_mcs,
      fun _ _ _ => mem_played, fun _ _ _ => mem_playedAll, fun _ _ _ _ => mem_playedAr, fun _ _ h => playedAr_lt h,
      popOf_binds, fun _ _ _ => popOf_roles, fun _ => mem_rules, schemaOf_strat objs, fun _ ha => mem_aggs ha,
      fun _ ha h => aggs_calc ha h, fun _ hr _ _ hk ho hw =>
        let ⟨f, hf, h⟩ := fnTypesIn_named hr hk ho hw; ⟨f, List.mem_append_left _ hf, h⟩,
      schemaOf_lv_strat objs, fun _ hn hU h => schemaOf_denied hn hU h, fun _ => mem_shortHeads, fun _ => mem_ruleOf,
      fun _ _ _ _ => rfl, fun _ _ _ _ h => givenOf_shape h,
      fun _ _ _ _ _ hc ho hi hs hy hg => givenOf_all hc ho hi hs hy hg,
      fun _ _ hpr _ _ _ _ _ hl hs hd f => mem_given_derive hpr hl hs hd f,
      fun _ _ hpr _ _ h => bindPop_bound hpr h, fun _ _ => mem_freeVars,
      fun _ _ hpr _ _ _ _ hl hs hd f => mem_bindPop_derive hpr hl hs hd f, fun _ => mem_unfixed,
      fun _ => derivedOnlyIn_iff, fun _ => derivedOnly_iff, fun _ => derivedIn_iff, fun _ => derived_iff,
      fun _ => assertedOnlyIn_iff, fun _ => assertedOnly_iff⟩⟩

theorem schemaIsFacts : SchemaIsFacts :=
  ⟨fun _ _ hQ => ⟨(readC?_sound hQ).1, (readC?_sound hQ).2.1, (readC?_sound hQ).2.2, readC?_joins hQ⟩,
    readC?_describeC, seed_fixed, seed_valid, fun _ _ h => bootstrap_perm h, fun _ h => seed_boot h,
    fun _ _ h => Bootstrap.rebuild_perm h, fun _ _ h => Bootstrap.replay_perm h,
    fun _ _ _ _ h _ hp => Bootstrap.fromReadings_replay h hp, fun _ hr => Bootstrap.missingF_empty hr, rho_meta⟩

theorem constraintFamilies : ConstraintFamilies :=
  ⟨fun _ _ => rfl, countOf_spec, fun _ _ _ => mem_keysCounted, fun _ _ _ => mem_countViol, fun _ => rfl, fun _ => rfl,
   ucs_viol, mcs_viol, mandatory_over_players, validSpec_families, fun _ _ _ _ _ hq f => mem_denialViol hq f,
   fun _ h _ hq => joinsWF_saidFirst h hq,
   fun _ _ _ _ _ _ _ hq hq' hs hd hh ho hc f => derive_perm hq hq' hs hd hh ho hc f,
   fun _ _ f => mem_newSpec_testOfJ f,
   fun _ _ hs ht hb => testOfJ_nil_iff_newSpec_nil hs ht hb,
   fun _ _ _ _ hp hs f => polarity_split hp hs f⟩

theorem hypothesesQueried (reg : Reg) : HypothesesQueried reg :=
  ⟨fun R P => stratSpec_cand R P, stratB_iff_stratified, stratB_iff,
    fun _ h => ⟨deniedFixed_strat h, strata_fixed h⟩, fun S Q hp => deniedFixedF_mu reg S Q hp,
    fun S Q hp ha => stratV_mu reg S Q hp ha,
    Join.deniedFixedB_iff,
    fun _ _ hQ => readC?_strat hQ, fun S Δ S' P I ha => (admit_commits reg S Δ P I S' ha).2.2.2.1⟩

theorem extensionClosed (reg : Reg) (S : CSchema) : ExtensionClosed reg S :=
  fun Δ => ⟨noDesignB_iff _, noDesignB_iff _, extend_viol S Δ, fun P I => ⟨admit_refuses S Δ P I, fun S' ha => by
    obtain ⟨h1, h2, h3, h4, hj, hL, h5⟩ := admit_commits reg S Δ P I S' ha
    exact ⟨h1, h2, h3, h4, hj, hL, readC?_describeC S' h3 hj h4, h5⟩⟩⟩

theorem processForecast {N : Forecast.Machine String} (hc : Forecast.Closed N) (ha : Forecast.Acyclic N) :
    ProcessForecast N := fun _ =>
  ⟨Forecast.forecast_fixed hc ha, fun _ hg s => Forecast.fixed_unique hc ha hg s,
    fun _ hg s => Forecast.forecast_least hg s, Forecast.rounds_rise,
    fun n _ hs => Forecast.rounds_mem_cands hc ha n hs,
    Forecast.forecast_eq_heaviest hc ha, Forecast.forecast_attained hc ha,
    fun _ _ hp => Forecast.path_le_forecast hc ha hp, fun _ _ h => Forecast.forecast_least_bound hc ha h,
    fun _ _ => Forecast.weighs_iff hc ha, fun _ hs => Forecast.forecast_eq_weighs hc ha hs,
    fun _ _ hp hw => Forecast.run_sound hc ha hp hw, fun _ _ hp => Forecast.through hc ha hp,
    fun _ _ _ hp hw => Forecast.run_through hc ha hp hw,
    fun _ _ hsub _ r₀ r h₀ h₀w hp hr => Forecast.nested_sound hc ha hsub r₀ r h₀ h₀w hp hr⟩

/-- An app's design is facts: read from its readings, admitted by queries, and changed only as admission admits. -/
theorem csdpChecks (reg : Reg) : CSDPChecks reg :=
  ⟨fun objs => ⟨factsOf_typed objs, fun _ _ h => read_or_unread h⟩, instanceOfIn_eq, fun _ _ hK h => n_minus_one hK h,
    fun _ _ hk ha => split_of_arity hk ha, coversB_iff, rulesTypedB_iff, fun _ _ hc => kept_iff_follows hc,
    fun _ _ _ hf hd => follows_entered hf hd, fun _ _ _ _ hk hs h => objectify_split hk hs h,
    fun _ _ _ _ hs h => objectify_spanning hs h,
    fun M P => ⟨process_acyclic M P, fun h _ _ hp hne => process_ends h hp hne,
      fun h => processForecast (processOf_closed M P) ((process_acyclic M P).mp h),
      fun _ _ _ hp hend hw g => Forecast.no_closed_on_cycle hp hend hw g⟩, fun objs hc hR hA =>
      have h := csdp_step reg objs hc hR hA
      ⟨_, by rw [h.1, h.2.1], h.2.2.1⟩⟩

theorem explanation (S : CSchema) : Explanation S := fun ha hp U =>
  ⟨fun B O hU => ⟨followsFrom_ground ha hp B O hU, consistentWith_ground ha hp B hU⟩,
    fun _ _ _ hU h => explainsF_ground hp hU h,
    fun _ _ _ hC hU h => explainsR_ground (fun r hr => (List.mem_append.mp hr).elim (hp r) (hC r)) hU h,
    fun _ _ _ _ hU hH hf => Explain.follows_mono_posits hU hH hf,
    fun C _ _ hB hf => Explain.follows_mono_rules hB
      (by rw [groundOn_append]; exact fun c hc => List.mem_append_left _ hc) hf,
    fun P O => ⟨Explain.background_sub P O, Explain.background_excludes P O⟩,
    fun _ _ _ hU => Iff.trans ⟨fun h => (model_groundOn hp hU).2 _ h, fun h => (model_groundOn hp hU).1 _ h⟩
      (Explain.follows_iff_backward (Finiteness.Sub.trans (sub_cand _ _) hU)),
    fun _ _ _ _ => ⟨fun _ h => ⟨(Explain.select_sound h).1, (Explain.select_sound h).2, Explain.select_minimal h,
      Explain.learned_follows h⟩, Explain.select_none, fun _ he h0 => Explain.exact_of_cost_zero he h0⟩,
    fun _ hB => ⟨fun _ h => Explain.inference_concludes hB h, fun _ h => Explain.base_or_inferred hB h,
      fun _ h => Explain.implication_asserts_nothing hB h⟩⟩

theorem designedByCSDP (reg : Reg) : DesignedByCSDP reg :=
  ⟨readingsCanonical, fun V => readingsCanonical (Verbalization.vocabulary V), schemaIsFacts, constraintFamilies,
    valueComparisons, hypothesesQueried reg,
    fun _ S _ => ⟨extensionClosed reg S, explanation S⟩, csdpChecks reg, Contribution.covers, Contribution.givenFast_eq,
    Audit.given, Apart.given⟩

/-! ### RMAP: each entity its own cell, and the app's functional fact types rank its entity types -/

theorem rmapCells : RmapCells := fun objs =>
  ⟨halpin_admissible objs, fun _ h => topOf_own h, fun _ _ h he => topOf_sub h he,
    fun w g fts => ⟨fun _ _ _ h => capped_some h, capped_width w _ g fts⟩,
    fun w U Mn fts kept sps => ⟨place_parents w U Mn fts kept sps, place_width w U Mn fts kept sps⟩, narrow_width,
    fun g hg =>
    ⟨fun _ hp _ hk hl => cellOf_isSome hg hp hk hl, fun _ _ h => cellOf_some h, fun _ hM => typedOn_iff_cells hg hM,
      fun _ hp _ _ hk hl h2 hj hu => cellOf_functional hg hp hk hl h2 hj hu, fun _ _ _ h => cellOf_object h,
      fun _ _ _ _ _ hk hn hj => key_child hg hk hn hj, fun M =>
      ⟨cells_nodup objs g M, fun _ hf _ hc => mem_cell hf hc, fun _ hx _ hf => of_cell hx hf,
        fun _ hx _ hy _ hfx hfy => one_cell hx hy hfx hfy,
        fun hv _ hx _ hf _ hf' he => cell_row hg hv hx hf hf' he⟩⟩⟩

theorem viewHierarchy : ViewHierarchy :=
  fun objs =>
    have h := Admissibility.viewHierarchy (childOfR objs) (entityTypesOf objs)
    ⟨fun _ _ _ _ _ _ _ _ ho hq hr => child_of_sentence ho hq hr,
      fun _ _ _ _ _ _ _ ho hs hb hr => child_of_forEach ho hs hb hr,
      fun _ _ _ _ hk =>
        ⟨functional_uc objs hk, functional_lt objs hk, functional_nouns objs hk, functional_one objs hk⟩,
      fun _ _ hk => uc_functional objs hk, h.1, h.2⟩

/-- Each entity has its own cell, a row over every population the app commits, and an app's functional fact types rank
its entity types. -/
theorem rmapKeys : RmapKeys :=
  ⟨fun _ _ _ hv hk _ hu _ hx _ hy _ hf _ hf' h1 h2 ha => uc_key hv hk hu hx hy hf hf' h1 h2 ha,
    fun _ _ ha _ _ hs _ ho => ownKey_long ha hs ho⟩

theorem rmapExtension : RmapExtension :=
  ⟨tablesOf_nodup, fun _ _ _ _ h => cellOf_table h, tables_apply, tables_exact, fun _ _ _ h => RmapCost.ops_local h,
    fun _ _ _ h hc => RmapCost.relOps_held h hc, fun cC cP old new => RmapCost.ops_cost cC cP old new,
    RmapCost.scenario_ops, RmapCost.b_independent.1, RmapCost.b_independent.2, RmapCost.runtime_eq⟩

theorem rmapStore : RmapStore :=
  ⟨fun objs k ns j h => Sql.halpin_le_two objs k ns j h, fun _ _ hg _ hM k row => Sql.read_store hg hM k row,
    fun _ _ M A h x => Sql.put_store M A h x, fun _ _ hg M R x => Sql.drop_store hg M R x,
    fun objs g hg M hM ik up whole pairs => by
      have mem : ∀ x u, (ik, [x, u]) ∈ Membership.follow ik ik up
          ((Sql.readOf objs g ik (Sql.storeOf objs g M)).map (ik, ·)) ↔
          ∃ t, (ik, [x, t]) ∈ M ∧ (u = t ∨ u ∈ Membership.above up t) := by
        intro x u
        rw [Membership.follow_same (Q := M) fun f => ?_, Membership.mem_follow pairs]
        simp only [sliceOf, List.mem_filter, List.mem_map, beq_iff_eq]
        constructor
        · rintro ⟨⟨row, hrow, rfl⟩, _⟩
          exact ⟨(Sql.read_store hg hM ik row).mp hrow, rfl⟩
        · obtain ⟨k, row⟩ := f
          rintro ⟨hf, rfl⟩
          exact ⟨⟨row, (Sql.read_store hg hM k row).mpr hf, rfl⟩, rfl⟩
      refine ⟨mem, fun x u h v hv => ?_, fun Q rows closed x u h => ?_⟩
      · obtain ⟨t, ht, rfl | hu⟩ := (mem x u).mp h
        · exact (mem x v).mpr ⟨u, ht, .inr hv⟩
        · exact (mem x v).mpr ⟨t, ht, Membership.mem_above whole hu hv⟩
      · obtain ⟨t, ht, rfl | hu⟩ := (mem x u).mp h
        · exact rows x u ht
        · exact closed x t (rows x t ht) u hu,
    fun _ _ hg _ hv => Sql.apart_of_valid hg hv⟩

theorem rmapIndependence : RmapIndependence :=
  ⟨Bootstrap.participation_iff, Verbalization.parse_independence, fun source =>
    ⟨fun _ => Verbalization.mem_independentOf, fun _ h _ => Verbalization.mem_independentOf_perm h,
     Verbalization.withoutIndependence_idem source, fun g hg =>
      ⟨independentIn_nodup _ g _ _, fun _ => mem_independentIn,
       fun _ ht hn hf => independentIn_of_no_functional hg ht hn hf,
       fun _ ht => independentIn_no_cell ht,
       fun _ own up P => ⟨Membership.referenceRowsIn_nodup own up _ P,
        fun pairs _ _ => Membership.mem_referenceRowsIn pairs⟩⟩⟩,
   fun ik noun cs subs =>
     ⟨participationTest_testWF ik noun cs subs, fun _ h => participationHolds_iff ik noun cs subs h⟩⟩

theorem mappedByRMAP : MappedByRMAP :=
  ⟨rmapCells, viewHierarchy, rmapKeys, rmapExtension, rmapStore, rmapIndependence, Membership.correct,
    Serve.rowsCorrect, TableView.tables_eq⟩

/-! ### AST: the app runs as an applicative state transition system -/

theorem derivationFinite_of_facts (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) : DerivationFinite S := by
  have hsA : Stratified S.lv := (stratB_iff _).mp (readC?_strat hQ)
  have hs : Stratified S.rules :=
    (stratB_iff _).mp (stratB_sub (fun r hr => List.mem_append_left _ hr) (readC?_strat hQ))
  have hok := strata_ok hs
  refine ⟨hok, fun _ => mem_strata, strataA_ok hsA,
    fun _ => ⟨rule_mem_strataA, fun ⟨_, hp, hr⟩ => (mem_strataA hp).1 _ hr⟩,
    fun _ => ⟨agg_mem_strataA, fun ⟨_, hp, ha⟩ => (mem_strataA hp).2 _ ha⟩, fun P => ?_⟩
  have hl := stratSpec_least hs P
  have hm := modelSpec_model hsA P
  refine ⟨fun B hB h => ⟨fun n => iter_binOn S.rules hB n P h, stratSpec_binOn S.rules hB P h⟩,
    fun B hB h => ⟨fun n => iter_posOn S.rules hB n P h, stratSpec_posOn S.rules hB P h⟩, fun Rk hk => ?_, rfl,
    stratSpec_heads S.rules P, hl.1, hl.2.1, hl.2.2, rfl, hm.1, hm.2.1, hm.2.2,
    fun B hB hA h => modelSpec_binOn hB hA P h, fun B hB hA h => modelSpec_posOn hB hA P h,
    fun ha => modelSpec_nil ha P⟩
  have hf := strataOK_fixed hok Rk hk
  have hc := close_least Rk P
  have hL := Finiteness.lfp_spec (stepAtOp Rk P) P (sub_cand Rk P)
  have hsame : Same (closeSpec Rk P) (Finiteness.lfp (stepAtOp Rk P) P) := closeSpec_lfp hf P
  exact ⟨hf, fun n => ⟨(iterSpec_least Rk P n).1, (iterSpec_least Rk P n).2, iterSpec_fixed Rk hf P n⟩,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2 hf, fun n hn => close_iter Rk P n hn, hsame,
    fun x hx => (hsame x).mpr (hL.1 x ((stepAtOp Rk P).monotone _ _ (fun y hy => (hsame y).mp hy) x hx)),
    fun Q hPQ hQ x hx => hL.2.2.2 Q hPQ hQ x ((hsame x).mp hx), closeSpec_cand Rk P, closeN_prefix Rk _ P,
    roundIn_same (fun x => (hsame x).symm) (by
      have h : Finiteness.subsetViolations (roundIn Rk P) (Finiteness.lfp (ruleOp Rk P) P) = [] :=
        Finiteness.lfp_satisfies_subset _ _ _ _ P (sub_cand Rk P)
      rwa [lfp_ruleOp] at h),
    fun Q hPQ hQ x hx => by
      have h : Finiteness.Sub (Finiteness.lfp (ruleOp Rk P) P) Q :=
        Finiteness.lfp_least_satisfying _ _ _ _ P Q (sub_cand Rk P) hPQ hQ
      rw [lfp_ruleOp] at h
      exact h x ((hsame x).mp hx),
    groundAt_isModel hf P, model_groundAt hf P⟩

theorem stateTransfer_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    StateTransfer reg S := by
  have hS := (readC?_sound hQ).2.2
  refine ⟨fun P I h => ?_, fun P h hR => (validate_mu reg S P h hR).1, valid_iff S⟩
  intro E
  refine ⟨createW_lambda reg S hS P I h, rfl, fun ha => ?_⟩
  have hE : E = entered S.rules (P ++ I) := by simp only [E, CSchema.lv_nil ha]
  rw [hE]
  exact ⟨answersSpec_nil ha _, modelSpec_nil ha _, rfl, stratSpec_length S.rules _, verdictsFit_strat S _,
    fun hf => ⟨stratSpec_fixed hf _, fun n hn => by
        rw [stratSpec_fixed hf]; exact validSpec_same S (close_iter S.rules _ n hn),
      fun hE hIh hId => by
        rw [stratSpec_fixed hf] at hE ⊢; rw [stratSpec_fixed hf]; exact close_entered hf hE hIh hId⟩⟩

theorem singleTransition : SingleTransition :=
  ⟨fun S N P I _ _ hr hu hb h => stored_status_kept S N P I hr hu hb h,
    fun S N du P I hr hI => commit_keeps_machine S N du P I hr hI,
    writeMoves_eq_movesSpec, writeMoves_ignore,
    fun N du D hc => ⟨fun l e c hk => move_command N du D l e c hk,
      fun l e c h => Admissibility.unauthorized_is_refused _ _ ⟨l, e, c⟩ h,
      fun l e e' h => move_frame N D l e e' hc h,
      fun l e => move_schema N du D l e hc,
      fun e s0 E he hs => ⟨moves_live N du e hc E D s0 he hs, fun c ha => by
        rw [moves_live N du e hc E D s0 he hs, Admissibility.enter_live _ c e E _ s0 he ha hs], fun ho => by
        rw [moves_live N du e hc E D s0 he hs, Admissibility.machine_eq_live_ordered _ s0 E ho]⟩,
      fun s0 E E' hp hn => Admissibility.machine_perm _ s0 E E' hp hn,
      fun s0 E => Admissibility.machine_eq_live_sorted _ s0 E⟩⟩

theorem representationDerived (reg : Reg) (S : CSchema) : RepresentationDerived reg S :=
  ⟨fun n e c M h => represent_mu reg S n e c M h, fun n e c => derivability_exists reg S n e c,
    fun r hr M => (authorize_mu reg S r hr M).1⟩

theorem policyRepresentable (reg : Reg) (S : CSchema) : PolicyRepresentable reg S :=
  ⟨fun r hr M => (authorize_mu reg S r hr M).2, refused_links, fun c M e t => linksSpec_mem c M e t, open_links,
    fun M h => ⟨fun c => mayRead_first c M h, grantRows_first M h⟩, grantRows_eq_first,
    fun _ hg => ⟨(grantRows_modelSpec _ _ hg).1, (grantRows_modelSpec _ _ hg).2, fun c => mayRead_modelSpec _ _ hg c⟩,
    fun M req c W k h => rate_mu reg M req c W k h, fun P req c W hd => rate_model S P req c W hd,
    fun n e c M h t ht w hw => transform_mu reg S n e c M h t ht w hw⟩

theorem subscriptionRepresented_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    SubscriptionRepresented reg S :=
  fun hd hda M xs hM hxs => subscription reg S (readC?_sound hQ).2.2 hd hda M xs hM hxs

theorem tenantIsolated_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    TenantIsolated reg S :=
  fun root t I => ⟨fun q h => tenant_isolated reg S root t I q (Tenancy.diverge_append h [fileCell]),
    fun a b q ht hab => by subst ht; exact tenant_sibling reg S root hab I q,
    fun pre x y q ht hxy => by subst ht; exact tenant_nested reg S root pre hxy I q,
    fun root' rel h => Tenancy.tenant_read root root' t h rel,
    fun c rest hc => tenant_isolated reg S root t I _ ⟨t, fileCell, c, [], rest, rfl, rfl, Ne.symm hc⟩,
    fun root' h => tenant_own reg S root root' t I h,
    fun P hP h hR hA => tenant_commits reg S (readC?_sound hQ).2.2 root t I P hP h hR hA⟩

theorem hostBoundary_of_facts (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) : HostBoundary S :=
  have hS := (readC?_sound hQ).2.2
  ⟨fun defs reg _ _ _ h => Den_reg defs reg h, fun P I h hR hA => createW_lambda _ S hS P I h hR hA,
    fun P h hR => (validate_mu _ S P h hR).1, fun reg xs h => dedup_lambda reg xs h,
    fun _ _ hd => not_dedup_unbounded hd, fun _ xs h => Den_dedup_over dedupTable_defs xs (by simpa using h),
    fun D n n' hle e x w h => Boundary.eval_mono_le D n n' hle e x w h,
    fun D hD r e hb ha x => Boundary.compiled_total D hD r e hb ha x,
    fun D hD e x h => Boundary.failure_at_boundary D hD e x h, fun D h => Boundary.boundary_empty D h,
    fun D h₁ h₂ e hag n x => Boundary.hosts_agree D h₁ h₂ e hag n x,
    fun D h e hall n x => Boundary.platform_independent D h e hall n x⟩

theorem createRuns_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) : CreateRuns reg S :=
  ⟨fun P I h hR hA => ⟨Steps.runs_of_Den (createW_lambda reg S (readC?_sound hQ).2.2 P I h hR hA),
    fun _ _ _ _ _ _ h1 h2 => Steps.steps_unique _ _ h1 h2⟩,
    fun ha hf P h hx => by
      rw [modelSpec_nil ha, stratSpec_fixed hf] at hx ⊢; exact verdictsFit_close S P h hx,
    fun ha hf P I k hk => createWSpec_eq S ha hf P I k hk, fun ha => createWV_nil ha⟩

/-- What a uniqueness constraint's forms cost holds of every schema: it asks nothing of the population's arities. -/
theorem verdictCost_of_schema (S : CSchema) : VerdictCost S :=
  fun u _ P => ⟨ucVF_cost P u.1 u.2, ucViolF_cost P u.1 u.2⟩

/-- The incremental install of rules that deny nothing holds of every schema, its rules read as ground clauses. -/
theorem incrementalInstall (S : CSchema) : IncrementalInstall S := fun hp U => by
  have hM : ∀ {B}, Finiteness.Sub (cand S.rules B) U →
      Incremental.IsModel U (groundOn U S.rules) B (closeSpec S.rules B) := fun hB => groundOn_isModel hp hB
  have hBU : ∀ {R : List Join.JRule} {B}, Finiteness.Sub (cand R B) U → Finiteness.Sub B U :=
    fun hB => Finiteness.Sub.trans (sub_cand _ _) hB
  refine ⟨fun _ hB => hM hB,
    fun _ _ hB => ⟨insert_ground hp hB, Incremental.insert_adds _ _, (closeSpec_insert hp hB).1,
      (closeSpec_insert hp hB).2⟩,
    fun B D w hB => ⟨groundMin_isModel hp
        (Finiteness.Sub.trans (cand_mono S.rules (Incremental.sub_append_left B D)) hB),
      insert_groundMin hp hB, Ground.insertInc_added _ _ _ _, Incremental.installCost_le w _ _ _, fun hun =>
        have h0 := Incremental.unread_costs_nothing (U := U) (R := groundMin U S.rules) (U.length + 1)
          (closeSpec S.rules B ++ D) D fun x hx => deg_groundMin_unread (hun x hx)
        ⟨h0.1, by rw [Ground.insertInc_added, h0.2, List.append_nil]⟩⟩,
    fun B D hB => ?_, fun R' B hp' hB hB' => ?_,
    fun _ _ _ hp' hB hB' => dred_ground hp hp' hB hB', fun B ch hB hI => ?_, fun R' B B' hR hBB hB hB' => ?_,
    fun R' B B' hp' hB hB' => ⟨fun x hx hn => ?_, ?_, fun x hx => ?_⟩⟩
  · have hF : Finiteness.Sub (cand S.rules (Ground.without B D)) U :=
      Finiteness.Sub.trans (cand_mono S.rules (Incremental.sub_filter B _)) hB
    exact (Incremental.delete_correct (hBU hB) (hM hB) D).trans (model_groundOn hp hF)
  · exact (Incremental.rules_correct (hBU hB) (hM hB) (groundOn U R')).trans (model_groundOn hp' hB')
  · exact Incremental.applyChange_correct ch (hBU hB) hI (hM hB)
  · have hp' : ∀ r ∈ R', Join.Positive r := fun r hr => hp r (hR r hr)
    exact (Incremental.shrink_rederive_exact (hBU hB) (hM hB) (groundOn_mono hR) hBB).trans
      (model_groundOn hp' hB')
  · exact Incremental.lost_sub_overestimate (R' := groundOn U R') (B' := B') (hBU hB) (hBU hB') (hM hB) hx
      (fun h => hn ((model_groundOn hp' hB').1 x h))
  · exact Incremental.examined_in_cone (hBU hB) (hBU hB') (hM hB)
  · have h := Incremental.full_unchanged_outside_cone (R' := groundOn U R') (hBU hB) (hBU hB') (hM hB) hx
    exact ⟨fun h' => h.mp ((model_groundOn hp' hB').2 x h'), fun h' => (model_groundOn hp' hB').1 x (h.mpr h')⟩

/-- The incremental install stratum by stratum holds of every schema whose strata are in order, as those of every
schema read from facts are (DerivationFinite). -/
theorem stratifiedInstall {S : CSchema} (hok : StrataAOK (strataA S)) : StratifiedInstall S :=
  ⟨fun S' P P' => ⟨candsA (strataA S) P ++ candsA (strataA S') P',
      fun x hx => List.mem_append_left _ (sub_candsA _ _ x hx),
      fun x hx => List.mem_append_right _ (sub_candsA _ _ x hx),
      candOK_mono _ (fun _ hx => List.mem_append_left _ hx) (candOK_candsA _ _),
      candOK_mono _ (fun _ hx => List.mem_append_right _ hx) (candOK_candsA _ _)⟩,
    fun _ _ h => h.elim Agg.sym_count fun h => h.elim Agg.sym_max fun h => h.elim Agg.sym_min Agg.sym_calc,
    fun _ _ _ h _ _ _ => Agg.fact?_extreme h,
    fun _ _ h _ ho hc => Compare.rank_compareVal h ho hc,
    ⟨fun h r hr => (Join.positiveB_iff r).mp (List.all_eq_true.mp h r hr),
      fun h => List.all_eq_true.mpr fun r hr => (Join.positiveB_iff r).mpr (h r hr)⟩,
    fun ha hp _ _ h => modelSpec_mono hok ha hp h, insert_retracts_above,
    fun U => ⟨fun p _ g hg => by
        rcases List.mem_append.mp hg with h | h
        · obtain ⟨hs, hU, hd, _⟩ := of_mem_groundRules h
          exact ⟨Ground.sub_of_mem_subs hs, hU, .inl hd⟩
        · obtain ⟨hs, hU, hd, _⟩ := mem_groundAggs.mp h
          exact ⟨fun x hx => (List.mem_filter.mp (Ground.sub_of_mem_subs hs x hx)).1, hU, .inr hd⟩,
      negBelow_ground (strataA S) U hok, (Incremental.negBelowB_iff _).mpr (negBelow_ground (strataA S) U hok),
      fun _ _ _ _ h => Incremental.reduct_antitone _ h,
      fun hs p hp _ hL => groundStratum_isModel (strataAOK_stratum hok p hp).1 (strataAOK_stratum hok p hp).2
        (fun a ha => hs a ((mem_strataA hp).2 a ha)) hL,
      fun _ hP => readsFinal_ground hok hP,
      fun hs _ hU hP => install_model hok hs hU hP,
      fun _ _ _ hok' hs' hU' hP hP' =>
        ⟨incInstall_model hok' hs' hP hP' hU', Incremental.incInstall_inOrder _ _ hP hP'⟩⟩⟩

/-- An app runs as an applicative state transition system: each create finite and committing where it
validates, and a tenant's step writing its own FILE cell alone. -/
theorem openWorldRead : OpenWorldRead :=
  ⟨fun S K g h => (OpenWorld.val3_stored S K g h).trans (by congr),
    fun S K g h => (OpenWorld.anti_join_closed S K g h).trans (by congr),
    fun S K _ _ envs e hP hl hc => World.step_denied_closed S K hP hl hc envs e,
    fun S K _ _ _ _ hP hl h => World.step_said_known S K hP hl h,
    fun S K g h hp => OpenWorld.negation_open_explicit S K g h hp, OpenWorld.complete_on_cover,
    fun S K K' T hP hN hR hK hK' => OpenWorld.read_monotone S K K' T hP hN hR hK hK',
    fun S K T hK => OpenWorld.deontic_violation_genuine S K T hK, OpenWorld.closed_world_misreading_unsound,
    OpenWorld.deontic_absence_uninformative, fun _ _ h hc n _ _ hW => Assumption.sound h hc n hW, Assumption.unsound⟩

theorem queriesKnown : QueriesKnown := ⟨Query.answers, Query.forms, Query.coverage, Query.recursion, Query.shapes⟩

theorem compiledAsProved : CompiledAsProved :=
  ⟨strata_eq_strataFast, strataA_eq_strataAFast, stratB_eq_stratBFast, levels_eq_levelsFast,
    lvRoundsB0_eq_lvRoundsB0Fast, lvRounds_eq_lvRoundsL, rdTable_eq_rdTableFast, chTable_eq_chTableFast,
    allFTs_eq_allFTsFast, closeSpec_eq_closeSpecFast,
    closeTSpec_eq_closeTSpecFast, commitDSpec_eq_commitDSpecFast, Mu.veq_csimp, Grouping.through_eq, toV_a, toV_n,
    toV_T, toV_F,
    fun _ reg _ _ _ _ h => serve_means reg h, fun _ _ h0 _ _ _ => Rules.means_iff h0⟩

theorem deployedNeedsNoMetamodel : DeployedNeedsNoMetamodel := fun _ Meta x =>
  ⟨fun s e => Deployed.spec_eval Meta s x e, fun s e => Deployed.spec_reads Meta s e,
    fun s s' hb e => Deployed.deployed_answers Meta s s' hb x e, fun w s hw => Deployed.run_keeps_meta Meta x w s hw,
    fun w s s' hw hb => Deployed.deployed_run Meta x w s s' hw hb⟩

/-- The core's mandatory verdict is Instances' violation over the instances the roles say, where the schema's player of
a role is the mandatory's type exactly at the roles the verdict lists. -/
theorem mcSpec_instances (P : List Fact) (plays : List (String × Nat)) (sch : Instances.Schema) (T ft : String)
    (k : Nat) (hp : ∀ f p, (f, p) ∈ plays ↔ sch f p = T) (x : String) :
    x ∈ mcSpec P plays ft k ↔ Instances.Violation (instFacts P) ft k (Instances.Plays sch (instFacts P) T) x := by
  have hhas : x ∈ (ofType P ft).filterMap (·[k]?) ↔ Instances.Has (instFacts P) ft k x := by
    constructor
    · intro hx
      obtain ⟨r, hr, hrx⟩ := List.mem_filterMap.mp hx
      exact ⟨⟨ft, r⟩, List.mem_map.mpr ⟨(ft, r), mem_ofType'.mp hr, rfl⟩, rfl, hrx⟩
    · rintro ⟨g, hg, hft, hgx⟩
      obtain ⟨⟨f, r⟩, hfr, rfl⟩ := List.mem_map.mp hg
      obtain rfl : f = ft := hft
      exact List.mem_filterMap.mpr ⟨r, mem_ofType'.mpr hfr, hgx⟩
  constructor
  · intro h
    obtain ⟨hin, hnot⟩ := List.mem_filter.mp h
    obtain ⟨⟨f, p⟩, hfp, hx⟩ := List.mem_flatMap.mp hin
    obtain ⟨r, hr, hrx⟩ := List.mem_filterMap.mp hx
    refine ⟨⟨⟨f, r⟩, List.mem_map.mpr ⟨(f, r), mem_ofType'.mp hr, rfl⟩, p, hrx, (hp f p).mp hfp⟩, fun hh => ?_⟩
    exact absurd (hhas.mpr hh) (by simpa using hnot)
  · rintro ⟨⟨g, hg, i, hgx, hgT⟩, hnh⟩
    obtain ⟨⟨f, r⟩, hfr, rfl⟩ := List.mem_map.mp hg
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(f, i), (hp f i).mpr hgT,
      List.mem_filterMap.mpr ⟨r, mem_ofType'.mpr hfr, hgx⟩⟩, ?_⟩
    have hm : x ∉ (ofType P ft).filterMap (·[k]?) := fun hm => hnh (hhas.mp hm)
    simpa using hm

theorem instancesPlayed : InstancesPlayed :=
  ⟨Instances.judged_over_played_exact, Instances.filed_misses, Instances.write_violations_local,
    fun P plays sch T ft k hp x => mcSpec_instances P plays sch T ft k hp x⟩

/-- Execute directly from the metamodel declarations. The caller needs
neither the author's readings nor a separately supplied schema. -/
theorem run_reopened (reg : Reg) {p : List Fact} {m : Bootstrap.Model} {s : CSchema}
    (h : Bootstrap.replay p = .ok (m, s)) :
    DerivationFinite s ∧ StateTransfer reg s ∧ CreateRuns reg s ∧ ASTSystem reg s :=
  have ha := Bootstrap.replay_admitted h
  ⟨derivationFinite_of_facts _ s ha, stateTransfer_of_facts reg _ s ha,
    createRuns_of_facts reg _ s ha, astSystem reg (readC?_sound ha).2.2⟩

theorem runByAST (reg : Reg) : RunByAST reg :=
  ⟨fun Q S hQ =>
    ⟨derivationFinite_of_facts Q S hQ, stateTransfer_of_facts reg Q S hQ, representationDerived reg S,
      policyRepresentable reg S, subscriptionRepresented_of_facts reg Q S hQ,
      tenantIsolated_of_facts reg Q S hQ, hostBoundary_of_facts Q S hQ, createRuns_of_facts reg Q S hQ,
      verdictCost_of_schema S, buildCost reg (readC?_sound hQ).2.2,
      relationChecks reg S,
      localWrite reg S (readC?_sound hQ).2.2,
      judgedWrite reg S (readC?_sound hQ).2.2, deltaWrite reg S (readC?_sound hQ).2.2 (readC?_joins hQ).1,
      deltaExact reg S (readC?_sound hQ).2.2 (readC?_joins hQ).1 ((stratB_iff _).mp (readC?_strat hQ)),
      enteredExact reg (readC?_sound hQ).2.2 (readC?_joins hQ).1 ((stratB_iff _).mp (readC?_strat hQ)),
      wholeCheck reg S,
      incrementalInstall S, stratifiedInstall (derivationFinite_of_facts Q S hQ).2.2.1,
      astSystem reg (readC?_sound hQ).2.2⟩,
    fun _ _ _ h => run_reopened reg h,
    singleTransition, deonticWarns reg, systemRules reg, programsAlgebra reg, costsWhatItAsks, foundByHalving reg, openWorldRead, queriesKnown,
    compiledAsProved, deployedNeedsNoMetamodel, Residual.correct, instancesPlayed, writeBounds reg,
    Retry.correct, Actor.signed, Serve.Install.exact reg, Serve.answering reg⟩

/-! ### HATEOAS: the controls read off what the app commits are the admissible ones -/

theorem transitionControls_of_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) :
    TransitionControls reg S :=
  fun P I N du h hp hN hNa hcu hev hto => controls_mu reg S (readC?_sound hQ).2.2 P I N h hp hN hNa hcu hev hto du

theorem relationalControls : RelationalControls := fun _ =>
  ⟨fun _ _ _ hp hn => declared_rel hp hn,
   fun _ hr => rel_declared hr,
   fun _ hr _ hi => rel_unique hr hi,
   fun _ hv _ hr _ hi hu => rel_one hr hi hu hv,
   fun M N du => ⟨Admissibility.navLinks_iff_adm _ _ _ _ _, fun hd => read_gate N M du hd, links_appPop _ N M,
     Admissibility.allLinks_iff_adm _ _ _ _ _, fun H hH => Admissibility.controlMap_nonredundant _ _ _ _ _ H hH⟩⟩

theorem controlMapNonredundant : ControlMapNonredundant :=
  fun M N du H hH => by
    have hl : ∀ c e l, l ∈ H c e ↔ l ∈ Admissibility.links (admSchema N du M) (admPop N M) c e :=
      fun c e l => by rw [hH, Admissibility.links_iff_adm]
    exact ⟨hl, fun c e hr l => by rw [hl]; simp [navigate, hr]⟩

/-- The controls read off what an app commits are exactly Definition 8's admissible controls, as Admissibility models
them. -/
theorem servedByHATEOAS (reg : Reg) : ServedByHATEOAS reg :=
  ⟨transitionControls_of_facts reg, relationalControls, controlMapNonredundant, gate_ops_store,
    Serve.Resource.routeResolution, Serve.NavPolicy.grantProjection, Subject.correct reg⟩

/-! ### Table 1: the paper's declaration, run as an app -/

/-- Where closing the entered facts stratum by stratum gives the population and the input, and they validate, create
commits them as they are. -/
theorem createWSpec_of (S : CSchema) (P I : List Fact) (hc : modelSpec S (entered S.lv (P ++ I)) = P ++ I)
    (hv : validSpec S (P ++ I) = true) : createWSpec S P I = .q [popObj (P ++ I), T] := by
  simp only [createWSpec, hc, hv, ite_true]

/-- Where the app declares no user, every caller is offered the same links. -/
theorem links_open (N : Machine) (M : List Fact) (c c' e : String) :
    Admissibility.links (admSchema N false M) (admPop N M) c e =
      Admissibility.links (admSchema N false M) (admPop N M) c' e := by
  have ha : ∀ x, Admissibility.authorized (admSchema N false M) (admPop N M) x = fun _ => true :=
    fun _ => funext fun _ => rfl
  unfold Admissibility.links
  rw [ha c, ha c']

theorem orderSchema_wf : WF orderSchema := (wfB_iff _).mp (by decide)

theorem tableRow_of (reg : Reg) (P I : List Fact) (st : String) (ls : List String)
    (hb : posOnB orderSchema.mcPos (P ++ I) = true)
    (hR : verdictsFitB orderSchema (stratSpec orderSchema.rules (entered orderSchema.rules (P ++ I))) = true)
    (hc : stratSpec orderSchema.rules (entered orderSchema.rules (P ++ I)) = P ++ I)
    (hv : validSpec orderSchema (P ++ I) = true)
    (hs : (admPop orderMachine (writeMoves orderMachine orderRoles (P ++ I) I "o1")).status "o1" = some st)
    (hl : Admissibility.links (admSchema orderMachine false (writeMoves orderMachine orderRoles (P ++ I) I "o1"))
      (admPop orderMachine (writeMoves orderMachine orderRoles (P ++ I) I "o1")) "c1" "o1" = ls) :
    TableRow reg P I st ls :=
  have hm : modelSpec orderSchema (entered orderSchema.lv (P ++ I)) =
      stratSpec orderSchema.rules (entered orderSchema.rules (P ++ I)) := by
    rw [modelSpec_nil rfl, CSchema.lv_nil rfl]
  ⟨by rw [createW_lambda reg orderSchema orderSchema_wf P I ((posOnB_iff _ _).mp hb)
        (hm ▸ (verdictsFitB_iff _ _).mp hR) (answersSpec_nil rfl _),
      createWSpec_of orderSchema P I (hm.trans hc) hv],
    hs, fun c => (links_open orderMachine (writeMoves orderMachine orderRoles (P ++ I) I "o1") c "c1" "o1").trans hl⟩

theorem symbolicExecution (reg : Reg) : SymbolicExecution reg :=
  ⟨readC?_describeC orderSchema orderSchema_wf
    ⟨fun _ hr => by simp [orderSchema] at hr, fun _ hq => by simp [orderSchema] at hq,
      fun _ hx => by simp [orderSchema] at hx, fun _ hs => by simp [orderSchema] at hs,
      fun _ ha => by simp [orderSchema] at ha⟩
    (by decide),
    tableRow_of reg _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    tableRow_of reg _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    tableRow_of reg _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    fun D pre post e other h => by
      apply writeMoves_ignore
      have hr : triggerRole? "Order" [] ["Customer", "Order"] = some 2 := rfl
      simp [triggerPlayer?, orderRoles, hr, Option.bind_eq_some_iff, h]⟩

/-! ## The central theorem -/

/-- AN APPLICATION IS GENERATED FROM FACTS. An application, the paper's AREST system, is designed as readings, and its
design is facts (DesignedByCSDP); each entity has its own cell, and its functional fact types rank its entity types
(MappedByRMAP); it runs as an applicative state transition system, a tenant's step writing its own FILE cell alone
(RunByAST); and the controls read off what it commits are exactly Definition 8's admissible controls, as
LambdaHost.Admissibility models them (ServedByHATEOAS). The same design supplies the schema diagram and an abstract
view after either outcome of create, with the uniform list's placement proved of the emitted program
(PresentedFromFacts). Registration, measurement and native event handling remain host obligations. This does not
identify every SQL resource with the abstract control map or verbalize arbitrary Lean terms.
Each part holds of every app whose schema is read off facts,
Corollary 3 and the relational controls of every app whose schema readings give, and the paper's declaration, run as an
app, is Table 1 (SymbolicExecution). The header of this file lists what each part states short of the paper; the largest
gaps are that CSDP's machine is not stated, only the checks closing its steps, nor RMAP past its steps 0 to 3 and the
keys of its tables; that no form of the app computes the store those steps make, a move, a reconstruction or the
controls; that the command semantics the controls are stated against is Admissibility's, whose create is not the app's;
and that the engine's write and links, which compute the moves and the transition controls, are modeled (Core.Controls),
not proved of its definitions. -/
theorem app_from_facts (reg : Reg) :
    DesignedByCSDP reg ∧ MappedByRMAP ∧ RunByAST reg ∧ ServedByHATEOAS reg ∧
      PresentedFromFacts reg ∧ TheoremReadings.Correct ∧ KernelReadings.Correct ∧
      DomainMeaning.Correct ∧ Microkernel.Correct ∧ SymbolicExecution reg :=
  ⟨designedByCSDP reg, mappedByRMAP, runByAST reg, servedByHATEOAS reg, presentedFromFacts reg,
    TheoremReadings.correct, KernelReadings.correct, DomainMeaning.correct, Microkernel.correct,
    symbolicExecution reg⟩

end Core
