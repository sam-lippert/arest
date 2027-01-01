# Core reconstruction and committed effects

Build `readings-census` in `tools/lean-host` and compile the Java runner following
its README. From the repository root run

```sh
python -B -u tools/lean-host/tests/effects.py
```

The suite builds a disposable package and store under the Lean build directory.
It calls the generated verbs over MCP stdio and tests the browser and native
protocols on loopback. All external calls use a local fixture. Run an individual case by appending its unittest name,
for example `Effects.test_seed`.

`Effects.test_http_navigation` follows a collection link through both pane
modes, tests the selected row and parent destinations, and checks the
receipt against the freshly returned resource. It covers refusal with an
unpaired alert, a stale resubmission and an ordinary refresh. It also
checks identifiers with leading zeroes and very long decimal suffixes.
`Effects.test_navigation_indexes` checks the SQLite plan for listing
objects in this order and for looking up a fixed prefix.

The `test_crudl` cases cover generated edit forms, tuple addresses,
unary facts, duplicate and stale submissions, protected predicates,
independent references and separate read, list and mutation grants.
[streams.py](streams.py) exercises standalone and routed event streams
and a conflicting edit from a second SQLite writer. Both suites compile
disposable applications. The [renderer tests](../../react-runner/README.md#tests)
also exercise concurrent edits in two browser tabs.

[defaults.py](defaults.py) covers the fact types declared with `+`, whose
rules give a value while nothing is entered. An entered value takes the
place of the default, and the default is back when that value is withdrawn.
In a fact type that holds several facts for one object, the entered and the
derived stand side by side. The suite also compiles the package again over a
written store and checks that a default is still a default there.

[install.py](install.py) changes the readings over a store that holds facts, and
compares the store and the program with those a compile from the start gives.

[lean.py](lean.py) has Lean prove what a package's readings conclude, and checks
that the census runs each definition in the faster form proved equal to it
(`proof-axioms --late`). Build `proof-axioms` as well for it.

[explain.py](explain.py) covers the search for events that explain what was
observed. One case judges every single event the fixture's names allow and
checks that working back through the rules finds exactly those that explain.

[orient.py](orient.py) covers what `orient` answers for an App and for a Domain: the
Domain of the name, those an App navigates, their Descriptions, and each required
instance in the Domain that it or its type belongs to.

[reader.py](reader.py) checks what the census reads each kind of sentence as, and
which sentences it refuses, with no host.

[toolbox.py](toolbox.py) says the constraints of NORMA's toolbox in NORMA's own
words, each as a rule and as an obligation, and writes facts that keep and that
break each: a rule refuses and an obligation warns, with the sentence it is said in.

[verbs.py](verbs.py) covers what a store does when it is asked: the number that a new
entity takes, a trigger that came before its time, and a constraint in words.

[dialogues.py](dialogues.py) holds conversations with the worked examples of the
literature and the paper ([examples](../examples)) against the answers they
print. Its header says how a dialogue is written. A line `! ...` in one says what
the program does not do yet, and `waits for: ...` why its test is skipped.

[lessons.py](lessons.py) takes the [tutor](../../../tutor/README.md)'s lessons in
their order, as one learner would, and compiles its larger apps.

[hosts.py](hosts.py) puts the same calls to the Java, JavaScript, C#, Rust,
WebAssembly and Python hosts, each over its own copy of one store, and compares every
reply and the database afterwards. It also runs the HTTP and stream cases on
the JavaScript host, and compares each other host's HTTP with Java's. Its
header says how to build the hosts.

`AREST_TEST_HOST=js`, `cs`, `rust`, `wasm`, `py` or `durable` runs the cases of
effects.py, defaults.py and toolbox.py on that host, over an app the Java host
compiled. `durable` is the JavaScript host over a database with the limits of a
Durable Object's.

[moves.py](moves.py) covers the step a trigger takes: one for each trigger a
write states, none when its guard is met later, the last taken back with its
trigger, and the Status a compile carries.

[schema.py](schema.py) covers the relational schema of a package's readings: it runs
the statements in SQLite, checks what is said beside them, and asks the schema server.

[evaluator.py](evaluator.py) holds each host to what the proofs' evaluator
answers: of each rule of the evaluator, each primitive and each registered
function at a few operands of every kind
([ConformanceTests.lean](../LambdaHost/ConformanceTests.lean) writes them, with
the answer or that there is none), of decimals and of the readers of a numeral, of the core's forms, of the edges of the
primitives, and of `fetch` and `crypt:verify`. [signatures.js](signatures.js) makes the keys and the signatures of the
last at each run. `python -B tools/lean-host/tests/evaluator.py Signatures`
runs them alone, without Lean.

[worker.py](worker.py) runs the Worker with wrangler, puts the requests of
hosts.py and the signatures to it, and has the app make a call: the reply is
held back while the store is read and a second submission waits.

The [grid tests](../../js-runner-tests) lay out children, place them and measure them with
[lambda/layout](../../../lambda/layout), on Node alone, and the
[contract test](../../monoview/contracts.test.js) compiles the monoview readings and holds their grids to the same
frames. Build `readings-census` for that one.

```sh
node --test tools/js-runner-tests/grid-layout.test.js tools/js-runner-tests/grid-measure.test.js tools/js-runner-tests/grid-placement.test.js tools/js-runner-tests/grid-sizing.test.js tools/monoview/contracts.test.js
```

[uefi.py](uefi.py) boots the UEFI image under QEMU, puts the same HTTP requests
to it, and reads a committed state again after the power is cut.

`Effects.test_guarded_write_scope` files a turnstile under an identifier
that also identifies a badge. It isolates one guarded submission with
`AREST_PROFILE_READ_MS=0` and counts SQL reads and result rows, including
both resource reads. The limits of 192 reads and 512 rows apply to this
fixture. The test then withdraws a badge witness, checks the state of
both turnstiles, and calls `verify` to compare the stored facts with the
full model computed from its entered facts.

## From a reading to a table and back

The census resolves each role of each declared fact type once. It stores each
primary and alternate reading, its text and predicate, each player and each
role position as elementary facts. It also stores internal alethic uniqueness
spans, simple mandatory roles, declaration orders, reference modes and the
subtype paths used for identification. The readings of one predicate share
role identities. Reading positions start at one. The compiled argument vector
starts at zero. A constraint span numbers its arguments independently.

Each direct subtype link is itself a fact type with two roles and a reading.
Its population is the existing subtype inclusion. It needs no extra physical
table. A typed reference to a fact type can use its id, primary reading or
an unambiguous alternate. Text in ordinary value roles stays literal.

`Core.KernelLoader.load` checks the seed of eight self-describing relations.
Its reference specification is `Core.bootstrap`. Describing the admitted
schema must give back exactly the same seed rows. Metacomposition evaluates
the recovered uniqueness constraints over that description. The parser, the
initial interpretation of the eight relations, and the meaning of UC remain
explicit bootstrap inputs. The [microkernel checks](../MICROKERNEL.md)
include a replay with opaque role identifiers and stale-reference tests.

`Core.Bootstrap.rebuild` groups declarations by ownership and reconstructs
their argument vectors, constraints and verbalization templates. The census
checks the eight core declarations against the proved witness and checks
that rendering each recovered template reproduces its reading. RMAP consumes
the recovered players and keys. The first eligible uniqueness in declaration
order selects a separate table's key. Lean proves that every permutation of
the same input rows gives the same reconstruction result, including failure.

## From declaration rows to the executable schema

`Core.Bootstrap.replay` takes only relation names and rows. It reconstructs
the entire `CSchema` returned by the readings compiler. This covers internal
and external uniqueness, mandatory constraints with their player populations,
join rules, membership tests, literal populations, join subsets and aggregates.

* A constraint can occur more than once. Each occurrence has an ordinal
  for the order in which a refusal names violations. The key itself is still
  a span on roles shared by all readings.
* Each asserted declaration contributes roles in primary order. A mandatory
  covers the roles of its player and of subtypes through all supertype links.
  Identification for RMAP can follow a single preferred path.
* A comparison's spans supply the arguments. Explicit visits and variable
  numbers restore the evaluation order and the bindings a diagnostic reports.
* A path can visit a fact type twice. Separate steps bind variables or
  literals at each position. A step can deny a fact or compare values.
  A pair of ordered projections specifies a join subset. A fold records its
  operator, grouping length and output position. The declared values of a
  type are singleton inclusive ranges.

The reader takes no source schema. At publication the compiler compares the
result against `schemaOfFast` and installs the reconstructed value on exact
agreement. A difference stops publication. `Bootstrap.fromReadings_replay`
proves that every successful metamodel compilation gives `schemaOf` again
for every permutation of the emitted declaration rows. This is a conditional
guarantee. A corpus can fail to parse or fail the publication checks.
The theorem concerns the compiler's executable schema. It does not extend
to every FORML sentence, the SQLite engine, or the effects of host calls.

`Bootstrap.replay_admitted` and `Core.run_reopened` apply independently of
the source check. Every accepted population satisfies the admission conditions
of the core's derivation and execution theorems. Their hypotheses on input
positions, verdict sizes and aggregate evaluation still apply. The internal
`describeC` witness is constructed from the recovered schema in Lean. No
internal proof rows are needed in the database.

## One implication, two outcomes

In the test package, `Parcel is labelled if that Parcel is sorted` has one
role in each sequence. Both have position 1. For a sorted parcel named
`box`, the missing fact is `["ParcelIsLabelled", "box"]`. The declaration
`Parcel is labelled. **` makes AREST supply that fact. An asserted-only
consequent requires the caller to supply it for the write to succeed.

An alethic `if` uses SS and an `iff` uses EQ. Sequence 1 carries the
antecedents and sequence 2 the consequent. A shared position joins roles.
Positions above the argument length are local. A singleton inclusive range
fixes a literal, and a negated entry denies a step. Only the consequent's
`FactTypeHasDerivationMode` decides whether to supply the missing facts.
All four marks survive reconstruction. The storage choice is metadata here.
The current application keeps its existing evaluation strategy.

The one-step preview covers comparisons with one occurrence of each fact
type, all consequent variables bound by positive legs and no comparison
operators. The executable schema includes the remaining paths as well.
A checked equality retains the compiler's supported converse tests.
Filling a consequent never invents a converse witness.

The store keeps no record of which rows of a semi-derived fact type were
entered. A row its rules give is the default, whoever said it, and any other
row was entered. `Core.readBack_exact` proves that closing the facts read
back this way gives the same population, where the keys hold and no default
depends on itself. The compiler's report names the fact types that do depend
on themselves. In those an entered value cannot take a default's place.

Lean proves that projecting a failed check onto the consequent gives exactly
the facts a round would add, including when a premise is negated. The result
is by membership, so several witnesses may identify the same missing fact.
For every accepted implication, the generated preview has no missing facts
exactly when the forward check passes. See `Core.mem_newSpec_testOfJ`,
`Core.testOfJ_nil_iff_newSpec_nil` and `Core.Bootstrap.missingF_empty`.

## Agent discovery

Ask MCP for `tools/list`. Each call uses a single `args` array.

| Tool | Example args | Result |
| --- | --- | --- |
| `describe` | `[""]` | Followable calls for the declarations |
| `describe` | `["DispatchConcernsParcel"]` | Roles, players, readings, positions, numbered spans, derivation mode and links |
| `say` | `["DispatchConcernsParcel", ["d1", "p1"]]` | Each reading id with the sentence parts in its own order |
| `consequences` | `["ParcelIsLabelled", [["ParcelIsSorted", "box"]]]` | One forward step per targeting constraint over the supplied facts |
| `resource` | `[["Dispatch","d1"]]` | Facts, readings, status, links and actions for an item |
| `actions` | `["d1"]` | Executable offers in a full application, forecasts in the read server |
| `submit` | `["Dispatch","d1","check parcel",[["1","Ada"]]]` | A fresh representation and the outcome of the selected action in a full application |
| `declarations` | `[]` | The structural relations, executable paths and machine declarations |
| `validate` | `[]` | Current violations and their bindings, including on a reopened store |

For the test package, `say` returns “Dispatch d1 concerns Parcel p1” and
“Parcel p1 receives Dispatch d1”. Both readings place the uniqueness on
Dispatch. A role id can be opaque. Its spelling need not encode a column.

## Reopening an existing store

Pass the JSON array returned by `declarations` on standard input. When using
MCP, take the JSON in the result's text field, excluding the RPC envelope.

* `readings-census --from-facts` writes JSON containing the readings, key
  and mandatory positions, derivation modes, implications, counts for
  all eight components of the executable schema, RMAP tables,
  DDL, navigation patterns and structural input bindings.
* `readings-census --from-facts --read-server` writes lambda definitions to
  standard output. Save those as UTF-8 `app.lam` in a fresh directory beside
  a consistent copy of the matching `store.db`. Start the Java `Host` on this
  directory with the standard base definitions. Keep the original program.

The JSON `inputs` object describes how an assertion would enter the model.
`places` lists each input fact type and its arity. Semi-derived facts have
input places. Fully derived facts have none, even when stored. `filing`
lists the one-based primary roles that classify a player, including its
supertypes. `independent` lists types whose references survive withdrawal
of their last optional fact.

Each step in `inputs.machines` names its transition, source and target,
trigger fact type and one-based `subjectPosition`. Its `sqlSubject` gives
the quoted table and column for that role after relational mapping, or
`null` when there is no input binding. `unresolvedTransitions` counts
steps the machine reader could not bind. These are structural observations.
They do not establish application ownership, caller grants, current guard
satisfaction, or authorization to invoke registered effects.

The generated server reads the existing database. It offers `query`, `get`,
`rmap`, `nav`, `resource`, `navigate`, `actions`, `describe`, `declarations`, `say`, `validate` and `consequences`.
The action menu reads the stored forecast and has no submit link. Each preview answers a list
of `[constraint, "fill" or "check", missing facts]` triples. It uses only
the supplied population and never writes. The read-only server uses the
reconstructed schema to validate stored facts. Recomputing the forecast,
applying writes, performing calls and initializing a database still require
the full application compiler. Regenerate older packages before exporting
declarations so their stores contain the occurrence and path relations.

`Effects.test_seed` projects the seed through `query` into `Reconstruct.lean`
and checks missing and conflicting positions. `Effects.test_from_facts`
shuffles all structural relations and compares every table, DDL statement
and navigation pattern. It also changes a role id, swaps span positions
and tests malformed declarations. `Effects.test_read_server` regenerates
the program from reversed rows and calls it in a separate host. It tests
the real rule for a functional role against a simple alethic uniqueness,
a different constraint type, a different modality and a failed join.
`Effects.test_implications` checks the preview, a write and retraction,
and the refusal of a write missing an asserted consequent.
`Effects.test_population` checks the declarations with the same `validate`
and `verify` verbs used for application data.

## What a write answers

A committed change keeps its original fields. When it performs work, it
appends a pair containing `effects` and the list of results. A refused write
cannot dispatch. An unarmed connection leaves a call owed. A dry connection
answers the request and records performance without sending anything.
A live connection uses the registered fetcher. A returned non-2xx status
records performance and adds no success facts. Only a permitted fact type
can receive a success assertion or a value from the answer. A missing binding
or missing required credential refuses the call before transmission.

The performance marker prevents resending on a subsequent ordinary write
or restart. An HTTP exchange and its local marker cannot commit atomically.
Where a service supports idempotency, the model can supply the key through
`Function sends Role to Header`.

An object-type sync reconciles only document keys returned on the current
page. It can cause an owed call. It never echoes received documents back as
updates. The path dialect is read-only. A Payload write groups changed
fields by document and checks that the read filter recovers the committed
value before issuing a PATCH. A remote refusal leaves the local commit intact.

## Operation latency on a disposable host

After building the census and Java host, run this from the repository root.

```sh
python -B -u tools/lean-host/tests/operation_latency.py --sizes 32 256 --warmups 1 --samples 3
```

The script compiles the desk example with an assignment guard and a small
editable card type. Each population gets a fresh store and Java process.
Size counts both the number of memo cards and the number of additional
guarded cases. Each round takes a different card and case. A create,
update and delete cycle restores the card count. An untitled case verifies
that the assignment guard can withhold the action.

The client keeps one HTTP connection to the loopback host. Timings include
client serialization, transport, server processing and JSON decoding.
Each write follows an advertised address. Its discovery is outside the
submission interval. Navigation returns a native frame for a single pane
or a split view including the sibling list. The output reports the median,
nearest-rank 95th percentile, sample maximum and median JSON response
size. In a short run the 95th percentile is the sample maximum. Use at
least 20 samples to distinguish these. Rendering, startup and seeding are
excluded. Measurements depend on machine load and provide no worst-case
execution-time guarantee.

To diagnose a slow write, run
`python -B tools/lean-host/tests/operation_latency.py --profile-only 32 256 --trace`.
Each submission runs in a separate JVM with SQL tracing and lambda stack
sampling. Compare the number of statements, the rows returned and the
most frequent queries. Timings from traced runs include profiler overhead.

The profiler rejects unbound relation reads even when the table is empty.
It also asks SQLite for each keyed query plan with automatic indexes
disabled. A scan through an index still fails. Scalar policy checks and
the identifier list returned after deletion are separate. A successful
create has no reason to list identifiers. A value replacement on the
same subject must avoid the type declaration probes.

The desk fixture allows 48 reads and 32 non-list rows per card write,
or 112 reads and 80 rows per guarded assignment. When several sizes
are supplied, both counts must match exactly across sizes. To time and
profile independent copies from one compile, use `--sizes 32 256 --profile`.
The [measurement notes](../DEADLINES.md) describe the remaining sources
of variable work, including the number of applicable machine edges.
