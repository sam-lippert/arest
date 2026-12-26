# What boots AREST?

The reviewed metamodel supplies a self-description and the declarations
that extend it. The same population supplies both. The 98 seed facts alone
cannot tell an evaluator which applications someone designed.

## From authored readings to a running snapshot

Run these commands from the repository root with Node or substitute Bun.

```powershell
node tools/js-runner/cold.js metamodel/core.md -- seed
node tools/js-runner/cold.js metamodel -- member FactTypeHasArity RoleHasPositionInReading 3
node tools/js-runner/cold.js metamodel tools/js-runner-tests/fixtures/cold-turnstile.md -- rows ObjectTypeInstanceIsCurrentlyInStatus
node --test tools/js-runner-tests/cold-boot.test.js
```

[cold.js](../js-runner/cold.js) reads each file as a name, text and path.
It loads [arest](../../arest), [kernel](../../kernel) and
[kernel.boot](../../kernel.boot) into the ordinary evaluator. This path
uses no Lean installation, exported schema, SQL store or registered effects.
It produces a read-only snapshot. Each invocation starts from source.

1. `k:cold_parse` and `k:cold_decls` read the FORML declarations before
   storage mapping supplies default keys. `k:cold_seed` selects the eight
   root relations. Their names are known to the reader. The declarations
   supply their players, keys, roles and reading positions. The current
   [core.md](../../metamodel/core.md) alone yields 98 facts.
2. `k:cd_seed_ok` checks root identity, duplicate rows and the declared
   keys. It boots the seed, reads its populations through `k:rho` and
   reconstructs the signatures from the rows. `k:cd_alts_ok` checks
   that alternate readings use every role exactly once.
3. For a full boot, supply the metamodel directory followed by the app
   readings. `k:cold_admit` uses the parsed declarations to build
   descriptors, rule modes, symbolic clauses and a motion plan.
   `k:cold_boot` feeds that data to `k:boot_model`. The same query
   interface reads the seed, derived facts and guarded passages.

The [source tests](../js-runner-tests/cold-boot.test.js) reverse seed
rows and groups, reject a position collision and check the result of a
guard on the second role. Files within a directory are read in filename
order. Reordering stored rows and reordering declarations are separate
questions.

The current readings supply 393 fact types and 77 direct subtype facts,
918 roles, 923 placements and 54 derivation groups. Both readers recover
345 uniqueness constraints and 89 explicit mandatory roles. Two of the
latter illustrate why the role itself matters.

- “Each Role has some Position in some Reading” in
  [core.md](../../metamodel/core.md) obliges the Role player to appear
  in a ternary fact. The two existential binders share one witness tuple.
- “Each Object Type Instance is instance of some Object Type” in
  [instances.md](../../metamodel/instances.md) requires classification.
  A single instance may have several classifications. Losing one while
  retaining another leaves a witness.

An implied mandatory can span several alternatives. The reviewed
Function constraint has 78. Its sequences retain their own positions
and do not turn each alternative into a mandatory role.

`k:cp_source` examines source sentences in order, including implications
whose consequent is asserted. `k:cp_emit` describes the 33 subset and
27 equality constraints that fit the two sequences of a set comparison.
The 2,061 facts include variable bindings, visit order, negative legs,
literal bounds and derivation provenance. Whether a missing consequence
calls for completion or rejection depends on its declaration. The
[comparison test](tests/role_parity.py) checks the rows against Lean.
The test also compares reading text, the preferred identifiers and
all 470 fact type and 350 assertion ordinals. Explicit keys and mandatory
constraints have 432 distinct declaration ordinals. A repeated constraint
keeps its own occurrence even when it shares a declaration. The source
boundary is recorded before compound identifiers are expanded so their
implied roles follow the explicitly stated mandatory roles.

The lambda reader emits one execution schedule for comparison occurrences,
role paths and literal ranges. A repeated visit to one fact type gets
its own path step, since a constraint and role identify just one span.
On the reviewed metamodel the schedule has 815 positions. There are
494 constraint occurrences (including 60 set comparisons), 150 role
paths and 171 singleton inclusive ranges. The 39 enum tests cover
asserted roles of any arity and inherited roles. In particular, Permission
is the second role in each of the two ternary authorization facts.
The four-place verbalization snippet has separate tests at positions
two and three.

### Reading a program from English

The following pipeline starts in the repository root. Only the last
command uses the Lean verification host.

```powershell
node tools/js-runner/cold.js metamodel -- forml > tools/lean-host/.lake/build/program.md
Get-Content -Raw tools/lean-host/.lake/build/program.md | tools/lean-host/.lake/build/bin/readings-census.exe --from-forml
```

Each line is an elementary assertion with its values quoted. For example,
these two sentences describe the same placement.

> Role 'RoleHasPositionInReading.3' has Position '1' in Reading 'RoleHasPositionInReading.alt.1'.

> Reading 'RoleHasPositionInReading.alt.1' has Role 'RoleHasPositionInReading.3' at Position '1'.

The [reader](LambdaHost/Core/ProgramReadings.lean) begins with eight
dictionary signatures from [DomainKeys](LambdaHost/Core/DomainKeys.lean).
They describe role ownership, players, reading ownership, primacy, role
positions, declaration order, text and predicates. This vocabulary serves
a different purpose from the eight relations of the seed. The document
must declare the dictionary too. The reader reconstructs the vocabulary,
reads every sentence under it and checks that the program yields the same
readings and derivation provenance. The input requires no metamodel
directory. Add `--read-server` to emit the recovered read-only server.

The independent `--program-readings ../../metamodel` command from
`tools/lean-host` writes the same facts through the Lean compiler.
The cross-reader test compares all 15,584 sentences with multiplicity.
It also checks that reversing their order and switching both alternates
preserves the population and program. Editing an enumerated value
changes the emitted validator.

`ProgramReadings.meaning` identifies the truth of an admitted sentence
in every population. `recoverAll` proves exact row recovery for a
successful token encoding. `reopen_written` requires dictionary agreement,
a replayable population and matching provenance. The lexer, dictionary
discovery and lambda implementation are checked against the corpus.
These theorems do not establish completeness for arbitrary Lean terms or
arbitrary FORML sentences. For example, acyclicity and antisymmetry lack
join tests and value ranges currently compile as enumerations. The source
snapshot still uses its direct rule evaluator. A local publication adds the information needed for
writes. Registered effects and target-specific execution times remain
outside that reconstruction.

### Reopening a local application

Run these commands from `tools/lean-host` with a trusted application
package and a matching, already initialized copy of its store.

```powershell
.lake/build/bin/readings-census.exe --service-readings $package > service.forml
Get-Content -Raw service.forml | .lake/build/bin/readings-census.exe --from-forml --write-server > app.lam
```

Alternatively, supply the JSON returned by the original compiler's
`declarations` verb on standard input to `--from-facts --write-server`.
The document describes a program. It carries neither the application
population nor the caller's grants. Treat it as trusted code. Reordering
facts is safe, changing them can change policy. The application and
database must come from the same publication. Reopening does no migration.

[Publication](../../metamodel/publication.md) records the fact types
and entities for which submit accepts input, the anonymous default
and evidence that the local publisher can complete a commit. The
compiler supplies these facts from the package boundary. Core declarations,
generated events and actor-owned roles remain reserved. A package
that declares User retains its authentication requirement even when
the user table is empty. The local recovery path requires a publication
without external calls, federated views or connected readers.

When a package supplies a sentence for a compiled implication, the
publisher records it with the existing “Derivation Rule has Text” reading.
The recovered comparison or role path supplies the conclusion. Wording
cannot supply an input permission, a guard result or an executable rule.
Reopening rejects unknown rule identifiers and multiple texts for one
rule. A rule referring to a sealed type is excluded. The resource shows
wording only in an unrestricted view, beside a visible conclusion. That
sentence explains the rule. It does not identify which witnesses proved a
particular instance.

The recovered host exposes `resource`, `navigate`, `panes`, `actions`
and `submit`. The last operation recomputes the offer, permissions,
guard witnesses and constraints in the transaction. No public raw
writer or initialization verb is emitted. The existing `--read-server`
is a separate inspection tool for trusted operators.

[Publication.english](LambdaHost/Core/Publication.lean) proves the
generated definitions agree after a successful token round trip
and arbitrary reordering of those rows. The [integration test](tests/write_replay.py)
also compares text and cell recovery byte for byte and submits the
same requests against independent copies of the store. Neither check
proves integrity of a document received from an untrusted publisher.

For the application cross-check, run
`python -B tests/program_readings.py ProgramReadings.test_lambda_application`.
The publisher processes application declarations first. Give the standalone
reader the same inputs in that order, for example
`node ../js-runner/cold.js $package/gate.md ../../metamodel -- forml`.
The test independently reconstructs the structural sentences in lambda,
adds the trusted publication's design and policy facts, reverses the
result and compares the generated server byte for byte. The executable
writer is still built by the Lean host. Serving the generated lambda
requires no Lean installation.

### Identification and table grouping

The recovered model keeps every subtyping for membership and the
preferred identifier for reconstruction. The optional
`FactTypeHasAssimilationAbsorptionChoice` row names one subtyping.
For example, the following declaration moves User fields out of the
root table while keeping the same inherited memberships.

> Fact Type 'UserIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.

With no choice the identifying path determines grouping. Explicit
`Absorb` along that path has the same effect. A legacy snapshot can
omit the entire optional cell. Replay rejects contradictory choices,
`Partition`, and requests to absorb along a non-identifying path.
Partitioning requires a mapping that duplicates inherited data.
Changing an existing database layout still requires a migration.

The generated server and replay share input positions, type filing
and trigger resolution. A structural input position determines where
an assertion can be judged. Application policy determines who may
submit it. The reopened read server remains read-only.

## The independent Lean check

[KernelSlice](LambdaHost/Core/KernelSlice.lean) starts with eight relation
names and the meaning of their roles. It discovers the roles, readings and
alethic uniqueness constraints of those relations from the population. If a
constraint touches a seed role the reader keeps its entire span. Multiple
constraints may describe one role. The projection retains duplicate rows
so the subsequent comparison can detect them.

Consider the two readings of a placement in [core.md](../../metamodel/core.md).

> Role has Position in Reading / Reading has Role at Position.

The role, position and reading in the first wording occupy positions 2, 3
and 1 in the second. The two keys remain (Role, Reading) and (Position,
Reading). Changing the order of stored rows changes neither key. Changing
the role a key spans can change which populations are legal.

[KernelCompiler](LambdaHost/Core/KernelCompiler.lean) builds a uniqueness
checker at run time. Its input is a relation name and the list of one-based
selectors for the roles spanned. The compiler folds over that list to build
an equality test for every selected pair of values. The checker reports
every ordered pair of distinct rows that agrees on the entire key.

For a compiler `c`, payload `a` and operand `x`, the evaluator gives the
controlling expression both the instruction itself and `x`. It takes
`a` from the instruction, runs `c` on `a`, then applies the result to `x`.
`KernelCompiler.dispatch` proves this rule for *any* compiler that returns
a body under the stated definition table. The rule needs no registered
uniqueness operation.

[Rebuild](LambdaHost/Core/Rebuild.lean) calls
[KernelLoader.load](LambdaHost/Core/KernelLoader.lean) **before** reading
the extended model. It checks the result against
the independently reviewed seed. It also requires the extended reader to
describe exactly the same seed. An exhausted evaluator fails admission.
The original Lean `ucKind` supplies a reference answer for the proof.

## What Lean establishes

[Microkernel.correct](LambdaHost/Core/Microkernel.lean) is a conjunct of
[Core.app_from_facts](LambdaHost/Core/App.lean).

* [KernelSeed](LambdaHost/Core/KernelSeed.lean) proves that extraction
  commutes with permutations and repeats without change. Every successful
  replay recovers the exact seed with multiplicities, satisfies its own
  keys and reproduces its description. This follows from admission itself.
* [KernelSelection](LambdaHost/Core/KernelSelection.lean) proves that the FP
  projection agrees with the reference slice on every population, including
  duplicate or conflicting declarations. [KernelReflect](LambdaHost/Core/KernelReflect.lean)
  proves agreement for the eight tables, role players and reading positions.
  `KernelLoader.perm` preserves the entire optional answer at fixed fuel.
  `KernelLoader.sufficient` gives one fuel threshold for the generated checks
  across all extensions whose projected rows are a permutation of the seed.
  The cost of extracting those rows can still grow with the input.
* `KernelCompiler.replaces` equates the generated program's complete answer
  with the reference at every arity when each selected position exists.
  Every successful boot is sound. For each well-shaped reflected population
  a finite amount of evaluator fuel suffices for agreement with the
  reference. One amount suffices for all permutations of the seed.
* [KernelClosure](LambdaHost/Core/KernelClosure.lean) checks every executable
  primitive occurrence, including an untaken branch. Quoted names remain
  data. The generator uses `apndl` and `concat` at the FP interface. Its
  emitted checkers use seven FP names. The larger basis of 23 FP names
  covers mandatory constraints, joins, validation and bounded creation.
  The proof for stratified creation also accounts for the loop and
  composition forms surrounding those programs.
* `Microkernel.ready` applies to any accepted declaration population.
  Subject to the existing position, arithmetic and aggregate hypotheses,
  the form `createWV` produces the specified answer. For each such
  write the same finite fuel suffices under every effect registry.
* `Microkernel.published` connects any successful publication and any
  permutation of its declaration rows to the installed program, including
  participation and choice tests. The abstract view uses the population
  this program returns. Acceptance shows the derived population.
  Rejection shows the prior population. The available width must meet the
  control profile's minimum. A transition appears exactly when navigation
  offers it to that caller. The separate model audit binds fixed host
  relations and guard semantics to the reviewed readings.

## Reproduce the checks

From `tools/lean-host` in PowerShell, run

```powershell
lake build LambdaHost readings-census kernel-boot kernel-derivations kernel-query proof-readings
python -B tests/role_parity.py
python -B tests/program_readings.py
python -B tests/absorption.py
python -B tests/effects.py Effects.test_from_facts_subtype_storage Effects.test_last_instance_membership
lake env lean --run tests/KernelCompiler.lean
lake env lean tests/IdentityJoins.lean
lake env lean --run tests/WalkImpact.lean
lake env lean --run tests/KernelGuards.lean
lake env lean --run tests/KernelCompilerPaths.lean
lake env lean --run tests/KernelPredicate.lean
node --test ../js-runner-tests/kernel-predicate.test.js ../js-runner-tests/kernel-compiler.test.js ../js-runner-tests/kernel-walk.test.js
$env:CENSUS_BOOT = Join-Path $PWD '.lake/build/kernel-input.json'
$env:CENSUS_POPULATION = Join-Path $PWD '.lake/build/population.json'
try {
  lake exe readings-census --meanings ../../metamodel
  if ($LASTEXITCODE -ne 0) { throw 'Metamodel admission failed' }
  lake exe kernel-boot --file $env:CENSUS_BOOT
  lake env lean --run tests/OpaqueRoles.lean $env:CENSUS_BOOT
  lake exe kernel-derivations $env:CENSUS_BOOT
  lake exe kernel-query $env:CENSUS_POPULATION inventory
  lake exe kernel-query $env:CENSUS_POPULATION member FactTypeHasArity RoleHasPositionInReading 3
  lake exe kernel-query $env:CENSUS_POPULATION rows ConstraintIsRedundant
  .lake/build/bin/kernel-query.exe $env:CENSUS_POPULATION program > .lake/build/model.json
  node ../js-runner/kernel-query.js .lake/build/model.json member FactTypeHasArity RoleHasPositionInReading 3
} finally {
  Remove-Item Env:CENSUS_BOOT
  Remove-Item Env:CENSUS_POPULATION
}
lake env lean --run Axioms.lean --root Core.app_from_facts
lake env lean --run Axioms.lean
lake exe proof-readings --audit
```

[KernelBasis](LambdaHost/Core/KernelBasis.lean) supplies just
`CONS`, `CONST`, `theta:append_phi` and `theta:flatten` from
[lambda/base](../../lambda/base), plus the evaluator's own forms and
primitives. The executable checker uses this table. `KernelCompiler.same`
proves agreement with the larger table for any registry, relation and list
of key positions present in every row of that relation. Removing each
definition in turn breaks a representative [compiler test](tests/KernelCompiler.lean).

The [native boot test](tests/KernelBoot.lean) independently runs the
shipped [kernel](../../kernel) with no registrations. It passes only
the grouped rows into `k:boot`. Expected signatures are used afterwards.
The test checks role slots, reads each supplied population back via
`k:rho`, compares multiplicities and tuple positions, and exercises
membership, unknown types and removal of a required definition.
It repeats the test with the input reversed. When primary placements
are present the kernel follows their actual role identifiers. The tests
include an asymmetric ternary reading, its inverse and overlapping spans.
Legacy carriers without placements retain the ordinal fallback.

[OpaqueRoles](tests/OpaqueRoles.lean) changes every role identifier
outside the seed, adds an inverse reading and reverses the population.
It checks that the reconstructed schema, RMAP tables, DDL and SQL
plans agree. A stale placement or stale constraint reference must fail.
The eight seed relations still require exact agreement with the reviewed seed.

The signature oracle in `CENSUS_BOOT` is
test data. [KernelQuery](KernelQuery.lean) takes only the JSON population
of `[relation, [value, ...]]` pairs in `CENSUS_POPULATION`: the facts
that the declarations are, then those the readings say. It accepts a
filename or `-` for standard input, then `inventory`, `program`, `rows TYPE`
or `member TYPE VALUE ...`.

## Running an admitted design on another host

The `program` command exports the whole admitted snapshot as JSON.
It includes the population, so handle it like the original data. Regenerate
it when the facts or design change. A relation that the inventory lists as
unavailable is left out, and a host asked for it refuses. [KernelRecipes](LambdaHost/Core/KernelRecipes.lean)
groups the recovered rules by head and orders their dependencies.
[KernelMotion](LambdaHost/Core/KernelMotion.lean) resolves the machines,
files governed members using the server's filing rules and selects the
dependencies needed for each phase. The export contains four sequences.

1. Descriptors hold entered rows and the filed memberships. Reserved
   populations have a slot even when empty.
2. Modes specify how each head combines derived and entered rows.
3. Each ordinary group names its head and symbolic rules. Each rule gives
   legs, output arguments, comparisons, an optional lexical source and
   an optional aggregate. Variables and positions are numbers. A singleton
   containing text denotes a literal, including a numeric string.
4. The optional motion plan gives the three relation names for membership,
   status and passage, the ordered machines, governed memberships, symbolic
   seeds, the two dependency orders and any unavailable heads.

The [JavaScript reader](../js-runner/kernel-query.js) loads just
`kernel` and `kernel.forms`, evaluates `k:boot_model` on the export and
passes the returned database to `k:rho`. It requires no Lean installation,
registrations or SQL store. The exported format is an internal interface
for an already admitted model. It includes no precomputed `state:rpaths`.
The kernel runs `k:compile_recipe` for both ordinary and seed rules,
calls `k:boot` once and checks that every expected read rule is installed
exactly once with its paths and mode intact. It refuses an unbound
output or comparison, an unsupported fold or a missing installation.

The reviewed population installs every group but those a function calculates. The inventory runs the
plan before reporting it. An ordinary query can select just its dependencies.
Queries involving machine outputs or instance membership retain the full
plan because the supplied facts can connect guards to other relations.

Of these groups, 52 use ordinary recipes. A positive role binding can
witness a subtype identity only for the very same variable. This recovers
three supplying constraints from the reviewed readings. A recursive
default joins an existing lexical value from its declaration. Admission
fails if the witness is missing. Comparisons use the join evaluator's decimal
ordering when both values qualify and Unicode scalar order otherwise.
[KernelCompilerPaths](tests/KernelCompilerPaths.lean) compares the answers
with an independent Lean translation and the join specification. The
JavaScript tests also execute generated SQL using Node's SQLite module.

The two count recipes return decimal text in both the pure evaluator and
SQL. The checks compare 470 arities, 495 constraint span sizes, 340 simple
constraints, 251 functional roles and 89 mandatory roles against the
recovered semantics. Existing three-argument count recipes retain their
numeric representation.

`k:snapshot` handles the two other groups. It evaluates the recovered
seed rule with `k:rp_eval` and preserves stored
`StateMachineIsCurrentlyInStatus` rows. It reads live guard attachments
and their references, looks up witnesses through `k:pop` and runs the
ordered `k:walk`. An attached guard with no references fails. A transition
without guards imposes no requirements. The kernel records
`ObjectTypeInstanceHasPassedTransition` in the new snapshot before
combining moved rows with the ordinary status rules. The seed bindings
expire before this last phase. The original database stays unchanged.

[KernelDerivations](tests/KernelDerivations.lean) exercises each of the
supplying constraints with positive and negative witnesses. It also tests
the twelve recovered groups, including withdrawal of guard evidence and
restoration of initial status. [WalkImpact](LambdaHost/Core/WalkImpact.lean)
proves which current and passage rows the walk of a snapshot produces,
over facts that say no Status. A store applies each trigger once, when a
write states it, and keeps the Status ([Moves](LambdaHost/Core/Moves.lean)).
For fixed machines and step order, permuting population rows preserves
membership of each subject's results. The theorem uses
[`Guard.permits_perm`](LambdaHost/Core/GuardImpact.lean) to derive
invariance of guard decisions. [WalkImpact tests](tests/WalkImpact.lean)
compare the specification and the shipped `k:walk`. Universal equivalence of the shipped programs to
the Lean specifications remains open.

For the independent audit and its export, Lean parses the readings,
reconstructs the schema and resolves aliases and role positions. The
source command above performs those steps in AREST lambda.
Native rendering, storage and registered effects remain at the
boundary. There is no proof of a smallest possible evaluator or a uniform
execution deadline.

For the two checked English formats, see [Proof facts](PROOF-FACTS.md).
Use `--english` for a controlled mathematical statement and FORML proof,
or `--export` to pass the entire declaration through the FORML reader.
For example, to check publication from the exported facts, run

```powershell
lake exe proof-readings --export Core.Microkernel.published .lake/build/published.md
lake exe readings-census --audit-readings .lake/build/published.md
lake exe proof-readings --synthesize .lake/build/published.md
lake exe proof-readings --check .lake/build/published.md
```

The proof reader resolves named constants in the Lean environment.
Reconstructing a proof of `Published` does not by itself expand its
definition into the domain vocabulary of the application.
