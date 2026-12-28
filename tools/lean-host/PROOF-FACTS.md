# Reading and synthesizing a theorem from FORML facts

## Reconstruct a theorem from English

From `tools/lean-host`, run

```text
lake build LambdaHost readings-census proof-readings
lake exe proof-readings --audit-statements .lake/build/explicit-heads.json
lake exe proof-readings --english Core.app_from_facts application.md
lake exe proof-readings --infer application.md
lake exe proof-readings --synthesize application.md
lake exe proof-readings --check application.md
```

The statement is one controlled mathematical sentence. It includes all
binders, premises, levels and ordered arguments, including implicit ones.
The proof is a population of elementary FORML facts. Only the theorem row
refers to the statement by its key ending in `:statement`. No proof row
can refer to that key. References to other definitions and lemmas are
resolved in the same Lean environment.

* `--infer` asks the kernel for the type of the proof alone. It also
  accepts the proof section on its own, starting at its vocabulary.
  The result can use different binder names or unfold a definition.
* `--synthesize` reads the statement independently, requires kernel
  definitional equality with the inferred type and checks a fresh
  declaration. It needs no original declaration under the supplied name.
* `--check` additionally requires the exact original statement, proof,
  binders and declaration fields. A change in binder style can pass
  conversion and still fail this check.

`--audit-statements` reads every statement back independently, including
generated helpers, then compares the parsed and typed expressions to
the declaration. The optional file ranks constants still spoken with
“applying” by the number of occurrences. Each entry points to a theorem
for inspection. Higher-order applications with a variable head do not
name a constant. This inventory distinguishes successful reconstruction
from coverage by domain readings. The proof archive has its own checks.

### A library of another project

The commands above read this project's `LambdaHost` modules. To read
another library, name its module with `--module` before the other
arguments, once per module. A declaration of a named module, or of a
module below it, counts as the library's own. The library has to be
compiled by this project's Lean version, and its compiled modules have
to be on `LEAN_PATH` beside this project's when the built program runs:

```text
proof-readings --module Lending.Loans --english Lending.within_limit loan.md
proof-readings --module Lending.Loans --check loan.md
proof-readings --module Lending --audit
proof-sources --module Lending definitions.json
```

`proof-sources` leaves the source text of a declaration empty where the
module's file is not below the current directory.

When `--check` or `--synthesize` refuses a document, the message says why
in sentences. Where the statement and the proof disagree, it gives what
the proof proves and what the statement says, each as the statement's
sentence. Where the kernel does not know a name, it names it.

Ordinary list membership has a direct reading. For example,
“number 2 is a member of list variable 'xs' with element type 'Nat'”
specifies the member, collection and type. The reader reconstructs the
standard list instance and both level-zero universes. A custom instance
or different universe keeps its explicit application. Earlier complete
statements with the generic application spelling still parse. The
reader rejects mixtures of the two canonical formats.

The statement reader also gives direct mathematical readings to
ordered pairs, options and lists at universe zero. A list with a
known prefix and an open tail retains both. Sequences of AREST
objects, text atoms and numeric atoms have distinct readings. A list
remains a value, even when it contains the arguments of a fact. The
constructor and its complete arguments must agree for a direct reading
to apply. A partial application or a different universe keeps its
explicit spelling. Previous complete sentence formats remain readable.

Natural-number arithmetic has a direct reading. For example,
“(natural number 2 plus the length of (variable 'xs') with element type 'Nat')”
preserves the list's element type and both operands. The words
“natural number 2” denote the standard Lean numeral. Its index and the
index of its `OfNat` instance must agree. The separate spelling “number 2”
denotes the underlying literal.

The reader also recognizes successor, subtraction, multiplication,
division, remainder, powers, “is at most” and “is less than” on natural
numbers. Subtraction stops at zero and division gives the natural quotient.
The short forms require the exact operator, universe levels, types and
instances. A different instance retains every argument in the explicit
application. List length uses the short form only at universe zero.
Statements and definition terms from all three earlier editions still
parse when the entire passage uses one edition.

For example, a list of two values in the publication theorem is read as
“the list (text 'submit', variable 'k') with element type 'String'”.
The theorem says that the published inputs include this fact type
exactly when it belongs to the eligible declarations and the publisher
did not reserve it. `Core.Publication.noDerived` proves that a derived
head cannot be published as an input. An actual submission must still satisfy the current policy.

```text
lake exe proof-readings --english Core.Publication.input_iff publication.md
lake exe proof-readings --check publication.md
```

For an example that connects membership to an ORM value constraint, run

```text
lake exe proof-readings --english Core.ProgramReadings.rejects_exactly values.md
lake exe proof-readings --synthesize values.md
```

For any asserted role in the selected type or a subtype, the returned
violations are exactly the input rows of the declared arity whose
value at that position lies outside the enumeration. This uses agreement
of the enumerations and separation of literal names from application
fact names. Extra rows supplied for a literal relation cannot extend it.
The [program document](MICROKERNEL.md#reading-a-program-from-english)
records a separate negative membership step for each such role.

The mathematical English preserves constants by name. A reference to
an entity identifier, a value or a function must be interpreted in its
declaring context. The value types in the proof vocabulary describe
serialized fields, including the keys of expressions and declarations.
They say nothing about the ORM kinds of the objects those terms denote.

## Does a relation mean what the model says?

Run these from `tools/lean-host`.

```text
lake build LambdaHost readings-census proof-readings proof-sources
lake exe readings-census --meanings ../../metamodel
lake env lean tests/DomainMeaning.lean
python -B tests/proof_facts.py DomainMeaning
```

The metamodel check begins with the reviewed Markdown. It requires the
ordinary parsing and instance checks, then bootstraps the design, reopens
the stored declaration rows, and compares the complete vocabulary. It also
repeats the reconstruction with the storage rows reversed.

The [microkernel checks](MICROKERNEL.md) also extract the seed directly
from these rows and run its uniqueness constraints as generated programs.

For example, [core.md](../../metamodel/core.md) declares

> Role has Position in Reading / Reading has Role at Position.

“Reading 'r' has Role 'owner' at Position '2'” and “Role 'owner' has
Position '2' in Reading 'r'” both denote the tuple
`RoleHasPositionInReading(owner, 2, r)`. The alternate uses primary roles
3, 1 and 2. The two keys still cover Position with Reading and Role with
Reading. [ReadingMeaning](LambdaHost/Core/ReadingMeaning.lean) interprets a
sentence by asking whether a population contains a witness in the declared
role order. The compiler instead places the supplied arguments in primary
order and queries the named relation. Lean proves equivalence at every
binding on every population, including ones that violate constraints.
The model reconstructed from stored positions must agree with the source
even for two roles of the same player type.

[DomainKeys](LambdaHost/Core/DomainKeys.lean) records the fixed relation
interfaces used by the host. It specifies the key, primary player sequence
and predicate words expected by each consumer. A changed predicate can
parse correctly throughout a model while the host keeps querying the old
relation. The regression test renames “Guard guards Transition” consistently
in temporary copies and checks that this fails the stronger audit.
[DomainMeaning.symbol](LambdaHost/Core/DomainMeaning.lean) connects the
recovered Lean expression for a named or literal key in relation position
to that relation's English truth conditions. The proof requires the audit
to succeed. The general bootstrap does not impose AREST's own fixed host
vocabulary on unrelated application schemas.

[ConstraintMeaning](LambdaHost/Core/ConstraintMeaning.lean) checks the
full sequence of internal uniqueness and mandatory projections, including
their participant populations. It proves their effect on acceptance and
checks obligatory bodies separately for warnings. Other tests, including
external uniqueness joins, remain explicit in the residual predicate.
[GuardMeaning](LambdaHost/Core/GuardMeaning.lean) proves the separate
behavioral obligation for guard groups. Every attached guard must have a
reference, and one event must support every reference of every guard.
An empty guard blocks that event. An absent guard imposes no condition.

The bindings cover declared relations. A subtype link reflects inclusion,
and has no separate application table. A function, entity, value, example,
internal compiler tag or library lemma acquires no domain reading by name
alone. Checking that a host operation uses the expected relation cannot
establish the behavior of every function consuming it. Independent laws
for those functions still require their own specifications.

## What must survive the round trip?

The [grammar theorem](LambdaHost/Verbalization.lean) recovers an admitted
object after verbalization and parsing. Its main instance uses the identity
compiler. A sentence can pass this test while leaving its scope implicit.
For example, a row containing a control suffices for visibility in a view
generated by `present`. A proposed view can contain that same row and omit
the required region.

[A counterexample](tests/Visibility.lean) shows why this matters. A test
compiler drops every premise after the first. It satisfies `RoundTrip`
because applying it a second time drops nothing further. In the visibility
law it loses admissibility. An empty population permits reading in this
model, yet contains no instance for which to show a transition. Lean proves
both that the test compiler passes the round trip and that its resulting
proposition is false. The test compiler is confined to this regression test.

[Visibility](examples/visibility.md) is a worked example of checking the
meaning in both directions. The first FORML sentence is the statement.
The remaining four are equivalences used to prove it. Quoted notes and
tables explain the subproofs and are excluded by the Markdown reader.

* [The translation](LambdaHost/Core/VisibilityProof.lean) binds design,
  population, request and control. The generated view, caller and instance
  follow from those arguments. Each atom must have an interpretation in
  that scope. A law about a write, for example, needs further input.
* The proof reader starts with the visibility predicate and rewrites it
  using only the decoded steps. Lean proves each step independently and
  proves substitution preserves equivalence. Any permutation of the four
  steps yields the same conclusion. Checking additionally requires the
  stated claim and the result to agree with the visibility theorem.
* [The independent check](tests/Visibility.lean) reads the authored file
  with the census lexer. It also reads the type of `Core.Surface.visible`,
  opens the binders, decomposes the biconditional and conjunction, and
  requires one matching interpretation for each atom. The kernel checks
  the original theorem at the reconstructed type, exact agreement with
  the statement tokens, and the proof derived from the other sentences.

Run the example from this directory after building `readings-census`.

```text
lake exe readings-census --ui-proof
lake exe readings-census --check-ui-proof examples/visibility.md
lake env lean tests/Visibility.lean
```

With only the proof sentences in a file, `--derive-ui-law FILE` prints
the inferred law. A shorter derivation can stop at an intermediate result.
The checker rejects that result as a proof of the full claim.

This standalone visibility reading uses six interpreted predicates.
The proof by substitution establishes the same proposition as the original
Lean proof. To recover that original proof term, use the structural records
below. The Markdown lexer and the reverse matcher are executable checks.
The kernel proofs operate on the tokens and propositions they produce.
[ViewCorrespondence](LambdaHost/Core/ViewCorrespondence.lean) independently
specifies all eight compact UI readings in their shared context, including
the distinction between a proposed view and a newly generated one.

## Reading the structural records

Start with the last sentence of a generated document. For example, the
application theorem names two expressions.

> Theorem 'Core.app_from_facts' has statement Expression 'Core.app_from_facts:22' and proof Expression 'Core.app_from_facts:65' with universe parameters Name List '' in mutual group Name List 'Core.app_from_facts'.

Follow the statement first. It binds `reg` and asserts a conjunction.
The first conjunct applies `Core.DesignedByCSDP` to the bound registry.
The proof abstracts the same parameter and uses `And.intro` to assemble
the proofs of the conjuncts. Named constants are references into the Lean
environment. For a reference to another written theorem, follow its name
in `index.tsv` to read its own document.

## Read a document

The first lines declare the vocabulary and elementary fact types. Each
remaining line is an instance. The declaration of an expression assigns
it one identity. The predicate fixes the order of the roles. For example,

> Expression 'Core.app_from_facts:3' applies Expression 'Core.app_from_facts:1' to Expression 'Core.app_from_facts:2'.

All three players have the same object type. Their positions identify the
result, the function and the argument. Swapping the last two changes the
application. Swapping whole fact rows preserves it. A function applied to
several arguments is a chain of applications, as in Lean. Follow the
function links and read the arguments from the innermost application out.
Direct forms for conjunction, equivalence, equality and other logical
operators retain the inputs needed to rebuild the original applications.

* Each expression key consists of its theorem's name and a local number
  after a colon. Different theorems can share one population. References
  in a document use smaller local numbers. The physical line order is free.
* Binder distance zero denotes the nearest enclosing binder. Increase the
  distance by one for each intervening binder. Only the body of a binder
  opens its scope. A shared expression can occur under different binders.
* Names use dots between components, `#` for a numeric component and `~`
  for the anonymous name. Reserved characters in components are written
  as a percent sign, their decimal character number and a semicolon.
  Universe lists retain their order and their constructors. An empty
  list is written as an empty quoted value.
* A doubled apostrophe inside a value stands for an apostrophe. The proof
  reader decodes `\\`, `\n`, `\r` and `\t` inside the one-line values.
  Text, numeric literals, projections, binder styles, let flags and
  annotations are retained.

## Run the checks

For a focused reader covering the route from facts to a screen, run these
commands from `tools/lean-host` and open `.lake/build/screen-reader/index.html`.
Choose a fresh output directory each time.

```text
lake build LambdaHost readings-census proof-readings proof-sources
python -B screen_proofs.py .lake/build/screen-reader
```

[The selection](screen_proofs.py) includes declarations for pane navigation,
editing, layout, redraw, membership and timing. Follow a proposition such as
`Core.FieldDesign.Correct` to inspect its individual claims. Each claim
retains the proof of the enclosing proposition as a premise. The exporter
reads back each projection's type and checks exact recovery. An ordinary
record such as `Core.SurfacePlan.Plan` supplies data and has no such claims.
Both `--archive-english` and `proof-sources` accept a list of names after
their output path. Omit the list for the whole inventory.

For individual documents and the complete archive, run

```text
lake build LambdaHost readings-census proof-readings proof-sources
lake exe proof-readings --export Core.Surface.visible view.md
lake exe readings-census --audit-readings view.md
lake exe proof-readings --check view.md
lake exe proof-readings --synthesize view.md
lake exe proof-readings --audit
lake exe proof-readings --archive-english .lake/build/english/written
lake exe proof-readings --archive-generated .lake/build/english/generated
lake exe proof-sources .lake/build/english/definitions.json
python -B domain_readings.py .lake/build/english/relations.json
python -B proof_reader.py .lake/build/english .lake/build/english/index.html
lake exe proof-readings --archive .lake/build/exported-proof-facts
python -B tests/proof_facts.py
```

The full audit enumerates all theorem declarations belonging to the
imported LambdaHost modules, including generated equation and simplifier
lemmas. `--audit-written` limits the run to declarations with source
ranges. The two English archive commands cover these disjoint groups.
Each requires a fresh directory. `index.tsv` maps names to documents.
`references.tsv` lists direct constant references separately for each
statement and proof. References outside the theorem index can include
definitions and library symbols. The two structural commands `--export`
and `--archive` retain the older format with both roots as fact rows.
The latter archives the written declarations. Any failed declaration
is reported as `UNSPOKEN` and makes the command fail.

The optional [domain index](domain_readings.py) runs the semantic check,
locates each primary and alternate declaration in the reviewed files, and
compares the fixed key inventory to literal key occurrences in host source.
This last regression finds additions or deletions of literal references to
declared keys. It cannot infer the intent of arbitrary computed strings.
The source locator expects single-line declarations and reports ambiguous
or missing locations. The Lean census remains the parser.

Open `index.html` in the export folder. Choose **Metamodel readings** to
find the original declaration, primary and alternate positions and direct
key references. Search by theorem name and
follow references in either direction. The full proofs stay in the two
adjacent folders. [ProofSources](ProofSources.lean) optionally supplies
the source text, Lean category and English type of each non-theorem
declaration with a source range. For generated project symbols referenced
by a theorem it provides their category and type without inventing a
source location. It checks transparent definition bodies
as terms without asserting them. A name from the environment that has
neither a theorem document nor a source entry remains a named constant.

The synthesis command rebuilds a declaration from the facts and asks
Lean's kernel to check it under a fresh name in a disposable environment.
It works with a new theorem name and does not look up an original
statement or proof. It requires the definitions and lemmas referenced
by the document. It installs nothing. The check command additionally
compares both reconstructed roots by structural equality, checks all other
theorem fields and rejects superfluous or noncanonical rows.

## What is proved and what is tested

[SemanticRoundTrip](LambdaHost/SemanticRoundTrip.lean) requires coverage
in both directions and preservation of an independently specified meaning.
[KernelReadings](LambdaHost/Core/KernelReadings.lean) proves by induction
that interpreting the resolved readings of **any** Lean expression recovers
it. This gives exact recovery of both roots of every theorem declaration,
of lists of declarations, and of the result of kernel inference on the
proof independently. The target includes the proof term itself. Two
different proofs of one true proposition cannot be substituted for one
another under this requirement.

[AtomReadings](LambdaHost/Core/AtomReadings.lean) proves the FORML
round trip for any number of roles in an admitted fact, preserving
ordered arguments and the bound terms in rule atoms. An assertion with
zero arguments is reified as “Proposition 'p' holds.” This is a reserved
reading. The proposition's name supplies its identity. A missing or
extra value fails the arity check.

[TheoremReadings](LambdaHost/Core/TheoremReadings.lean) proves that a
well-formed sequence of theorem records is recovered exactly and that
lookup by identity is invariant under every permutation of the records.
Both results are in the closure of `Core.app_from_facts`.

[ProofFacts](ProofFacts.lean), [ProofNames](ProofNames.lean) and
[StatementReading](StatementReading.lean) implement the bridge between
text, resolved typed readings and kernel declarations. The audit reverses
the rows, checks each role against its declared noun, uses the proved
constructor interpretation, and compares the independently parsed statement
and the reconstructed declaration with the original. It also infers the
type from the proof and submits a fresh copy to the kernel. Syntax-valued
metadata retains its constructor tree, source positions and resolution
alternatives. These text codecs, graph sharing and reference resolution
are tested on the actual corpus. The universal proofs start at the typed
readings and FORML tokens. The separate relation audit above supplies
the correspondence for fixed metamodel keys.

The facts preserve the elaborated proof term. The original tactic script,
comments and formatting are outside the declaration. The readable
summaries in the optional HTML viewer are aids for exploring the facts.
Use the facts themselves for reconstruction. The scope of the binary
constraint pattern selector is described separately in
[PRESENTATION.md](PRESENTATION.md).
