# What an application must present

[Core.app_from_facts](LambdaHost/Core/App.lean) includes
[PresentedFromFacts](LambdaHost/Core/Presentation.lean). An app supplies an
abstract view even if its only consumer is an agent. A display host must
supply the chosen layout engine and the paired widgets. No native toolkit
is imported by the proof.

The [shared interface comparison](INTERFACES.md) follows an input field
through the original layout, reuse and submission code. The
[executable reference population](../monoview/README.md) preserves the
interface declarations as FORML facts and relates them to the registered
widgets.

## From readings to an observable view

1. [DesignReadings](LambdaHost/Core/DesignReadings.lean) checks the entire
   sequence of tokenized readings. A rejected source sentence, an object
   outside the grammar and an unresolved instance are separate failures.
   Replaying a clean design recovers the exact object sequence, including
   repeats. Any pure projection of that sequence therefore agrees.
2. [SchemaView](LambdaHost/Core/SchemaView.lean) arranges the actual entity
   types by functional rank. Each type has one position. The initial
   collections are the first row. If removal stalls immediately, every
   remaining type is a starting point. A column number is local to its row.
3. [Surface.step](LambdaHost/Core/Surface.lean) closes the input with the
   schema's derivations and uses the same acceptance test as createWSpec.
   Under createW_lambda's hypotheses the emitted create program answers
   with that population and verdict. Refusal displays the prior population.
   Acceptance displays the closed population. Set the initial population
   to the empty list and the input to factsOf the readings for the
   design's own examples.
4. A read exposes the rank-zero collections, instances and selection.
   The entity's control sequence comes from Admissibility.allLinks under
   the read gate. Relational links belong to detail, transitions to actions.
   A stack and a split preserve the same ordered context. Changing the
   measurements or pane mode preserves the selected entity and the controls.
   This is the abstract read and authorization model used by Core.navigate.
5. [Layout](LambdaHost/Core/Layout.lean) consumes logical measurements.
   Measured track spans stay within bounds and ordered spans stay disjoint.
   Vertical flow preserves every item, provides the required height and
   separation, and fits the scrollable extent if the available inner width
   meets the minimum hit size. Replacing one row at equal pitch preserves
   the prefix and suffix. This equality permits reuse. It gives no timing
   guarantee for a host.
6. [FrameBindings](LambdaHost/Core/FrameBindings.lean) checks the emitted
   subforms for reads, forecasts, submit addresses and required fields.
   A draft belongs to its caller, resource path, transition and role.
   The abstract collector takes the requested roles in order and refuses
   a missing value. Each renderer has to preserve this identity on reuse.
7. [FrameIndex](LambdaHost/Core/FrameIndex.lean) proves the uniform list's
   emitted placement program against the shared flow, including the base
   numbering and zip loop. It assumes the stated definitions in the host
   table and bounds on width, row count and extent for checked arithmetic.
   [PreservesDesign](LambdaHost/Core/Presentation.lean) recovers the
   complete unplaced rows. Agreement with the abstract controls after
   placement is equivalent to agreement before it, for any interpretation
   of the rows.

## Bounded grid tracks

[GridTracks](LambdaHost/Core/GridTracks.lean) extends `PresentedFromFacts`
with a mathematical result for a measured row or column axis. Absolute
tracks reserve their extents first. Auto tracks consume the remainder
in order, capped by the available space. Positive Star weights split
what remains. Rounding cumulative edges in whole units conserves the
budget when a Star exists. Without a Star the unused space is explicit.
The proof covers every position, the allocated total and valid and
invalid half-open spans.

[kernel.layout](../../kernel.layout) implements this policy with checked
integer arithmetic. The [field example](../monoview/field.md) gives two
different arrangements of the same children. This is an opt-in layout
path. The uniform list proof above continues to describe served frames.
Equivalence between the mathematical allocator and the executable
lambda remains open.

## Measurement and arrangement

The [target boundary](TARGET-BOUNDARY.md) traces the shared behavior of
`TargetFactory` and `NativeFactory` through the overrides and bindings
of each concrete target factory.
The [grid protocol](../monoview/README.md) takes measurements as inputs.
It uses explicit child order, preserves a hidden child's space and issues
no measurement request for a collapsed child.

[GridArrangement](LambdaHost/Core/GridArrangement.lean) proves the
arrangement over two resolved allocations. The first determines the
measurement request. A wrapping label spanning any Auto row has no upper
height constraint. The second determines the final boxes. Invalid spans
on either grid refuse the entire arrangement. The result retains child
keys in order and stays within the padded bounds. Under fixed allocations
a change in one child's measurements leaves the other keys alone. When
allocations change, other children can move. The proof does not choose
the instructor or prove the index search, request transport, calculation
of Auto maxima or native measurements.

## What English can recover

[Proof facts](PROOF-FACTS.md) describes how to export, read and check
both roots of a theorem, its statement and its proof. It also describes
the arity-independent round trip for the elementary facts.

[RoleVerbalization](LambdaHost/Core/RoleVerbalization.lean) goes from
the schema's uniqueness and mandatory constraints to FORML. It implements
the positive binary forms from Halpin, Curland et al., *ORM 2 Constraint
Verbalization*, Technical Report ORM2-02, §§2.1.2, 3.1.2 and 3.3.
These correspond to [the metamodel patterns](../../metamodel/verbalization.md)
for uniqueness, simple mandatory participation and their combination.

| Constraint on the same fact type and role | Quantifier |
| --- | --- |
| Uniqueness | at most one |
| Mandatory participation | some |
| Both | exactly one |

The predicate words come from the declared readings. The selector prefers
a reading starting with the constrained role. When only the other role
leads it can say “For each Role, exactly one Fact Type has that Role.”
It checks the primary role index and the complete list of participating
roles when compiling the generated sentence. A missing match is reported.
The census checks the printed words with the lexer as well. This covers
the indicated constraint families and uses the existing FORML token
printer. It does not execute the general Pattern Step trees.

[SurfaceReadings](LambdaHost/Core/SurfaceReadings.lean) uses the
fully derived rule form with an explicitly supplied UI vocabulary. The FORML parser
recovers the exact head and ordered premises of each biconditional. The
proof then checks its meaning for every assignment. The executable also
runs the printed words through the census lexer.

The first five sentences form the view specification. The first four
check starting points, list membership, selection and controls. The fifth
requires the schema diagram, region sequence, ordered controls, row sizes
and spacing. The list rule checks every instance independently of selection.
[Surface.readable](LambdaHost/Core/Presentation.lean) proves that replaying
a clean design and checking this decoded specification against **any**
proposed view is equivalent to `Surface.Valid` after the write. Dropping a
sentence fails even for an empty view. The other three laws describe
reflow, commit and visibility after a write.

[ControlReadings](LambdaHost/Core/ControlReadings.lean) handles functional
constraints with primary or alternate role ordering. It recovers the
resolved key, constrained role and mandatory participant set before
interpreting the sentence over populations. Examples include a control's
submit key, a button's title and a region's owner. Mandatory participation
is over the players represented by the model.

Run these commands from `tools/lean-host`.

```text
lake build LambdaHost readings-census proof-axioms
lake exe readings-census --ui-laws
lake exe readings-census --role-readings ../../metamodel
lake exe readings-census --audit-readings ../../metamodel
lake env lean --run Axioms.lean --root Core.app_from_facts
lake env lean --run Axioms.lean --inspect-readings Core.app_from_facts
lake env lean --run Axioms.lean
python -B tests/effects.py Effects.test_http_navigation
```

The audit accepts explicit Markdown files or directories of Markdown.
Supply the whole vocabulary the readings depend on. It exits with failure
for rejected sentences, failed replays or unresolved instances. It checks
the census's normalized objects before bootstrap. A clean result alone
does not establish that every rule is executable or correctly scoped.

The inspection emits one JSON record per reachable written claim, then
a frequency table. The `constants` field lists names outside a small set
of logical operators. This includes standard types and definitions with
known verbalization patterns. Only the expression together with its role
bindings can establish a match. The frequency table measures usage alone.

## What a fresh frame tells the caller

Each pane has its own parent address. On an item screen, the parent
pane leads to **Collections** and the detail pane leads to the collection.
`BackLink` holds the address and `BackTitle` names it. A link keeps its
original label. `Selected` marks equality of the full path. This follows
MonoView's separation of a cell's navigation link from selection style
and accessories. The platform draws the highlight. The shared navigation
map determines the address.

Object collections order siblings by stem and trailing decimal value,
then by the actual identifier for ties. SQLite maintains a separate
expression index on each object key. This uses additional storage and
index maintenance on writes. Fact paths retain their declared role order.

After a submission the host passes its receipt separately from the
request. The shared frame pairs the alert with registered controls and
reports the outcome. A successful receipt also carries the actual target
and status read back from the resource. A subsequent read has no receipt.
A state with no visible actions says “No transitions available.” This
avoids disclosing whether a guard, a permission or a final state explains
the absence. [FrameBindings](LambdaHost/Core/FrameBindings.lean) proves
these bindings on the corresponding inputs. The HTTP tests exercise the
transport, generated program and database together.

## Shared interaction and editing

[PaneInteraction](LambdaHost/Core/PaneInteraction.lean) models the
shared decisions in iFactr's PaneManager. It separates a cell from its
accessory, and a handler from a default link. It checks vetoes on the
affected panes, replacement of a matching stack identity, protected
roots, back navigation and per-tab master histories. Pane selection
after target fallback and callback answers are inputs.

The explorer specializes that model to a hierarchy of resources. Its
master trail runs from the root to the current path on one pane, or to
the parent on two. A sibling occupies the same collection and depth.
It replaces the detail root. The frame supplies the path, stack identity,
selection and explicit parent address. Native clients measure the
contents of a Flow list using the emitted rectangles as minimum sizes.
The general tab, veto and popover model is broader than this explorer.

[Crud](LambdaHost/Core/Crud.lean) compiles the application's writable
roles. [CrudProof](LambdaHost/Core/CrudProof.lean) gives the context and
grant conditions for all five operations and checks the actual lambda
subforms for field permissions, snapshot binding, complete address
matching, ambiguity rejection, ordered keys, role direction and native
control properties. Offer membership is decided on a fresh projection.
The shared writer still has to accept the proposed population.

The [wire contract](../java-runner/README.md#editing-a-generated-resource)
uses a visible field snapshot for optimistic concurrency. Two populations
with identical authorized projections need no stream invalidation. The
proof treats a projection as an input. Integration tests exercise SQLite
writer reservation, event delivery, revocation and refresh.

[AutoPlacement](LambdaHost/Core/AutoPlacement.lean) checks placement
order, reserved manual spans, collision avoidance, blocker jumps and
grid bounds. [GridProtocol](LambdaHost/Core/GridProtocol.lean) checks
the identity and completeness of measurement replies, independence of
their order, and agreement with direct arrangement given the same
measurements and both allocations.

## Design, interaction and refresh

The [presentation theorem](LambdaHost/Core/Presentation.lean) in
`Core.app_from_facts` includes `Core.Surface.redraw`. A cell or its
accessory selects a target, subject to the shared pane policy. A query
and a projection for that selection supply the address and caller.
The proof connects the Lambda verdict on the proposed facts to the
resulting view, the permitted transition trace and the output of the
row placement program. If the write fails the population stays the same.
The projection must describe all its reads, including absent facts
whose insertion could change a decision. Under that condition, with a
covering change set, applying the keyed edits reconstructs the same rows
as reading again. SQL projection and the client drawing code are tested
separately. The current event transport invalidates a resource, then the
client reads it again. It does not transmit the mathematical edit list.

[SurfacePlan](LambdaHost/Core/SurfacePlan.lean) reads the browser App Role
when the optional MonoView facts exist. It resolves mode, density, minimum
hit target, interaction, accessibility and visible region metadata.
The compiler currently ranks platform policy ahead of user, derived and
app defaults. This priority is a design choice. Ambiguity at the winning
priority leaves the view default in force. A single pane or stack requests
one pane. A split view also needs two available widths. Stored preferences
are compiler inputs. The declarations export carries the optional surface
relations to a fresh read server and accepts older structural exports.
The selected plan is invariant under permutation of its rows.

[FieldDesign](LambdaHost/Core/FieldDesign.lean) attaches properties only
to the fields in the current authorized command. This includes a submit
key, choice domain, keyboard hints, control kind and focus behavior.
The native frame keeps the portable textbox binding with a typed Control
property. A forged choice is checked against the freshly projected domain.
Keyboard instructions and input patterns are presentation hints. They
cannot substitute for constraint validation. An item can expose the original
sentence of a compiled rule explaining a derived predicate. This identifies
the rule, without claiming to identify the actual witness. Rule text is
withheld when policy restricts the projection.

[GridSizing](LambdaHost/Core/GridSizing.lean) covers the first Auto pass,
the final constraints, track minima, spanning, clipped frames, reuse under
stable measurements and two measurements per child at most. It compares
the scalar operations with the DEFs in `kernel.measure`. The generated Flow
explorer uses profile-based list placement and native text remeasurement.
See [conditional execution bounds](DEADLINES.md) for the timing assumptions.

## Check which views lack a region

The separate [MonoView readings](../../../apps/ui/readings/monoview.md)
first derive which views have a navigation region or a content slot.
They then deny the result for a particular view. A navigation region
owned by view A cannot excuse its absence on view B. A single-pane view
may omit navigation and still needs content. The same rule applies to
an application's default pane preference and to a [theme's required
color roles](../../../apps/ui/readings/design.md). The latter projection
keeps both the theme and the color role.

With the UI and Organizations checkouts present, run these checks from
`tools/lean-host`. Organizations declares `Domain has Access` for the UI
library. The first command after the build checks the combined inventory.
The [population test](tests/UIScope.lean) reads the two design files,
executes their derivations on mixed owners and checks the missing and
restored witnesses with both forward and reversed rows.

```text
lake build readings-census
lake exe readings-census --meanings ../../metamodel ../../../apps/arest-libraries/organizations/readings/organizations.md ../../../apps/ui/readings
lake env lean tests/UIScope.lean
```

## Limits to keep visible

* The proof gives a shared default layout and the emitted uniform list.
  It does not establish that all authored region preferences, platform
  instructors or grid policies are resolved by the served frame.
* The correspondence between every resource produced by SQL and its
  abstract controls remains open. In particular, a transition label
  alone does not identify a writable submit address. The interpreter
  in PreservesDesign makes that distinction explicit.
* The English facts preserve references to named Lean definitions.
  Understanding their domain meaning can require following those references.
  Native measurements, event handlers, storage effects and painting
  remain outside the pure presentation results.
