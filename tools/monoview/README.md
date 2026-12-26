# Shared presentation contracts

Start with [the field example](field.md). A switch and a title can trade
places when an instructor changes. Both arrangements reserve the full
span of a hidden validation label and zero space for a collapsed hint.
The field keeps its identity in both. The example supplies two column
arrangements and leaves the row indices automatic. The caller selects
the instruction.

## Reproduce the checks

Run from the AREST repository root with Node 22 or later.

```powershell
node --test tools/js-runner-tests/grid-layout.test.js tools/js-runner-tests/grid-placement.test.js tools/js-runner-tests/grid-measure.test.js tools/monoview/contracts.test.js
$bin = 'tools/lean-host/.lake/build/bin'
$env:CENSUS_POPULATION = 'tools/lean-host/.lake/build/field-facts.json'
& "$bin/readings-census.exe" --meanings metamodel tools/monoview/readings tools/monoview/field.md
& "$bin/kernel-query.exe" $env:CENSUS_POPULATION program > tools/lean-host/.lake/build/field.json
node tools/js-runner/kernel-query.js tools/lean-host/.lake/build/field.json member SurfaceContractExposesContractMember iFactr.UI.IGridCell iFactr.UI.IGridBase.Padding
node tools/js-runner/kernel-query.js tools/lean-host/.lake/build/field.json rows SelectionRequestConsultsContractMember
```

The first query returns true through inheritance. The second returns the
accessory link and the main navigation link for their respective requests.
An event handled by a subscriber produces no default link. Build
readings-census and kernel-query first, with `lake build` in
tools/lean-host. The first reads the metamodel and the sources, the second
writes the program of what they say, and the JavaScript evaluator answers
from that alone. No database, iFactr binaries, network or platform
bindings are needed.

## Scope

[contracts.md](readings/contracts.md) describes the interfaces.
[interfaces.md](readings/interfaces.md) is a reference population of
3,335 atomic facts. The [source test](contracts.test.js) reconstructs
every sentence from its relation and ordered roles, then compares the
derived member relation against a separate inheritance traversal.

| Public interface declarations | Interfaces | Direct members |
| --- | ---: | ---: |
| MonoView | 51 | 302 |
| Other iFactr.UI sources | 15 | 70 |
| MonoCross Navigation | 4 | 11 |

These 70 interfaces expose 989 pairs of interface and member. Generic
views retain their distinct model binding. An inherited member keeps its
original declaration even when reached through two parents. Method
identities include parameter types and modes. Positions order the named
arguments. External bases such as `IEquatable<T>` remain external types.

The population also includes 28 enumerations, 11 delegate signatures
and 23 supporting records. The records cover such data as Thickness,
the declared and actual dimensions of a track, Binding, Section, Link
and submission or validation event arguments. Record extraction covers
public instance fields, properties, events and abstract operations.
Implementation bodies, concrete methods, constructors and private setters
are outside the snapshot. Type expressions preserve their source spelling.

[presentation.md](readings/presentation.md) pairs the 21 registered
widgets in [resolution.md](../../metamodel/resolution.md) with their
source interfaces. It separates the indicator from the highlight and
the accessory action from the main selection action. A pairing says
which function draws a widget. It provides no assurance that every
member or event works in that renderer.

These readings are an optional conformance model. The existing
[UI library](../../../apps/ui/readings/ui.md) owns application views,
controls and regions. Loading this fixture does not change live app
designs, grant permissions, or register extra native controls.
See [the behavior comparison](../lean-host/INTERFACES.md) for the
conversion, measurement, validation and reuse rules to preserve.

## From a field to two-dimensional frames

The [factory comparison](../lean-host/TARGET-BOUNDARY.md) separates the
choice of a layout, the decisions inside it and the observations needed
from a device. [grid.md](readings/grid.md) relates a grid to its two
axes and orders its children explicitly. A child is measurable if its
contract exposes the original element measurement operation. Inheritance
can supply that operation. A declared visibility and alignment in each
direction must resolve to options of the right enum.

The [JavaScript adapter](../js-runner/layout.js) passes measurement
questions to the target. For example, inside an async function with a
target callback named `measure`, run the following from the repo root,
over the `field.json` of the commands above.

```js
const { readFileSync } = require('node:fs');
const { boot } = require('./tools/js-runner/kernel-query.js');
const { loadLayout, prepare } = require('./tools/js-runner/layout.js');
const db = boot(readFileSync('tools/lean-host/.lake/build/field.json', 'utf8'), 'lambda/base');
loadLayout();
const field = prepare(db, 'before');
const missing = field.missing(['render:switch', 'render:label']);
const frame = await field.arrange({ width: 176n, height: 100n, rowCapacity: 3n }, measure);
```

Prepare once for the chosen design snapshot. Use the resulting bindings
to match child IDs to the appropriate widgets. An agent can inspect the
bindings without drawing. `missing` checks each immediate child, including
a collapsed child. Call `arrange` again on a size change. Prepare again
when the design changes. The row capacity bounds materialization of rows
after automatic placement, including rows occupied by collapsed children.

The callback takes a child ID, maximum width and maximum height. The
height can be `'unbounded'` for a wrapping label. Return a pair of
nonnegative BigInt measurements in logical units. The adapter also
accepts a promise. Measurements belong to this invocation. The evaluator
checks keys and constraints but cannot detect a change of text or font
under an identical key and constraint. The caller must measure the current
content. Each frame row gives the child ID, x, y, width, height and
visibility. Only Visible requests painting.

1. [kernel.design](../../kernel.design) prepares the instruction from
   the population and looks up control bindings. Absence of a placement
   on one axis requests an automatic index with span one.
2. [kernel.placement](../../kernel.placement) reserves explicit rectangles,
   allows intentional overlaps and places automatic children in order.
   Missing axes receive one Auto track. The MonoView input convention
   clamps oversized explicit indices and clips spans to the available
   tracks. Automatic placement can grow the row set. Subsequent internal
   spans must be valid.
3. [kernel.measure](../../kernel.measure) requests desired sizes only
   where an Auto track participates. Only a child confined to one track
   can determine its Auto size. Its contribution includes its own margins.
   A spanning child gets the flexible budget just once.
4. Measure again against resolved widths. A label spanning an Auto row
   gets an open height. Recompute Auto maxima from all final answers
   before placing any child. This makes the result independent of reply
   order. Hidden children reserve space. Collapsed children keep the
   span origin with zero size and receive no measurement calls.

With the [test measurements](contracts.test.js), the 176-unit grid
reserves 8 units of padding at each side and 44 for the switch including
its margins. The label gets 116 units. Wrapping grows its height from
18 to 40. The switch centers at y = 6 and the validation line starts at
y = 40. The other instruction moves the same switch from x = 12 to
x = 128. Repeating either instruction accumulates no child or measurement.

The placement tests cover deliberate departures from the historical
implementation. A rectangle contained entirely inside another still
intersects it. Unresolved children cannot obstruct earlier siblings.
When the next candidate row is blocked, the search advances past that
obstacle. Alignment clips measured extents and margins before computing
origins. Whole units round centers toward the leading edge.

## Sizing an axis

[tracks.md](readings/tracks.md) supplies one-based positions and spans.
The [shared lambda](../../kernel.layout) reads the selected axis from
the booted model. For example, after loading `arest`, `kernel`,
`kernel.boot` and `kernel.layout`, evaluate

```text
k:grid_axis <leading, 160, <<editor, 36>>, D>
```

The answer contains track sizes and rows of child, offset, extent and
paint flag. The example gives sizes 36 and 124. The trailing variant
gives 124 and 36. The order is determined by position facts. The names
of the axes and the children occur only in the fixture and tests.
Changing a measurement affects that call alone.

For one bounded inner axis, reserve the Absolute sizes, satisfy measured
Auto demands in order and split the remaining space by positive Star
weights. AREST rounds cumulative boundaries down to whole units, which
keeps the total exact. This is an explicit integer policy for AREST.
The original shared implementation used floating point. A fixed
overcommit, invalid span or unsafe arithmetic fails the request.

[GridTracks.lean](../lean-host/LambdaHost/Core/GridTracks.lean) proves
allocation and span properties. [GridArrangement.lean](../lean-host/LambdaHost/Core/GridArrangement.lean)
proves bounds, ordering and visibility after index resolution given
initial and final allocations. [AutoPlacement.lean](../lean-host/LambdaHost/Core/AutoPlacement.lean)
checks automatic placement safety and manual reservations.
[GridProtocol.lean](../lean-host/LambdaHost/Core/GridProtocol.lean)
checks reply completeness and invariance under reordering. First-pass
demand calculation and full equivalence to executable lambda remain
open. The grid has
bounded outer axes and nonnegative insets. Intrinsic image transforms,
signed margins, minimum-size redistribution, unlimited outer extents and
the connection to the served screen remain open.

## Compare to the original sources

The optional development audit uses the C# syntax parser shipped with
PowerShell 7. The reference checkout is `iFactr-UI` at
`53fad221ce57b411cbcba2b39d0a6c3c887dfd82`. The tool inspects public
source declarations in `iFactr.UI` and `MonoCross/Navigation`. It does
not compile the projects or claim binary compatibility.

```powershell
./tools/monoview/Export-Contracts.ps1
./tools/monoview/Test-Platforms.ps1
```

`Test-Platforms.ps1` expects the five sibling repositories. Android's
copy matches the reference. The WPF, iOS and NETCF copies omit
`iFactr.UI.Controls.IGrid` and `iFactr.UI.SearchFilterResult`. The tile
grid `iFactr.UI.IGrid` exists in all four. These are source differences,
independent of what the underlying operating systems can draw.

Use `Export-Contracts.ps1 -Write -Destination PATH` for a candidate
snapshot. Review changes to the source, facts and behavioral tests
before updating the reference population.
