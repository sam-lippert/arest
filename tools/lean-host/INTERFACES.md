# From a MonoView design to an AREST screen

Consider a field labelled **Powered** with a switch and a validation
message. A designer specifies which fact supplies the value, what a
tap changes and where the error belongs. WPF puts the switch before
the label. Android can put it after the label. Both need the same
field identity, binding and submission rule. A list of supported widget
names cannot recover that design.

The [interface inventory](../monoview/README.md) identifies the source
declarations. This guide traces behavior that also lives in constructors,
converters, layout instructions and platform overrides. The
[presentation results](PRESENTATION.md) describe the scope of the proofs.
The original libraries are design references. Running AREST requires
neither the Xamarin assemblies nor their signing keys.

Source locations below use the sibling checkout `iFactr-UI` at
`53fad221ce57b411cbcba2b39d0a6c3c887dfd82`. Paths starting with
`MonoView/` are relative to its `iFactr.UI/` directory. The UI readings
are in the separate [apps/ui/readings](../../../apps/ui/readings/)
directory. They describe more than the current frame generator emits.

## Follow one field

1. **Choose the view and bind its model.** MonoCross associates a model
   type, the current model and a render operation with a view.
   `MonoCross/Navigation/MXView.cs` lines 14–49 define the untyped and
   typed contracts. In `MonoView/Extensions/iLayerExtensions.cs` lines
   25–64, tabs, browser and login have special paths. The default is
   a list. `MonoView/Reflection/ReflectiveUIBuilder.cs` lines 15–137
   shows a second route from annotated model members. Both routes
   produce views. AREST can take its design input from facts.
2. **Ask for the cell at a position.** A section has a header, footer,
   count and optional providers. The list can request a cell by section
   and index and pass a reusable cell. The reuse identifier describes
   compatibility of structure. Two different entities can share it.
   `MonoView/Cells and Tiles/Section.cs` lines 29–72 and
   `MonoView/Views/ListView.cs` lines 401–430 warn that old content and
   handlers can survive recycling. Rebinding must retire stale handlers,
   values and errors while preserving drafts for their original owner.
3. **Compose and bind the controls.** `MonoView/Converter.cs` lines
   575–638 build or reuse a headered cell for a Boolean field. Selection
   toggles the switch even though its selection style is None. The
   converter assigns the field ID as the submit key, clears the old
   binding, installs a two-way value binding and adds or removes the
   error label. `MonoView/Binding.cs` lines 23–66 distinguish source,
   paths, direction and optional conversion. A field value, a change
   event and a committed write have different meanings.
4. **Arrange, then submit when requested.** The instructor chooses the
   layout described below. `MonoView/Elements/Controls/Interfaces/IControl.cs`
   lines 13–42 separate enablement, value, submission and validation.
   A control without a submit key contributes no parameter. In
   `MonoView/Extensions/iLayerExtensions.cs` lines 214–236 the list
   cancels default submission, validates the layer, then either navigates
   with the values or renders the errors and displays an alert.

AREST's [frame bindings](LambdaHost/Core/FrameBindings.lean) already
distinguish reading from submitting and identify required inputs by
caller, path, transition and role. Retaining these identities through
recycling, focus changes and validation is a separate renderer obligation.

## Preserve the composition before choosing rectangles

The two original `IGrid` declarations have different namespaces.
`MonoView/Elements/Interfaces/IGrid.cs` defines `iFactr.UI.Controls.IGrid`,
an element that can itself contain children. It shares `IGridBase` with
grid views and grid cells. `MonoView/Cells and Tiles/Interfaces/IGrid.cs`
defines `iFactr.UI.IGrid`, used by `IGridTile`. A tile has size bounds.
A cell has height bounds. A list view owns sections. The broader
`Element` category in the [UI readings](../../../apps/ui/readings/ui.md)
lines 77–84 also includes views and menus. Membership in that category
alone cannot imply support for the nested grid placement operations
of `IElement`.

Three shared designs show what a layout must be able to express.
The files are in `MonoView/Cells and Tiles/`.

| Design and source lines | Construction to preserve |
| --- | --- |
| `ContentCell.cs` 38–123 | Two Auto rows and three columns sized Auto, one Star, Auto. The image spans both rows and can use **negative** margins against cell padding. An absent image is removed. Text and value share the first row. Subtext spans the last two columns. |
| `HeaderedControlCell.cs` 206–246 | A header precedes ordered controls in a single Star column. A text area stretches in a Star row. An empty header suppresses the first control's top gap. |
| `TableCell.cs` 342–381 | A title spans all columns, followed by column headers and data rows. The leading column holds row headers. Each data column gets one Star. |

These choices can depend on content. For an ordinary list item,
`MonoView/Converter.cs` lines 146–177 puts short subtext in the value
slot and longer subtext below. Its seven-character threshold is specific
to that converter. A general layout should keep the two slots distinct.

### Where the platforms differ

`MonoView/Instructions/ILayoutInstruction.cs` lines 11–17 and
`MonoView/Instructions/UniveralInstructor.cs` lines 11–26 supply the
fallback. An instructor can replace it for one design or refine it
afterwards. For the headered field, compare these sibling checkouts.

| Source | Decision |
| --- | --- |
| [WPF](../../../iFactr-WPF/iFactr.Wpf/UIBuilder/WindowsInstructor.cs) lines 25–78 | Auto columns for switches precede the Star header. Other controls below span the columns. Buttons and date and time pickers stretch horizontally. |
| [NETCF](../../../iFactr-NETCF/iFactr.Compact/CompactInstructor.cs) lines 10–78 | Starts with the default. A short group beginning with a switch or image gets a trailing Auto column. For content cells with subtext it can also raise the minimum height. |
| [Android](../../../iFactr-Android/iFactr.Droid/AndroidInstructor.cs) lines 10–65 | Starts with the default. For one or two controls beginning with a switch or image, the first control moves into the trailing Auto column. |
| [iOS](../../../iFactr-iOS/iFactr.Touch/TouchInstructor.cs) lines 39–132 | The kind and count of controls before the first label decide between one or two inline controls and stacked controls. Text inputs and sliders can receive the flexible column. |

For AREST this gives a useful test. Change the instructor and keep the
same field, switch, value and validation message. Their geometry can
change. A tap must still address the same field exactly once. Test an
empty header too. The NETCF implementation writes `Columns[2]` after
adding just two columns. Preserve the design intent and check the index
against the declared columns before placement.

### The shared measurement algorithm

`MonoView/Extensions/GridExtensions.cs` contains decisions beyond the
public method signatures. The following are reference behaviors to check
when extending the [shared layout](LambdaHost/Core/Layout.lean).

* Lines 74–229 apply the instruction, obtain cell bounds, supply a
  missing axis with one Auto track, check positive spans and resolve
  automatic placement. The automatic index is −1. Explicit positions
  are zero-based. Occupancy and child order matter, so order needs a
  position fact if the design is reconstructed from relational rows.
* Lines 230–423 account for display scale and padding. Absolute tracks
  consume fixed space. Auto sizing asks for desired sizes under
  constraints. A child spanning multiple tracks cannot assign its entire
  width to each of them. An unbounded axis uses a least-weight Star
  track as a measurement base.
* Lines 425–632 measure again under the resolved spans. A changed
  measurement can resize an Auto track. Hidden children retain space.
  Collapsed children skip measurement and get an empty size. Automatic
  index assignment occurs earlier. Content stretch, alignment and
  margins affect the final location. UniformToFill requires clipping
  by the platform.
* Lines 676–879 distribute space by Star weight and handle minimum
  extent, including extra space assigned to the last positive Auto
  track. The measured extent and the declared track unit are different
  values.

Native text and image measurements can be supplied as inputs to a pure
layout function. The same constraints can produce different measurements
after a font or width change. Reusing geometry requires checking those
inputs as well as the semantic identity of a row.

## Coverage and remaining checks

The [UI vocabulary](../../../apps/ui/readings/ui.md) lines 6–84 and
163–321 already describes five view kinds, sections, controls, menus,
toolbars and some placement facts. [MonoView](../../../apps/ui/readings/monoview.md)
describes region and pane policy. [Components](../../../apps/ui/readings/components.md)
lines 177–289 models toolkit bindings, properties, events and slots.
These declarations, a registered widget and a verified layout each
answer a different question.

| Contract | Existing evidence and scope still to check |
| --- | --- |
| View and history | `MonoView/Views/Interfaces/IHistoryEntry.cs` lines 18–64 gives stack identity, pane, popover style, veto and activation. `iFactr.UI/Stack/PaneManager.cs` lines 86–129 and 216–254 resolve placement and veto. [PaneInteraction](LambdaHost/Core/PaneInteraction.lean) checks replacement, per-tab history, cancellation and dismissal to root. [Frames](LambdaHost/Core/Frames.lean) emits the explorer's one- or two-pane trail and stack identities. |
| Selection and accessory | `MonoView/Cells and Tiles/Interfaces/IGridCell.cs` lines 12–54 gives the cell and its accessory separate actions. [PaneInteraction](LambdaHost/Core/PaneInteraction.lean) checks that handling one suppresses its default link independently of the other. `MonoView/Enums/SelectionStyle.cs` distinguishes indicator, highlight, both and neither. A disclosure glyph belongs outside the caption. |
| Editing | [CrudProof](LambdaHost/Core/CrudProof.lean) checks the field identity, initial value, required flag, button address and confirmation from [Crud](LambdaHost/Core/Crud.lean). The server rechecks the address under the current caller. The native renderers scope input by operation and submit group. Browser and React clients retain drafts for review on a changed witness. |
| Fields and input | [FieldDesign](LambdaHost/Core/FieldDesign.lean) gives a field its control, submit key, keyboard and completion, and [Frames](LambdaHost/Core/Frames.lean) puts them in the served frame. The earlier UI vocabulary lines 122–127 lacks Justified alignment and the original PIN and Symbolic keyboards. MonoView's `TextCompletion` combines suggestions with auto-capitalization. Autocorrection has a different meaning. Check focus, return-key intent, picker activation and validation results on each target. |
| Layout and metrics | Each native client gives the 22 names of `MonoView/IPlatformDefaults.cs` its own values, as [Gui.java](../java-runner/Gui.java) does. The earlier UI vocabulary lines 305–313 has indices, alignment and visibility. Resolving ownership, spans, signed margins, padding, track units, automatic placement and repeated measurement through the served frame still needs evidence. The uniform placement proof covers a narrower case. |
| Other view families | [resolution.md](../../metamodel/resolution.md) lines 909–1029 describes 19 paired kinds and the layout engines. [Frames](LambdaHost/Core/Frames.lean) composes list cells, buttons and view properties. Check grid scrolling, list recycling, section footers, tab badges, toolbar groups, browser history, canvas save options, search and modal dismissal at their own interfaces. A browser view does not require reviving the old WebKit target. |

The surrounding iFactr contracts include application navigation, layer
markers, history stacks, rich content and platform services.
`iFactr.UI/iApp.cs` lines 28–70, `Stack/IHistoryStack.cs` lines 62 onward
and `Views/Items/IHtmlText.cs` lines 13–24 show examples. Preserve the
distinction between a requested operation, its arguments, its possible
results and the registered effect that performs it. Counting declarations
alone cannot establish that the round trip preserves those behaviors.
