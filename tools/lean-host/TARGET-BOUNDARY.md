# What belongs in the shared presentation model?

The shared inheritance chain runs from MonoCross `MXContainer` through
`TargetFactory` to [`NativeFactory`](../../../iFactr-UI/iFactr.UI/Targets/NativeFactory.cs).
The concrete target factories are `WpfFactory`, `DroidFactory` on Android,
`TouchFactory` on iOS and `CompactFactory` on NETCF. Each overrides
`Instructor` and `OnSetDefinitions`. Calling an inherited method on a
concrete factory instance does not make that method platform-specific.

Use the shared implementation as the starting point for the AREST model.
Trace each concrete override and the implementations it registers to
find platform differences. Preserve the inputs, ordering and observable
consequences of shared decisions, including requests for effects. A
target supplies native measurements and events and performs the effects.

Consider a wrapped label. The shared grid decides **which width to ask
about**, which other tracks consume space, when to ask again and where
the result belongs. The target knows the actual glyph metrics. On WPF
even measuring a label can temporarily change its text to find the height
of a given number of lines. The measurement and the instruction to move a
native object are separate operations. See
[GridExtensions.cs](../../../iFactr-UI/iFactr.UI/MonoView/Extensions/GridExtensions.cs)
lines 325–423, 425–525 and 629, and
[Label.cs](../../../iFactr-WPF/iFactr.Wpf/UIBuilder/Label.cs) lines 529–565.

## Shared contracts and base classes

Source references use the shared checkout
[`iFactr-UI`](../../../iFactr-UI/) at `53fad22`. Paths beginning with
`Targets/`, `MonoView/` or `Stack/` are relative to its `iFactr.UI/`
directory. MonoCross references are relative to `MonoCross/Navigation/`.

* [ITargetFactory](../../../iFactr-UI/iFactr.UI/Targets/ITargetFactory.cs)
  lines 22–208 names platform and form factor, style, device and session
  services, storage, networking, logging, threading, compositing and
  response output. The 23 declared members describe only part of the
  boundary.
* [TargetFactory](../../../iFactr-UI/iFactr.UI/Targets/TargetFactory.cs)
  lines 47–104 and 143–220 also supplies a converter, an instructor,
  platform defaults and a shared output sequence. Its default instructor
  calls the design's own layout method. The concrete factories can
  replace that instructor. The decision to place a switch beside its
  heading is reproducible given the selected instruction and its inputs.
* The same class starts timers and dispatches work to the main thread
  (lines 109–131 and 596–635). Its default layer handling can even start
  sensors and navigate from callbacks (lines 325–421). Preserve the
  request, continuation, cancellation and resulting event. The registered
  implementation owns the device, timer and thread.
* `Targets/NativeFactory.cs` lines 22–85 supplies common defaults for
  temporary paths, configuration and settings across native targets.
  These defaults are shared even though the underlying storage is local
  to a device.

The source location alone cannot classify an operation. For instance,
`MonoView/Binding.cs` lines 424–483 and 572–631 check direction and
property identity, post to a synchronization context, invoke converters
and mutate objects. The binding direction, paths and conversion rule
belong to the design. A native subscription, an arbitrary converter
callback and a setter on a live widget each need an explicit boundary.

## Three lookups with different keys

| Question | Key and source behavior | Implication for AREST |
| --- | --- | --- |
| Which resource? | `MXNavigation.cs` lines 83–133 and 397–434 match a nonempty address by segment count and literal segments. Parameter slots capture the remaining values. `MXContainer.cs` lines 405–445 overlay captures on supplied parameters and fill only absent defaults. | Preserve role positions and address identity. The original takes the first matching route. Overlapping patterns need an explicit precedence or an ambiguity verdict when reconstructed from unordered facts. |
| Which view? | `MXViewMap.cs` lines 45–81 uses model type and perspective. `TargetFactory.OutputController` tries an existing view, then a layer's view for layers, otherwise a mapped type or a reflected design. `MonoView/Views/CanvasView.cs` lines 326–329 directly registers a canvas by model type and perspective. | A presentation choice can vary independently of resource identity. A design may also need a particular existing view and its state. |
| Which implementation? | Installing `MXContainer.Instance` calls `OnSetDefinitions` (`MXContainer.cs` lines 191–208). Its type map supports names, initialization arguments and shared instances (lines 480–758). `NamedTypeMap.cs` lines 330–355 even treats an unknown name as a constructor argument if an unnamed binding exists. | Preserve the requested capability, variant, arguments and lifetime separately. A missing implementation and a default policy are distinct outcomes. Keep host objects out of the facts. |

Direct calls also matter. `MonoView/Extensions/ElementHostExtensions.cs`
lines 62–95 reuse a child by type and ID or create and attach one.
`MonoView/Cells and Tiles/HeaderedControlCell.cs` lines 124–144 resolve
an `IGridCell`, add a header and ordered controls and invoke the
instructor. `GridExtensions.cs` lines 76–107 may invoke it again through
the grid or its pair before reading cell bounds. Repeating preparation
must preserve field identities and avoid accumulating tracks, controls
or subscriptions. This is a behavioral test to run, independent of
whether a binding name is present.

## Four concrete target factories

The factory chooses an instructor and installs bindings. Native controls
then call back into the shared grid. The [field comparison](INTERFACES.md)
shows how the four instructions arrange the same children.

| Reference | Factory evidence | Shared layout call |
| --- | --- | --- |
| [WPF](../../../iFactr-WPF/iFactr.Wpf/WpfFactory.cs) `2b5084a` | Lines 54–59 and 153–189 select WindowsInstructor and register views, header and footer, grid cells, toolbar items and controls. The standalone grid registration is commented out. | `UIBuilder/GridCell.cs` 427–437 |
| [NETCF](../../../iFactr-NETCF/iFactr.Compact/CompactFactory.cs) `dbf30d9` | Lines 36–41 and 164–203 select CompactInstructor and bind the list to SmoothListbox, a tab view to MenuTabView and labels to TransparentLabel. | `Views/SmoothListbox.cs` 597 |
| [Android](../../../iFactr-Android/iFactr.Droid/DroidFactory.cs) `ff523f8` | Lines 402–463 and 507–520 select AndroidInstructor. There is a default switch, plus named CheckBox and RadioButton variants. A grid is registered under IGridBase. | `Controls/GridBase.cs` 291 |
| [iOS](../../../iFactr-iOS/iFactr.Touch/TouchFactory.cs) `7a1354e` | Lines 83–88 and 501–536 select TouchInstructor. The OS version changes list, section, menu and alert bindings. | `MonoView/GridCell.cs` 355–376 |

## Shared behavior beyond the grid

These are reference behaviors and proposed checks. The order of the
following decisions matters even for a client that never paints pixels.

1. **Resolve intent.** In `iApp.cs` lines 380–440 a submit can enter a
   list or grid collector, an inactive link can stop immediately, and
   confirmation can defer navigation. In `NavigationMap.cs` lines 18–21
   an unmatched address containing a colon can become a browser layer.
   Keep an external launch distinct from following a resource link.
2. **Choose context and ask permission to leave.** `iApp.cs` lines
   453–522 and `Stack/PaneManager.cs` lines 216–258 consider active tab,
   pane, prior URI and the affected views. A layer override takes
   precedence over its factory fallback. Check a refused departure
   separately from a denied process transition.
3. **Bind, render and publish.** `Targets/TargetFactory.cs` lines 181–220
   set the model and preferred pane, render and raise a cancellable
   output event. Cancellation here precedes updating tabs, recording
   the URI, outputting the view and announcing completion. A prepared
   view can therefore exist without becoming the displayed view.
4. **Reconcile history.** `Stack/StackExtensions.cs` lines 20–31,
   56–128 and 146–190 distinguish an explicit back link from the prior
   view. HistoryShy affects back visibility. A matching stack ID can
   replace an entry and pop to it. ForceRoot changes that policy.
   `Stack/PaneManager.cs` lines 86–150 also clear higher panes when
   required. Test separate histories for two tabs with the same resource.
5. **Bind a list item.** `MonoView/Extensions/iLayerExtensions.cs`
   lines 238–306 distinguish password fields and have target-dependent
   section and reuse rules. Structure compatibility, field ownership and
   resource identity must remain distinguishable. A runtime hash is
   unsuitable as persistent identity.
6. **Validate and submit once.** `MonoView/Extensions/ControlExtensions.cs`
   lines 11–14 require a nonempty submit key. WPF's
   `UIBuilder/ListView.xaml.cs` lines 519–555 and 635–650 gather values,
   update validation errors and allow cancellation. The shared layer
   handler in `iLayerExtensions.cs` lines 214–236 cancels that default,
   validates and either navigates or redisplays errors. Check that a
   successful custom handler cannot also trigger default submission.
7. **Update surrounding UI.** `iLayerExtensions.cs` lines 90–139 and
   608–701 update section counts after searches, project menus and tab
   badges, optionally refresh a focused tab and synchronize split detail
   on activation. Lines 526–601 use file existence to choose browser
   controls. `MonoView/Views/CanvasView.cs` lines 235–274 distinguish
   loading, clearing and saving with an optional composite background.
   Model the choices and outcomes. Focus, file access, external launch
   and saving remain registered work.

## What AREST establishes

The [FORML reference population](../monoview/README.md) preserves public
declarations and inheritance. [Presentation readings](../monoview/readings/presentation.md)
pair 19 widgets and distinguish selection styling, handling and default
links. [FrameBindings](LambdaHost/Core/FrameBindings.lean) checks emitted
bindings, including read and submit destinations. The
[pairing result](LambdaHost/Core/Presentation.lean) checks engine, list
view and top-level row registration names. The
[served list](LambdaHost/Core/Frames.lean) uses a uniform profile.
The [track proof](LambdaHost/Core/GridTracks.lean) establishes bounded
integer sizing and span properties. The
[arrangement proof](LambdaHost/Core/GridArrangement.lean) covers the
measurement request and final frame for each resolved child. The
[executable grid](../monoview/README.md) checks immediate child pairings,
resolves automatic positions and exchanges two batches of measurement
requests with the host. It is separate from the served list.

Full correspondence still needs checks over nested children, named
variants, binding lifetime, history changes, measured reflow and the
ordered effect requests a host receives. A useful comparison runs the
same field through reuse, a width change, a rejected submit and a second
selection. Compare the selected resource, draft owner, errors, requested
controls and outgoing operation at each step. Compare geometry under
the same instructor and measurements.
