# wpf-runner — the WPF platform

The AREST client builds with the .NET 10 SDK on Windows and uses standard
WPF controls. iFactr is a historical design reference. The build and runtime
require no iFactr or MonoCross assemblies, source repositories or signing keys.

The WPF client registers controls, sends navigation events and draws the
frames returned by AREST. It shares its frame format with the Swing client
in `tools/java-runner/Gui.java`.

- `Registry.cs` pairs the twenty-one `render:<kind>` names declared in the
  AREST metamodel with WPF controls. It also supplies the `render:wpf`
  layout engine, margins, cell height and fonts.
- `Controls.cs` draws placed controls on a canvas. For a list with
  `Layout` set to `Flow`, the frame supplies minimum rectangles. Both
  native clients preserve the insets and gaps, measure wrapped text
  at the current viewport width and move subsequent rows down by the
  extra height. Resizing keeps the controls and issues no requests.
- The `Control` property of a generated field selects text, multiline,
  masked, choice, switch, date, time or integer slider input. The
  server supplies the initial `Text`, choices, bounds and hints.
  Unrepresentable slider ranges use text. Unary switches submit `T`
  or an empty string. Single-line fields use `KeyboardReturnType` and
  `NextField` to move or submit within the specified form.
- `LinkPages.cs` and the Swing counterpart locally filter and page
  Flow lists with more than 50 read links. The initial page contains
  the current selection. Paging retains the original controls, including
  unsent form values, and never sends a navigation request.
- Only the application supplies actions. An explicit Submit button
  collects enabled fields with its own `Operation` and `SubmitGroup`, in
  placement order. Transition fields and buttons omit `Operation`.
  Each `SubmitKey` identifies the field even when labels coincide.
  `Required` set to `T` or `true` returns focus to a missing input.
  An optional `F` field sends its empty string so clearing a value works.
  Links for reading and listing never collect fields. A nonempty
  `ConfirmationText` requests confirmation before following the button.
- Before manual navigation or window close, both clients check for
  outstanding edits in Flow panes. The discard dialog defaults to
  Cancel. Saving carries its own fields, while edits on a different
  form still require confirmation. Reverting to the initial value
  removes the warning. A rejected draft retains its original baseline.
  This is a local departure veto. The explorer follows `BackLink` and
  the resource ancestry returned by `/navigate`. Its paths lack the
  tab keys, per-entry stack identities and root flags needed for the
  separate `/panes` history protocol.
- `PaneStyles.xaml` distinguishes links from explicit Submit actions.
  A navigation button with `Selected` set to `"true"` remains highlighted
  after the pointer leaves. The parent pane restores its scroll position
  and reveals that link if it would otherwise be outside the viewport.
  The header and Back link stay fixed while the content scrolls.
  `BackTitle` names the destination of that pane's `BackLink`.
  Navigation labels use the resource text verbatim.
  The window reserves space for the pane divider and vertical scroll bar
  before asking AREST to place the rows.
- The App's own lists are tabs above the panes. A page shows its fields as
  labels with their values beside them, and a value that has a page of its
  own is a link. What a page folds stays closed until a person opens it.
  An action looks as its `Style` says: `danger`, `warning`, `success`,
  `neutral` or `secondary`.
- Where the serving host offers a sign-in, a strip above the tabs takes a
  person's own key, once, and says who is signed in. The window holds the
  host's cookie in memory until it closes and keeps the key nowhere.
- `Navigate.cs` sends `POST /navigate` with
  `<stacks, address, widths, registered, defaults, from, app>` and reads
  `<stacks, style, panes, unpaired, alert>`. A submission carries the
  server-supplied link followed by pairs of keys and values. For create,
  update and delete, that link contains the resource path, operation and
  witness supplied by the application. The application checks the request
  and returns a fresh frame. On HTTP 422 the client restores submitted
  text only when the full link still matches and the same form offers
  the field. It discards stale drafts on HTTP 409. An alert can
  distinguish `committed`, `refused` and `unavailable` via `Outcome`.
  A commit carries the resource's `Target` path and resulting `State`.
  For example, turning off a switch may produce the message
  “Turnstile is powered — off”. The fresh authorized form supplies the
  value. The next manual navigation clears the receipt.
  The window measures the alert above the panes. Frames without these
  optional properties still display.
- `LiveFrames.cs` and the remote Swing client subscribe to each distinct
  visible Flow `Path` under `/events`. A `ready` or `invalidate` event
  triggers a read of the current resource through `/navigate`. They
  coalesce overlapping requests, ignore late replies after navigation
  and preserve unchanged panes. On a changed pane, an edit survives
  only if its resource, operation, group, field key and full command
  link including witness still match. Passwords are never copied into
  replacement controls. If a live projection removes a pane, revokes a command or
  changes its witness, both clients warn when any unsaved field could
  not be carried forward. Each submission replaces the prior
  receipt with a pending indicator until the server answers. Snapshots and Swing's local transport do not subscribe.

Each request carries the registered control names. The client declines to
draw a frame when the server reports an unpaired control. The application
owns validation and persistence.

    dotnet build -c Release
    AREST_PORT=8787 AREST_APP=support bin/Release/net10.0-windows/arest-wpf.exe
    AREST_PORT=8787 AREST_APP=support bin/Release/net10.0-windows/arest-wpf.exe SupportCase/SC-1043
    AREST_PORT=8787 bin/Release/net10.0-windows/arest-wpf.exe snapshot <dir> '["SupportCase","SC-1043"]'

`AREST_APP` names the App the window opens at, by its id. Without it the
window shows the lists of every App in the store. With an address, as the
browser has it after the app's own, the window opens at that resource.

With one or more JSON paths, `snapshot` reads the root and those resources
without submitting forms. It writes each frame to a PNG using the same WPF
controls as the window. Omitting all paths runs the legacy base-store
fixture, which includes writes.

## Offline control checks

From this directory, run the following in PowerShell with the .NET 10
SDK, PowerShell 7.6 or newer and a JDK. Both clients render the same
fixture in memory, exercise the buttons and check the exact submissions.
The checks do not start a server, open a window or access a store.

    dotnet build -c Release
    pwsh -NoProfile -STA -File checks/Check.ps1
    javac -encoding UTF-8 -cp "../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" -sourcepath ../java-runner -d obj/native-check ../java-runner/Gui.java checks/GuiCheck.java
    java "-Djava.awt.headless=true" -cp obj/native-check GuiCheck checks/frame.json

The optional event test runs both suites in sequence and starts a
disposable loopback service for each. It checks that a dirty field
survives a matching offer and is replaced when the witness changes.
Both events must cause resource reads. The service accepts no writes.

    python -B checks/events.py
