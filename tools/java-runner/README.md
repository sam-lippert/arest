# java-runner — the second thin μ, and the GUI container

Two containers. The console one runs over the certified strict μ
(`Arest.java`, mirroring the js-runner's head point for point); the Swing
one is a platform over the serving host's `navigate`. No law semantics, no
mode names, no rendering decisions live here; if a guard or a name list ever
appears in this directory, delete it — accretion is how the first fleet died.

    javac -encoding UTF-8 Arest.java Reader.java Registrations.java Program.java Gui.java GuiSnapshot.java TransportCheck.java
    java -Xss512m -cp ".;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" Program [mode…]   # console container: THE HOST CONTRACT
    AREST_PORT=8787 java -cp . Gui # the Swing platform over a serving host
    AREST_PORT=8787 java -Djava.awt.headless=true -cp . GuiSnapshot <dir> [<pane>=<address>|<pane>@<button>]…
    AREST_PORT=8787 java -cp . TransportCheck   # local and remote answer the same bytes

There is no compose step. The console container READS the lambda and the base store at
runtime through `Reader`, so a lambda edit needs no rebuild — and lambda stays
STATE, which AREST.tex:59 requires of D: a station holding it as object code
cannot be handed a different one. `compose.py` produced a 2.16 MB
`Composed.g.java` that javac chewed on every edit, because the JVM caps a method
at 64 KB and the lambda is one 1.1 MB tuple. A parser has no such cap.

## Program — the console container

The host contract, final: convert argv to atoms, evaluate lambda `main`,
print the one text atom (plus `"\n"` — never `println`, whose platform
separator would break byte parity), exit by the flag. Six lines, no
branches, forever. Certified byte-identical to `bun composed.g.js` on the
same carriers: base 53 laws, app 10, solve, explain, and the unknown-mode
refusal with exit 1.

## Registrations — the functions outside D

`Registrations.java` gives a body to each Function that
`metamodel/resolution.md` declares with Definition Origin 'registered' and that
lambda applies: the clock, `round`, the files (`fs:dir`, `fs:read`,
`fs:write`, `carrier:cells`), `module:root`, the crypt rows and `hook:seal`,
and the SQLite engine (`storage:engine` and the `sqlite:` calls, over
xerial's sqlite-jdbc in `../lib`). Each is written from its row there, and
every entry point (Program, CasesTest, Gui's local transport) registers the
same set. A number is a 64-bit integer, and arithmetic past 64 bits is bottom.

## Router, Host and Compile — the MCP transport

`Router` is the connection a client starts, one MCP connection for every app the
registry names.

    java -Xss512m -cp ".;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" Router

Its own store is the registry's: the registry package (AREST_REGISTRY, by
default `~/.arest/residents`, a package that depends on
`tools/js-runner/registry` and states the App facts) compiled into its store
directory (AREST_REGISTRY_STORE, by default `~/.arest/stores/registry`) as an
app's package is, where it has not been. The core says from it which apps are
served and where (`route:apps`): each App with a Package Directory and a Store
Directory, less those suspended. Every verb takes `app`, and each app is a
`Host` process over its Store Directory, started at its first call and stopped
after ten minutes without one. The tools listed are the router's own four,
described in the registry's readings (`route:tools`): `apps` lists the apps and
how each stands, `apps_check` runs the census over an app's package and writes
nothing, `apps_compile` compiles it (`Compile`) with the app's server stopped,
and `request_fact` asks the person at the client for a fact by MCP elicitation
and asserts it as the user AREST_APPROVER names only if they accept. Then come
the verbs the registry's store describes (`app:tools`). Every sentence the
router answers is the core's (`route:*`): an atom is written as its text, and
any other answer as its JSON. A change to the registry's readings is compiled as
any package is, `Compile ~/.arest/residents ~/.arest/stores/registry`, and a
running router reads the registry again once its DEFs or store have changed.

AREST_BASE names `lambda/base` and AREST_CENSUS the census (`readings-census`,
built in `tools/lean-host`), each by default where it stands beside these
classes; AREST_LOGIN names the caller of every MCP call, whatever a call names
(a credential where AREST_LOGIN_URL names the identity provider's endpoint that
answers whose it is: the caller is then that user, asked again every ten
minutes); AREST_APP_HEAP is each app's heap (4g). The driver must be sqlite-jdbc
3.46 or later: 3.45's parser stack overflows on the deepest views the map writes
(a view over a ring of one type on itself, such as
`TrigramIsTheComplementOfTrigram`).

`Host <store directory>` serves one app over MCP on stdio from the DEFs the
census writes for it (`tools/lean-host`, `Core.Serve`), read beside
`lambda/base` and no other lambda: the directory holds them as `app.lam` and the
database as `store.db`, which `app:init` creates from the app's facts where
there is none. The tools listed are `app:tools`, the served verbs the store
describes, and a call of a verb is `verb:<name>` over <database, caller,
arguments>. The host reads JSON into the core's objects and writes the answer
back, and nothing else: a number is handed over as its numeral's text, as the
store holds every value. `--call <tool> <json>` answers one call and exits, with
status 1 where the verb does not answer it.

`Compile <package directory> <store directory>` compiles an app. The census
writes the app's DEFs (`app.lam`) from the package's readings, those of each
package its package.json's dependencies reach, and the metamodel; the store is
built from them (`app:init`), and the facts written to the store it replaces
(the verb `facts`, answered over the DEFs that store was built from) are
asserted into it as one write the readings judge. A census that fails or a write
the readings refuse replaces nothing. What was served is kept as `app.lam.prev`
and `store.db.prev`; a store with no DEFs beside it was not built by the core,
and is kept as `store.db.lambda` with none of its facts carried.

`Serve <directory>` serves a store the old lambda built; the router keeps only
its transport (JSON-RPC lines and HTTP).

## Gui — the Swing platform

A platform is a shim that registers its paired controls, hands each event
to lambda and draws what lambda answers, with a registration surface per
platform and any host language through the same one. `Gui.java` is the Java
one, the sibling of the web renderer:

- **The registration**: one Swing widget per iFactr interface lambda places,
  `render:<kind>` for the nineteen (`WIDGETS`), and its own layout engine,
  `render:swing` (`screen`), which draws a screen's placed rows at the
  rectangles lambda gave them inside the view's chrome.
- **Its IPlatformDefaults**: the look and feel's own fonts and the iFactr
  margins, so lambda places and measures for this platform.
- **The one call**: `navigate`, the request
  `<stacks, address, widths, registered, defaults, from, app>` and the answer
  `<stacks, style, panes, unpaired, alert>`. A write is a request of the
  same interface: a form's Submit sends its values with its link
  (IListView.Submit) and main:api commits or refuses it, the refusal drawn
  as the IAlert. `AREST_APP` is the App the container opens at (lambda roots
  every navigation there); `AREST_CALLER` is who is signed in, sent as the
  serving host's `x-arest-caller`, so a transition fired here names them as
  its actor.
- **Its transport**, a registration (`AREST_TRANSPORT`, remote unless set):
  `remote` is `POST /navigate` on a serving host (`AREST_SERVE`, or
  `AREST_PORT` on this machine); `local` is lambda in this process, the
  store read from the base directory (`AREST_LAMBDA`, `AREST_SCENARIOS`,
  `AREST_CARRIERS`, as Program reads them), booted as the js host boots one
  (FILE, then the closure) and asked the same `main:api` the serving host
  asks. Both answer the same bytes (`TransportCheck`). Local is not usable
  yet: this evaluator takes about 20 minutes to close even the base store,
  where the js host takes about a second.
- **The stacks**, its form factor (master and detail), carried from one
  answer to the next request.

The pairing is lambda's: each request carries the names registered here and
`ui:unpaired` answers over them, so a frame naming one is a refusal to
draw. Nothing here validates or persists. `GuiSnapshot` drives the same
container with no window and writes each frame it draws to a PNG; a step
written `<pane>@<title>` clicks the button of that title, as a person would.

## The admin path: the Swing UI against a serving host

An admin fires an app's transitions in this container, against the JS host
serving the app's store. Two commands, one per terminal:

    # 1. serve the store (the module is built from the current lambda)
    cd apps/<app> && AREST_PORT=8946 bun run serve

    # 2. the Swing UI against it, opened at the App, signed in as its Admin
    cd arest/tools/java-runner && javac -encoding UTF-8 Arest.java Reader.java Gui.java
    AREST_PORT=8946 AREST_APP=<app> AREST_CALLER=<admin email> java -cp . Gui

**A live store that declares a send connection sends for real.** On it, a
transition whose performer sends (an approval that sends a reply, say) sends
through the connection the store declares. Try it on a copy first:

    mkdir <copy> && sqlite3 apps/<app>/.check/store.db "VACUUM INTO '<copy>/store.db'"
    cd arest/tools/js-runner && env -u AREST_MASTER_KEY AREST_CARRIERS=<copy> AREST_OUT_DIR=<copy> AREST_STORE_DB=<copy>/store.db AREST_PORT=8946 bun build.js serve --run

A copy of the live store keeps live's connections, so fence it before the
first write: make every connection it declares dry, which resolves a send and
records what it would carry without sending it, and serve it without
`AREST_MASTER_KEY`, so no sealed credential can be unsealed:

    curl -s http://127.0.0.1:8946/DomainConnectsToFederationHasSendMode          # the connections
    curl -s -X PUT -H 'content-type: application/json' -d '["<connection>","dry"]' http://127.0.0.1:8946/DomainConnectsToFederationHasSendMode

On a copy that declares no Send Mode at all, such a transition answers 201
and records the approval, and the entity stays where it was, since the
transition is guarded by the send succeeding. Without
`AREST_CALLER` the same click is refused with the alert "... needs its Admin".
Serve a store from one process at a time: the MCP router serves the same
store when asked, and two processes each hold their own copy of it.

## The linker (`compose.py`) — the one honest deviation

C#, js, and python accept the lambda's one tuple literal whole; the JVM
caps a method's bytecode at 64KB, so the lambda cannot compile as a single
call. `compose.py` is a real program but SYNTAX ONLY: it counts parens
and quotes, splits the tuple at top-level commas into slice methods, and
hoists oversized balanced subexpressions into helpers. It never inspects
a name and never evaluates anything; every lambda byte appears verbatim in
the generated `Composed.g.java` (class `Composed extends Arest`, so the
lambda's unqualified `DEF/A/N/K/PHI/S1..S9` resolve by inheritance).
