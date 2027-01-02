# java-runner: the Java host, the router and the Swing client

The host runs a compiled app over the certified strict mu (`Arest.java`). The
Swing client is a platform over the host's `navigate`. No law semantics, no
mode names and no rendering decisions live here.

    javac -encoding UTF-8 -nowarn -cp "../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" -sourcepath . Host.java Router.java Compile.java HttpTransport.java GuiSnapshot.java TransportCheck.java
    java -Xss512m -cp ".;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" Host <store directory> --http 8787
    AREST_PORT=8787 java -cp . Gui # the Swing platform over a serving host
    AREST_PORT=8787 java -Djava.awt.headless=true -cp . GuiSnapshot <dir> [<pane>=<address>|<pane>@<button>[{"<field>":"<value>"}]]…

`Reader` reads `lambda/base`, the driver of the store and the app's DEFs at
runtime, so an edit of any of them needs no rebuild. The lambda stays state, as AREST.tex requires of D.
A generated Java source would also pass the JVM's 64 KB cap on a method.

## Registrations — the functions outside D

`Registrations.java` gives a body to each Function that
`metamodel/resolution.md` declares with Definition Origin 'registered' and that
lambda applies: the clock, `round`, the files (`fs:dir`, `fs:read`,
`fs:write`, `carrier:cells`), `module:root`, the crypt rows and `hook:seal`,
and the SQLite engine (`storage:engine` and the `sqlite:` calls, over
xerial's sqlite-jdbc in `../lib`). Each is written from its row there, and
every entry point (Host, Router, Compile, Gui's local transport) registers the
same set. A number is a 64-bit integer, and arithmetic past 64 bits is bottom.

## Overrides — six definitions a compile answers itself

`Arest.java` applies each definition as `lambda/base` writes it, as every other
host does. A compile orders whole populations, so there `Overrides.java`
answers `rmap:vtext`, `rmap:msort`, `rmap:runs`, `theta:keyed`, `theta:at_key`
and `theta:member` directly. Each is proved to answer what its definition does,
`metamodel/resolution.md` calls each overridable, and `tools/thin-hosts.py`
refuses any other. Set `AREST_NO_OVERRIDE` to leave them to their definitions:
`tests/moves.py` compiles one package both ways and compares the stores.

`AREST_PROFILE=1` says at the end which definitions took the time, and with a
file name writes it there every 30 seconds (`Profile.java`).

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
Directory, less those suspended. Every verb takes `app`, and `cell` for a store
that the app's store holds (`north`, or `north/lyon`), and each is a
`Host` process over its Store Directory, started at its first call and stopped
after ten minutes without one. The tools listed are the router's own four,
described in the registry's readings (`route:tools`): `apps` lists the apps and
how each stands, `apps_check` runs the census over an app's package and writes
nothing, `apps_compile` compiles it (`Compile`) with the app's server stopped,
and `request_fact` asks the person at the client for a fact by MCP elicitation
and asserts it as the user AREST_APPROVER names only if they accept. That user
is one the provider vouches for, never a bare name, and the person is asked
only where the app took their document and holds them as authenticated and as
granted the fact, and where the app offers them the fact as a link, only where
the fact names them in the place the link fills in with its caller; otherwise
nothing is asked and the answer says why and who the person is. Then come
the verbs an app can serve, as the registry's store describes them
(`route:verbs`): `sync` is among them, which only an app with a Source answers.
Every sentence the
router answers is the core's (`route:*`): an atom is written as its text, and
any other answer as its JSON. A change to the registry's readings is compiled as
any package is, `Compile ~/.arest/residents ~/.arest/stores/registry`, and a
running router reads the registry again once its DEFs or store have changed.

### An app of another server

An App has its store on this machine, or another server serves it:

    App 'orders' is served at URL 'https://apps.example/orders'.

The URL is the app's own root on that server, the one a browser opens. Its last
segment is the app's name there, which need not be the name it has here. A URL
with no path is a server that serves that one app. The router passes each verb
on to that server's `/mcp`, and each page, form and event stream under
`/orders/` to the same address there (`route:remotes`, `Remote.java`). So an MCP
client calls it by name like any other app, and a browser shows its screens on
this machine's page and sees them change. `apps` lists it as `remote`, with its
URL. It is checked and compiled where it is served.

Each call is its caller's. It carries the credential this router holds for that
person: AREST_LOGIN for an agent's calls, AREST_APPROVER for the person the
router asks, the key given on the page, or the `Authorization` header a request
signed in with. The server there judges the call by its own provider and its own
facts. A caller with no credential, such as a login that is only a name, is
nobody there. So name only a server that may hold the credentials of whoever
uses it. One is sent over https, or to this machine, and to no other address: a
redirect is not followed.

AREST_BASE names `lambda/base`, AREST_DRIVER the driver of the store
(`lambda/sqlite`) and AREST_CENSUS the census (`readings-census`, built in
`tools/lean-host`), each by default where it stands beside these classes; AREST_LOGIN names the caller of every MCP call, whatever a call names
(a credential where AREST_LOGIN_URL names the identity provider's endpoint that
answers whose it is: the caller is then that user, asked again every ten
minutes, and what the provider answered of the user is handed to each app as
a page of its User view, where its readings make User a federated view, so
whoever signs in is known to the app by their own document; while it names none, each call is anonymous and its answer has a second
text that says so); AREST_APP_HEAP is each app's heap (4g); AREST_PYTHON names the Python
that reads a mailbox (Fetcher 'mbox', `mbox_read.py`), by default the `python` of
the path. The driver must be sqlite-jdbc
3.46 or later: 3.45's parser stack overflows on the deepest views the map writes
(a view over a ring of one type on itself, such as
`TrigramIsTheComplementOfTrigram`).

`Host <store directory>` serves one app over MCP on stdio from the DEFs the
census writes for it (`tools/lean-host`, `Core.Serve`), read beside
`lambda/base` and `lambda/sqlite`: the directory holds them as `app.lam` and the
database as `store.db`, which `app:init` creates from the app's facts where
there is none. The tools listed are `app:tools`, the served verbs the store
describes, and a call of a verb is `verb:<name>` over <database, caller,
arguments>. The host reads JSON into the core's objects and writes the answer
back, and nothing else: a number is handed over as its numeral's text, as the
store holds every value. `--call <tool> <json>` answers one call and exits, with
status 1 where the verb does not answer it.

`Compile <package directory> <store directory>` compiles an app. The census
writes the app's DEFs (`app.lam`) from the package's readings, those of each
package its package.json's dependencies reach, and the metamodel, and what they
say (`app.lam.said`). Over a store that holds facts, a compile is a change of
that store: the census compares what is said now with what the compile before
said and writes the difference (`app.lam.install`), and a copy of the store is
changed so. Where only facts have changed that no definition is made from, the
app's own and a judge's rules, the DEFs stay but for the one that says those
facts (`Core.Loose`). Where the alternate readings of fact types have changed,
the two DEFs that hold the wordings are written too (`Core.Worded`). Both stand
at the end of `app.lam`, and the census reads the changed sentences alone.
`Compile` keeps the DEFs it has read of the program served, up to the first one
that differs. Otherwise the DEFs that say what a change of a fact type
does are taken from `app.lam` as it was, for each whose rules, constraints and
places are the ones it was written of (`Core.Change.Item`, found by number in
`app.lam.kept`, `Core.Kept`), and the others are written. A form that is named
by its content is taken from there by that name. A compile also begins with
what the one before worked out: how it read each phrase (`app.lam.said`), its
schema and what it said of the store (`app.lam.state`). A program that another
compiler wrote gives none of these, and then everything is worked out again.
The store's tables gain and lose columns, the facts said now and not before are
entered and those said before and not now withdrawn, each fact type whose rules
changed is derived anew from the facts its rules read, and each new constraint
is asked of the whole population (`Core.Serve.Install`). What the readings said
of a fact type or an object type that is gone is withdrawn before that, by the
DEFs that have it (`app:install_withdraw`), and so is what was entered about a
constraint that is gone, which the census names. A declaration keeps its
Declaration Order, and a new one takes an ordinal between those of its
neighbors, so a sentence in the middle of the readings changes no fact of the
others.

A fact type stored elsewhere, a changed object type or state machine, a new
constraint the facts break and a compiler that reads its declarations another
way are no extension of what was said. The census or the install names which it
is, and the store is built from
the start: from the DEFs (`app:init`), with the facts written to the store it
replaces (the verb `facts`, answered over the DEFs that store was built from)
asserted into it as one write the readings judge, less those about a constraint
that is gone (`app:carry`). A census that fails or a write
the readings refuse replaces nothing. What was served is kept as `app.lam.prev`
and `store.db.prev`; a store with no DEFs beside it was not built by the core,
and is kept as `store.db.lambda` with none of its facts carried. Rules that lead
in a circle to something one of them denies have no order to apply them in, so
the census refuses them and names the circle. What the readings say themselves
is the store's first write. Where it breaks a constraint the readings state, the
compile names the constraint with its violations and replaces nothing. An
obligation the store does not meet refuses nothing: a compile names it, and so
does `validate`. Where only facts or wordings changed, the compile names those
that its change does not meet, as a write does.

To discover a model through MCP, call `describe` with `[""]` and follow a
returned `[verb, args]` link. Use `say` with a fact type and its row to see
each of its readings. For a closed copy of a database, the `declarations`
result can regenerate a read-only `app.lam` via
`readings-census --from-facts --read-server`. The
[reconstruction guide](../lean-host/tests/README.md) covers the inputs and
the verbs available in that host.

The generated app uses `Host` for MCP and for the HTTP interface below.

## Browse and operate a generated app

From `tools/lean-host`, run `lake build readings-census`. Then compile the Java
classes as above and run these commands in `tools/java-runner` with a fresh
directory for the demo store.

    java -Xss512m -Xmx4g -cp ".;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" Compile ../lean-host/examples/desk ../lean-host/.lake/build/desk-demo
    java -Xss512m -Xmx4g -cp ".;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" Host ../lean-host/.lake/build/desk-demo --http 8787

Use a colon between classpath entries on Unix. Keep `browser.html` and
`resource-client.mjs` on the classpath beside `Host.class`. The viewer
shares its client with the optional [React adapter](../react-runner/README.md).
Open [the collection directory](http://127.0.0.1:8787/)
or [the first case](http://127.0.0.1:8787/SupportCase/SC-1042). Stop the foreground
host with Ctrl+C. Port 0 selects a free port and reports it on stderr.

Try **Assign case** on SC-1042. The server returns the assignment fact,
the current status and two choices. Choose **Resolve with a note** to
provide the first role of “Case Resolution resolves Support Case”. The
case fills the second role. Reloading shows the saved fact and the closed
status. Use a fresh demo store to repeat the sequence.

The HTTP listener is a **trusted local session**. It binds to 127.0.0.1.
Every client shares the host's MCP login, and a request header cannot select
another user, with one exception: where AREST_LOGIN_COOKIE names the cookie
the identity provider keeps a browser's session in, a request that carries
that cookie is asked as the user the provider at AREST_LOGIN_URL names for
it. Only that cookie is sent to the provider. So a person at the browser acts
as themselves beside an agent whose calls are the server's login. A request
with an `Authorization` header is asked as the user the provider names for
that credential, and as no one where it names none.

Several routers on one machine can have the same AREST_HTTP_PORT, as each
client starts one of its own. The first has the port. Another serves its
client without it, says so on stderr, and takes the port once it is free. A
sign-in is kept by the router it was made at, so a page asks for it again then.
Hosts that serve one store keep apart in the store: a call that is owed is
made by the one that writes its receipt.

On the router's listener a person signs in on the page. Where AREST_LOGIN_URL
is set, **Sign in** takes a key of their own. The provider is asked once whom
the key is for. The browser gets a random token in a cookie that scripts can't
read and other sites' requests don't carry. The router holds the key in memory
with that token, since an app of another server is asked with it, and writes it
nowhere. Both last eight hours at most, and end at **Sign out** or when the
router stops. Until someone signs in, a page is asked for as nobody: it shows
only what the app shows to anyone, and every write is refused with 401. So a
write from a page always has the name of who made it. The page then shows that
name in the field of who acts, and the app refuses another. An agent's calls
over MCP stay the server's login.

The person AREST_APPROVER names gives no key. **Sign in** then has the router
open the page in the browser of whoever sits at this machine, signed in as that
person: the desktop's own browser, or the program AREST_BROWSER names. It goes
by a link that works once and for a minute. What asked learns only that the
page was opened, so an agent that asks holds no session. The key is still asked
for where the page is in another browser, and where AREST_HTTP_HOST or
AREST_HTTP_BIND let others reach the listener.

| Request to `/session` | Answer |
| --- | --- |
| `GET` | `signIn` (whether a person can sign in here), `provider`, `user`, `name`, and `open` (whether no key is needed) |
| `POST` with `{"key": "…"}` | the same for who signed in, and the cookie; 401 where the provider vouches for no one |
| `POST` with `{"key": ""}` | signs out |
| `POST` with `{"open": "/<app>/…"}` | `opened`, once that page is opened where the person is signed in; 404 where no one can be, 429 within three seconds of the last |

The Swing and WPF windows sign in the same way, with a key in the window's
sign-in bar. `Host --http` serves one app as its own login.

The router's listener also takes MCP: one JSON-RPC message a `POST` to `/mcp`,
answered in the response, so a client connects to it by URL with its own
credential in the `Authorization` header. A verb called by a request that
signed in by itself is passed on only where the app's facts hold that User as
authenticated; `request_fact`, `apps_check` and `apps_compile` are answered
only at the server's own connection.

To serve several people from one machine, set AREST_HTTP_HOST to the host the
listener is published under, behind a proxy that ends TLS, and AREST_HTTP_BIND
to the address the proxy reaches. The listener then answers that host alone,
and no request is the server's login: each signs in by its cookie or its
credential, or on the page, and one that does not is no one. The router's
optional `AREST_HTTP_PORT` listener uses the same interface at `/<app>/` for
each rebuilt app it serves. Keep this listener private. Any local process with
access can read and write as that login where no AREST_LOGIN_URL is set.

* GET with `Accept: application/json` returns the resource. A browser
  requesting HTML gets a viewer that reads the same JSON, with the status
  that the resource has. One that may not be read says so there, and a
  person can sign in. A link is a
  pair of a label and an array of path segments. Encode each segment
  individually and join with slashes after the app root. A listed identifier
  with an empty target is a label only. The caller cannot open that item.
* In MCP, call `resource` with `args: [[]]` for the root. Pass the path of
  any returned link as the next call's sole argument. A prefix fixes one
  more role of a fact. A leaf presents the stored tuple, its readings
  and the transitions available at the instance's current status.
* An executable action carries a `submit` link and ordered `fields`.
  Follow the link's first member as the verb, take the remaining arguments
  and append one array of `[role position, value]` pairs. Use `[]` for a
  unary trigger. Send these arguments as `application/json` to `POST /submit`
  or as the MCP tool's `args`. For example, the second command above uses
  `["SupportCase","SC-1042","Resolve with a note",[["1","Address updated"]]]`.
* Native platforms send their frame request to `POST /navigate`. An ordinary
  address is the resource's path array. An explicit Submit button sends an
  address containing the entire link followed by its field pairs. It returns
  a fresh frame for one or two panes. The host passes the committed
  projection to the renderer on a private operand so the item need not
  be fetched again. A successful update can name each changed value in
  the fresh offer. Passwords and fields without a unique witness or design
  are omitted. Set `AREST_SERVE` to the app root without
  a trailing slash to use Swing with a different port or router.

### Shared pane histories

The optional `panes` tool and `POST /panes` calculate a navigation decision
over client-owned stacks. The HTTP body and the tool's positional arguments
are the same vector.

```json
["a",[[["master","a"],[["home",[],"T"]]],[["detail",""],[]]],
 "show","detail","",["case",["SupportCase","SC-1042"],"F"],"F",[]]
```

The elements are the current tab, registered stacks, operation (`show`,
`back` or `tab`), requested pane, target tab, entry, clear flag and vetoes.
Every stack has a key and a newest-first trail. Each entry carries its
stack identity, address and protected-root flag. The key of a shared detail
or popover has an empty tab. A veto pairs the affected key with its current
entry. The result contains the outcome, resulting tab, stacks, departures and
arrivals. A stored address carries no authority. Follow it through the
ordinary resource interface. The single and split native explorers follow
the canonical parent links supplied by `navigate` and use local prompts
to protect edits. They do not maintain general tab and popover stacks.

### Editing a generated resource

Recompile the application's definitions with the current census to pick
up the resource verbs and table lifetime rules. The server reconstructed in
read-only mode continues to serve navigation and transition forecasts.
The browser and [React adapter](../react-runner/README.md) use the same
client for commands and resource subscriptions.

Read and list follow the links above. The generated server supplies a
`commands` array alongside the transition `actions`. Each command is an
ordered list of property pairs. On collections look for `create`. On an
item or fact look for `update` and `delete`. A prefix fixes roles for
navigation. It offers no writes. A client must use the command it received.

```js
const edit = resource.commands.map(Object.fromEntries)
  .find(command => command.operation === "update");
if (edit) {
  const [verb, ...bound] = edit.submit;
  const fields = edit.fields.map(([key, label, initial, required]) =>
    [key, draft.get(key) ?? initial]);
  // For an agent, call the returned verb with these arguments.
  const args = [...bound, fields];
}
```

HTTP clients POST the same argument array as JSON to the returned verb
under the app root. Treat the bound arguments as opaque. Submit every
key once in order. Required fields carry `T`. An empty optional value
withdraws that fact. A unary fact accepts `T` or blank. A delete has
no fields and carries a confirmation prompt for the client. The returned
path is authoritative, including when a tuple changes address or a
deletion returns to its collection.

The server resolves inputs from the application's declarations and
relational map. It excludes the imported metamodel, rule heads, sealed
roles, event triggers and declared effect outputs. A grouped form edits
its authorized cells. A separate fact table binds all roles in primary
order. A dependent reference blocks an entity delete. Independent
identifiers can outlive their final optional fact.

With access policy active, explicit list grants govern enumeration.
In their absence read includes listing for compatibility. Listing alone
does not grant read. A write also needs read and its operation grant.
A specific predicate grant can restrict the fields available within
that table. The server rebuilds the authorized command before binding
the submitted values. An obsolete witness, lost grant or duplicate
destination returns 409. A bad field list or failed population check
returns 422. Only a commit runs the configured effects.

Each command also carries `design`, a list of submit key and property-list
pairs. The keys have the same order as `fields`. Property names include
`Control`, `Items`, `KeyboardReturnType`, `NextField` and `ValueProperty`.
Keep the four-slot field representation unchanged when submitting. The
server obtains its own fresh command and design to check a submission.
Related role addresses are in `references` as pairs of caption and path.
They can refer to objects without a visible item row. An explanation
pairs a one-based fact position with a source rule, when available.

An entity's page has its `fields`, and the browser page, the React
adapter and the windows draw those. Each is a name and a property list:
its `Text`, its `Type`, its `Control` and the data type of its values,
with its `Value` or with the address of the `List` of its values. See
[what an entity's page says](../../docs/25-navigation-graph.md#what-an-entitys-page-says).

The browser and React adapter search, sort and page the links returned
by the server. Selecting multiple entries for deletion starts a review.
Each accepted deletion submits a separate server offer, with its own
result. A failed or uncertain write is never retried automatically.

### Transitions

The generated command looks up the offer again before binding the trigger.
A stale or unavailable offer returns 409. A rejected write returns 422 and
the constraint names. A successful write runs the same post-commit effects
as assertion, subject to the configured send modes, and returns 200. The
browser and MCP receive the current resource with `outcome` and `details`.
After a transport failure, reload before deciding whether to submit again.

An application that uses users requires an authenticated login with read
access to the collection and create access to the trigger or its entity.
An explicit grant on a field takes precedence over inherited access.
The resource interface reads the population's direct and derived grants.
Raw MCP database tools remain privileged. An offered command must satisfy
all guard references using its trigger type and the supplied subject.
An empty guard hides the command. A direct assertion can supply other
event players. It records a valid input even when a missing witness
prevents passage. Adding or removing that witness revisits the affected
subjects. Actor bindings, sealed roles and ambiguous triggers can also
prevent a command from being offered.

Both `resource` and `navigate` are also emitted by
`readings-census --from-facts --read-server` for an existing database.
That output has no submit verb. Its action list checks guards and carries
no executable links. The structural forecast remains available through
`ObjectTypeInstanceMayTakeTransition`.

For local writes, use a trusted publication and the corresponding
initialized store. [Reopening a local application](../lean-host/MICROKERNEL.md#reopening-a-local-application)
describes both `--from-facts --write-server` and `--from-forml --write-server`.
The writable host registers only five public verbs. The resource links
lead callers to `submit` for all mutations.

## Gui — the Swing platform

A platform is a shim that registers its paired controls, hands each event
to lambda and draws what lambda answers, with a registration surface per
platform and any host language through the same one. `Gui.java` is the Java
one, the sibling of the web renderer:

- **The registration**: one Swing widget per iFactr interface lambda places,
  `render:<kind>` for the twenty-one (`WIDGETS`), and its own layout engine,
  `render:swing` (`screen`), which draws a screen's placed rows at the
  rectangles lambda gave them inside the view's chrome.
- **Its IPlatformDefaults**: the look and feel's own fonts and the iFactr
  margins, so lambda places and measures for this platform.
- **The one call**: `navigate`, the request
  `<stacks, address, widths, registered, defaults, from, app>` and the answer
  `<stacks, style, panes, unpaired, alert>`. A write is a request of the
  same interface: a form's Submit sends its values with its link
  (IListView.Submit) and the core commits or refuses it, the refusal drawn
  as the IAlert. `AREST_APP` is the App the container opens at (lambda roots
  every navigation there). A transition fired here names the host's login
  (`AREST_LOGIN`) as its actor.
- **Its transport**, a registration (`AREST_TRANSPORT`, remote unless set):
  `remote` is `POST /navigate` on a serving host (`AREST_SERVE`, or
  `AREST_PORT` on this machine). `local` is the host in this process, over the
  store directory `AREST_STORE` names. It needs the sqlite-jdbc and slf4j jars
  on the classpath, as `Host` does. Both answer the same bytes
  (`TransportCheck`, run by `tools/lean-host/tests/streams.py`).
- **The stacks**, its form factor (master and detail), carried from one
  answer to the next request.

The pairing is lambda's: each request carries the names registered here and
`ui:unpaired` answers over them, so a frame naming one is a refusal to
draw. Nothing here validates or persists. `GuiSnapshot` drives the same
container with no window, writes each frame it draws to a PNG and says which
buttons each pane offers; a step written `<pane>@<title>` clicks the button of
that title, as a person would, and `<pane>@<title>{"<field>":"<value>"}` types
into the fields that the button sends first. So a flow from the root on is one
command.

## The admin path: the Swing UI against a serving host

An admin fires an app's transitions in this container, against the host that
serves the app's store. Two commands, one per terminal, both in this
directory:

    # 1. serve the store, as the Admin who will use it
    AREST_LOGIN=<admin> java -Xss512m -Xmx4g -cp ".;../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar" Host <store directory> --http 8946

    # 2. the Swing UI against it, opened at the App
    #    (with an address as the browser has it, at that resource: Gui Order/17)
    AREST_PORT=8946 AREST_APP=<app> java -cp . Gui

**A live store that declares a send connection sends for real.** On it, a
transition whose performer sends (an approval that sends a reply, say) sends
through the connection the store declares. Try it on a copy first, in a
directory of its own beside the DEFs the store was built from:

    mkdir <copy> && cp <store directory>/app.lam <copy>/
    sqlite3 <store directory>/store.db "VACUUM INTO '<copy>/store.db'"

A copy keeps the live store's connections. Before the first write, make every
connection it declares dry, which resolves a send and records what it would
carry without sending it, and start its host without `AREST_MASTER_KEY`, so no
sealed credential can be unsealed:

    java … Host <copy> --call ask '{"args":[[["1","DomainConnectsToFederationHasSendMode"]]]}'
    java … Host <copy> --call assert '{"args":[[["DomainConnectsToFederationHasSendMode","<connection>","dry"]]]}'

On a copy that declares no Send Mode at all, such a transition is committed
and records the approval, and the entity stays where it was, since the
transition is guarded by the send succeeding. In an app that uses users, the
same click without a login is refused. Serve a store from one process at a
time.

## Live updates for a generated resource

Open an EventSource at `/events` for the directory or at
`/events/<encoded-resource-path>` for a collection, prefix, item or fact.
For example, the case at `/SupportCase/SC-1042` has an event stream at
`/events/SupportCase/SC-1042`. With the router, prefix both URLs with
`/<encoded-app>`. Encode each path segment separately. A non-browser
subscriber sends GET with `Accept: text/event-stream`.

On each `ready` event, including after a reconnect, fetch the resource
again. Repeat on each `invalidate` event. Both events carry only `{}`.
The ordinary GET applies current permissions and supplies the current
commands. Clear the old view on 403 or 404. Close the subscription when
leaving the resource.

The listener uses the same login as ordinary requests and accepts up to
32 streams. Each local commit wakes the subscribers whose generated
`app:watchPlan` probes match a put or drop in that program, including
derived changes. Each put and drop names the fact type that it changes. A
probe can bind any mapped role or a whole path prefix. Unknown writes and missing plans force a fresh projection.

Every two seconds the listener also checks SQLite `data_version` for
commits from another connection. It compares only the subscriber's
authorized representation. Hidden or unrelated changes send no
notifications. Deletion or loss of access sends a final invalidation
and closes the stream. Several commits can coalesce into a single
refresh. There is no retained event log.

HTTP, native and MCP submissions reserve the SQLite writer before the
generated server rechecks the offer. The judged write releases the
reservation before post-commit effects run. Refusals and stale offers
also release it. Run `python -B tools/lean-host/tests/streams.py` from
the repository root after building the census and Java host to exercise
both listeners and an independent writer on disposable stores.
