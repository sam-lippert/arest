# React resource viewer

The [local Java host](../java-runner/README.md#browse-and-operate-a-generated-app)
serves its own browser viewer. A React app can use the same
[resource client](../java-runner/resource-client.mjs) through this adapter.
Supply the app's React 18 or later once at module scope.

```jsx
import * as React from "react";
import { createArestReact } from "./tools/react-runner/resource.mjs";

const { Resource, useResource } = createArestReact(React);

export function Directory() {
  return <Resource base="/" path={[]} />;
}
```

Use the same origin and the trusted local session of the generated app.
For a routed app, set `base` to its encoded root path including the final
slash. Supply unencoded role values in the `path` array. The component
follows resource links in place. Modified clicks open ordinary links.
The host page owns styling and browser history.

For a custom view, `useResource({base, path})` returns the current
`resource`, `path`, `forms`, `busy`, `feedback`, `live` and `client`.
In `resource.links`, an empty target grants the label alone. Display it
as plain text. Render other links with `client.address(target)` and navigate
with `client.open(target)`. An entity's page is its `fields`.
`entityFields(resource, lists)` gives them in order, each with its `Text`, its
`Type`, its `Control` and the data type of its values, and with its `Value` or
the `page` of its `List`. The client reads those lists by itself into `lists`.
`shownValue(field)` says a value as its type is read. The resource also contains
its facts, optional alternate readings and any read-only forecasts. Only offered commands and
transitions with submit links appear as forms.

- The server pairs each field's key with a design. `field.design` contains
  the widget, finite choices, keyboard and return hints, completion,
  alignment, placeholder and expression where supplied. The viewer uses
  text inputs for numeric keyboard hints to retain leading zeroes. A
  switch submits `T` or a blank. A text area retains line breaks.
- A Next key can move only to the named input of the same form. Go uses
  the form's submit control. Validation checks required inputs and finite
  choices. A browser can apply the supplied pattern when supported. The
  server checks each write against the current offer and constraints.
- Search, ordering and pages operate on the links returned for this
  resource. The default keeps server order. No partial page request is
  sent to the server. What a list is divided into appears only when
  provided in `references`, and the rules behind a field in its `Rules`.
- Apply an edit with `client.edit(form.key, field.role, text)`. Preserve
  optional empty values. The client sends roles in the server's order.
- Submit with `client.submit(form.key, message => window.confirm(message))`.
  Submit prompts come from the server. The component also checks for
  unsaved changes before following a link. A custom router can use
  `client.hasDraft()` before replacing the current resource.
  A commit follows the returned path. A refused write keeps the draft.
  An unconfirmed write requires explicit refresh before resubmission.
- While mounted, the client subscribes to the current resource under
  `events/`. Both `ready` and `invalidate` cause an authorized read.
  The old stream closes on navigation or unmount. Pass `EventSource={null}`
  to use only manual refreshes with `client.refresh()`.
- Edits stay local to that resource. If a witness changes, present the
  latest `field.initial` beside the draft `field.value`. While `form.review`
  is true, submission waits for `client.review(form.key)` to keep the
  edits or `client.review(form.key, true)` to restore current values.
  A withdrawn offer clears its draft.

## Reviewing selected entries

The browser and React viewer allow a selection across pages of one list.
Only entries with a read link have a checkbox. Select **Review selection**
to fetch each current record. A deletion requires its own zero-input
delete action from the server. The review lists the eligible entries
and any exclusions. One confirmation starts sequential writes.

Each deletion is independent. The client checks the link, current action,
fields and witness again before each write and reports the outcome on
that row. If a notification arrives while checking an unchanged offer,
the client reads the list and item again once. A changed offer or a
second invalidation skips the item. A failure leaves earlier commits intact. After a lost response,
check the result before starting a fresh review. The client never retries
a deletion automatically.

Custom views can use `client.selectEntry(target)`, `client.reviewDeletes()`,
`client.deleteReviewed(message => window.confirm(message))` and
`client.clearSelection()`. The snapshot's `selected` holds encoded links.
The `deletion` member holds the review phase and public result rows.

## Tests

Run from the repository root with Node 22 or later. The first check
needs only Node. The second uses jsdom, React 19 and react-dom on the
module path. The third uses `@playwright/test` and its Chromium binary
after building the census and Java host. It compiles a disposable app in
`tools/lean-host/.lake/build` and opens two tabs against a loopback host.
Add `--screenshots` to the last command for desktop and phone captures
in a fresh temporary directory.

```sh
node tools/js-runner-tests/resource-client.test.mjs
node tools/react-runner/resource.test.cjs
node tools/react-runner/browser.integration.cjs
```
