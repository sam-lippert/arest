# Changing an app

An app changes by its readings. Edit them, check them, and compile. The compile changes the store that is there, so the app keeps its data.

There is no verb that adds a fact type, a constraint or a rule to a running app. `propose` only answers the fact types there are.

## The steps

1. **Edit the readings** in the package, under version control. The history of the readings is the history of the app.
2. **Check them.** `apps_check` reads the package and answers what the [census](06-compile-pipeline.md#check) finds. It writes nothing. Without the router, run the census itself.
3. **Try the compile on a copy** if the change is large. Copy the store directory, and compile the package into the copy.
4. **Compile.** `apps_compile` stops the app's server, compiles, and lets the next call start it again. Without the router, stop the host and run `Compile`.

An agent can do all four, if its client lets it edit the package.

## What happens to the data

Where the new readings only extend or adjust the old ones, the store is changed in place, on a copy that then replaces it. Otherwise it is built anew, and the facts entered since are carried over as one write. [The compile](06-compile-pipeline.md#build-or-change-the-store) has the details.

- **A new constraint** is asked of all the facts there are. If the facts you entered break it, the compile answers with its sentence and replaces nothing. Correct the facts or the constraint.
- **A changed rule** derives its facts again.
- **A status** is stored, so it stays. No past event is applied again.
- **A fact type you remove** goes with what the readings said of it. While the store holds a fact of it that somebody entered, the compile names the fact and replaces nothing, so withdraw such facts first. A rename is an addition and a removal: declare the new fact type, enter the facts under it, withdraw the old ones, and then remove the old.

To go back, put the files kept as `.prev` in place of the current ones. Facts entered since the compile are then lost.

## Why this is safe

The paper shows (Corollary *Closure under admitted extension*) that adding admitted readings keeps what held before: writes stay complete, links stay exactly the operations a caller may take, and every value stays derivable. Taking readings away is no extension. That is why the facts that no longer fit are judged, and not dropped in silence.

## The design procedure as facts

The metamodel also describes the design of a schema: Halpin's seven steps as a state machine about `Schema Design` ([metamodel/csdp.md](../metamodel/csdp.md)). An app can keep such designs as facts, with who approved them. Recording a design there changes no schema. Only a compile does.

Next: [Hosts](11-portability.md)
