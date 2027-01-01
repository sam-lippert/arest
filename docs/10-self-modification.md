# Changing an app

An app changes by its readings. Edit them, check them, and compile. The compile changes the store that is there, so the app keeps its data.

The readings are those of the package, and those of each design the store holds as applied ([below](#the-design-procedure-as-facts)). No verb changes the schema of a running app in the write itself: a change takes effect at a compile. `propose` only answers the fact types there are.

## The steps

1. **Edit the readings** in the package, under version control. The history of the readings is the history of the app.
2. **Check them.** `apps_check` reads the package and answers what the [census](06-compile-pipeline.md#check) finds. It writes nothing. Without the router, run the census itself.
3. **Try the compile on a copy** if the change is large. Copy the store directory, and compile the package into the copy.
4. **Compile.** `apps_compile` stops the app's server, compiles, and lets the next call start it again. Any other router that serves the same store lets go of it until the compile ends. Without the router, stop the host and run `Compile`. If another process still holds the store open, the compile says so before it builds anything.

An agent can do all four, if its client lets it edit the package.

## What happens to the data

Where the new readings only extend or adjust the old ones, the store is changed in place, on a copy that then replaces it. Otherwise it is built anew, and the facts entered since are carried over as one write. [The compile](06-compile-pipeline.md#build-or-change-the-store) has the details.

- **A new constraint** is asked of all the facts there are. If the facts you entered break it, the compile answers with its sentence and replaces nothing. Correct the facts or the constraint.
- **A changed rule** derives its facts again.
- **A status** is stored, so it stays. No past event is applied again.
- **A fact type or an object type you remove** goes with what the readings said of it. While the store holds a fact or an instance of it that somebody entered, the compile names it and replaces nothing, so withdraw such facts first. To give the facts a new place, see [Moving facts](#moving-facts-to-other-fact-types).
- **A rule you remove** goes with what was entered about it, such as a judge's verdicts on it. The compile names each such rule. A rule under a new name is a new rule, and is judged afresh. An obligation written as a sentence has a number for a name, so where its wording changes, or a sentence before it goes, it is a new rule too.

To go back, put the files kept as `.prev` in place of the current ones. Facts entered since the compile are then lost.

## Moving facts to other fact types

Another wording alone needs none of this: write it after a slash, as a [second reading](02-writing-readings.md#fact-types) of the same fact type.

A fact type that is to go, or to become two, is derived from what takes its place. The rule says how, and a `Migration` says that what was entered moves:

```forml2
Customer bought Order.
Order was sold to Customer. *
* Order was sold to Customer iff that Customer bought that Order.
Migration 'bought' has Fact Type 'Order was sold to Customer' as source.
Migration 'bought' produces Fact Type 'Customer bought Order' as target.
Migration 'bought' has Timestamp '2027-01-01T00:00:00Z'.
```

The compile makes of each entered fact the facts that the rule's clauses say of it, and judges them as any write. So what was entered still holds: it follows now, and whoever reads the old fact type still finds it. At a later compile you can take the old fact type away, with its rule and its Migration.

One fact can become several, as where `Parcel was dropped at Depot by Carrier` follows from one fact about the Depot and one about the Carrier. Name each as a target. The rule is a single one, with `iff`, and its clauses name each role of the old fact type and nothing else, so no value is lost and none is made up. Where a Migration can't be carried out, the compile says why, and refuses as without one.

## Why this is safe

The paper shows (Corollary *Closure under admitted extension*) that adding admitted readings keeps what held before: writes stay complete, links stay exactly the operations a caller may take, and every value stays derivable. Taking readings away is no extension. That is why the facts that no longer fit are judged, and not dropped in silence.

## The design procedure as facts

The metamodel also describes the design of a schema: Halpin's seven steps as a state machine about `Schema Design` ([metamodel/csdp.md](../metamodel/csdp.md)). Every app holds that machine, since every app contains the metamodel. A design is an entity of the store. It is entered with its `Design Note`, the Domain it targets and what it proposes, and its links offer its next step and nothing else.

Step 1 turns familiar examples into elementary facts. That takes a judgment, so the store asks for it. `drive` with the operation `csdp:elementarize` answers the question and the text it is asked about, and writes nothing. The same call with `facts` asserts the answer: a design whose note says the simple sentences. A model or a person answers, and the answer is judged as any write is.

A design that has reached the status `applied` is read at the next compile. `Compile` writes the notes of the applied designs to `designs.md` beside the store, and the census reads that file with the package. So what a design says is read, checked and mapped as what the package says is: a fact type gets its table or its column, a constraint judges the facts there are, and a fact the note says is held. A design short of `applied` adds nothing. A sentence of a note that is no FORML 2 sentence is named in the compile's report as not read. The compile names the designs it reads.

A design is entered by a write, and `assert` takes a write from any caller that reaches the app. So whoever can write to an app can add to its schema at the next compile, where before a caller could only change its facts. Give the verbs of an app that holds credentials only to callers you would let edit its readings.

Each step's event is a fact that a caller asserts, and so is `Schema Design is evaluated`, which the guards of step 6 read. The compile is the check. Applying a design changes no table in the write that applies it. Only the compile does.

### What the facts show

Steps 4 and 5 look for the uniqueness constraints and the mandatory roles. `propose` with a fact type answers those that its facts show:

```json
{ "name": "propose", "arguments": { "args": ["PersonWasInRoom"] } }
```

```json
["PersonWasInRoom", ["Person", "Room"], [["2"]], ["1"], "3"]
```

The third member holds the smallest sets of roles on which no two facts agree. Here each Room occurs once. The fourth holds the roles that every known instance of their player plays. Here every Person was in some Room. The last is the number of facts that the answer rests on. Without any, they show nothing.

The facts cannot prove a constraint, only rule one out. Here three facts do not tell whether two persons can have been in one room. So ask someone who knows the business, and write the constraint if it holds.

Where a set leaves out two roles or more, the facts split into smaller ones without loss. The fact type is then not elementary, unless the facts mislead.

Next: [Hosts](11-portability.md)
