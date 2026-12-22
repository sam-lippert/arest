# AREST write bounds and UEFI deadlines

`Core.app_from_facts` includes [WriteBounds](LambdaHost/Core/WriteBounds.lean) through `RunByAST`.
There are two ways to use it. Analyze the work caused by a signed change, or check complete
dispatches of a particular program in the Lean evaluator. These overlap. Adding the repair
estimate to an already priced dispatch would charge the same work twice.

## Check a workload

Start with the executable [examples](LambdaHost/Core/DeadlineTests.lean). Their costs are synthetic.
Run these commands from `tools/lean-host`.

```sh
lake build LambdaHost readings-census
lake env lean --run Axioms.lean
lake env lean --run Axioms.lean --root Core.app_from_facts
```

1. Supply the definitions and pure registration environment for the program under test. A
   [request](LambdaHost/UefiDeadline.lean) includes the cell snapshot, decoded method, resource,
   caller, fillers and expected text. Verify the intended successful reply. Matching an expected
   refusal certifies only that refusal.
2. Set an evaluator depth, a shared step budget and a per-command deadline in nanoseconds.
   Supply a positive worst-case time per evaluator application, including built-ins at the
   admitted operand sizes. Price each registration by name, input and result. Include allocation,
   copying, lookup, device and storage costs where they occur, plus argument and result handling
   and maximum interference. An unknown registration price returns `none`.
3. Run `Deadline.Uefi.check`. A result of `some t` proves both `main:api` and `system:show`
   complete in the model with the expected text, within their combined step budget and deadline.
   The [simulation](LambdaHost/Deadline.lean) preserves the ordinary budgeted evaluator's
   answer and exact step count. Lower costs preserve the bound.
4. For a [process](LambdaHost/Core/ProcessDeadline.lean), supply the machine, its facts and a
   nonempty list of scenarios keyed by transition identifier. `processNs` takes the maximum
   checked cost over all named alternatives on an edge and bounds the sum along a path.
   Pass `none` for an acyclic process or `some n` for at most `n` dispatches. Enforce this
   horizon in the application. `meetsDeadline` also checks a separate total dispatch budget.
   Inter-command waiting is excluded.

In the example, two successive commands cost at most 20 and 30 synthetic nanoseconds.
Each fits a 30 ns command budget. The process passes at 50 ns and fails at 49 ns.
A three-command prefix around the cycle costs at most 70 ns.

`links_checked` relates each offered HATEOAS event at the current status to a checked case for
the same transition and endpoints. The application must still show that the cases cover all
reachable requests, states and registration behaviors, that requests realize the indicated
transitions, and that a run follows the graph. A case for one caller or one population alone
cannot establish this for other callers or populations.

## Follow a navigation address

The [route proof](LambdaHost/Core/NavMap.lean) relates the generated patterns to
the resource resolver. Matching a nonempty path uses its collection and arity.
Neither the caller nor the number of stored instances changes the plan.

For a writable item, the menu requests up to four relations by subject through
the same role reader as signed changes. These cover membership, current status,
possible transitions and transitions already passed. The status shown on the
item has a separate subject lookup. Both the recovered read server and the
writable menu check the guards on their candidate routes. The recovered
server emits no submit address. The unfiltered `may take` relation remains
the structural forecast. Both servers order displayed controls by transition
identifier. This leaves the order of the machine's steps unchanged.

The [permission proof](LambdaHost/Core/NavGrant.lean) covers the spellings of
each requested grant target and the fallback decision. It assumes accurate
replies to the existence tests. A grant for another caller on the same trigger
can block an inherited permission. Policy activation also needs a global
existence check when the application has no declared users. Triggers needing
a verified actor binding still suppress an executable control.

[Guard agreement](LambdaHost/Core/GuardAgreement.lean) ties the emitted
offer and keyed event filter to the same guard test. For a fixed machine,
permuting population rows preserves each subject's passage and status facts.
The offer assumes faithful declaration and first-role reads. It probes the
attachments of candidate transitions, the references of the resulting guards
and at most `r × v` first-role lookups for `r` references and `v` supplied
event players per candidate. A route supplies its subject. A write has the
complete event. Filling additional roles preserves a true test at a fixed
population. A change to a supported fact can change the result. The keyed
filter proof assumes fewer than 2⁶² input rows.

These bounds count requests and candidates. Price the indexed probes, SQL
execution, returned rows and rendering separately. A collection can enumerate
many links, and a multi-pane navigation can also request a parent collection.
Fresh stores get [navigation indexes](LambdaHost/Core/NavIndexes.lean). Reopening
an older store read-only does not install indexes. Account for their maintenance
on writes when profiling a fresh deployment.

## Bound a signed change

* [Reach](LambdaHost/Core/Reach.lean) makes one plan of a schema when it is compiled. A tag holds
  values: those a changed fact has at a role, or those another tag's facts have there. The plan
  says which changes fill which tags, which facts are read by the values of a tag, which tags the
  facts read fill in turn, and for which values each derived fact type is asked. A fact type a rule
  joins by no value known is read by a value the rule states, and whole only where it states none. The
  [check](LambdaHost/Core/ReachCheck.lean) decides over the plan and the schema that no rule,
  constraint or default needs a fact the plan leaves out. A schema whose plan fails is refused, so
  a store never has a second, wider way to load a change.
* [ReachRun](LambdaHost/Core/ReachRun.lean) concerns the emitted program. Where the store's reads
  answer, it answers the facts the plan reads for the values the change reaches and the values each
  conclusion is asked for. Each value of each tag is followed once, so there are at most
  `tags × values` of them, and the store is asked at most `reads` times for each. The number of
  other facts in the store does not occur in the bound. How many facts one value has does: a read
  by a value with many facts returns all of them, and each can bring further values.
* [ReachModel](LambdaHost/Core/ReachModel.lean) shows that the rules, limited to the values asked for
  and closed over what was loaded, give the model after the change wherever a conclusion is asked for.
  A constraint's join has the same new rows over what was loaded as over the populations before and
  after, and the facts a uniqueness constraint compares are loaded together. Defaults, denied legs and
  aggregates are included.
* [WriteBounds](LambdaHost/Core/WriteBounds.lean) adds these to one budget. A replacement can withdraw
  a membership and file the same pair again. Such a filing is no change, and neither is one the store
  holds already.
* [IndexedChecks](LambdaHost/Core/IndexedChecks.lean) covers mandatory roles and participations. Each is
  asked of the store for the instances the change names, by index, and gives exactly the new violations
  the populations have. Allow one probe for each role of the constraint and each such instance.
* The emitted `app:roleSets` request carries a role and its distinct identifiers together. No
  identifiers means no statements. A singleton keeps the scalar query. For larger sets the emitter
  binds one JSON array per role and uses SQLite membership against `json_each(?1)`, so the statement
  count is at most the number of roles. Account separately for quoting, parsing, index lookups and all
  returned rows. The bound assumes faithful SQLite responses and does not guarantee a query plan.
* [HistoryBounds](LambdaHost/Core/HistoryBounds.lean) adds at most
  `t × (1 + t) × c` probes for `t` distinct trigger roles and `c` filed changes. The bounds
  use filed additions and withdrawals, including both endpoints of a replacement. Set explicit
  caps for returned table rows and role fanout. A request can return many rows.
  Given complete old memberships and filings from both endpoints, the
  retained path selects a trigger role only if a machine of that subject
  uses the role. Missing evidence or a derived membership keeps the full
  bound. One identifier can represent several classifications.
* [Guard impact](LambdaHost/Core/GuardImpact.lean) covers changed events,
  declarations and witness players. In addition to loading the change allow
  for the live declaration reads, affected-type lookup, and reverse probes
  at every role of relevant triggers. An edit to the declarations can
  require all events of an affected transition. A reverse lookup can bring
  additional subjects into scope. Charge loading and the history bound
  again for their event rows. The walk probes witnesses over the distinct
  references and event players in the slice. If a derived witness or event
  can change, budget a repair before the walk as well as one for its results.
  Without this early repair the two guard decisions share one computed difference.
  For unchanged declarations, discovery follows each impacted head to
  referring guards and their transitions. After discovering the subjects,
  evaluation reads complete guard groups for all their applicable machines.
  [GuardAgreement](LambdaHost/Core/GuardAgreement.lean) establishes the
  coverage of those lookups under its reader hypotheses. An attachment with
  no reference still denies the event.
* [RepairRounds](LambdaHost/Core/RepairRounds.lean) bounds the rounds from the row and arity
  limits entering each stratum. `repairCost` bounds evaluator steps for the expanded repair
  program on its concrete input under the primitive cost contracts. It includes the selection
  guards and later rounds. For a fixed deployment budget bound this cost across all admitted
  inputs. `loadRepairNs` combines priced lookup requests and repair steps. Preparation,
  shared definition dispatch overhead, validation, persistence and effects need their own costs.

## Bound a question about one subject

* The verbs that say something of one subject (`get`, `synthesize`, `orient`, `describe`, `tutor`) read by the
  roles it plays, as the navigation of a resource does. What files the subject says its types, and the types say
  the roles. A role that a rule can fill with an object nothing files is asked of every subject. The compile
  checks that these are all, and refuses a schema where they are not. An id filed nowhere is a value and is asked
  at each role of a value type.
* [SubjectReads](LambdaHost/Core/SubjectReads.lean) shows that this gives every fact of the subject and nothing
  else, by one statement for its types and at most one for each role they play and each role asked of every
  subject. The number of other facts in the store does not occur in the bound. The number of facts the subject
  itself has does: an object type is a subject too, and its instances are among its facts.
* `synthesize` also says which constraints the subject violates. Each constraint is asked, as a rule is asked for a
  conclusion, for the rows that hold the subject at one of its roles. A plan of the kind made for changes says
  what that reads, and passes the same check at compile. The rows found are those the constraint has over the store.
* `schema`, `propose`, `cells` and an `ask` that names nothing are answered from the schema: collections, each with
  the link to its rows. Following such a link reads one collection.
* `validate`, `verify`, `facts` and `derive` are about the whole population and read all of it.

## Bound a request outside

A request the core makes is tried at most three times, with pauses of one and three seconds between
(`Core.Retry`, `trail_length`). It is tried again when no connection was made, and, where asking twice does what
asking once does, when no useful answer came back. `Function is idempotent` says which calls those are; a read of
a Source and an update of a federated document always are. A call that is not idempotent arrives at most once
(`trail_once`).

A host waits up to 15 seconds for a connection and 120 for an answer, so one request costs at most 364 seconds:
three answers and the pauses. A service that refuses at once costs the 4 seconds of the pauses. A Function that is
read again until its answer yields adds at most six readings, ten seconds apart.

A call that never arrived is owed still, and each later write makes it again. So while a service can't be reached,
a write takes at least 4 seconds longer for each call owed to it, and at most 49 where connecting times out.

## Measure a generated application

With the Java host and census built, run the following from `tools/lean-host`.
The [driver](tests/operation_latency.py) creates disposable SQLite stores, checks
each result and separately checks SQL scope against limits for this fixture.

```text
python -B tests/operation_latency.py --sizes 32 256 --profile --trace
python -B tests/operation_latency.py --profile-only 32 256
```

These are local medians in milliseconds, of three requests after one warmup over a persistent
loopback HTTP/1.1 connection. Each size counts memo cards and the same number of titled support
cases. The Java host ran on OpenJDK 21.0.13.1 with `-Xss512m -Xmx4g`. Times include client
serialization and JSON decoding. They exclude setup, discovery of the guarded action and painting.
With three requests a median can move by a third from one run to the next.

| Operation | 32 | 256 |
| --- | ---: | ---: |
| List | 3.2 | 5.2 |
| Read | 4.2 | 4.1 |
| Navigate, single pane | 3.7 | 4.2 |
| Navigate, split panes | 6.2 | 11.3 |
| Create | 44.7 | 63.1 |
| Update | 23.6 | 30.2 |
| Delete | 47.4 | 54.1 |
| Guarded transition | 67.5 | 81.7 |

The profile made the following reads at **both** sizes. Rows include the result of permission checks
and exclude only the collection returned after a deletion.

| Operation | SQL reads | Non-list rows |
| --- | ---: | ---: |
| Create | 41 | 8 |
| Update | 8 | 8 |
| Delete | 48 | 19 |
| Guarded transition | 68 | 58 |

SQLite 3.53.4, with automatic indexes disabled, reported no scans of stored relations in the keyed
plans. The driver replays the captured SQL on the generated schema outside the timed Java process.
Fresh and reconstructed stores get the generated indexes. Reopening a preexisting store does not
install them.

A schema of 1,486 tables and 1,700 rules, over a store of 240,000 rows, shows what following a
change saves. The answers and the facts stored were the same.

| Call | Loading by the graph of rules | Loading what the change reaches |
| --- | ---: | ---: |
| `assert` one name | 58.5 s | 2.6 s, 304 reads |
| `replace` it | 27.4 s, 28,630 rows | 1.0 s, 6 rows |
| `retract` it | 82.3 s, 40,006 rows | 4.4 s, 551 rows |
| Compile | 6 min 40 s | 7 min 0 s |

In the same store, questions about one subject and about none. Before, each loaded the store's 327,000 rows.

| Call | Loading the store | Reading by the subject's roles |
| --- | ---: | ---: |
| `get` | 5.0 s | 0.6 s, 276 reads |
| `orient` | 5.5 s | 0.7 s, 561 reads |
| `synthesize` a record | 120 s | 2.6 s, 5,258 reads |
| `synthesize` an object type | 303 s, with other work running | 2.7 s, 5,310 reads |
| `schema` | 2.0 s | 0.01 s, no reads |

`facts` asks which facts of the whole store its rules don't give, and took 452 s there.

The fixture varies unrelated records. Additional applicable transitions, declarations, high fanout
and genuinely global constraints can still increase the work. A split view can return a whole parent
list. These samples establish neither an asymptotic bound nor a worst-case time.

## Budget a dispatch and one screen

[ScreenDeadline](LambdaHost/Core/ScreenDeadline.lean) charges a checked dispatch
once. For a successful grid with `n` children, the two passes together request
at most `2 × n` measurements and return exactly `n` frames. Supply an inclusive
arrangement bound at the admitted capacity, plus per-measurement and per-frame
bounds. The admission check requires both the capacity and the deadline to hold
for `dispatchNs + arrangeNs + 2 × n × measureNs + n × paintNs`. Applying the
result to a device requires showing that its renderer follows the plan, that
layout succeeds and that the supplied prices cover its actual work.

## Firmware boundary

The dispatch shape follows [the Rust host](../rust-host/src/lib.rs). The
[wire model](LambdaHost/UefiWire.lean) follows the [UEFI driver](../../engine/os/src/main.rs)
and the [request reader](../rust-host/src/request.rs) it shares with the Rust host. Each
connection accepts at most 16,384 header bytes, including the request line and final CRLF
pair. Each appended byte after the first three adds one four-byte comparison. A terminator
ending exactly at the limit is accepted. Reaching the limit without one selects HTTP 431
and skips dispatch. A body has the length its header says, at most 1,048,576 bytes. A longer
one selects HTTP 413, a chunked one 411, and a length that is not one number 400.
The driver waits for a writable socket, claims the request once and resumes short writes
from the response offset. A second connection starts a fresh trace.

`UefiWire.connection_bound` limits dispatch to one per connection over any finite
sequence of fragments and stalls. For a matching checked command costing at most
`t`, `Deadline.Uefi.header_bound` bounds accumulation, comparisons and dispatch by
`(16,384 + 1,048,576) × byteNs + 16,381 × windowNs + t`. The caller must relate the decoded
request to the checked case and supply inclusive costs for these operations.
Socket polling, connection setup, response framing and delivery need separate
bounds. The transmit recycle loop can make exactly 100,001 calls per successful
transmit, including the last poll. Each call must return within its cost, and a
total time bound requires a bound on attempts. The poll counter measures iterations.

The checks run offline. A hard deadline on a physical target requires evidence that the
firmware and compiled evaluator implement the modeled operations within the supplied bounds,
including stack and memory capacity, preemption and device progress. Bounding HTTP service
also requires limits on connections, polling, response size, retries and delivery. The Lean results
alone give no wall-clock guarantee for a board or network.
