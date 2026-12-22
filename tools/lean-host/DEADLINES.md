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

* [RepairSupport](LambdaHost/Core/RepairCorrect.lean) uses the generated read table for each
  root. It covers alternative producers, denied legs and aggregate dependencies. Counts use
  membership agreement. General aggregates require the same ordered inputs. Within a stratum,
  selective reclosure agrees with full recomputation when unaffected inputs agree, the impact
  set is closed and denied predicates are fixed. Aggregate outputs enter as inputs to this proof.
* [WriteBounds](LambdaHost/Core/WriteBounds.lean) charges at most one membership probe
  per filed fact. A replacement can withdraw a membership and file the same pair again.
  The loader can omit membership as a change root when every filed pair already exists
  for the subject and every withdrawn pair is restored, including supertypes. Other
  roots still read membership as evidence. A participation witness can use a bound role
  when every use and every possible uniqueness conflict agrees on that position.
* [MembershipImpact](LambdaHost/Core/MembershipImpact.lean) handles actual changes to
  membership. A rule asking whether something is a Role cannot see a change confined
  to membership of Memo Card. The planner can exclude that dependency when every
  changed type is disjoint from the literal type filters. A different leg may still
  select the rule. Selected heads retain all their producer and constraint reads.
  Derived membership or a possible literal match keeps the general plan.
* [SignedScope](LambdaHost/Core/SignedScope.lean) separates naming a changed
  type from reading all the constraints that mention membership. For each
  literal membership in a test, including a denied subtype, the type's entry
  supplies every leg of that test. A check elsewhere in the graph can still
  request the same relations. The [join proof](LambdaHost/Core/JoinDelta.lean)
  traces a new result to a changed positive leg when the denied matches agree.
  A missing positive witness rules out that join at the affected type. A
  semiderivation can reuse a retained result only on an exact tuple match.
  A mandatory role of the type needs a live witness for each changed name.
  Allow up to `distinct roles × distinct filed types` extra probes, even if
  the evidence fails and the loader falls back to its ordinary plan.
* [MachineReads](LambdaHost/Core/MachineReads.lean) follows the variables in
  each process rule from an affected subject, its existing membership and
  its prior or possible steps. It can reach a status graph via the definitions
  for the subject's type. An absent link cannot bind a variable. If a needed
  input has no such path, or a changed head or constraint crosses the local
  scope, the general loader remains available. The [stage bound](LambdaHost/Core/MachineReadBounds.lean)
  checks the generated request form. Add the number of probes in each stage
  times its maximum source population to the cell budget. Charge each
  additional replay for subjects reached through guard evidence as well.
  These results assume complete role replies, coverage of the applicable
  rules and the stated source bounds. They do not prove SQL execution time.
* [CellBounds](LambdaHost/Core/CellBounds.lean) bounds requests to the loader, including its
  fallback to whole relations. Each fixed reverse lookup belongs to the rule heads that
  use it. The emitted form requests it once if any of those heads is needed. With no
  such lookups and no reverse witnesses in the other relations, `endpoint_reads`
  limits the final role probes to selected roles times distinct changed endpoints.
  For an isolated trigger, every uniqueness span must include the subject position.
  `event_conflict` proves that conflicting rows therefore have the same subject.
  The static worst case still allows every fixed lookup and its full fanout.
  The emitted `app:roleSets` request carries the selected roles and distinct
  identifiers separately. No identifiers means no statements. A singleton
  keeps the scalar query. For larger sets the emitter binds one JSON array
  per role and uses SQLite membership against `json_each(?1)`. The logical
  lookup pairs still have the product bound. The statement count for this
  stage is at most the number of selected roles. Account separately for
  quoting, parsing, index lookups and all returned rows. The bound assumes
  faithful SQLite responses and does not guarantee a particular query plan.
* [HistoryBounds](LambdaHost/Core/HistoryBounds.lean) adds at most
  `t × (1 + t) × c` probes for `t` distinct trigger roles and `c` filed changes. The bounds
  use filed additions and withdrawals, including both endpoints of a replacement. Set explicit
  caps for returned table rows and role fanout. A request can return many rows.
  Given complete old memberships and filings from both endpoints, the
  retained path selects a trigger role only if a machine of that subject
  uses the role. Missing evidence or a derived membership keeps the full
  bound. One identifier can represent several classifications.
* [Guard impact](LambdaHost/Core/GuardImpact.lean) covers changed events,
  declarations and witness players. In addition to the base loader allow
  for the live declaration reads, affected-type lookup, and reverse probes
  at every role of relevant triggers. An edit to the declarations can
  require all events of an affected transition. A reverse lookup can bring
  additional subjects into scope. Charge the same loader and history bounds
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

## Measure a generated application

With the Java host and census built, run the following from `tools/lean-host`.
The [driver](tests/operation_latency.py) creates disposable SQLite stores, checks
each result and separately checks SQL scope against limits for this fixture.

```text
python -B tests/operation_latency.py --sizes 32 256 --profile --trace
python -B tests/operation_latency.py --profile-only 32 256
```

These local medians in milliseconds compare the earlier membership plan with
typed check lookups and staged machine reads. Each size counts memo cards and the same number of
titled support cases. The Java host ran on OpenJDK 21.0.13.1 with `-Xss512m -Xmx4g`.
Each cell uses three requests after one warmup over a persistent loopback HTTP/1.1
connection. Times include client serialization and JSON decoding. They exclude
setup, discovery of the guarded action and painting. The earlier sample ran
alongside other builds. The last run had no concurrent build or test job.

| Operation | 32 before | 32 after | 256 before | 256 after |
| --- | ---: | ---: | ---: | ---: |
| List | 3.404 | 3.087 | 4.322 | 3.794 |
| Read | 3.706 | 3.843 | 3.530 | 3.396 |
| Navigate, single pane | 4.096 | 4.432 | 4.002 | 3.671 |
| Navigate, split panes | 6.563 | 6.820 | 12.010 | 10.350 |
| Create | 2342.264 | 33.328 | 2016.057 | 31.731 |
| Update | 30.494 | 28.900 | 22.721 | 28.104 |
| Delete | 2237.151 | 33.140 | 1504.808 | 32.518 |
| Guarded transition | 113.365 | 72.355 | 97.061 | 70.685 |

The traces show what changed in the search. At size 32 the previous create
and delete read 2,531 metadata rows each. The profile after restoring the mandatory
instance classification made the following reads at **both** population sizes. Rows include the result of permission
checks and exclude only the collection returned after a successful deletion.

| Operation | SQL reads | Non-list rows |
| --- | ---: | ---: |
| Create | 29 | 10 |
| Update | 27 | 14 |
| Delete | 32 | 14 |
| Guarded transition | 89 | 51 |

The latency samples above omit the classification probes. The read
profile counts reads only. Without those probes a delete takes 29 queries
and returns 13 rows outside the list. The additional probes check
whether a player still needs a classification after a witness is removed.
[MembershipImpact.indexedMandatory](LambdaHost/Core/MembershipImpact.lean)
assumes an exact indexed reply at the affected identifier and sound
retained evidence. Its result compares newly violating players under
the same additions and withdrawals. It does not bound the number of
players affected by an arbitrary edit.

The create path revalidates the same command without listing siblings.
Deletion returns another 32 or 256 identifiers for the destination. A
guarded transition without the query that narrows the process support
makes 88 reads for 117 rows. SQLite 3.53.4, with automatic indexes disabled,
reported no scans of stored relations in the keyed plans. These checks replay
the captured SQL on the generated schema outside the timed Java process.
Fresh and reconstructed stores get the generated indexes. Reopening a
preexisting store does not install them.

The fixture varies unrelated records. Additional applicable transitions,
declarations, reverse witnesses, high fanout and genuinely global constraints
can still increase the work. A split view can return a whole parent list.
These samples establish neither an asymptotic bound nor a worst-case time.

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
