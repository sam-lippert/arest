# Resolution Registry Catalog

<!-- The lambda side of the Resolution Registry: which named
     operations admit a certified per-platform override. An operation's
     reference implementation is the lambda DEF carrying its name (or, for a
     verb, the lambda pipeline the verb reduces); a platform's fast override
     is held byte-equal to that reference by a parity pin behind the one
     kill switch (AREST_NO_OVERRIDE). The catalog is data so a target can
     enumerate what it is expected to twin and the parity-pin list can
     generate from it. The override bindings themselves are per-platform
     code, never lambda data. -->

## Domain Metadata

Domain 'resolution' has Description 'The Resolution Registry as lambda data: which named Operation admits a certified per-platform override, which Operation is registrable, which one a host has registered, and the Definition Origin and Type Expression catalog every Function name resolves through. The twelve lambda prefix families declared below are tenants of the base store, catalog rows rather than this file's own domain.'.

## Entity Types

Operation is an entity type.
Operation is a subtype of Object Type Instance.

## Fact Types

Operation is overridable.
Operation is registrable.
Operation is registered.
Operation awaits a driver. **

<!-- WHAT MAY BE REGISTERED IS NOT WHAT IS. `is registrable` says a host MAY
     fill this seam; nothing said whether one had, so Cor 6's honest list of where unverified
     computation enters could not be derived, and test:origin_boundary compares the manifest
     against the store's own declarations -- declaration against declaration, never against a
     host. Measured: of the seven registrable Operations FIVE are empty
     (compile, apps_compile and the three csdp seams) and THREE operations the host really
     does register -- clock, crypt:encrypt, crypt:decrypt -- are not in the registrable list
     at all. The boundary was unsound in both directions.

     A HOST ASSERTS WHAT IT FILLED. It knows its own table, so `Operation is registered` is a
     fact it can state at boot, and the awaiting list is then a DERIVATION rather than a
     comment. The LLM seams do not need wiring into the mu -- Ev is
     synchronous and no primitive is async -- they have to be driven manually by an llm or a
     person at those points. Driving them manually requires knowing where the points ARE, and
     that is what this derives. The negated clause follows `Domain Change is
     valid` exactly, which the oracle builds as a finite anti-join. -->
<!-- AND THE MARKER IS `**`, NOT `*`. The awaiting list has to be READABLE
     FROM THE TABLES -- a person or an llm driving these seams does not boot the closure
     to find out where the points are -- and `*` is defined as `derive at runtime`
     (core.md's markers: the four are orthogonal, `*` derive,
     `**` derive and store, `+` derive or assert, `++` both). A `*` derived fact type therefore LEAVES
     THE STORED SCHEMA in both directions: the oracle drops it from state:fts citing Codd
     1970 1.5, a stored derivable relation is strong redundancy, and lambda's rmap:gate
     drops it from the relational map, which is NORMA's own GATE:187-188. So this derived fact type had
     no table AT ALL -- absent, not empty -- while both of its inputs were stored and
     correct, and the list this derivation exists to give was readable only by booting the
     rules. `**` is the marker that says derive AND store, and it stays unassertable,
     which is right for a derived fact type that is nothing but a consequence of the other two.
     The price is stated where the markers are: a stored cell is materialized and
     persists, so between materializations the table GROWS under the rule and does not
     shrink -- a stored row seeds the closure and derivation is monotone. Retraction is
     the next materialization, which builds from the carriers with an empty seed. -->
** Operation awaits a driver iff that Operation is registrable and it is not true that that Operation is registered.

## The catalog

<!-- DEF-level: the operation name is the lambda DEF the override twins. -->
Operation 'system:ev_cols' is overridable.
Operation 'system:entity_view' is overridable.
Operation 'system:vb_fetch' is overridable.
Operation 'theta:NatJoin' is overridable.
Operation 'theta:append_phi' is overridable.
Operation 'theta:flatten' is overridable.
Operation 'theta:join_combine' is overridable.
Operation 'theta:member' is overridable.
Operation 'rmap:vtext' is overridable.
Operation 'CONS' is overridable.
Operation 'CONST' is overridable.
Operation 'theta:dedup' is overridable.
Operation 'csdp' is overridable.
Operation 'rmap' is overridable.

<!-- Verb-level: the operation is a verb whose reference is the lambda
     pipeline it reduces; the override is the host's native route. -->
Operation 'query' is overridable.
Operation 'synthesize' is overridable.
Operation 'apps_compile' is overridable.
Operation 'verify' is overridable.
Operation 'validate' is overridable.
Operation 'create' is overridable.
Operation 'replace' is overridable.
Operation 'apply' is overridable.
Operation 'retract' is overridable.
Operation 'assert' is overridable.
Operation 'get' is overridable.
Operation 'actions' is overridable.
Operation 'schema' is overridable.
Operation 'cells' is overridable.
Operation 'orient' is overridable.
Operation 'tutor' is overridable.
Operation 'derive' is overridable.
Operation 'nav' is overridable.
Operation 'explain' is overridable.
Operation 'induce' is overridable.
Operation 'compile' is overridable.
Operation 'propose' is overridable.
Operation 'ask' is overridable.

<!-- WHAT EACH SERVED VERB TAKES AND ANSWERS. The verb route
     dispatches by looking the name up in the store. One operand shape for
     all of them, <first argument, store state>, is wrong: most of
     these verbs read the STORE at their first selector, so they would be handed
     the argument where the store belongs and answer an empty schema, one
     empty cell, an empty menu -- wrong answers rather than errors. This is
     where the model says which shape each takes, and main:verb_pair reads it.
     The shapes were measured against the base store, comparing the CONTENT
     each verb answers under each operand rather than whether it merely
     returned. A verb whose shape is not yet settled carries no row and keeps
     the pair, which is what get, ask, induce and retract take. -->
<!-- WHAT EACH SERVED VERB IS FOR, SAID BESIDE ITS SHAPE. AREST
     should be the tool an LLM can use for thinking clearly, and a caller handed
     `takes the recipe-and-populations, answers the rows` cannot write a recipe.
     `Function has Description` (core.md) says what each verb does and what
     goes in its `args`, mcp:verbs answers it beside the shapes, and the tool
     description leads with it. rmap, nav and derive add none: each is also a
     Domain of the catalog below, so it is one Function, and the Description it
     has is its Domain's. -->
Function 'schema' accepts Type Expression 'store'.
Function 'schema' yields Type Expression 'table-list'.
Function 'schema' has Description 'Answers the relational schema: every table with its columns and its key. Takes no arguments. Use ask with a fact type for its rows.'.
Function 'cells' accepts Type Expression 'store'.
Function 'cells' yields Type Expression 'cell-list'.
Function 'cells' has Description 'Answers every fact type the store holds, each with the link to its rows as [verb, args]. Takes no arguments.'.
Function 'facts' accepts Type Expression 'store'.
Function 'facts' yields Type Expression 'fact-list'.
Function 'facts' has Description 'Answers the facts written to the store since it was built, those its readings do not say, each a fact type and one value for each of its roles as assert takes them: what a compile carries into the store it builds. Takes no arguments.'.
Function 'rmap' accepts Type Expression 'store'.
Function 'rmap' yields Type Expression 'cell-list'.
<!-- AND actions TAKES THE ENTITY AND THE CELLS. Neither
     'store' nor the pair is right: measured against a cell that was system:view_menu
     itself, under the pair that cell answers an empty menu, and so does the
     store. Both are wrong.
     Theorem 2's transitions(status(e)) is a function of an ENTITY -- the
     machine of a type it is an instance of, the status derived for it, the
     transitions leaving that status -- and a store alone names no entity, so
     `actions r-1` under 'store' drops the id and answers the empty menu for a
     Request whose whole lifecycle the app declares.
     THE CELLS AND NOT THE STORE STATE, for orient's reason: store:state is
     <descriptors, phi>, and the machine of an instance is found through
     state:otpops -- a top-level cell, no fact type, no descriptor -- so the
     projection cannot see which type's population holds the id. On a served
     app's store, under name-and-store the menu is empty, and under
     name-and-cells it is the instance's transitions. -->
Function 'actions' accepts Type Expression 'name-and-cells'.
Function 'actions' yields Type Expression 'menu'.
Function 'actions' has Description 'Pass [id] or [id, collection] to see the available transitions. Only actions with a submit link accept input. Each field gives its required role position and label in primary reading order, and the value it has if you leave it out.'.
Function 'submit' accepts Type Expression 'transition-request-and-store'.
Function 'submit' yields Type Expression 'resource-view'.
Function 'submit' has Description 'Follow a submit link from a resource. Pass its arguments after the verb followed by the ordered list of [position, value] pairs, using [] for no fields. The server checks the current offer, binds the subject and judges the trigger fact. Returns the updated resource with outcome committed, refused or stale and refusal details.'.
Function 'nav' accepts Type Expression 'store'.
Function 'nav' yields Type Expression 'pattern-list'.
Function 'resource' accepts Type Expression 'path-and-store'.
Function 'resource' yields Type Expression 'resource-view'.
Function 'resource' has Description 'Browse the relational map. Pass [[]] for the root or one array of path segments. An App named after it starts at its own lists. Follow a link by passing its second member as the path. The answer gives status, kind, path, links, columns, facts and available transitions. Reads only.'.
Function 'panes' accepts Type Expression 'navigation-request-and-store'.
Function 'panes' yields Type Expression 'frame'.
Function 'panes' has Description 'Apply show, back or tab to registered pane stacks. Supply the active tab, stacks, operation, preferred pane, target tab, entry, clear flag and vetoes. Returns the outcome, tab, stacks and departing and arriving entries. Follow each path through resource to read it.'.

Function 'navigate' accepts Type Expression 'navigation-request-and-store'.
Function 'navigate' yields Type Expression 'frame'.
Function 'navigate' has Description 'Draw the addressed resource in one or two panes for an AREST client. Pass stacks, path segments, pane widths, registered controls, platform defaults, source pane and app. Returns stacks, style, panes, unpaired controls and alert. A client that registers render:tabitem also gets what the App lists as a pane of tabs. Use submit for writes.'.
Function 'propose' accepts Type Expression 'store'.
Function 'propose' yields Type Expression 'descriptor-list'.
Function 'propose' has Description 'Answers every fact type descriptor, sorted by name: the fact type, its players and its uniqueness and mandatory roles. Takes no arguments. Use ask with a fact type for its rows.'.
Function 'get' accepts Type Expression 'name-and-store'.
Function 'get' yields Type Expression 'entity-view'.
Function 'get' has Description 'Give [id] for the facts in which it plays a role, grouped as [fact type, rows]: at each role that its object types play, or at each role that a value plays when it is no entity. Follow a fact type with describe or use say with its name and a row to speak that fact.'.
Function 'declarations' accepts Type Expression 'store'.
Function 'declarations' yields Type Expression 'cell-list'.
Function 'declarations' has Description 'Answers the declarations, constraint occurrences, role paths and value ranges as [relation, rows] pairs for readings-census --from-facts to rebuild the executable schema. Takes no arguments. Use describe for one fact type and its links.'.
Function 'consequences' accepts Type Expression 'arguments-and-populations'.
Function 'consequences' yields Type Expression 'rows'.
Function 'consequences' has Description 'Give [factType, facts] with each example fact in [name, value, ...] form. Answers [constraint, action, missing facts] for each recovered implication targeting this fact type. A fill would supply those facts. A check would flag their absence. This previews one forward step over the example alone. It never changes the store. Use say to read each missing fact.'.
Function 'explain' accepts Type Expression 'arguments-and-populations'.
Function 'explain' yields Type Expression 'rows'.
Function 'explain' has Description 'What would explain this? Give [observed facts], each a fact type and one value for each of its roles, in role order: args: [[[factType, value, ...], ...]]. Works back through the rules to the events each can follow from, and judges each set of events as a write is judged, with the observed facts left out, so none follows from itself. Answers ["explains", events, observed facts that follow, what else follows, inferences] for each set that is consistent, those that explain everything first, then ["nothing explains", facts]. An inference is [facts, rule, fact]: the facts hold and the rule holds, so the fact it concludes from them holds, "p, therefore q". The inferences lead from each observed fact down to facts that were entered. Give [observed facts, events] to judge those events alone, which answers ["is inconsistent", events, violations] where a constraint refuses them. Stores nothing.'.
Function 'say' accepts Type Expression 'arguments-and-populations'.
Function 'say' yields Type Expression 'rows'.
Function 'say' has Description 'Give [factType, row] with values in primary role order. Answers [reading id, sentence parts] for the primary and each alternate reading of that fact. A wrong arity or unknown fact type answers []. Calls assert nothing.'.
Function 'describe' accepts Type Expression 'name-and-cells'.
Function 'describe' yields Type Expression 'declaration-and-links'.
Function 'describe' has Description 'Give [""] to list links to stored fact type declarations. Give [factType] for its roles and players, readings with their text and primary flags, role positions, numbered constraint spans, negated steps, value ranges, types, modalities and derivation mode. Follow consequences with example facts to preview a rule. Each pair holds a relation name and its rows. The links pair holds [verb, args] calls. Positions count from one within a reading. A span names the same role in every reading. An unknown name answers [].'.
Function 'ask' accepts Type Expression 'arguments-and-populations'.
Function 'ask' yields Type Expression 'filtered-population'.
Function 'ask' has Description 'Answers the populations that pass every test, each a fact type with its rows. args: [[[1, factType]]] answers that fact type with its rows; a test [i, value] keeps a population whose part i (1 the name, 2 the rows) equals value. Tests that name no fact type are answered what cells answers.'.
<!-- AND THE POPULATIONS A RECIPE READS ARE HANDED AS THE STORE THEY
     ARE READ FROM. A store served from its database holds each population
     at its place there and answers the recipe as one SELECT over those
     places, so lambda builds recipe-and-populations as the recipe and the
     cells (main:verb_pair), which say where the database is and where each
     source is placed; a store held in memory alone reads the populations
     from them as before. The type expression is unchanged, so a store
     compiled before reads its query the new way without a compile. -->
Function 'query' accepts Type Expression 'recipe-and-populations'.
Function 'query' yields Type Expression 'rows'.
Function 'query' has Description 'Answers the rows of one recipe over the fact type populations, as a set. args: [recipe]. A recipe is a list whose first element names its form; a src is a fact type name or a nested recipe, nested at most twelve deep, and columns count from 1, up to 16. ["sel", src, col, value]: the rows whose column col equals value. ["starts", src, col, prefix]: the rows whose column col starts with prefix. ["contains", src, col, text]: the rows whose column col contains text. ["startscol", src, i, j] and ["containscol", src, i, j]: the rows whose column i starts with column j, or contains it. ["cmp", src, i, j]: the rows whose column i is less than column j. ["proj", src, [cols]]: those columns, in that order. ["join", G, H, [cols]]: the rows where column 2 of G equals column 1 of H, each the columns of G and then those of H after its first. ["joinon", L, R, [[i, j], ...], [cols]]: the rows where column i of L equals column j of R for every pair, each the columns of L and then those of R; an empty list of pairs is the cross product. ["minus", L, R]: the rows of L that are not rows of R. ["count", src, col]: one row per value of that column, with the number of rows holding it. ["sum", src, col, over]: one row per value of col, with the sum of column over across its rows. ["min", src, col, over] and ["max", src, col, over]: one row per value of col, with the least or the greatest of column over across its rows. ["pairwith", src, value]: each row with value appended. ["flat", src]: each row with its first column, itself a tuple, spliced into its components.'.
Function 'synthesize' accepts Type Expression 'name-and-cells'.
Function 'synthesize' yields Type Expression 'sentences-and-checked-and-unchecked-and-verdict'.
Function 'synthesize' has Description 'Speaks an entity as FORML 2 sentences and checks it: answers the sentences, the violations that name it, the obligations only a judgment can settle, and T when nothing decided is violated. args: [id].'.
Function 'derive' accepts Type Expression 'rules-and-asserted-populations'.
Function 'derive' yields Type Expression 'populations'.
Function 'validate' accepts Type Expression 'cells'.
Function 'validate' yields Type Expression 'violation-list'.
Function 'validate' has Description 'Answers every violation of a constraint that the store holds at rest, as a write the constraint refuses lists them: each constraint violated beside its name, a uniqueness, a mandatory, a membership test, an external uniqueness or a join subset over its fact types and roles, with each of its violations. Takes no arguments.'.
Function 'verify' accepts Type Expression 'cells'.
Function 'verify' yields Type Expression 'boolean'.
Function 'verify' has Description 'Runs every law over the store and answers T when all of them hold. Takes no arguments; on a large store it takes minutes.'.
Function 'orient' accepts Type Expression 'name-and-cells'.
Function 'orient' yields Type Expression 'orientation-rows'.
Function 'orient' has Description 'Answers the context of an App or a Domain, over each Domain in scope (the Domain and the Domains it reaches): first each instance that belongs to one and is required orientation, less the instances in a terminal status, as a row of the Domain, the fact type ObjectTypeInstanceIsRequiredOrientation, the instance and its facts, less that one (get answers what it links to); then the Description of each Domain, as a row of the Domain, FunctionHasDescription and the text. No other instance is answered. args: [name]; the empty name answers the work standing in each status.'.
Function 'verbalize' accepts Type Expression 'name-and-cells'.
Function 'verbalize' yields Type Expression 'text'.
Function 'verbalize' has Description 'Speaks one constraint as NORMA does, in its positive form, from the constraint`s facts and the snippet and pattern facts of verbalization.md (AREST.tex prop:spec). args: [constraint id].'.
Function 'tutor' accepts Type Expression 'name-and-cells'.
Function 'tutor' yields Type Expression 'tutorial-text'.
Function 'tutor' has Description 'Teaches one FORML 2 verbalization pattern: its form, an example and a note. args: [pattern name]; a name that is no pattern answers the list of pattern names.'.
<!-- AND THE ONE THAT WRITES. Every verb above reads, so the
     served verb surface would have no way to make a fact at all: a Request
     has three mandatory roles and is therefore only sayable as a whole ROW,
     and the only address that took one was an HTTP POST to its collection.
     `apply` cannot be that verb -- it is the mu's own apply combinator,
     registered below with the shape it has always had, and a lambda cell of
     that name would shadow the combinator everywhere in lambda. `create` is
     the name the model itself uses for the write (an app's authorization
     readings say `Operation 'create' on Protected Resource
     'Request'`), so that is the Operation declared here. It takes ONE
     argument, the row -- the entity whole, its fact types naming its values
     and the pair named for the collection carrying the id -- and answers
     what Theorem 1 says a transition answers: the outcome AND the successor
     store. `row-and-cells` is a new type expression over a construction
     main:verb_pair already builds, the argument beside the cells, so the
     route needed the map row and no new arm. -->
Function 'create' accepts Type Expression 'row-and-cells'.
Function 'create' yields Type Expression 'outcome-and-store'.
Function 'create' has Description 'Creates one entity with its facts in one step, validated once. args: [row], an object pairing the collection with the new id and then each fact type with its value, as {"Function": "f-1", "FunctionHasName": "a name"}. Answers the outcome and its violations.'.
Function 'replace' accepts Type Expression 'row-and-cells'.
Function 'replace' yields Type Expression 'outcome-and-store'.
Function 'replace' has Description 'Replaces one fact in one step. args: [row], the collection with the id and exactly one fact type with its new value, as {"Function": "f-1", "FunctionHasName": "a new name"}.'.
Function 'retract' accepts Type Expression 'row-and-cells'.
Function 'retract' yields Type Expression 'outcome-and-store'.
Function 'retract' has Description 'Retracts one fact, an entity whole, or many entities whole. args: [row], the collection with the id and one fact type with the value to remove, as {"Function": "f-1", "FunctionHasName": "a name"}; the collection and the id alone retract every fact the entity plays a role in, with what cannot stand without it; the collection and a query recipe in place of the id, as {"Observation": ["minus", ["proj", ["sel", "ObjectTypeInstanceIsInstanceOfObjectType", 2, "Observation"], [1]], ["proj", "ObservationIsOfFact", [1]]]}, the recipe language of query, retract whole every entity whose id is the first column of a row it answers, in one step validated once; a recipe that answers no rows retracts nothing and says so.'.
Function 'assert' accepts Type Expression 'row-and-cells'.
Function 'assert' yields Type Expression 'outcome-and-store'.
Function 'assert' has Description 'Asserts a list of facts in one step, validated once, each a fact type and one value for each of its roles, in role order. args: [[[factType, value, ...], ...]]. A fact already held is not asserted again. Answers committed, committed_with_violations or refused, how many facts were new and how many already held, and the violations whose subject is a value these facts name; a refused write answers the alethic violations that refuse it.'.
<!-- AND A PAGE IS ONE WRITE. `assert` takes a list of facts -- each a fact type and
     its role values -- and asserts every one not already held in ONE step, validated once and
     closed once, so a federation's page lands whole or not at all and a second sync of the same
     page asserts nothing. The argument beside the cells is the list, so `row-and-cells` carries
     it and the route needs no new arm. -->
<!-- AND THE ONE THAT CORRECTS. `create` is additive and a functional fact
     type refuses a second value for the same key, so a typo taken at intake
     was permanent: over the MCP the store was append-only, and nothing could
     put a customer's real address where a placeholder stood. The correction
     is one checked step ALREADY -- http:method_kinds maps PUT to
     `replacement`, main:api0 routes it to main:replace_step, and
     main:replace builds ONE successor population, the old rows dropped and
     the new row added in the same step, which main:write_answer then
     validates once. Only the served verb was missing, and this is that verb
     on exactly create's terms: main:api applied to PUT and the row, so a
     tool call and a PUT are one operation and not two. The row carries the
     collection's id and ONE fact type, because PUT at a fact-type resource
     replaces one fact; a row carrying more is refused rather than quietly
     folded into several checks.

     THE THREE ROWS THAT SERVE IT ARE HELD, and this is the whole of the
     hold: mcp:verbs lists an Operation that carries an accepts row and
     resolves to a cell, the cell is in lambda now, and these are the rows --

       Operation 'replace' is overridable.
       Function 'replace' accepts Type Expression 'row-and-cells'.
       Function 'replace' yields Type Expression 'outcome-and-store'.

     Measured with them in: lambda's reader compiles them, mcp:verbs
     answers 18 verbs where it answered 17, and the new row is
     ('replace', 'row-and-cells', 'outcome-and-store'). Measured with them in
     AND the witness carrier left as it stands: `the reader reproduces the
     witness's schema, to the pinned distance` moves rows 250 -> 247 and
     stateRows 258 -> 255, exactly the three fact types these rows populate and
     nothing else, and state:otpops grows Function and Operation by one each.
     That is the carrier being stale, not the readings being wrong, and the
     remedy is the one that test's own comment names: regenerate
     tools/norma-oracle over metamodel/. They go in with that regeneration, in
     the commit that does it.

     WHAT THIS DOES NOT SERVE is DELETE: the name `retract` is already a
     lambda cell, Backus's population-level one
     that answers rows and no store, and solve:cell would serve THAT cell to
     a caller who asked for a retraction. The address argument the note
     below gives is stale -- create answered it by taking the row whole --
     but the name collision is not, and freeing the name is the move
     already made for create: the pipeline goes under cmd:retract
     and `retract` becomes main:api applied to DELETE. -->
<!-- AND THE ONE THAT REMOVES. The name collision the paragraph
     above named is closed: `retract` was Backus's population-level cell
     (THE VERB ROUTE note's Backus 14.4.2, theta:setminus of derive:news_for
     over a named population), so it moved -- create's own move, made here
     for retract -- to cmd:retract, its one real caller (test:verbs) repointed
     and unchanged in value. `retract` is now main:api applied to DELETE and
     the row, replace's shape (the collection's id and exactly one fact type)
     carrying the value being removed rather than a new one, and the DELETE
     side of main:api0 needed no new plumbing: main:retract_step, main:retract
     and main:retract_rows already answer http:method_kinds' `retraction`
     kind, unreachable from the MCP only because the verb name was taken.

     THE TWO ROWS THAT SERVE IT ARE HELD, beside create's and replace's above;
     `Operation 'retract' is overridable` was already asserted (the catalog
     above), so the accepts/yields pair was the whole of what was missing --

       Function 'retract' accepts Type Expression 'row-and-cells'.
       Function 'retract' yields Type Expression 'outcome-and-store'.

     MEASURED with them in, on the base carriers booted by the
     test module: lambda's reader compiles these rows, mcp:verbs answers 19
     verbs where it answered 18, and the new row is ('retract',
     'row-and-cells', 'outcome-and-store'). test:verbs holds over
     cmd:retract; test:one_name, test:catalog and test:origins_match hold. A
     round trip on an in-memory store: create <Function 'probe:test-fn',
     FunctionHasDefinitionOrigin 'compiled'> answers 200
     committed_with_violations (FunctionBelongsToDomain, deontic) and the
     row is in the population; retract with the same row answers 201
     committed and the row is gone; retract again answers 201 and changes
     nothing, case:retract-absent's no-op; a row carrying the id alone is
     refused 400, `a retract removes one fact, so the row carries the
     collection's id and the one fact type's current value`. The status is
     main:write_answer's for a committed write, the one replace answers.
     The witness distance the paragraph above measured is not a
     measurement any more: the base carriers are regenerated by
     lambda's own compile, and design-state moved by exactly the six facts
     of that regeneration (these two and llm:validate_judge's four below),
     623,291 -> 623,715 bytes, `compiled` by its stamp alone. -->
<!-- AND THE KEY ALONE RETRACTS THE ENTITY. The row-and-cells shape
     is unchanged and
     now admits a second row: one pair, the collection's key. It retracts the
     entity -- every row of every declared fact type in which the id fills an
     entity-typed role (state:declared's players against
     ObjectTypeIsOfObjectKind, the two cells main:cr_pairs registers an
     instance by, read the other way), the id out of state:otpops in the same
     step, one closure and one Theorem 1 check -- and the body's rows are the
     facts removed, as <fact type, rows> pairs. main:api0 routes DELETE at a
     collection (a word in ui:groups, the POST arm's own test) to
     main:retract_entity_step, so DELETE /Function/<id> and the tool call are
     one operation, as create's POST and replace's PUT are. The one-fact row
     is byte-for-byte what it was.

     MEASURED on the base store booted by the test module, before:
     retract {Function: id} answered 400 `a retract removes one fact` on the
     served route and the direct one; a single-fact retract left the id
     registered (ObjectTypeInstanceIsInstanceOfObjectType kept its row, ui:ids
     listed it); DELETE /Function/<id>/extra answered 201 committed and
     changed nothing. After: create <Function id, FunctionHasDefinitionOrigin
     compiled> then retract {Function: id} answers 201 committed in 239 ms,
     the body naming FunctionHasDefinitionOrigin and
     ObjectTypeInstanceIsInstanceOfObjectType with the one row of each, ui:ids Function shorter by one, every other row
     kept; the same over main answers T and the store; an id that is nobody's
     answers 201 and no rows (case:retract-absent's no-op); a row with two
     fact types and DELETE /Function/<id>/extra answer 400; an entity whose id
     another entity carries as a Name keeps that Name when it goes. The
     wholesale rewrite emitToDb makes rewrites 2 tables, 2,579 rows
     (ObjectTypeInstanceIsInstanceOfObjectType 1,446, Function 1,133) where a
     single-fact retract rewrites Function's 1,134; no id-keyed SQL delete is
     needed, the write is the population re-projected as every write is.

     NOT A CASCADE, because the readings do not say one: instances.md says
     what an instance is and nothing ties a bound child's life to its
     parent's. On the Ticket store retracting t1 by key removes `Ticket has Note` and
     answers 201; the Note keeps its Body and Stamp and retracts by its own
     content-spelled key. A child whose role toward the parent an app's
     readings make alethically mandatory is what makes Theorem 1 refuse the
     parent's retract, naming that role. A store that does not declare the two
     instance fact types keeps the top-level cells ui:instance_facts wrote by
     name (the Ticket store does); the base and every app store declare them,
     and there they go with the rest. -->
<!-- AND THE ONE THAT ASKS (what the MCP needs is a way of
     asking an LLM to do something). The comment above `Operation awaits a driver`
     says that these seams "have to be driven manually by an
     llm or a person at those points"; MEANWHILE AN LLM IS ATTACHED, because
     every caller of the MCP is one, and the protocol has the request for exactly
     this -- sampling/createMessage, which a SERVER sends to the CLIENT. So the
     seam is called and something answers. `drive` takes the operation to drive
     and the subject to drive it over, and answers the facts the completion
     commits the store to: the judgement lands as rows, with the Completion that
     produced it beside them, so what a model decided is something someone can
     contradict rather than a paragraph in a transcript nobody can audit.

     `completion-and-cells` IS THE POINT OF THE NEW TYPE EXPRESSION, and it is
     not a shape: main:verb_shapes maps it onto the argument-beside-the-cells
     construction row-and-cells already uses. It is what tells a HOST that this
     verb's operand has to be FETCHED before lambda can be handed it -- the host
     reads the accepts row off mcp:verbs and knows to go and ask -- so which verb
     needs a completion is a fact of the model and not a name in a host. `drive`
     is NOT declared registrable: it is lambda's own pipeline, and what awaits a
     driver is the seam it drives, never the driving. -->
Operation 'drive' is overridable.
Function 'drive' accepts Type Expression 'completion-and-cells'.
Function 'drive' yields Type Expression 'outcome-and-store'.
Function 'drive' has Description 'Drives a judgment seam. args: [{"operation": name, "subject": id}] answers the question the store asks about the subject and writes nothing; [{"operation": name, "subject": id, "facts": answer, "completion": id, "input": the question, "output": the answer as given, "at": time}] asserts the answer's rows with the Completion that produced them, committed or refused as any write.'.
<!-- AND THE ONE THAT READS A SOURCE. `sync` takes a Source -- or the list
     <Source, bindings, cursor, page> -- and answers what the Source`s Connector yields. Handed no
     page it answers the REQUEST, the method, the address and the query parameters the model
     declares, and writes nothing, or, for a Source read only while a fact type holds and none of
     it does, that it was not needed (committed, nothing read, `needed` F); handed a page, the answer as the host reads any JSON body
     (fromJson), it asserts the facts the page yields in one step (`assert`), and answers the new
     and the held, the violations, whether there is more, and the cursor for the next page.
     `response-and-cells` is to a fetch what `completion-and-cells` is to a completion: the same
     argument beside the cells, and the fact that tells a host this verb`s operand is fetched
     before lambda can be handed it. -->
Operation 'sync' is overridable.
Function 'sync' accepts Type Expression 'response-and-cells'.
Function 'sync' yields Type Expression 'outcome-and-store'.
Function 'sync' has Description 'Reads a Source through its Connector and asserts what each page yields, one step per page, until no page follows or sixteen are read. args: [source] or [[source, {key: value}]], the bindings filling the parameters the Connector declares; a driver passes back the page it fetched as [source, {key: value}, [parameter, cursor], page]. Answers each page: the address it came from, what it asserted or its violations, whether more follow and the cursor they follow from; then, where more follow than one call reads, the cursor a call goes on from. A connection that declares no live Send Mode answers the request it would send, and a Fetcher that is not registered answers the request for its driver; a Source read only while a fact type holds answers committed and needed F, reading nothing, while none of it does (one the store does not declare counts as holding, and a request missing a binding is refused first).'.
<!-- AND THE ONE THAT REPLAYS, BY HAND. Such Events are not replayed
     automatically, they are a manual fire. A write steps the trigger facts it
     gains, and an Event that fits no machine when it is recorded fires nothing, then or later.
     An Event that reached a machine and that no `Event caused Transition in State
     Machine` names with it is replayed only when someone fires `replay` naming it, or naming an
     instance it reached: oldest first, each cause naming the original Event, so no Event is
     minted. It writes, so it is gated as every write verb is (main:as), and its operand is the
     argument beside the cells, which `row-and-cells` already builds. -->
Operation 'replay' is overridable.
Function 'replay' accepts Type Expression 'row-and-cells'.
Function 'replay' yields Type Expression 'outcome-and-store'.
Function 'replay' has Description 'Replays by hand the Events that reached a state machine and were never consumed, oldest first. args: [name] or [[name, ...]], each an Event or an instance.'.
<!-- MEASURED, which is the condition the note these replace set.
     It said derive "reads its first element as a sequence, so it answers to
     <[], populations> and throws on the empty argument an address of one
     element gives it", and that its shape stays off the surface "until the
     argument it wants is measured rather than guessed". Both were asked, on
     the base store, for every operand the verb route can build:

       derive   <[], derive:store_pairs>   247 rows, the populations unchanged
                <[], store:state>          throws, selector 1 out of range 0
       validate store:fts                  0 rows, no violations on the base
                store:state                throws, expected sequence, got atom
                derive:store_pairs         throws, selector 5 out of range 2

     So derive wants what 'arguments-and-populations' already builds, <args,
     derive:store_pairs>, which is the operand derive:all_rules is handed at the
     one call site lambda has. No rules in the argument means no round runs and
     the populations come back as they went in: an answer, not a failure.
     validate wants the fact type DESCRIPTORS that store:fts holds, the shape
     the table declares. Given a one-element address both throw
     'selector 2 out of range 1'. query, given an empty recipe, throws
     'selector 1 out of range 0', raised inside query rather
     than while building its operand. query is declared and its operand is
     built as declared; what it does with an empty recipe is a separate
     question this did not settle. -->
<!-- AND THE THREE STILL UNDECLARED ARE UNDECLARED FOR A MEASURED REASON.
     explain, induce and retract have lambda DEFs and are not on
     the served surface, and the missing declaration is not what keeps them
     off it. Each was asked on the base store for every operand the route
     can build, with an empty argument and with a fact type's name:

       explain  <[], anything>   throws, selector 1 out of range 0
                <[name], pairs>  throws, selector 2 out of range 1
       induce   <[], anything>   0 rows
                <[name], pairs>  throws, selector 2 on atom
       retract  <[], pairs>      247 rows, the populations unchanged
                <[name], pairs>  throws, selector 1 on atom

     So all three take a STRUCTURED argument -- explain a pair, induce a
     pair of sequences, retract a sequence of rows -- and the route builds
     its argument half out of the words of an address, which are atoms. No
     declaration reaches them: the operand they want is not one an address
     can spell. THAT REASONING IS STALE FOR THE FIRST HALF:
     create took the row WHOLE through main:api rather than through an
     address, and `replace` above does the same for PUT, so a structured
     operand is no longer something an address has to spell. What still
     keeps retract off the surface is a NAME: `retract` already resolves to
     Backus's population-level cell, which answers rows and no store, so
     declaring it would serve that one and not main:retract_step. Freeing
     the name is the move made for create -- the pipeline under
     cmd:retract, the name left for the write -- and it is one commit, not
     a design question. explain and induce are untouched by this. That is a question about the address, not about this file,
     and it is why retract answering 247 rows to <[], pairs> is not enough
     to declare it -- an empty retraction is the only call it could serve.

     verify is the opposite and is declared above: `verify` IS test:all, it
     takes the CELLS (answering 'T' on the base store, where store:state
     raises `expected sequence, got atom`), and `cells` is an operand the
     route already builds. It was off the surface only for want of the two
     rows. Through the CLI it never reaches the route at all -- main's very
     first arm matches the address <'verify'> and answers the law report --
     but mcp:call goes through main:api, which has no mode chain, so this
     is what puts it in mcp:verbs beside the other twelve. -->

<!-- The REGISTERED class: operations a host may serve
     through a registered function (kernel.register, origin=registered, the
     Def 9 / Cor 5 (cor:boundary) surface — "Cor. 8" in the original note
     matched no draft's numbering) — an LLM shaping synthesize's wording under the name
     llm:synthesize_shaper, an LLM judge flagging deontic-only validate
     entries under llm:validate_judge. The plain paths are the unchanged
     fallbacks; the kill switch retires a registration like any row. -->
Operation 'synthesize' is registrable.
Operation 'validate' is registrable.
<!-- llm:validate_judge DECLARED AS A FACT, NOT ONLY NAMED IN PROSE.
     The comment above says that an LLM
     judge flags deontic-only validate entries under this name, but no
     instance fact ever declared it -- a name that lives only in a
     comment is neither an honest `may fill` (registrable) nor a false
     `does fill` (registered; lambda's own note: "a registered row naming a
     capability no host provides is a FALSE entry in Cor 6 enumerable
     boundary"). Declared registrable here and left off the `is
     registered` list below -- the same honest-until-filled state
     synthesize and validate are in. Accepts and yields reuse validate's
     own two Type Expressions verbatim rather than invent a new shape:
     an app's own law wiring can have the target populated --
     `Violation is of Constraint, has Text, occurred at Timestamp and is
     triggered by Object Type Instance are already the metamodel's`.
     Whether the judge's operand also needs widening to carry
     `Constraint has Text` is open and not
     decided by this row. Definition Origin 'registered' is ALSO given,
     which synthesize/validate do not carry -- they have a lambda DEF and
     this seam deliberately does not (it is filled only by being named
     in drive:seams), so its true structural precedent is
     the csdp: triplet below, not synthesize or
     validate; test:origins_match checks manifest:origins' computed
     classification against exactly this declared fact, and the csdp:
     triplet is how that law already passes for a seam with no DEF. -->
Operation 'llm:validate_judge' is registrable.
Function 'llm:validate_judge' has Definition Origin 'registered'.
Function 'llm:validate_judge' accepts Type Expression 'descriptor-list'.
Function 'llm:validate_judge' yields Type Expression 'violation-list'.
Function 'llm:validate_judge' has Description 'Judges which instances violate a constraint that no predicate decides, from the Text of the constraint.'.
<!-- the command increment: compile and apps_compile are the
     parse-and-compile verbs — their reference is the reading-to-DEFS leg
     (NORMA carries it as the oracle; a host carries it in
     production), which is registration-edge work by the Stage-1 doctrine:
     text enters the system only at the boundary. test:catalog holds every
     catalogued operation to a lambda DEF or a registered row; these two
     resolve here.

     AND COMPILE LEAVES THIS LIST (compile has a
     lambda implementation with registrations for the db engine, and
     an empty slot for it is wrong). It was an empty slot exactly as
     the derivation above describes one: registrable, never registered, and
     therefore awaiting a driver -- a reference implementation that no host
     supplied and lambda did not carry. DEF(compile) carries it now, so
     test:catalog resolves compile against a lambda DEF like csdp and rmap,
     and the registration-edge work the note names is no longer the whole
     verb: it is the three calls declared at the end of this file, which are
     a directory listing, a file's bytes and a database engine. Stage-1 is
     unchanged -- text still enters only at the boundary -- but the boundary
     is those three and not the compiler standing on them.

     apps_compile stays: it is compile over a named app's directories, and
     nothing yet answers which directories those are from the store. -->
Operation 'apps_compile' is registrable.

<!-- The CSDP boundary class: the lambda
     defines csdp and rmap symbolically (alpha/fold over the design
     state — see the CSDP AS LAMBDA / RMAP AS LAMBDA sections of `arest`),
     and the three names below are the REGISTERED seams those defs apply
     through DEFS: elementarize is world->facts, the one non-computable
     step (Stage-1 doctrine: text->atom stays at the boundary);
     combine_judgment and accept_judgment are modeling judgments (entity
     combination; acceptance of computed subtype candidates). Everything
     else in the procedure — the population gate, uniqueness induction
     from example populations, mandatory derivation, the n-1
     elementarity gate, and both RMAP grouping rules — is lambda. -->
Operation 'csdp:elementarize' is registrable.
Operation 'csdp:combine_judgment' is registrable.
Operation 'csdp:accept_judgment' is registrable.

<!-- REGISTERED BY THE JS HOST, and clock and the crypt pair are added to the registrable
     list at the same time because they were filled without ever being declared fillable.
     Probed through Ev: an unresolved atom is empty, anything else resolved.
     What is left registrable and unregistered -- compile, apps_compile, and the three csdp
     seams -- is what `Operation awaits a driver` now derives, and those are the points a
     person or an llm drives by hand. -->
Operation 'clock' is registrable.
Operation 'crypt:encrypt' is registrable.
Operation 'crypt:decrypt' is registrable.
Operation 'crypt:genkey' is registrable.
Operation 'crypt:verify' is registrable.
Operation 'storage:engine' is registrable.

Operation 'synthesize' is registered.
Operation 'validate' is registered.
Operation 'clock' is registered.
Operation 'crypt:encrypt' is registered.
Operation 'crypt:decrypt' is registered.
Operation 'crypt:genkey' is registered.
Operation 'crypt:verify' is registered.
Operation 'storage:engine' is registered.

## Def 9 boundary rows

<!-- The registered surface as instance-fact
     verbalizations — Cor 5's enumerable boundary stated as readings. The
     lambda's manifest:origins computes the same boundary from the store by
     set arithmetic (form-aware functional-position walk); the checker mu
     holds the two against each other, and the delta report is the honest
     surface. The five SALVAGE primitives carry dom/cod transcribed from
     the quarry implementations (system:registered in the lambda is the
     same manifest as data); the base primitives carry dom/cod from
     Backus 11.2.3's own signatures. Functional FORMS (COMP, CONS, CONST,
     COND, ALPHA, INSERT, WHILE) are the mu's grammar per H1, not DEFS
     entries, so they carry no rows. Type Expression values are lexical
     FFP shape expressions in the SALVAGE naming style. -->

Function 'lex' has Definition Origin 'registered'.
Function 'lex' accepts Type Expression 'text'.
Function 'lex' yields Type Expression 'token-records'.
Function 'implode' has Definition Origin 'registered'.
Function 'implode' accepts Type Expression 'separator-and-words'.
Function 'implode' yields Type Expression 'text'.
Function 'escape_html' has Definition Origin 'compiled'.
Function 'escape_html' accepts Type Expression 'text'.
Function 'escape_html' yields Type Expression 'html-text'.
Function 'slug' has Definition Origin 'compiled'.
Function 'slug' accepts Type Expression 'text'.
Function 'slug' yields Type Expression 'identifier'.
Function 'strip_prefix' has Definition Origin 'compiled'.
Function 'strip_prefix' accepts Type Expression 'prefix-and-text'.
Function 'strip_prefix' yields Type Expression 'text'.

<!-- THE COMPILER'S I/O. DEF(compile) reads a directory,
     reads each reading in it and answers the schema; DEF(compile:schema)
     runs the DDL. Everything between those is lambda. These three are what is
     left, and they are registered because they are outside D: a directory
     listing and a file's bytes are not a function of the population, and a
     database engine is not a function at all. The rule below decides it --
     lambda defines no fs: or sql: cell and must not.

     THEY ARE TRUE ROWS, each registered and implemented: these three
     are in tools/js-runner/host.js's PRIMS beside clock and the crypt pair,
     and if that directory goes the binding goes with it and the compiler
     does not. Measured: DEF(compile) over metamodel answers all
     22 design-state cells identical to a carrier a host writes
     with its own readdir and readFile. -->
Function 'fs:dir' has Definition Origin 'registered'.
Function 'fs:dir' accepts Type Expression 'path'.
Function 'fs:dir' yields Type Expression 'name-list'.
Function 'fs:read' has Definition Origin 'registered'.
Function 'fs:read' accepts Type Expression 'path'.
Function 'fs:read' yields Type Expression 'text'.
<!-- AND A CARRIER IS READ AS CELLS. The in-place compile reads a
     store through the schema that wrote it, which is the last compile's
     carriers beside it. The host's reader of intersection source registers
     what it reads, so reading them that way would replace the schema the
     module holds; carrier:cells reads a carrier's text into its cells and
     registers nothing. -->
Function 'carrier:cells' has Definition Origin 'registered'.
Function 'carrier:cells' accepts Type Expression 'text'.
Function 'carrier:cells' yields Type Expression 'cell-list'.
<!-- AND WHAT THE COMPILE WRITES, AND THE ENGINE IT WRITES THROUGH.
     compile.js is deleted and the compile is lambda's address (compile:run),
     so writing its carriers is two more registered calls: fs:write, a text
     written whole at a path, and crypt:digest, the SHA-256 the compiled
     carrier's stamp is cut from. And storage is an interface now (coded
     to an interface, the sqlite implementation resolving from DEFS through
     it, which is inversion of control): lambda calls storage:schema,
     storage:resolve applies <storage:engine>:<operation>, and the js host
     registers storage:engine as sqlite and sqlite:exec as that engine's one
     call. sql:exec was that call under a name lambda used directly, and it is
     gone. The rule is unchanged: sqlite:schema is lambda's, so it is compiled;
     sqlite:exec and storage:engine are not, so they are registered. -->
Function 'fs:mkdir' has Definition Origin 'registered'.
Function 'fs:mkdir' accepts Type Expression 'path'.
Function 'fs:mkdir' yields Type Expression 'path'.
Function 'fs:write' has Definition Origin 'registered'.
Function 'fs:write' accepts Type Expression 'path-and-text'.
Function 'fs:write' yields Type Expression 'path'.
Function 'crypt:digest' has Definition Origin 'registered'.
Function 'crypt:digest' accepts Type Expression 'text'.
Function 'crypt:digest' yields Type Expression 'digest'.
Function 'text:base64' has Definition Origin 'registered'.
Function 'text:base64' accepts Type Expression 'text'.
Function 'text:base64' yields Type Expression 'text'.
<!-- AND A VALUE OF A PACKAGE'S .env, SEALED. The census reads a package's .env with every
     quoted value masked, and a value of an object type stored through a Function never reaches
     it: app:said names the value's place, and env:seal reads it there and answers it sealed
     under the host's key, as crypt:encrypt seals a value, with its iv drawn from the key and the
     value, so the store holds no plaintext and a store built again holds what it held. -->
Function 'env:seal' has Definition Origin 'registered'.
Function 'env:seal' accepts Type Expression 'path-offset-and-length'.
Function 'env:seal' yields Type Expression 'text'.
Function 'storage:engine' has Definition Origin 'registered'.
Function 'storage:engine' accepts Type Expression 'object'.
Function 'storage:engine' yields Type Expression 'identifier'.
Function 'sqlite:exec' has Definition Origin 'registered'.
Function 'sqlite:exec' accepts Type Expression 'path-and-sql'.
Function 'sqlite:exec' yields Type Expression 'path'.
<!-- AND THE STORE A COMPILE WRITES. `compile-store` writes
     out/store.db through storage:fresh, storage:schema, storage:meta,
     storage:put and storage:install, and the sqlite engine's definitions of
     them are lambda over three more of its calls: sqlite:run, one prepared
     statement run over a list of rows in one transaction, with # bound as
     NULL; sqlite:fresh, a build file cleared; sqlite:install, the build
     renamed into place, refused over an existing store. module:root is where
     the composition's lambda came from, which build.js stamps, so the store
     can record the identity of the module that will read it. -->
Function 'sqlite:run' has Definition Origin 'registered'.
Function 'sqlite:run' accepts Type Expression 'path-and-sql-and-rows'.
Function 'sqlite:run' yields Type Expression 'number'.
Function 'sqlite:fresh' has Definition Origin 'registered'.
Function 'sqlite:fresh' accepts Type Expression 'path'.
Function 'sqlite:fresh' yields Type Expression 'path'.
Function 'sqlite:install' has Definition Origin 'registered'.
Function 'sqlite:install' accepts Type Expression 'path-pair'.
Function 'sqlite:install' yields Type Expression 'path'.
Function 'module:root' has Definition Origin 'registered'.
Function 'module:root' accepts Type Expression 'object'.
Function 'module:root' yields Type Expression 'path'.
<!-- AND WHAT THE HOST LOADED. module:text is the lambda file's text as the host
     read it when it loaded its definitions, the same for the life of the
     process. A check's stamp digests it, so a store is stamped with the text
     that compiled it and not with a later read of the file; and a host with no
     file system registers it where a read of a file is not its to offer. -->
Function 'module:text' has Definition Origin 'registered'.
Function 'module:text' accepts Type Expression 'object'.
Function 'module:text' yields Type Expression 'text'.
<!-- AND A STORE THAT EXISTS, CHANGED IN PLACE. The compile
     changes a store that exists in place (compile:inplace) through seven more
     storage operations -- tables, columns, holds, rows, set_aside, fill,
     rewrite -- which the sqlite engine defines in lambda, and three more of
     its calls: sqlite:query, a statement run with its bound parameters that
     answers its rows as a start reads them, each value its text and NULL as
     #; sqlite:copy, a consistent copy of a
     store (VACUUM INTO); and sqlite:replace, the copy renamed into the
     store's place with the store it replaces kept beside it as .prior. -->
Function 'sqlite:query' has Definition Origin 'registered'.
Function 'sqlite:query' accepts Type Expression 'path-and-sql-and-parameters'.
Function 'sqlite:query' yields Type Expression 'rows'.
Function 'sqlite:copy' has Definition Origin 'registered'.
Function 'sqlite:copy' accepts Type Expression 'path-pair'.
Function 'sqlite:copy' yields Type Expression 'path'.
Function 'sqlite:replace' has Definition Origin 'registered'.
Function 'sqlite:replace' accepts Type Expression 'path-pair'.
Function 'sqlite:replace' yields Type Expression 'path'.
<!-- AND A DATABASE WITH NO FILE. sqlite:scratch runs
     a script in a database held in memory and answers a select over it as
     sqlite:query answers one, so a law runs the SQL lambda builds over
     literal rows (test:schema_stored) without a store on disk. -->
Function 'sqlite:scratch' has Definition Origin 'registered'.
Function 'sqlite:scratch' accepts Type Expression 'script-and-sql-and-parameters'.
Function 'sqlite:scratch' yields Type Expression 'rows'.
<!-- AND A WRITE IS ONE PROGRAM.
     sqlite:program runs the steps lambda builds -- each <kind, sql,
     parameters, guard>, the last two optional, the parameters bound and
     never spliced and # bound as NULL -- in order between one begin and one
     commit, in the store at the path or in a database with no file
     (:memory:): exec answers the rows it changed, put runs as exec does
     with each parameter bound as its text, # among them, rows the rows it reads,
     fix runs again until it changes nothing, and a refuse step that answers
     a row rolls the whole program back and answers <refused, its step, its
     rows>. A deny step answers its rows and the program runs on; a row any
     deny step answers rolls the program back and answers <denied, each
     <step, rows>>, so a refused write names every alethic violation
     (Def. 9: V is the union of each V_c), not only the first. A guard is a
     select, and the exec, rows, refuse or deny step it guards is asked only
     when the guard answers a row: speed only, since a select over an empty
     input answers no row. Otherwise it answers <committed, each step's
     answer>. An entity retract is one such program (retract:program), and
     a write's checks another (delta:wa4). -->
Function 'sqlite:program' has Definition Origin 'registered'.
Function 'sqlite:program' accepts Type Expression 'path-and-steps'.
Function 'sqlite:program' yields Type Expression 'program-answer'.
<!-- AND WHETHER ANOTHER CONNECTION MOVED THE STORE. A server keeps
     what it read of its store, and a row another connection commits is
     not among it. sqlite:data_version answers PRAGMA data_version of the
     store at the path, on a connection the host keeps for that alone, so
     the number moves exactly when another connection commits there; lambda
     decides whether the store moved (store:stale) and the host drops what
     it read. -->
Function 'sqlite:data_version' has Definition Origin 'registered'.
Function 'sqlite:data_version' accepts Type Expression 'path'.
Function 'sqlite:data_version' yields Type Expression 'number'.
<!-- AND A STORE'S IDENTITY, WHICH EVERY COMMIT MOVES. sqlite:commits answers the file change counter of a
     rollback-journal store's header as text, -1 where there is no file, and in WAL mode, where no commit moves it,
     a value that never repeats. sqlite:scratch_if runs a script that ends by taking the lock (begin immediate), reads
     the identity of a store while it holds it, through a handle opened before the lock and closed after it (closing a
     file on a POSIX system releases every lock the process holds on it), and runs the rest and its select only where the identity is the one
     given, else rolls back and answers #moved: a check puts its build in place so, never over a write it did not
     read (compile:mark_commits). sqlite:fresh takes the identity kept beside a build with the build. -->
Function 'sqlite:commits' has Definition Origin 'registered'.
Function 'sqlite:commits' accepts Type Expression 'path'.
Function 'sqlite:commits' yields Type Expression 'text'.
Function 'sqlite:scratch_if' has Definition Origin 'registered'.
Function 'sqlite:scratch_if' accepts Type Expression 'script-path-identity-script-sql-and-parameters'.
Function 'sqlite:scratch_if' yields Type Expression 'rows-or-moved'.
<!-- AND A VALUE THE READINGS STORE THROUGH A FUNCTION. The
     compile seals such values before it writes anything (compile:sealed), and
     the master key is the platform's to hold, never a value lambda holds:
     hook:seal is the host applying lambda's own hook:write under that key,
     answering only what hook:write made of the value, as the served path
     applies hook:read. crypt:keyed says whether the platform holds a key at
     all, so a compile with values to seal and no key refuses by name. -->
Function 'hook:seal' has Definition Origin 'registered'.
Function 'hook:seal' accepts Type Expression 'type-and-value-and-store'.
Function 'hook:seal' yields Type Expression 'text'.
Function 'crypt:keyed' has Definition Origin 'registered'.
Function 'crypt:keyed' accepts Type Expression 'object'.
Function 'crypt:keyed' yields Type Expression 'boolean'.

<!-- The boundary is only a query over P if every registered function has an
     origin fact. Enumerating the runners' registration tables against lambda's
     own DEF names found six that had none: three js-host primitives (chars,
     reverse, trans), two controls the web and wpf hosts register beyond the
     eight ui:renderers names (render:button, render:textbox), and the durable
     write itself. Origin-only, since at-most-one is the constraint and the
     signature facts follow when the manifest lands.

     The rule that decides which side a name falls on: a host name lambda does
     NOT define is registered; a host name lambda DOES define is a native twin
     (an acceleration, like the js host's FASTPRIMS for theta:member and
     friends) and stays compiled. Getting that backwards would make Eq 5's
     restriction meaningless by marking half of lambda as boundary. -->

Function 'chars' has Definition Origin 'registered'.
Function 'reverse' has Definition Origin 'registered'.
Function 'trans' has Definition Origin 'registered'.
Function 'store:append' has Definition Origin 'registered'.
Function 'render:button' has Definition Origin 'registered'.
Function 'render:textbox' has Definition Origin 'registered'.

<!-- The lambda prefix families declared as
     Domains — TENANTS of the base store (namespacing is tenancy:
     Backus 14.7, a cell whose contents is another entire store). Each
     family's definitions are cells within its tenant sub-store; the
     colon in theta:dedup denotes the fetch path, not a flat prefix. -->
Domain 'theta' has Description 'The adequate relational algebra of Codd 2.2 as lambda: projection, natural join, tie, restriction, and the set helpers they ride on.'.
Domain 'system' has Description 'The AST system layer as lambda: cell reflection, state machine rows, compiled-rule builders, scheduler classification, views, and render.'.
Domain 'ast' has Description 'Cells, fetch, store, and DefineIn per Backus 13.3.4 and 13.3.5.'.
Domain 'constraints' has Description 'The constraint family builders: uniqueness, mandatory, subset, equality, exclusion, value, frequency.'.
Domain 'csdp' has Description 'The Conceptual Schema Design Procedure as lambda: seven steps composed, three registered seams.'.
Domain 'rmap' has Description 'The relational map gives [table, columns, key columns] for each table, including absorbed roles and separate fact types. Takes no arguments. Use nav for the corresponding navigation patterns.'.
Domain 'manifest' has Description 'Def 9 origins computed from the store: the enumerable boundary as set arithmetic.'.
Domain 'test' has Description 'The tests of the kernel, in kernel.tests: gates are definitions the mu applies, never host code, and a law that executes needs no restatement.'.
Domain 'nav' has Description 'The navigation map gives [path pattern, table, kind] for each collection, item, role prefix and complete fact generated from the relational map. Takes no arguments. Use actions with [id] for an entity’s transitions.'.
Domain 'derive' has Description 'The fixpoint as lambda, semi-naive and stratified from birth: seven recipe forms (proj, join, joinon, sel, cmp, minus, count), each round bounded to the deltas, layers ordered so settled-required reads and positive feeders precede their readers, rule scope fixed by the sources the recipe names — never the whole population.'.
Domain 'induce' has Description 'Codd 2.3 as lambda: attempts to induce the redundancies, fallible by construction — candidate recipes generated under declared-signature filtering, gated by coverage and exactness, ranked by the standing judge; adoption stays a modeling judgment at the boundary.'.
Domain 'rules' has Description 'The metamodel star rules as executable data, complete: the defined/terminal/rooted/effective-initial family, both Mealy edges, all three reaches closures, the dependency graph, the bridge casts and belongs-to family, arity by count, Domain Change blocking and validity, Transition occurred at Timestamp — held to ten known answers by law and to Cor 6 by stratification.'.

Function 'csdp:elementarize' has Definition Origin 'registered'.
Function 'csdp:elementarize' accepts Type Expression 'familiar-examples'.
Function 'csdp:elementarize' yields Type Expression 'design-state'.
Function 'csdp:elementarize' has Description 'CSDP step 1: states the elementary facts that the text of the subject commits the store to.'.
Function 'csdp:combine_judgment' has Definition Origin 'registered'.
Function 'csdp:combine_judgment' accepts Type Expression 'design-state'.
Function 'csdp:combine_judgment' yields Type Expression 'design-state'.
Function 'csdp:combine_judgment' has Description 'CSDP step 3: states which object types are one entity and which roles they share.'.
Function 'csdp:accept_judgment' has Definition Origin 'registered'.
Function 'csdp:accept_judgment' accepts Type Expression 'candidates-and-design-state'.
Function 'csdp:accept_judgment' yields Type Expression 'design-state'.
Function 'csdp:accept_judgment' has Description 'CSDP step 6: states which of the subtype candidates computed by population inclusion are accepted.'.

Function 'id' has Definition Origin 'registered'.
Function 'id' accepts Type Expression 'object'.
Function 'id' yields Type Expression 'object'.
Function 'atom' has Definition Origin 'registered'.
Function 'atom' accepts Type Expression 'object'.
Function 'atom' yields Type Expression 'boolean'.
Function 'null' has Definition Origin 'registered'.
Function 'null' accepts Type Expression 'object'.
Function 'null' yields Type Expression 'boolean'.
Function 'not' has Definition Origin 'registered'.
Function 'not' accepts Type Expression 'boolean'.
Function 'not' yields Type Expression 'boolean'.
Function 'and' has Definition Origin 'registered'.
Function 'and' accepts Type Expression 'boolean-pair'.
Function 'and' yields Type Expression 'boolean'.
Function 'eq' has Definition Origin 'registered'.
Function 'eq' accepts Type Expression 'pair'.
Function 'eq' yields Type Expression 'boolean'.
Function 'length' has Definition Origin 'registered'.
Function 'length' accepts Type Expression 'sequence'.
Function 'length' yields Type Expression 'number'.
Function 'le' has Definition Origin 'registered'.
Function 'le' accepts Type Expression 'number-pair'.
Function 'le' yields Type Expression 'boolean'.
Function 'ge' has Definition Origin 'registered'.
Function 'ge' accepts Type Expression 'number-pair'.
Function 'ge' yields Type Expression 'boolean'.
Function 'gt' has Definition Origin 'registered'.
Function 'gt' accepts Type Expression 'number-pair'.
Function 'gt' yields Type Expression 'boolean'.
Function '+' has Definition Origin 'registered'.
Function '+' accepts Type Expression 'number-pair'.
Function '+' yields Type Expression 'number'.
Function 'tl' has Definition Origin 'registered'.
Function 'tl' accepts Type Expression 'sequence'.
Function 'tl' yields Type Expression 'sequence'.
Function 'apndl' has Definition Origin 'registered'.
Function 'apndl' accepts Type Expression 'element-and-sequence'.
Function 'apndl' yields Type Expression 'sequence'.
Function 'apndr' has Definition Origin 'registered'.
Function 'apndr' accepts Type Expression 'sequence-and-element'.
Function 'apndr' yields Type Expression 'sequence'.
Function 'distl' has Definition Origin 'registered'.
Function 'distl' accepts Type Expression 'element-and-sequence'.
Function 'distl' yields Type Expression 'pair-sequence'.
Function 'distr' has Definition Origin 'registered'.
Function 'distr' accepts Type Expression 'sequence-and-element'.
Function 'distr' yields Type Expression 'pair-sequence'.
Function 'cat' has Definition Origin 'registered'.
Function 'cat' accepts Type Expression 'sequence-pair'.
Function 'cat' yields Type Expression 'sequence'.
Function 'apply' has Definition Origin 'registered'.
Function 'apply' accepts Type Expression 'representation-and-object'.
Function 'apply' yields Type Expression 'object'.
Function '1r' has Definition Origin 'registered'.
Function '1r' accepts Type Expression 'sequence'.
Function '1r' yields Type Expression 'element'.
Function 'tlr' has Definition Origin 'registered'.
Function 'tlr' accepts Type Expression 'sequence'.
Function 'tlr' yields Type Expression 'sequence'.

<!-- The render surface (the registration rule: components
     register INTO DEFS, never a side table): each abstract control's
     realization is a registered definition a container supplies at its
     OnSetDefinitions moment, so the manifest's total walk computes these
     rows. The surface is the whole pairing table: every
     kind lambda can place is declared here, because ui:ctl_declared reads
     THIS population and test:paired asks a container whether it registers
     every control in it, and one of the layout engines declared below, and
     a shortfall is a window that dies on the first row naming a kind no
     container was asked to have.

     THE SURFACE IS THE IFACTR INTERFACE SET (the idealized
     controls are based on the MonoView and iFactr interfaces). Names
     of lambda's own do not serve: canvas, headerbar,
     titletext, backbtn, sep, itemrow, blocktext, numericfield,
     navigationfield and imagepicker are not iFactr interfaces, and four of
     them were the view's chrome, which iFactr carries as properties of the
     view (IView.Title, IHistoryEntry.BackLink, IListView.SeparatorColor) and
     every binding draws itself. Each name below is an interface a binding
     registers in its factory (iFactr-WPF WpfFactory.OnSetDefinitions):
     IListView, ISectionHeader, IGridCell, ILabel, IRichContentCell,
     ITextBox, IPasswordBox, ITextArea, IDatePicker, ITimePicker,
     ISelectList, ISwitch, ISlider, IImage, IButton, IMenu, IMenuButton,
     ISearchBox, IAlert, ITabView and ITabItem, lower-cased without its I.
     Sixteen are placed: their rows are <kind, x, y, w, h, properties>. Five
     are not: a menu, its buttons and a search box are properties of a view,
     a tab is its tab view's, and an alert is the answer's own, so their rows
     are <kind, properties>. IToolbar is not
     declared: iFactr gives a toolbar to ICanvasView alone, and no screen is
     a canvas view. -->
Function 'render:listview' has Definition Origin 'registered'.
Function 'render:listview' accepts Type Expression 'placed-row'.
Function 'render:listview' yields Type Expression 'widget'.
Function 'render:sectionheader' has Definition Origin 'registered'.
Function 'render:sectionheader' accepts Type Expression 'placed-row'.
Function 'render:sectionheader' yields Type Expression 'widget'.
Function 'render:gridcell' has Definition Origin 'registered'.
Function 'render:gridcell' accepts Type Expression 'placed-row'.
Function 'render:gridcell' yields Type Expression 'widget'.
Function 'render:label' has Definition Origin 'registered'.
Function 'render:label' accepts Type Expression 'placed-row'.
Function 'render:label' yields Type Expression 'widget'.
Function 'render:richcontentcell' has Definition Origin 'registered'.
Function 'render:richcontentcell' accepts Type Expression 'placed-row'.
Function 'render:richcontentcell' yields Type Expression 'widget'.
Function 'render:textbox' accepts Type Expression 'placed-row'.
Function 'render:textbox' yields Type Expression 'widget'.
Function 'render:passwordbox' has Definition Origin 'registered'.
Function 'render:passwordbox' accepts Type Expression 'placed-row'.
Function 'render:passwordbox' yields Type Expression 'widget'.
Function 'render:textarea' has Definition Origin 'registered'.
Function 'render:textarea' accepts Type Expression 'placed-row'.
Function 'render:textarea' yields Type Expression 'widget'.
Function 'render:datepicker' has Definition Origin 'registered'.
Function 'render:datepicker' accepts Type Expression 'placed-row'.
Function 'render:datepicker' yields Type Expression 'widget'.
Function 'render:timepicker' has Definition Origin 'registered'.
Function 'render:timepicker' accepts Type Expression 'placed-row'.
Function 'render:timepicker' yields Type Expression 'widget'.
Function 'render:selectlist' has Definition Origin 'registered'.
Function 'render:selectlist' accepts Type Expression 'placed-row'.
Function 'render:selectlist' yields Type Expression 'widget'.
Function 'render:switch' has Definition Origin 'registered'.
Function 'render:switch' accepts Type Expression 'placed-row'.
Function 'render:switch' yields Type Expression 'widget'.
Function 'render:slider' has Definition Origin 'registered'.
Function 'render:slider' accepts Type Expression 'placed-row'.
Function 'render:slider' yields Type Expression 'widget'.
Function 'render:image' has Definition Origin 'registered'.
Function 'render:image' accepts Type Expression 'placed-row'.
Function 'render:image' yields Type Expression 'widget'.
Function 'render:button' accepts Type Expression 'placed-row'.
Function 'render:button' yields Type Expression 'widget'.
Function 'render:menu' has Definition Origin 'registered'.
Function 'render:menu' accepts Type Expression 'property-row'.
Function 'render:menu' yields Type Expression 'widget'.
Function 'render:menubutton' has Definition Origin 'registered'.
Function 'render:menubutton' accepts Type Expression 'property-row'.
Function 'render:menubutton' yields Type Expression 'widget'.
Function 'render:searchbox' has Definition Origin 'registered'.
Function 'render:searchbox' accepts Type Expression 'property-row'.
Function 'render:searchbox' yields Type Expression 'widget'.
Function 'render:tabview' has Definition Origin 'registered'.
Function 'render:tabview' accepts Type Expression 'placed-row'.
Function 'render:tabview' yields Type Expression 'widget'.
Function 'render:tabitem' has Definition Origin 'registered'.
Function 'render:tabitem' accepts Type Expression 'property-row'.
Function 'render:tabitem' yields Type Expression 'widget'.
Function 'render:alert' has Definition Origin 'registered'.
Function 'render:alert' accepts Type Expression 'property-row'.
Function 'render:alert' yields Type Expression 'widget'.

<!-- AND THE LAYOUT ENGINE IS REGISTERED BESIDE THE WIDGETS. A platform is
     its paired controls plus the engine that lays them out (iFactr):
     render:html is the html engine, the function from a screen's placed
     rows to a document -- the view with the paired widgets inside it.
     The React container binds it. It is registered for the same reason
     every render: name is registered: lambda defines no cell of that name,
     so the body comes from the container that serves the platform, and the
     name falls on the boundary side of Eq 5's restriction. -->
Function 'render:html' has Definition Origin 'registered'.
Function 'render:html' accepts Type Expression 'placed-rows'.
Function 'render:html' yields Type Expression 'document'.

<!-- AND EACH PLATFORM REGISTERS ITS OWN. An engine is told
     from a control by what it accepts: placed-rows, the whole of a screen,
     where a control accepts one placed-row or one property-row. test:paired
     asks a container for every control and for one engine, its own, so the
     web container is not asked for the Swing engine nor the Swing container
     for the web's; a container with no engine is refused, and ui:unpaired
     names the engines, any one of which pairs it. render:swing is the Java
     container's, render:wpf the WPF container's and render:slint the Slint
     surface's (engine/os): each draws a screen's placed rows
     as its platform's own widgets, where render:html writes a document. -->
Function 'render:swing' has Definition Origin 'registered'.
Function 'render:swing' accepts Type Expression 'placed-rows'.
Function 'render:swing' yields Type Expression 'screen'.
Function 'render:wpf' has Definition Origin 'registered'.
Function 'render:wpf' accepts Type Expression 'placed-rows'.
Function 'render:wpf' yields Type Expression 'screen'.
Function 'render:slint' has Definition Origin 'registered'.
Function 'render:slint' accepts Type Expression 'placed-rows'.
Function 'render:slint' yields Type Expression 'screen'.

<!-- The storage surface (the emit rule: recording is
     storage registration; the byte form is lambda, so a worthy driver
     holds nothing but the platform's one durable write). ntoa and
     quote_str sit at the registered boundary beside lex and
     escape_html. (store:append WAS listed here as the effect verb and is
     gone: Backus 13.3.4 defines store in the ALGEBRA --
     down-arrow-n = pair -> (push n).[1, (pop n).2] over apndl/tl/eq/length --
     and lambda already carries it as ast:Store/ast:Pop/ast:Purge. No host ever
     implemented store:append and nothing but the now-deleted store:effects
     named it, so it was a false row in the enumerable boundary: Cor 6 is
     meant to be the honest list of where unverified computation enters, and
     it claimed a host capability that did not exist.) Enumerable through
     the lambda's store:effects the way render:* is through
     ui:renderers. -->
Function '*' has Definition Origin 'registered'.
Function '*' accepts Type Expression 'number-pair'.
Function '*' yields Type Expression 'number'.
Function '/' has Definition Origin 'registered'.
Function '/' accepts Type Expression 'number-pair'.
Function '/' yields Type Expression 'number'.

<!-- The decimal surface. `*` above is exact decimal
     multiplication and `/` exact truncation toward zero; neither lands a
     product back in the scale its column declares, because DECIMAL(p1,s1) x
     DECIMAL(p2,s2) is DECIMAL(p1+p2, s1+s2). round<x, s> is that total map
     from the wider domain into DECIMAL(., s) -- half away from zero, which
     is what Abstract SQL Type DECIMAL means by ROUND in Postgres numeric,
     MySQL, Oracle and SQL Server, so a store and the SQL it projects agree.
     Half-even is a DIFFERENT function and would be another row here, never a
     mode flag. A negative scale rounds to tens and hundreds, so the operand
     is a number-pair like every other arithmetic row.

     A HOST'S NUMBERS ARE 64-BIT INTEGERS, at least largeInteger's domain
     (core.md), and a decimal is lambda's own <decimal, mantissa, scale>
     (dec:round), so round over a host number has scale 0: round<x, s> is x
     for s >= 0 and x to the nearest 10^-s otherwise. The Java host
     registers it (tools/java-runner/Registrations.java). This row is the
     declaration of record; design-state carries it once the oracle runs
     again, and until then the store simply does not mention round -- which
     test:origins_match permits, since the store's registered set need only be
     a SUBSET of the manifest's, not equal to it. -->
Function 'round' has Definition Origin 'registered'.
Function 'round' accepts Type Expression 'number-pair'.
Function 'round' yields Type Expression 'number'.
Function 'ntoa' has Definition Origin 'compiled'.
Function 'ntoa' accepts Type Expression 'number'.
Function 'ntoa' yields Type Expression 'text'.
Function 'quote_str' has Definition Origin 'compiled'.
Function 'quote_str' accepts Type Expression 'text'.
Function 'quote_str' yields Type Expression 'text'.
Function 'clock' has Definition Origin 'registered'.
Function 'clock' accepts Type Expression 'sequence'.
Function 'clock' yields Type Expression 'text'.

<!-- The encryption surface (the hooks rule: don't assume
     encryption is just there - the core carries the named seam, a host
     registers real platform crypto only when a domain's data types
     demand it, and an unregistered hook refuses loudly through the mu).
     Enumerable via the lambda's crypt:effects, the store:effects
     pattern. -->
Function 'crypt:encrypt' has Definition Origin 'registered'.
Function 'crypt:encrypt' accepts Type Expression 'key-and-text'.
Function 'crypt:encrypt' yields Type Expression 'ciphertext'.
Function 'crypt:decrypt' has Definition Origin 'registered'.
Function 'crypt:decrypt' accepts Type Expression 'key-and-ciphertext'.
Function 'crypt:decrypt' yields Type Expression 'text'.
Function 'crypt:encrypt' is inverted by Function 'crypt:decrypt'.
Function 'crypt:decrypt' is inverted by Function 'crypt:encrypt'.

<!-- AND THE KEY THOSE TWO TAKE HAS TO COME FROM SOMEWHERE (a method
     that generates a key, invoked through the MCP).
     Not lambda: Def 3 admits only a deterministic,
     side-effect-free total function, and a key consumes entropy and answers
     differently every call. Registered, then, in the boundary Cor 8 enumerates
     -- and the host already HAS the entropy, since randomBytes makes
     crypt:encrypt's iv. Naming it here is the difference between a boundary
     that lists where unverified computation enters and one that omits the step
     that mints the secret everything else depends on.

     IT YIELDS A FINGERPRINT, NOT A KEY, and that is what makes it safe to put
     on the MCP surface at all. An answer is transcript. core.md already
     rules the key "cannot live in the store it protects"; the reply is the same
     argument. So the yielded Type Expression is a truncated digest -- enough to
     tell two keys apart, useless for decrypting -- and the key itself reaches
     .env and nothing else. It refuses rather than overwriting, on an active
     environment key or one already in the file, because a second key silently
     orphans every ciphertext made under the first. -->
Function 'crypt:genkey' has Definition Origin 'registered'.
Function 'crypt:genkey' accepts Type Expression 'env-path'.
Function 'crypt:genkey' yields Type Expression 'key-fingerprint'.

<!-- AND WHETHER A SIGNATURE IS A TEXT'S, which a public key decides and no
     secret does. It answers T or F, and is bottom for an algorithm the host
     does not know. RS256 and ES256 are known, by the names RFC 7518 gives
     them. The key is one JSON Web Key as its issuer serves it, and the
     signature is in base64url, so both are taken as a signed token has them.
     A malformed signature is not the text's, and neither is one under a key
     that the algorithm does not take: an RSA key of 2048 to 8192 bits, or
     one on P-256.

     THE REST OF A TOKEN IS NOT THE HOST'S. Which part of it is signed, which
     key its kid names, for whom it was issued, by whom and until when are
     facts that rules decide on. The algorithm is the caller's to choose, not
     the token's to say. -->
Function 'crypt:verify' has Definition Origin 'registered'.
Function 'crypt:verify' accepts Type Expression 'algorithm-key-text-and-signature'.
Function 'crypt:verify' yields Type Expression 'boolean'.
