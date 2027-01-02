# Resolution Registry Catalog

<!-- The operations that a host may answer itself. What each means is the lambda that carries its name, or for a verb
     the program that the census writes for it. A host's own version adds nothing where the two are proved equal (AREST,
     Closure and the Enumerable Boundary), and one switch leaves every operation to its lambda (AREST_NO_OVERRIDE), so
     that the two are compared. Which of them a host answers itself is the host's to say (tools/java-runner/
     Overrides.java), and tools/thin-hosts.py checks that this catalog has each. -->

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

<!-- `Operation is registrable` says that a host may fill the seam, and `Operation is registered` that one has. What
     awaits a driver follows: the seams that a person or an LLM fills by hand. The list is stored (`**`), so it can be
     read from the tables, and nobody can enter one, since it only follows from the other two. -->
** Operation awaits a driver iff that Operation is registrable and it is not true that that Operation is registered.

## The catalog

<!-- Definitions of lambda/base. -->
Operation 'CONS' is overridable.
Operation 'CONST' is overridable.
Operation 'theta:NatJoin' is overridable.
Operation 'theta:append_phi' is overridable.
Operation 'theta:flatten' is overridable.
Operation 'theta:join_combine' is overridable.
Operation 'theta:member' is overridable.
Operation 'theta:dedup' is overridable.
Operation 'theta:at_key' is overridable.
Operation 'theta:keyed' is overridable.
Operation 'rmap:vtext' is overridable.
Operation 'rmap:msort' is overridable.
Operation 'rmap:runs' is overridable.
Operation 'csdp' is overridable.

<!-- Verbs. -->
Operation 'rmap' is overridable.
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
Operation 'compile' is overridable.
Operation 'propose' is overridable.
Operation 'ask' is overridable.

<!-- What each verb takes and answers, and what it is for. The Type Expression says the shape of its operand, and the
     Description, which a client reads, what goes in its args. rmap, nav and derive are each a Domain of the catalog
     below too, so the Description of that Domain is theirs. -->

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
<!-- The transitions are those of one entity (AREST, Theorem 2), so actions takes its name beside the cells. -->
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
Function 'propose' accepts Type Expression 'name-and-store'.
Function 'propose' yields Type Expression 'descriptor-list'.
Function 'propose' has Description 'Without arguments, answers every fact type descriptor, sorted by name: the fact type, its players and its uniqueness and mandatory roles. Give [factType] for what the facts held of it show instead: the smallest sets of roles on which no two of them agree, the roles that every known instance of their player plays, and the number of those facts. Use ask with a fact type for its rows.'.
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
Function 'explain' has Description 'What would explain this? Give [observed facts], each a fact type and one value for each of its roles, in role order: args: [[[factType, value, ...], ...]]. Works back through the rules to the events each can follow from, and judges each set of events as a write is judged, with the observed facts left out, so none follows from itself. Answers ["explains", events, observed facts that follow, what else follows, inferences, obligations broken] for each set that is consistent, those that explain everything first, then ["nothing explains", facts]. An inference is [facts, rule, fact]: the facts hold and the rule holds, so the fact it concludes from them holds, "p, therefore q". The inferences lead from each observed fact down to facts that were entered. An obligation broken is [its sentence, the facts that break it], as a write warns of it. Give [observed facts, events] to judge those events alone, which answers ["is inconsistent", events, violations] where a constraint refuses them. Stores nothing.'.
Function 'say' accepts Type Expression 'arguments-and-populations'.
Function 'say' yields Type Expression 'rows'.
Function 'say' has Description 'Give [factType, row] with values in primary role order. Answers [reading id, sentence parts] for the primary and each alternate reading of that fact. A wrong arity or unknown fact type answers []. Calls assert nothing.'.
Function 'describe' accepts Type Expression 'name-and-cells'.
Function 'describe' yields Type Expression 'declaration-and-links'.
Function 'describe' has Description 'Give [""] to list links to stored fact type declarations. Give [factType] for its roles and players, readings with their text and primary flags, role positions, numbered constraint spans, negated steps, value ranges, types, modalities and derivation mode. Follow consequences with example facts to preview a rule. Each pair holds a relation name and its rows. The links pair holds [verb, args] calls. Positions count from one within a reading. A span names the same role in every reading. An unknown name answers [].'.
Function 'ask' accepts Type Expression 'arguments-and-populations'.
Function 'ask' yields Type Expression 'filtered-population'.
Function 'ask' has Description 'Answers the populations that pass every test, each a fact type with its rows. args: [[[1, factType]]] answers that fact type with its rows; a test [i, value] keeps a population whose part i (1 the name, 2 the rows) equals value. Tests that name no fact type are answered what cells answers.'.
<!-- A recipe is answered by the store: it is one SELECT over the places its populations are stored in. -->
Function 'query' accepts Type Expression 'recipe-and-populations'.
Function 'query' yields Type Expression 'rows'.
Function 'query' has Description 'Answers the rows of one recipe over the fact type populations, as a set. args: [recipe], or [question]: a question in the words of the readings that ends in a question mark, each what a column of the answer, as in: what Customer placed some Order? A recipe is a list whose first element names its form; a src is a fact type name or a nested recipe, nested at most twelve deep, and columns count from 1, up to 16. ["sel", src, col, value]: the rows whose column col equals value. ["starts", src, col, prefix]: the rows whose column col starts with prefix. ["contains", src, col, text]: the rows whose column col contains text. ["startscol", src, i, j] and ["containscol", src, i, j]: the rows whose column i starts with column j, or contains it. ["cmp", src, i, j]: the rows whose column i is less than column j. ["proj", src, [cols]]: those columns, in that order. ["join", G, H, [cols]]: the rows where column 2 of G equals column 1 of H, each the columns of G and then those of H after its first. ["joinon", L, R, [[i, j], ...], [cols]]: the rows where column i of L equals column j of R for every pair, each the columns of L and then those of R; an empty list of pairs is the cross product. ["minus", L, R]: the rows of L that are not rows of R. ["count", src, col]: one row per value of that column, with the number of rows holding it. ["sum", src, col, over]: one row per value of col, with the sum of column over across its rows. ["min", src, col, over] and ["max", src, col, over]: one row per value of col, with the least or the greatest of column over across its rows. ["pairwith", src, value]: each row with value appended. ["flat", src]: each row with its first column, itself a tuple, spliced into its components.'.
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
Function 'verbalize' has Description 'Says one constraint in the sentence of the readings that gives it, the one a violation of it is answered with. args: [constraint], the name that its facts are entered under, as describe and query answer it.'.
Function 'tutor' accepts Type Expression 'name-and-cells'.
Function 'tutor' yields Type Expression 'tutorial-text'.
Function 'tutor' has Description 'Teaches one FORML 2 verbalization pattern: its form, an example and a note. args: [pattern name]; a name that is no pattern answers the list of pattern names.'.
<!-- The verbs that write. Each is one step: the facts that come and those that go are derived from, judged together, and
     all of them are in the store after it or none is (AREST, Theorem 1). create enters one entity with its facts, since
     an entity with mandatory roles can only be said whole. assert enters a list of facts, each that is held already left
     out, so that a page that is read twice enters nothing the second time. replace gives one fact another value, where
     a second one beside it would break a uniqueness. retract takes back one fact, or an entity with every fact it plays a
     role in. It takes no other entity with it: where the readings make a role toward it mandatory, the step is
     refused and names that role. -->
Function 'create' accepts Type Expression 'row-and-cells'.
Function 'create' yields Type Expression 'outcome-and-store'.
Function 'create' has Description 'Creates one entity with its facts in one step, validated once. args: [row], an object pairing the collection with the new id and then each fact type with its value, as {"Function": "f-1", "FunctionHasName": "a name"}. An empty id is the next number where the reference value of the collection has the data type autoCounter. Answers the outcome and its violations.'.
Function 'replace' accepts Type Expression 'row-and-cells'.
Function 'replace' yields Type Expression 'outcome-and-store'.
Function 'replace' has Description 'Replaces one fact in one step. args: [row], the collection with the id and exactly one fact type with its new value, as {"Function": "f-1", "FunctionHasName": "a new name"}.'.
Function 'retract' accepts Type Expression 'row-and-cells'.
Function 'retract' yields Type Expression 'outcome-and-store'.
Function 'retract' has Description 'Retracts one fact, an entity whole, or many entities whole. args: [row], the collection with the id and one fact type with the value to remove, as {"Function": "f-1", "FunctionHasName": "a name"}, or [sentence, ...] with each fact in the words of the readings; the collection and the id alone retract every fact the entity plays a role in, with what cannot stand without it; the collection and a query recipe in place of the id, as {"Observation": ["minus", ["proj", ["sel", "ObjectTypeInstanceIsInstanceOfObjectType", 2, "Observation"], [1]], ["proj", "ObservationIsOfFact", [1]]]}, the recipe language of query, retract whole every entity whose id is the first column of a row it answers, in one step validated once; a recipe that answers no rows retracts nothing and says so.'.
Function 'assert' accepts Type Expression 'row-and-cells'.
Function 'assert' yields Type Expression 'outcome-and-store'.
Function 'assert' has Description 'Asserts a list of facts in one step, validated once, each a fact type and one value for each of its roles, in role order. args: [[[factType, value, ...], ...]], or [sentence, ...] with each fact in the words of the readings, as in: Order ''o-1'' is shipped. A fact already held is not asserted again. Answers committed, committed_with_violations or refused, how many facts were new and how many already held, and the violations whose subject is a value these facts name; a refused write answers the alethic violations that refuse it.'.

<!-- What a person or a model has to judge is asked for with drive: of a seam that awaits a driver, over one subject. The
     answer is entered as facts beside the Completion that gave it, so that it can be looked up and contradicted. The Type
     Expression tells a host that it has to fetch a completion before the verb can be answered. -->
Operation 'drive' is overridable.
Function 'drive' accepts Type Expression 'completion-and-cells'.
Function 'drive' yields Type Expression 'outcome-and-store'.
Function 'drive' has Description 'Drives a judgment seam. args: [{"operation": name, "subject": id}] answers the question the store asks about the subject and writes nothing; [{"operation": name, "subject": id, "facts": answer, "completion": id, "input": the question, "output": the answer as given, "at": time}] asserts the answer's rows with the Completion that produced them, committed or refused as any write.'.
<!-- A Source is read with sync, through its Connector. Without a page it answers the request to make: the method, the
     address and the parameters that the readings declare, or that it is not needed. With a page, the answer that the host
     fetched, it enters the facts of that page in one step and answers what came, what was held, what is broken and the
     cursor of the next page. The Type Expression tells a host to fetch that answer first. -->
Operation 'sync' is overridable.
Function 'sync' accepts Type Expression 'response-and-cells'.
Function 'sync' yields Type Expression 'outcome-and-store'.
Function 'sync' has Description 'Reads a Source through its Connector and asserts what each page yields, one step per page, until no page follows or sixteen are read. args: [source] or [[source, {key: value}]], the bindings filling the parameters the Connector declares; a driver passes back the page it fetched as [source, {key: value}, [parameter, cursor], page]. Answers each page: the address it came from, what it asserted or its violations, whether more follow and the cursor they follow from; then, where more follow than one call reads, the cursor a call goes on from. A connection that declares no live Send Mode answers the request it would send, and a Fetcher that is not registered answers the request for its driver; a Source read only while a fact type holds answers committed and needed F, reading nothing, while none of it does (one the store does not declare counts as holding, and a request missing a binding is refused first).'.
<!-- A fact that triggers a Transition moves an instance only where the Transition leads from the Status it is in and its
     guards hold then. One that came before its time stays a fact and moves nothing later by itself. replay is for a
     person to state it again. -->
Operation 'replay' is overridable.
Function 'replay' accepts Type Expression 'row-and-cells'.
Function 'replay' yields Type Expression 'outcome-and-store'.
Function 'replay' has Description 'States again the facts that trigger a Transition of an instance and have not moved it, such as one that came before its time, in one step that is judged as any write is. args: [instance] or [[instance, ...]].'.

<!-- What a host may fill with a function of its own. What one has filled is said further down, and the difference awaits
     a driver. synthesize and validate have a definition too, which answers where no host fills them. -->
Operation 'synthesize' is registrable.
Operation 'validate' is registrable.
<!-- The judge of a constraint that no predicate decides. It has no definition, so a host or a person is the only one that
     can answer it. -->
Operation 'llm:validate_judge' is registrable.
Function 'llm:validate_judge' has Definition Origin 'registered'.
Function 'llm:validate_judge' accepts Type Expression 'descriptor-list'.
Function 'llm:validate_judge' yields Type Expression 'violation-list'.
Function 'llm:validate_judge' has Description 'Judges which instances violate a constraint that no predicate decides, from the Text of the constraint.'.
<!-- A package is a directory on the machine, so the operation that compiles one is a host's. -->
Operation 'apps_compile' is registrable.

<!-- The three judgments of the design procedure (csdp.md). Which elementary facts a text states, which object types are one
     entity and which computed subtypes are accepted is not computable. Every other step of it is a definition. -->
Operation 'csdp:elementarize' is registrable.
Operation 'csdp:combine_judgment' is registrable.
Operation 'csdp:accept_judgment' is registrable.

<!-- What every host fills. -->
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

<!-- Where the program ends. Each function that a host registers is said here with what it takes and answers, so the places
     where something outside the definitions enters are a population that can be asked for (AREST, Closure and the
     Enumerable Boundary). The functions of the algebra have the operands that Backus gives them (11.2.3). His functional
     forms are applied by the evaluator and name no definition, so they have no row. -->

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

<!-- A directory, the bytes of a file and a database are outside the store, so they are reached by registered functions. -->
Function 'fs:dir' has Definition Origin 'registered'.
Function 'fs:dir' accepts Type Expression 'path'.
Function 'fs:dir' yields Type Expression 'name-list'.
Function 'fs:read' has Definition Origin 'registered'.
Function 'fs:read' accepts Type Expression 'path'.
Function 'fs:read' yields Type Expression 'text'.
<!-- The cells of a program's text, without one of them being registered. -->
Function 'carrier:cells' has Definition Origin 'registered'.
Function 'carrier:cells' accepts Type Expression 'text'.
Function 'carrier:cells' yields Type Expression 'cell-list'.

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
<!-- A value of a package's .env is read by the host alone. The census sees each quoted one masked and names its place, and
     env:seal answers the value there sealed under the host's key. The seal is the same each time, so a store that is built
     again holds what it held. -->
Function 'env:seal' has Definition Origin 'registered'.
Function 'env:seal' accepts Type Expression 'path-offset-and-length'.
Function 'env:seal' yields Type Expression 'text'.
Function 'storage:engine' has Definition Origin 'registered'.
Function 'storage:engine' accepts Type Expression 'object'.
Function 'storage:engine' yields Type Expression 'identifier'.
Function 'sqlite:exec' has Definition Origin 'registered'.
Function 'sqlite:exec' accepts Type Expression 'path-and-sql'.
Function 'sqlite:exec' yields Type Expression 'path'.
<!-- A statement run over a list of rows in one transaction, a build begun, and a build put in its place, which is refused
     where a store stands there. # is the value that is not there, NULL in the store. -->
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
<!-- The text of the definitions as the host read it when it started. -->
Function 'module:text' has Definition Origin 'registered'.
Function 'module:text' accepts Type Expression 'object'.
Function 'module:text' yields Type Expression 'text'.
<!-- A statement's rows, each value as text and NULL as #; a consistent copy of a store; and a copy put in the place of its
     store, which is kept beside it. -->
Function 'sqlite:query' has Definition Origin 'registered'.
Function 'sqlite:query' accepts Type Expression 'path-and-sql-and-parameters'.
Function 'sqlite:query' yields Type Expression 'rows'.
Function 'sqlite:copy' has Definition Origin 'registered'.
Function 'sqlite:copy' accepts Type Expression 'path-pair'.
Function 'sqlite:copy' yields Type Expression 'path'.
Function 'sqlite:replace' has Definition Origin 'registered'.
Function 'sqlite:replace' accepts Type Expression 'path-pair'.
Function 'sqlite:replace' yields Type Expression 'path'.
<!-- The same over a database in memory that a script makes first. -->
Function 'sqlite:scratch' has Definition Origin 'registered'.
Function 'sqlite:scratch' accepts Type Expression 'script-and-sql-and-parameters'.
Function 'sqlite:scratch' yields Type Expression 'rows'.
<!-- A write is one program: steps that are run in order between one begin and one commit, each <kind, sql, parameters,
     guard, fact type>, the last for whoever watches the store. exec and put change rows, rows reads them, fix runs
     until it changes nothing. refuse ends the program and undoes it where it answers a row. deny lets it run on, so
     that each constraint that is broken is named, and undoes it at the end. A guard is a select, and its step is run
     only where that answers a row. The parameters are bound, never written into the statement. The answer is
     <committed, what each step answered>, <refused, step, rows> or <denied, each <step, rows>>. -->
Function 'sqlite:program' has Definition Origin 'registered'.
Function 'sqlite:program' accepts Type Expression 'path-and-steps'.
Function 'sqlite:program' yields Type Expression 'program-answer'.
<!-- A number that moves when another process has written to the store, so that a host drops what it read of it. -->
Function 'sqlite:data_version' has Definition Origin 'registered'.
Function 'sqlite:data_version' accepts Type Expression 'path'.
Function 'sqlite:data_version' yields Type Expression 'number'.
<!-- The identity of a store, which every commit moves, as text. sqlite:scratch_if begins its script under the store's lock
     and goes on only where the store still has the identity it is given, else it answers #moved: a check puts its build in
     place so, and never over a write that it did not read. -->
Function 'sqlite:commits' has Definition Origin 'registered'.
Function 'sqlite:commits' accepts Type Expression 'path'.
Function 'sqlite:commits' yields Type Expression 'text'.
Function 'sqlite:scratch_if' has Definition Origin 'registered'.
Function 'sqlite:scratch_if' accepts Type Expression 'script-path-identity-script-sql-and-parameters'.
Function 'sqlite:scratch_if' yields Type Expression 'rows-or-moved'.
<!-- A value that the readings store through a Function is sealed under the host's key, which no definition is given, and
     crypt:keyed says whether the host has one. -->
Function 'hook:seal' has Definition Origin 'registered'.
Function 'hook:seal' accepts Type Expression 'type-and-value-and-store'.
Function 'hook:seal' yields Type Expression 'text'.
Function 'crypt:keyed' has Definition Origin 'registered'.
Function 'crypt:keyed' accepts Type Expression 'object'.
Function 'crypt:keyed' yields Type Expression 'boolean'.

<!-- Every function that a host registers has its origin here, so what runs outside lambda is a query over the store. A
     name that lambda defines is not registered but compiled, whether or not a host overrides it. -->

Function 'chars' has Definition Origin 'registered'.
Function 'chars' accepts Type Expression 'text'.
Function 'chars' yields Type Expression 'sequence'.
Function 'reverse' has Definition Origin 'registered'.
Function 'reverse' accepts Type Expression 'sequence'.
Function 'reverse' yields Type Expression 'sequence'.
Function 'trans' has Definition Origin 'registered'.
Function 'trans' accepts Type Expression 'sequence'.
Function 'trans' yields Type Expression 'sequence'.
Function 'render:button' has Definition Origin 'registered'.
Function 'render:textbox' has Definition Origin 'registered'.

<!-- The families of the definitions, each a Domain: theta:dedup is the definition dedup of the Domain theta (core.md,
     Function has Local Name). -->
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
Function 'lt' has Definition Origin 'registered'.
Function 'lt' accepts Type Expression 'number-pair'.
Function 'lt' yields Type Expression 'boolean'.
Function '+' has Definition Origin 'registered'.
Function '+' accepts Type Expression 'number-pair'.
Function '+' yields Type Expression 'number'.
Function '-' has Definition Origin 'registered'.
Function '-' accepts Type Expression 'number-pair'.
Function '-' yields Type Expression 'number'.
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

<!-- The controls of a screen. A container registers each of them, and asks for every one that is said here, so that no
     screen names a kind that its container does not draw. They are the interfaces of iFactr and MonoView, in small
     letters and without the I: IListView, ISectionHeader, IGridCell, ILabel, IRichContentCell, ITextBox, IPasswordBox,
     ITextArea, IDatePicker, ITimePicker, ISelectList, ISwitch, ISlider, IImage, IButton, IMenu, IMenuButton, ISearchBox,
     IAlert, ITabView and ITabItem. Sixteen of them are placed: <kind, x, y, w, h, properties>. Five are not, since a menu,
     its buttons and a search box are properties of a view, a tab is its tab view's and an alert the answer's: <kind,
     properties>. -->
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

<!-- And the engine that lays a screen out. It takes all the placed rows of a screen, and a container has one. The web's
     answers a document. -->
Function 'render:html' has Definition Origin 'registered'.
Function 'render:html' accepts Type Expression 'placed-rows'.
Function 'render:html' yields Type Expression 'document'.

<!-- Those of Swing, of WPF and of Slint draw the rows with the controls of their platform. -->
Function 'render:swing' has Definition Origin 'registered'.
Function 'render:swing' accepts Type Expression 'placed-rows'.
Function 'render:swing' yields Type Expression 'screen'.
Function 'render:wpf' has Definition Origin 'registered'.
Function 'render:wpf' accepts Type Expression 'placed-rows'.
Function 'render:wpf' yields Type Expression 'screen'.
Function 'render:slint' has Definition Origin 'registered'.
Function 'render:slint' accepts Type Expression 'placed-rows'.
Function 'render:slint' yields Type Expression 'screen'.

<!-- Numbers. * is exact, and / is exact and cut off toward zero. -->
Function '*' has Definition Origin 'registered'.
Function '*' accepts Type Expression 'number-pair'.
Function '*' yields Type Expression 'number'.
Function '/' has Definition Origin 'registered'.
Function '/' accepts Type Expression 'number-pair'.
Function '/' yields Type Expression 'number'.

<!-- round<x, s> is the number of scale s nearest to x, and the one away from zero where two are as near, as ROUND is in
     PostgreSQL, MySQL, Oracle and SQL Server. So a value that a rule rounds is the one that the store's SQL rounds. -->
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

<!-- Encryption. A host that has no such function or no key refuses, and says so. -->
Function 'crypt:encrypt' has Definition Origin 'registered'.
Function 'crypt:encrypt' accepts Type Expression 'key-and-text'.
Function 'crypt:encrypt' yields Type Expression 'ciphertext'.
Function 'crypt:decrypt' has Definition Origin 'registered'.
Function 'crypt:decrypt' accepts Type Expression 'key-and-ciphertext'.
Function 'crypt:decrypt' yields Type Expression 'text'.
Function 'crypt:encrypt' is inverted by Function 'crypt:decrypt'.
Function 'crypt:decrypt' is inverted by Function 'crypt:encrypt'.

<!-- A new key is random, so no definition makes one. It is written to the package's .env and nowhere else, and is never
     written over one that is there, since what was sealed under that one could not be read any more. The answer is a
     short digest: it tells two keys apart and opens nothing. -->
Function 'crypt:genkey' has Definition Origin 'registered'.
Function 'crypt:genkey' accepts Type Expression 'env-path'.
Function 'crypt:genkey' yields Type Expression 'key-fingerprint'.

<!-- Whether a signature is that of a text under a public key, given as a JSON Web Key and in base64url, as a signed token
     has them. RS256 and ES256 are known, with the names of RFC 7518 and an RSA key of 2048 to 8192 bits or one on P-256.
     Which part of a token is signed, by whom, for whom and until when are facts that rules decide on, and the algorithm is
     the caller's to choose, not the token's to say. -->
Function 'crypt:verify' has Definition Origin 'registered'.
Function 'crypt:verify' accepts Type Expression 'algorithm-key-text-and-signature'.
Function 'crypt:verify' yields Type Expression 'boolean'.
