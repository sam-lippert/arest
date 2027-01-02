# MCP verbs

An agent works with an app through MCP (the Model Context Protocol). The tools a server lists are the verbs of the compiled app, each with a description that the app's own store holds. The descriptions are written as facts in [metamodel/resolution.md](../metamodel/resolution.md), so `tools/list` always describes the app it comes from, and this chapter only gives the overview.

The answers below come from the example app in [tools/lean-host/examples/desk](../tools/lean-host/examples/desk), a small support desk.

## Configuration

`Router` is one MCP connection for every app that the registry names. Build the census and the Java classes first, as [tools/java-runner/README.md](../tools/java-runner/README.md) says.

```json
{
  "mcpServers": {
    "arest": {
      "command": "java",
      "args": ["-Xss512m", "-cp", "<arest>/tools/java-runner;<arest>/tools/lib/sqlite-jdbc.jar;<arest>/tools/lib/slf4j-api.jar", "Router"]
    }
  }
}
```

On Unix, separate the classpath with colons. Every verb then takes `app`, the name of the app to ask, beside its own `args`. An app may also be served by another server: the registry then gives its URL in place of a package and a store, and the router passes each call on with the caller's credential ([An app of another server](../tools/java-runner/README.md#an-app-of-another-server)). To serve a single compiled app without the router, run `Host <store directory>` in its place, or one of the hosts in JavaScript, C# or Rust. A verb then takes only `args`.

### An app within an app

A cell of a store may hold another entire store, with cells of its own. To give an app such a cell, state it: `assert [["DomainIsContainedInDomain", "north", "orders"]]`, where `orders` is the Domain of the app. From then on a call that names the cell beside its app is asked of that store: `{ "name": "query", "arguments": { "app": "orders", "cell": "north", "args": [...] } }`, and `north/lyon` names a cell of that one. It starts with the app's readings and none of its facts.

- **Each store holds its own facts.** No call to one store names what is in another beside it or above it. A store reaches the cells it holds, and nothing else, so no filter keeps two customers apart.
- **Who may ask** is decided in the store that is asked. The cell is there for those who may read `Domain is contained in Domain` in the store it is in.
- **The app's readings reach each cell.** A compile changes the app's store and every cell that has its readings by the same change, or none of them.
- **A cell may have readings of its own.** Compile its package into its directory, `cells/north` in the app's store directory, and it has a program of its own from then on: `java Compile <package directory> <store directory>/cells/north`. Its facts are carried over, and later compiles of the app leave it as it is.

The caller is the login of the host, or the one `AREST_LOGIN` names. A call cannot name another. With a credential in `AREST_LOGIN`, the caller is the User that the identity provider at `AREST_LOGIN_URL` names for it. Where the app reads its User from that provider ([An object type that lives elsewhere](08-federation.md#an-object-type-that-lives-elsewhere)), it takes what the provider answers of the caller as that User's document, so a role that the provider holds is granted here without a list of users. While it names none, each call is asked as an anonymous caller, and beside its answer stands a second text: what the readings say of `Function 'login'`, the address asked and what it answered.

The router adds four tools of its own:

| Tool | What it does |
| --- | --- |
| `apps` | Lists the apps and how each stands. |
| `apps_check` | Reads an app's package and says what the census finds. It writes nothing. An app of another server is checked and compiled there. |
| `apps_compile` | Compiles an app's package into its store directory, with the facts entered before carried over as one judged write. |
| `request_fact` | Asks the person at the client for a fact that only a person may add. |

## Calling a verb

Arguments go in one list, `args`:

```json
{ "name": "ask", "arguments": { "args": [[["1", "SupportCaseHasCaseTitle"]]] } }
```

```json
[["SupportCaseHasCaseTitle", [["SC-1042", "Change the delivery address"], ["SC-1043", "Request a copy of an invoice"]]]]
```

A **fact** is the name of its fact type followed by one value for each role, in role order: `["SupportCaseHasCasePriority", "SC-1042", "High"]`. A **link** is `[verb, args]`: a call that is ready to be made. Roles, positions and columns count from 1, and every value is text.

You don't need to know the names beforehand. `cells` and `describe` answer links to every fact type, `resource` answers links to every collection and entity, and `actions` answers the links that would change something. Each reads only what the question is about.

## Finding out what there is

| Verb | `args` | Answer |
| --- | --- | --- |
| `cells` | none | Every fact type the store holds, each with the link to its rows. |
| `schema` | none | The relational schema: every table with its columns and its key. |
| `propose` | none, or `[factType]` | Every fact type with its players and its uniqueness and mandatory roles. With a fact type, those that [its facts show](10-self-modification.md#what-the-facts-show). |
| `describe` | `[""]` or `[factType]` | Links to every declared fact type, or one fact type's roles, readings, constraints and links. |
| `declarations` | none | All declarations as rows, from which the census can rebuild the program. |
| `rmap`, `nav` | none | The same as `schema`, and the address patterns generated from it. |
| `tutor` | `[pattern]` | One FORML 2 pattern with an example. A name that is no pattern answers the list of patterns. |

## Reading

| Verb | `args` | Answer |
| --- | --- | --- |
| `get` | `[id]` | The facts in which it plays a role, grouped by fact type. |
| `ask` | `[[[1, factType]]]` | A fact type with its rows. |
| `query` | `[recipe]` or `[question]` | The rows of one recipe, or the answer to a question in the words of the readings (see below). |
| `resource` | `[[]]`, `[[], app]` or `[path]` | The root, a collection or an entity, with its links, facts and available transitions. `[["diagram"]]` is the schema drawn as a page: every entity type in its rank, below each other type that a function leads from it to, with a link to its collection. |
| `actions` | `[id]` | The transitions the entity may take now, each with its link. |
| `say` | `[factType, row]` | The fact in each of its readings. |
| `synthesize` | `[id]` | An entity as FORML 2 sentences, with the violations that name it. |
| `orient` | `[name]` or `[""]` | The context of an App or a Domain, or the work standing in each status. |
| `facts` | none | The facts written since the store was built. |

`navigate` and `panes` serve clients that draw the resource in panes. See the [platform section](../tools/java-runner/README.md) of the host.

### Questions

`query` also takes a question in the words of the readings. It ends in a question mark:

```json
["what Academic occupies some Room that is in Building '69' and teaches at most 1 Subject?"]
```

Each `what` is a column of the answer, in the order you ask for them. A clause that leaves its subject out is about the first thing you ask for. Say `that` before a noun you have named already, `some` before one you haven't, and `it is not true that` before a clause to deny it. A value is compared as a rule compares it: `what Order has some Amount that is at least 200?`, or `exceeds`, `is greater than`, `is less than`, `is at most` and `is different from`. What a text starts with or contains is asked by a [recipe](#recipes). A count is asked as in a rule: `what Academic teaches some Subject and what Quantity is the count of Subject where that Academic teaches Subject?` The other clauses say who has a number, and it is 0 for those with nothing to count.

A question without a `what` answers `"yes"` or `"no"`: `Academic '715' teaches Subject 'CS100'?` The question `Rank values?` answers the values that a Rank may have.

Where the words fit no fact type, the answer names the clause, or the reading that says something of the same things: `the reading is: Academic has Rank`. The router reads questions, and the [facts that are said in words](#writing), by what the app's last compile left, so a store that a host serves without a router takes recipes and facts only.

### Recipes

A recipe for `query` is a list whose first element names its form. A source is a fact type or another recipe. A name that is no fact type refuses the query: `["refused", [["no fact type", "OrderHasTotl"]]]`.

| Form | Rows |
| --- | --- |
| `["sel", src, col, value]` | those whose column equals the value |
| `["starts", src, col, text]`, `["contains", src, col, text]` | those whose column starts with the text, or contains it |
| `["startscol", src, i, j]`, `["containscol", src, i, j]` | those whose column i starts with column j, or contains it |
| `["cmp", src, i, j]` | those whose column i is less than column j |
| `["proj", src, [cols]]` | those columns, in that order |
| `["join", G, H, [cols]]` | G's column 2 matched with H's column 1 |
| `["joinon", L, R, [[i, j], ...], [cols]]` | L and R matched on each pair of columns |
| `["minus", L, R]` | those of L that are not in R |
| `["union", L, R]` | those of L and those of R, each once |
| `["count", src, col]` | each value of the column with its number of rows |
| `["sum", src, col, over]` | each value of the column with the sum of another |
| `["avg", src, col, over]` | each value of the column with the average of another |
| `["min", src, col, over]`, `["max", src, col, over]` | each value of the column with the least, or the greatest, of another |
| `["pairwith", src, value]`, `["flat", src]` | each row with a value appended, or with its first column spliced in |

A query doesn't calculate a value from the columns of a row. A rule does, by a predicate that has a function: see
[calculated values](05-derivation-rules.md#calculated-values).

```json
{ "args": [["count", "SupportCaseConcernsCaseTopic", 2]] }
```

```json
[["Delivery", "1"], ["Address change", "1"], ["Billing", "1"], ["Orders", "1"]]
```

## Writing

Every write is one step. The rules derive what follows from it, the constraints judge the result, and then it is committed or refused whole.

| Verb | `args` | Effect |
| --- | --- | --- |
| `submit` | a link's arguments, then `[[position, value], ...]` | Takes a transition that `actions` or `resource` offered. |
| `create` | `[{"Collection": id, "FactType": value, ...}]` | Adds one entity with its facts. An empty id is the next number where the collection's reference value is an `autoCounter`. |
| `assert` | `[[fact, ...]]` or `[sentence, ...]` | Adds a list of facts. |
| `assert` | `[[fact, ...], [fact, ...]]` | Adds the facts of the first list and takes back those of the second. The constraints judge what is left after both. |
| `replace` | `[{"Collection": id, "FactType": value}]` | Gives one fact a new value. |
| `retract` | `[{"Collection": id, "FactType": value}]` or `[sentence, ...]` | Takes back one fact, or those that the sentences say. |
| `retract` | `[{"Collection": id}]` | Takes back an entity whole, with what others say of it. Refused where another entity would lack a fact it must have. |
| `retract` | `[{"Collection": recipe}]` | Does so for every entity a recipe answers, by the first value of each row, in one step. |

Through the router, a sentence in the words of the readings may stand in the place of a fact: `assert ["Academic '715' has Rank 'P'.", "..."]`, and `retract` with the same takes it back. It is read as a compile reads a fact of the readings, so any [reading](02-writing-readings.md#fact-types) of the fact type will do. Sentences and facts can go in one list, `assert [["Academic '715' has Rank 'P'.", ["AcademicHasName", "715", "Adams A"]]]`.

A sentence may name a player by a subtype of what its role is declared for. `Cat 'Tom' is tame` says what `Animal is tame` declares, and that Tom is a cat, so both are entered. Taking the sentence back takes back that Tom is tame; he stays a cat. Where a rule says who every instance of the subtype is, nobody can be entered as one, and the sentence is refused.

`create`, `replace` and `retract` take one row. Given more, they refuse the call and name `assert`, which takes any number of facts in one step.

An object stands for the list of its entries: `{"Room": "20", "RoomIsLocked": true}` is `[["Room", "20"], ["RoomIsLocked", "T"]]`. A fact type of one role takes any value. One of more than two takes the values of its other roles in their order, which only the list can say: `[["Room", "20"], ["RoomAtHourSlotIsBookedForActivity", "Mo9", "AQD"]]`.

Prefer a transition over a bare write where one is offered. The link is already bound to its subject, and `fields` says what is still to be filled in:

```json
[["transition", "Resolve with a note"], ["fact type", "CaseResolutionResolvesSupportCase"], ["role", 2], ["to", "Closed"],
 ["submit", ["submit", "SupportCase", "SC-1042", "Resolve with a note"]], ["fields", [["1", "Case Resolution"]]]]
```

```json
{ "name": "submit", "arguments": { "args": ["SupportCase", "SC-1042", "Resolve with a note", [["1", "Address updated"]]] } }
```

A field for a time can stay empty. It is then the time at which you submit it.

`submit` answers the updated resource, with the status 409 where the link was no longer offered. The other verbs answer the outcome first:

- `committed`, with the facts that were added and those taken back, which include what the rules derived, but for a fact
  type that the readings say is [for a call alone](08-federation.md#calling-a-service). Where the write
  breaks a deontic constraint it stands, and the answer ends with `["warnings", …]`: each such constraint's sentence,
  with the facts that violate it.
  An answer of more than 2,000,000 characters doesn't fit into a call of the router. It then says `committed` with how
  many facts were added and taken back, and doesn't list them.
- `refused`, where an alethic constraint is violated. Nothing is stored. Each violation names its constraint by the sentence that says it, with the facts that make it:

```json
["refused", [["Each Support Case has at most one Case Priority.",
              [[["SC-1042", "High"], ["SC-1042", "Low"]], [["SC-1042", "Low"], ["SC-1042", "High"]]]]]]
```

Whatever plays a role of a type is an instance of it. The fact that it is one, `ObjectTypeInstanceIsInstanceOfObjectType`, goes with the facts that say so: while one of them stands, taking it back is refused, and the answer names the type and those facts.

There is no verb that writes a fact type, a constraint or a rule. Those are readings: change the package, look at it with `apps_check`, and compile it with `apps_compile`. See [Changing an app](10-self-modification.md).

## Reasoning

| Verb | `args` | Answer |
| --- | --- | --- |
| `consequences` | `[factType, facts]` | What the rules and checks of a fact type would do with example facts. Nothing is stored. |
| `explain` | `[facts]` or `[facts, events]` | The events that the observed facts can follow from. |
| `validate` | none | Every violation the store holds, and under `warnings` each obligation it doesn't meet, with what breaks it. |
| `verify` | none | `T` when every law holds over the store. On a large store it takes minutes. |
| `derive` | none | The facts the rules derive from the whole population. |

### `explain`

An observation is what follows from events that are consistent, so `explain` works back through the rules that could have derived it, and judges each set of events as a write is judged. Nothing is stored.

```json
{ "args": [[["PersonDiedWithoutAWound", "guest"]]] }
```

```json
[["explains", [["SpeciesKilledPerson", "adder", "guest"]],
              [["PersonDiedWithoutAWound", "guest"]],
              [],
              [[[["SpeciesKilledPerson", "adder", "guest"], ["SpeciesIsVenomous", "adder"]],
                "+ Person died without a wound if some Species killed that Person and that Species is venomous",
                ["PersonDiedWithoutAWound", "guest"]]],
              []]]
```

Each row is `"explains"`, the events, the observed facts that follow from them, what else follows, the inferences those facts rest on, and the obligations that the events would break. An inference is three statements that all hold: the facts a rule reads, the rule, and the fact it concludes from them, "p, therefore q". The inferences lead from each observed fact down to facts that were entered. Rows that explain every observed fact come first. Facts no event leads to are answered as `"nothing explains"`.

Give facts as the events too, and the answer says what a write of them would meet before anyone makes it:

```json
{ "args": [[["OrderShipsToRegion", "ord-1", "EU"]], [["OrderShipsToRegion", "ord-1", "EU"]]] }
```

An event that a constraint refuses is answered as `"is inconsistent"`, with the constraint's sentence and the facts that break it. One that breaks an obligation still explains, and its row ends with the obligation's sentence and the facts, as a write's `warnings` do. See [Abduction](14-induction.md) for how readings are written so that they can explain.

## Outside the store

| Verb | `args` | Effect |
| --- | --- | --- |
| `drive` | `[{"operation": name, "subject": id}]` | Answers the question that a model or a person is asked about the subject. The same with `facts` and the completion asserts the answer. |
| `sync` | `[source]` or `[[source, {key: value}]]` | Reads a Source through its Connector and asserts what each page yields. With several `[source, {key: value}]` it reads each in turn and answers a list. A host lists it only where the app's readings declare a Source to read, and the router always. |

What a commit owes to the outside, such as a message to send, is sent by the host after the commit, through the connector the readings name. See [Federation](08-federation.md).

## The same surface over HTTP

`Host <store directory> --http 8787` serves the same resources on loopback. A GET answers a collection or an entity as JSON, or the viewer to a browser. A POST to `/submit` takes the arguments of a link. The [host's README](../tools/java-runner/README.md) has the details, including the event stream.

Next: [Changing an app](10-self-modification.md)
