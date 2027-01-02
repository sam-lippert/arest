# arest

An implementation of [AREST](AREST.pdf), the system described in *Compiling Facts into Applications*.

You write what is true of your business as sentences in FORML 2, the language of Object-Role Modeling. arest compiles the sentences into an application: a relational schema, the checks on every write, the rules that derive further facts, the state machines, and a REST interface whose links are the moves a caller may make. The sentences are the program. Nobody translates them into models and controllers.

The design builds on [John Backus](https://en.wikipedia.org/wiki/John_Backus) (FFP and the state system, 1978), [E.F. Codd](https://en.wikipedia.org/wiki/Edgar_F._Codd) (the relational model, 1970), [Terry Halpin](https://en.wikipedia.org/wiki/Terry_Halpin) (ORM 2, 2008), and [Roy Fielding](https://en.wikipedia.org/wiki/Roy_Fielding) (REST, 2000).

## Hello, Order

An app is a folder with a `package.json` and its sentences in `readings/`. Write `orders/package.json`:

```json
{ "name": "orders", "version": "1.0.0" }
```

and `orders/readings/orders.md`:

```forml2
Order(.Order Id) is an entity type.
Customer(.Name) is an entity type.

Order was placed by Customer.
  Each Order was placed by exactly one Customer.
Order is confirmed.
Order is shipped.

State Machine Definition 'Order' is for Object Type 'Order'.
Status 'In Cart' is initial in State Machine Definition 'Order'.
Transition 'place' is defined in State Machine Definition 'Order'.
Transition 'place' is from Status 'In Cart'.
Transition 'place' is to Status 'Placed'.
Transition 'place' is triggered by Event Type 'Order is confirmed'.
Transition 'ship' is defined in State Machine Definition 'Order'.
Transition 'ship' is from Status 'Placed'.
Transition 'ship' is to Status 'Shipped'.
Transition 'ship' is triggered by Event Type 'Order is shipped'.
```

You need [Lean](https://lean-lang.org) for the compiler and a JDK for the host (21 works). The SQLite driver isn't in the repository. Save [sqlite-jdbc](https://github.com/xerial/sqlite-jdbc) as `tools/lib/sqlite-jdbc.jar` and [slf4j-api](https://central.sonatype.com/artifact/org.slf4j/slf4j-api) as `tools/lib/slf4j-api.jar`. Then build both. On Windows, separate the classpath with semicolons.

```sh
cd tools/lean-host && lake build readings-census
cd ../java-runner
export CLASSPATH=.:../lib/sqlite-jdbc.jar:../lib/slf4j-api.jar
javac -encoding UTF-8 -nowarn -sourcepath . Host.java Router.java Compile.java HttpTransport.java GuiSnapshot.java
java -Xss512m -Xmx4g Compile <path>/orders <path>/orders-store
```

Create an order, ask what it may do next, and follow the link:

```sh
java -Xss512m Host <path>/orders-store --call create '{"args":[{"Order":"ord-1","OrderWasPlacedByCustomer":"acme"}]}'
java -Xss512m Host <path>/orders-store --call actions '{"args":["ord-1"]}'
```

```json
[[["transition", "place"], ["fact type", "OrderIsConfirmed"], ["role", 1], ["to", "Placed"],
  ["submit", ["submit", "Order", "ord-1", "place"]], ["fields", []]]]
```

```sh
java -Xss512m Host <path>/orders-store --call submit '{"args":["Order","ord-1","place",[]]}'
```

The order now stands in `Placed`, and the only action it offers is `ship`. An order with no customer is refused, and the answer is the sentence it breaks:

```json
["refused", [["Each Order was placed by exactly one Customer.", [["Order participates", "ord-2"]]]]]
```

Start the host with `--http 8787` in place of `--call` to browse and edit the same app at <http://127.0.0.1:8787/>, or with neither to serve it to an agent over MCP.

## What readings compile into

| In the readings | In the app |
| --- | --- |
| Entity type | A table keyed by its identifier, by Halpin's Rmap. |
| Fact type | A column of that table where one role determines the other, or a table of its own. |
| Constraint | A check on every write. An alethic one refuses the write, a deontic one warns. |
| Derivation rule | Facts that are derived in the write that makes them true, and go when they no longer follow. |
| State machine | A stored status, and the step a write takes when it states a transition's trigger. |
| Instance fact | A row of the store's first write. |

## MCP server

A compiled app serves its verbs to agents over MCP. `Router` is one connection for every app the registry names:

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

- **Find out what there is:** `cells`, `schema`, `propose`, `describe`, `resource`. Their answers are links to follow.
- **Read:** `get`, `ask`, `query`, `actions`, `say`, `synthesize`, `orient`.
- **Write, judged as one step:** `submit`, `create`, `assert`, `replace`, `retract`.
- **Reason:** `consequences`, `explain`, `validate`, `verify`.

Each tool's description is a fact of the app's own store. [docs/09](docs/09-mcp-verbs.md) has the arguments and the answers.

## Other systems

A type can be backed by a service elsewhere. The readings say where it is and which fact each field states:

```forml2
Client(.id) is an entity type.
Client has Email Address.
  Each Client has at most one Email Address.

Federation 'crm' has URL 'https://crm.example.com/api'.
Federation 'crm' speaks REST Dialect 'path'.
Object Type 'Client' is backed by Federation 'crm'.
Object Type 'Client' has URI '/clients'.
Object Type 'Client' is identified at JSON Path 'id'.
Fact Type 'Client has Email Address' is federated at JSON Path 'email'.
```

What is read becomes facts, judged like any other write. Credentials are sealed in the store. [docs/08](docs/08-federation.md) has the rest.

## Architecture

```mermaid
flowchart LR
    R["readings"] --> C["readings-census<br/>(Lean)"]
    M["metamodel"] --> C
    C --> L["app.lam<br/>the definitions"]
    L --> H["host"]
    B["lambda/base<br/>and a store's driver"] --> H
    H <--> S["store.db<br/>the facts"]
    H --> A["MCP, HTTP, screens"]
```

The compiler and the program it writes are the subject of the proofs. A host only applies the definitions, with Backus's primitives and the functions registered in it, such as the clock, the database and the network. So every host gives the same answers.

| Paper | Here |
| --- | --- |
| D, the state | The definitions in `lambda/base`, `lambda/sqlite` and `app.lam`, and the facts in `store.db`. |
| P, the population | The facts, in the tables of the relational map. |
| S, the schema | What the readings compile to: fact types, constraints, rules and machines. |
| ρ | The evaluator in each host. |
| SYSTEM | The app's verbs, applied to the store, the caller and the arguments. |
| Registered functions | Those `metamodel/resolution.md` declares, each with a body in the host. |

| Host | What it serves |
| --- | --- |
| [Java](tools/java-runner/README.md) | MCP, HTTP with event streams, the router for several apps, the compile, and a Swing client. |
| [JavaScript](tools/js-runner/README.md) | MCP and HTTP with event streams, in Bun or Node. |
| [Rust](tools/rust-host/README.md) | MCP and HTTP in one program, and the evaluator as WebAssembly. |
| [C#](tools/cs-runner/README.md) | MCP and HTTP. A [WPF client](tools/wpf-runner/README.md) draws an app's screens. |
| [Python](tools/py-runner/README.md) | MCP, in the shortest host. |
| [Cloudflare Worker](tools/workers-host/README.md) | HTTP and MCP over a store in a Durable Object. |
| [UEFI](engine/os/README.md) | HTTP from an image that boots without an operating system. |

## Development

```sh
cd tools/lean-host
lake build LambdaHost readings-census proof-axioms       # the proofs and the compiler
lake env lean --run Axioms.lean --root Core.app_from_facts   # what the proofs assume
python -B tests/hosts.py                                 # the hosts against each other
```

[tools/lean-host/tests](tools/lean-host/tests/README.md) describes the tests. The metamodel, in [metamodel](metamodel/), is written in FORML 2 itself and is part of every app.

## What the paper shows

The [paper](AREST.pdf) states what holds of every app and under which conditions. In short:

- **One reading, one meaning.** Each sentence of the admitted fragment has one parse, and sentences that say the same compile to the same object.
- **Complete writes.** A write derives everything that follows, collects every violation, and is committed or refused as one step. A state machine takes one step for one event.
- **Generated links.** The links of an entity are exactly the operations its caller may take on it, so a hand-written menu can add nothing.
- **Derivability.** Every value in an answer is computed from the facts and the definitions.
- **Closure.** Adding admitted readings keeps all of this. Removing some takes a migration.

The Lean proofs in [tools/lean-host](tools/lean-host/LambdaHost) prove this of the program the compiler writes, under the conditions each theorem states. They all hang from `Core.app_from_facts`.

## Documentation

- [Developer docs](docs/README.md): writing readings, what they compile to, and how to serve an app.
- [Tutor](tutor/README.md): lessons that build an app a sentence at a time, and larger apps to read.
- [Smart contracts](contracts/README.md): Solidity generated from the state machines, with a Foundry project to test and deploy it.
- [Paper](AREST.pdf).

The npm package `arest-hateoas` belongs to an earlier engine that is no longer in this repository.

## License

- **Everything in this repository** (the lambda definitions, the kernel, the hosts that run them, the metamodel and readings, the paper and the docs): **AGPL-3.0-or-later**. Building a derivative product on AREST's core means publishing source — including SaaS deployments. See `LICENSE`. The copyright holder may also license AREST under other terms.
- **What you make with AREST is yours**: the readings you write, and the schema, the checks and the interface that follow from them. The licence covers AREST itself and claims none of your work.
- **Web glue** (the web rendering library, kept in its own repository): **MIT**, so applications built on top of AREST stay unencumbered. Its `LICENSE-MIT` says so.
- **The shared libraries** ([arest-libraries](https://github.com/sam-lippert/arest-libraries) and [arest-ui](https://github.com/sam-lippert/arest-ui), each in its own repository): **MIT**.
