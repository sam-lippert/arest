# arest Developer Docs

These pages explain how to build an app with arest. You don't need the [paper](https://github.com/sam-lippert/arest/blob/main/AREST.pdf) to follow them. For a quick start, see the [README](https://github.com/sam-lippert/arest#readme).

Read the first five in order if you are new. The rest are for looking up.

**Write the readings**

- [Introduction](01-introduction.md): what arest is for, and what it isn't.
- [Writing readings](02-writing-readings.md): object types, fact types, facts and subtypes.
- [Constraints](03-constraints.md): what must hold, what ought to, and how a violation is answered.
- [State machines](04-state-machines.md): statuses, and the events that move an instance.
- [Derivation rules](05-derivation-rules.md): facts that follow from other facts, and calculated values.
- [Abduction](14-induction.md): asking what would explain an observation.
- [What a text says](12-statements.md): holding a mail or a draft against the facts, and answering what it asks.
- [Federation](08-federation.md): reading from other systems and writing to them.

**Compile and serve them**

- [The compile](06-compile-pipeline.md): what is checked, what is written, and what happens to the data you have.
- [SQL, Solidity and Lean](07-generators.md): the schema alone for another database, contracts from state machines, and a module to prove things from.
- [Changing an app](10-self-modification.md): how a running app gets new readings.
- [Hosts](11-portability.md): the programs that serve an app, and what each offers.
- [An app on the internet](cloud.md): who may do what, and how to serve it to others.

**Use an app**

- [MCP verbs](09-mcp-verbs.md): what an agent can ask an app and tell it.
- [Navigation](25-navigation-graph.md): where an app's links and menus come from.
