# SQL and Solidity

A compiled app runs on SQLite. The same readings can also give you a relational schema for another database, and smart contracts for the state machines.

## The schema alone

To see the tables of some readings without making an app of them, ask the compiler for the schema:

```sh
CENSUS_METAMODEL=metamodel CENSUS_DIALECT=PostgreSql CENSUS_SCHEMA=schema.sql readings-census <dialects> <readings>
```

`<dialects>` is a package whose readings say each dialect's column types (`SQL Dialect maps SQL Value Type to SQL Type`) and what a table's definition may say in it (`SQL Dialect takes SQL Feature`: unique, unique with nulls, check, foreign key, forward reference). `<readings>` is a folder or a file, and only its fact types become tables.

The answer starts with each sentence that was not read or has no effect. It ends with the constraints the tables do not hold and the rules whose facts they do not calculate, each in its own words. Those are yours to enforce if you use the tables without arest.

`tools/schema-server` serves the same answer to an agent, as an MCP server with one tool, `schema`. It takes readings and a dialect and stores nothing.

## Solidity

The verb `solidity` writes a contract for each object type that has a state machine:

- `create` refuses an identifier that exists, and sets the initial status.
- Each transition is a function that requires the status it leaves, sets the one it reaches, and emits the fact that triggers it.
- Each fact type in which the object has at most one value is a function that stores the value. A second value is refused where the uniqueness is alethic, and reported by an event where it is deontic.

Other constraints and the derivation rules are not in the contracts.

[contracts](../contracts/README.md) is a Foundry project with an example. `make gen` compiles its readings, asks the store for the contracts and a deployment script, and writes both. `make test` tests them.

```sh
cd contracts
make gen READINGS=../my-app/readings OBJECTS=Order
make test
```

The generator is written in lambda, in [lambda/solidity](../lambda/solidity). Any host answers it when `AREST_BASE` names that file.

Next: [Federation](08-federation.md)
