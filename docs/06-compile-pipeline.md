# The compile

A compile takes a package of readings and a store directory:

```sh
java -Xss512m -Xmx4g Compile <package directory> <store directory>
```

The [Java runner](../tools/java-runner/README.md) says how to build it. Two programs do the work. The census, written in Lean, reads the readings and writes the app's definitions. `Compile` then builds or changes the store with them.

```mermaid
flowchart LR
    R["the package,<br/>its dependencies,<br/>the metamodel"] --> P["read"]
    P --> K["check"]
    K --> M["map to tables"]
    M --> W["write definitions"]
    W --> S["build or change<br/>the store"]
```

## Read

The census reads the package's sentences, those of the packages its `package.json` depends on, and the metamodel. Every app contains the metamodel, so it can describe itself. Over a store that holds designs in the status `applied`, it also reads their notes ([Changing an app](10-self-modification.md#the-design-procedure-as-facts)). The parser is proved: a sentence it accepts has one meaning.

To run the census alone, without a store:

```sh
CENSUS_DUMP=all readings-census <metamodel> <package or folder>
```

This also prints every sentence it could not read.

## Check

The census names each sentence of the package that holds less than it says:

- **is not read:** no sentence form fits.
- **holds nothing:** it is read, but names no declared fact type or says something the compiler doesn't check.
- **derives nothing:** a rule that can't be used, for example because it leaves a role of its conclusion open.
- **holds in part:** only some of it is checked.

A compile names them too, as the last thing its report says. These don't stop the compile, so look at the list. What does stop it is a set of rules that lead in a circle to something one of them denies. The census names the circle.

It also names each type that is declared in two ways, with the domain of each: as an entity type in one place and as a value type in another, or with two reference modes. One name then stands for two things, and a fact of the one is taken for a fact of the other. The census only names them, but a compile stops. An entity type that is declared without its reference mode agrees with every other.

It also counts the facts that break a uniqueness, and names each: two values are said of something that has at most one. And it counts the things that lack a mandatory fact, and says which fact that is. What a rule concludes isn't known yet, so a mandatory fact that a rule can give isn't counted. The census refuses none of these, but the compile does.

## Map

Halpin's Rmap turns the fact types into tables:

- An object type gets a table keyed by its identifier. Each fact type in which it has at most one of something becomes a column there.
- A fact type whose uniqueness spans several roles gets a table of its own.
- A one-to-one fact type goes to the side where it leaves the fewest empty cells.
- A subtype's columns stand in its supertype's table, unless the readings [say otherwise](02-writing-readings.md#subtypes).

`schema` answers the tables of a compiled app.

## Write

The result is a program in Backus's algebra: one definition for each verb, with the checks and rules it needs compiled into it. What follows a change is not written as code. Each of its definitions is an object that names its kind and then what the readings say: the legs of a rule, where each is read, what is compared. One definition for each kind, the same in every app, makes the functions of its objects, and a host makes each at its first use and keeps it. This is the paper's equation for kinds (Definition "The metamodel"), and Lean proves it of what a compile writes (`LambdaHost/Core/ChangeItems.lean`). The store directory then holds:

| File | Holds |
| --- | --- |
| `app.lam` | the app's definitions |
| `app.lam.ddl`, `app.lam.places` | the statements that make the tables, and where each fact type is stored |
| `app.lam.said` | what the compile read, how it read each phrase, and what the readings said, for the next compile to compare with |
| `app.lam.kept` | where each definition stands in `app.lam`, and what it was formed from, as a number |
| `app.lam.state` | the schema and what is said of the store, as the compile held them, for the next compile to begin with |
| `store.db` | the facts, in SQLite |

A [host](11-portability.md) needs `lambda/base`, the driver of its store (`lambda/sqlite`), `app.lam` and `store.db`, and nothing else.

## Build or change the store

The facts in the readings are the store's first write. If they break a constraint, the store is built all the same, and the compile names each violation. It also names each obligation the store doesn't meet. A compile that changes only facts or words names those that its own change doesn't meet, as a write does. `validate` always names all of them.

If there is a store already, its data stays:

0. Where nothing that the compile reads has changed, it says so and leaves the store as it is.
1. Where only facts have changed that no definition is made from, the program is kept but for those facts, and they are entered in a copy of the store and withdrawn from it. The app's own facts are of this kind, and so are the text and the type of a rule that a judge reads. A new fact type, a changed rule, or a fact of a machine, a call or a page is not.
2. Where only the words of fact types have changed, or these and such facts, the definitions that hold the words are written again, and no others. This is so for an [alternate reading](02-writing-readings.md#fact-types) that comes, goes or changes. It names no table and no column, and the order of the roles stays that of the first reading. One that binds an adjective with a hyphen names a column, so it is read like any other change. So is one that another sentence of the readings uses, or could use.
3. Where the new readings only extend or adjust the old, a copy of the store is changed. Tables gain or lose columns, facts said now are entered, facts no longer said are withdrawn, and changed rules are derived again. What the readings said of a fact type or an object type that is gone is withdrawn first, by the program that has it, and so is what was entered about a constraint that is gone. A new constraint is asked of the whole population, and so is one that waits for what a changed rule derives.
4. Otherwise the store is built anew, and the facts entered since the last build are carried into it as one write, which the new readings judge. Those about a constraint that is gone stay behind. So does what a read left of a fact type that rules now derive: the next read says it again.

The program is written with what the last one has. What a change of a fact type does is a set of definitions of its own, made from the rules and constraints that read the fact type and from the places it is stored at. Where all of these are as they were, the definitions are copied from the last program. The same holds for the parts of the big definitions, which are named by what they say: one that stands in the last program is taken from there. A compile thus forms the ones that a new sentence reaches, and those that look over the whole app: its menus, its pages and its checks.

What one step works out is handed to the next, within a compile and from one compile to the next. The rules go to the later steps as they were compiled, and the model that is read back from the written facts is checked against them side by side. Nothing is written before the two agree. The next compile begins with what this one left: how each phrase was read, the schema, and what was said of the store. A compile without `app.lam.state` works these out itself and gives the same program.

Most of a compile's time goes into the readings. For an app of 26,000 sentences and 4,900 fact types with a rule changed the census takes 11 to 20 seconds and the change of the store 2 to 4 more, by how warm the laptop is that it was measured on. The first compile by a new compiler forms every definition again and takes longer. A compile takes about 3 seconds where only such facts or the words of fact types have changed, and a little over one where nothing has. The census then reads only the sentences that changed. `CENSUS_TIME=1` prints where the census spends its time.

A store that [holds others](09-mcp-verbs.md#an-app-within-an-app) is changed with them: the same steps are taken in every cell that has the app's program.

If the census fails, or the new readings refuse the facts entered before, in the app's store or in one of these cells, nothing is replaced. The previous program and store are kept as `app.lam.prev` and `store.db.prev`.

Stop the host before you compile, since a store is served by one process at a time. The router does this for its apps.

## What a write does

A verb that writes takes one step:

1. It resolves the facts to the places they are stored at.
2. It derives what follows from them, and withdraws what no longer does.
3. It judges the result against the constraints on what changed.
4. It commits all of it, or refuses all of it.
5. After a commit, the host makes the calls that the write owes to other systems.

The checks are compiled for each constraint to read the rows that a changed fact can affect, and not the whole table.

Next: [SQL, Solidity and Lean](07-generators.md)
