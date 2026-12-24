# Introduction

arest compiles sentences into an application. You write what is true of your business:

```forml2
Order was placed by Customer.
  Each Order was placed by exactly one Customer.
```

From this the compiler makes a table with a column for the customer, a check that refuses an order with none or with two, and an address for every order, which answers its facts and the steps it may take. You write no models, handlers or menus.

It combines four published ideas:

- **[Halpin](https://www.orm.net/pdf/IMRD2EPreface.pdf):** Object-Role Modeling. Business facts are said in elementary sentences, and a procedure called Rmap turns them into tables without redundancy.
- **[Codd](https://dl.acm.org/doi/10.1145/362384.362685):** the relational model. A population of facts is a set of relations, and a question about it is an expression of the relational algebra.
- **[Backus](https://dl.acm.org/doi/10.1145/359576.359579):** programs as expressions of an algebra, applied to a state that holds both the data and the definitions.
- **[Fielding](https://ics.uci.edu/~fielding/pubs/dissertation/top.htm):** REST. A client finds its next steps as links in the answer.

One sentence serves all four: it is a relation, a constraint, a resource and a program.

## When it fits

- **Your domain consists of facts.** You can say what you want in sentences like the one above.
- **The rules matter and change.** The people who know the rules can read the sentences, and the sentences are what runs.
- **Agents or people should change data safely.** Every write is judged by the constraints before it is stored, and an answer offers only the steps its caller may take.
- **You need to know why.** A refusal is answered with the sentence it breaks, and a derived fact can be explained from the facts it follows from.

## When it doesn't

- **The heart of it is numerical work,** such as statistics, simulation or optimization. Rules can [calculate](05-derivation-rules.md#calculated-values), but an algorithm belongs in a program of its own.
- **Every microsecond counts.** A write derives, judges and commits. That suits people and agents at work, not an inner loop.

## Conventions

Blocks marked `forml2` hold sentences that you could put in an app's `readings/` folder. Examples may leave out declarations that the text has already shown.

Next: [Writing readings](02-writing-readings.md)
