# Propositions — what a text states or asks, held against what is known

<!-- A PROPOSITION IS A STATEMENT THAT A FACT HOLDS, which the store may or may not hold. It is not a Fact: a Fact is an
     Event (instances.md), so entering one asserts that something happened, and a statement that is false is what
     `contradicted` has to name.

     It is identified by the sentence that says it: a reading of a fact type with the value of each role in single quotes,
     a quote in a value written twice (functions.md). Plan 'Starter' costs Monthly Price '29'. One that asks says what
     before an object type in the place of its value: Plan 'Starter' costs what Monthly Price? So a person, a program and
     a language model write the same thing, and a model has only to translate a text into such sentences. Which fact type
     one is of, what it gives for each role, whether it holds and what answers it, is decided by the rules here and by the
     facts. -->

Domain 'propositions' has Description 'What a text states or asks: a statement that a fact holds, or one that leaves a role open, which fact type it is of, what it gives for each role, whether the facts that are known hold it or contradict it, and what answers it.'.

## Entity Types

Proposition(.Statement) is an entity type.
Proposition is independent.

## Value Types

Statement is a value type.
  The data type of Statement is text.

## Fact Types

### What it says

<!-- A fact type is held against statements where a model says so. -->
Fact Type may be stated.

<!-- What a function does, or a part of a model is about, may be asked of every app: Function 'propositions' has what
     Description? -->
Fact Type 'Function has Description' may be stated.

<!-- The words that a sentence of such a reading says, which are the reading's without a hyphen that binds (first- Name).
     Who is to write the sentences is given these. -->
Reading is worded as Text. *
  Each Reading is worded as at most one Text.
Proposition is worded as Text. *
  Each Proposition is worded as at most one Text.
Proposition is of Fact Type. *
  Each Proposition is of at most one Fact Type.
Proposition gives Value for Role. *
  For each Proposition and Role, that Proposition gives at most one Value for that Role.
Proposition is open for Role. *
Proposition is open. *

<!-- In the words of no reading of a fact type that may be stated: what it says or asks has no fact type here. -->
Proposition is outside the readings. *

### Whether it holds

<!-- Each fact type that may be stated takes rules of its own, which the compile makes from its reading and its uniqueness
     constraints (Core.Stated). A Proposition of it is held if the store holds the fact it states, contradicted at a role
     if the store holds another value there where a uniqueness allows one alone, and answered for the role it leaves open
     by what the store holds there. -->
Fact Type is open-world. *
Proposition is held. *
Proposition is contradicted at Role by Value. *
Proposition is contradicted. *
Proposition is undecided. *

Proposition is answered by Value for Role. *
Proposition is answered. *

## Derivation Rules

* Reading is worded as Text iff some Fact Type may be stated and that Fact Type has that Reading and that Reading has some Text1 and that Text is the wording of that Text1.
* Proposition is worded as Text iff that Proposition is some Object Type Instance and that Proposition is identified by some Statement and that Text is the wording of that Statement.
* Proposition is of Fact Type iff that Proposition is worded as some Text and some Reading is worded as that Text and that Fact Type has that Reading and that Fact Type has some Arity and that Proposition is identified by some Statement and that Arity is how many places that Statement has.
* Proposition gives Value for Role iff that Proposition is of some Fact Type and that Proposition is worded as some Text and some Reading is worded as that Text and that Role has some Position in that Reading and that Proposition is identified by some Statement and that Value is given at that Position in that Statement.
* Proposition is open for Role iff that Proposition is of some Fact Type and that Proposition is worded as some Text and some Reading is worded as that Text and that Role has some Position in that Reading and that Proposition is identified by some Statement and that Statement is open at that Position.
* Proposition is open iff that Proposition is open for some Role.
* Proposition is outside the readings iff that Proposition is some Object Type Instance and it is not true that that Proposition is of some Fact Type.

* Fact Type is open-world iff some Object Type has World Assumption 'open' and that Object Type plays some Role and that Fact Type has that Role.
* Proposition is contradicted if that Proposition is contradicted at some Role by some Value.
<!-- Of closed types all that holds is known, so what is not held does not hold. -->
* Proposition is contradicted if that Proposition is of some Fact Type and it is not true that that Fact Type is open-world and it is not true that that Proposition is open and it is not true that that Proposition is held.
* Proposition is undecided iff that Proposition is of some Fact Type and it is not true that that Proposition is open and it is not true that that Proposition is held and it is not true that that Proposition is contradicted.
* Proposition is answered iff that Proposition is answered by some Value for some Role.
