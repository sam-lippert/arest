# What a text says

A mail states things and asks things. So does the reply that someone drafts. An app can hold both against its facts: is what the text states so, and what is the answer to what it asks?

Someone has to translate the text. A person can, and so can a language model. Each answers with simple sentences in the words of your readings. All that comes after is decided by the app: which fact type a sentence is of, whether it holds, and what answers it.

## The sentences

A sentence that states a fact is a reading with the value of each role in single quotes:

```forml2
Plan 'Starter' costs Monthly Price '29'.
```

A quote in a value is written twice: `Customer 'O''Brien'`.

A sentence that asks says `what` before the object type whose value it wants:

```forml2
Plan 'Starter' costs what Monthly Price?
```

It is the same sentence with one place left open. To ask only whether something holds, write the sentence that states it.

The words are a reading's own, in any of the fact type's readings. A hyphen that binds two words may be left out: of `Person has first- Name`, both `first Name` and `first- Name` are read.

The metamodel calls each such sentence a `Proposition`, identified by its text. See [metamodel/propositions.md](../metamodel/propositions.md).

## Saying what may be stated

Name the fact types that a text may be held against:

```forml2
Fact Type 'Plan costs Monthly Price' may be stated.
Fact Type 'Plan includes Feature' may be stated.
```

In every app `Function has Description` may be stated too, so that a question about the model has an answer: `Function 'propositions' has what Description?`

The compile makes rules for each of them, from its reading and its uniqueness constraints. Then your readings can say who states what:

```forml2
Message claims Proposition.
Message asks Proposition.
Reply states Proposition.
```

## What follows

These are derived. Ask for them, or use them in your own rules:

| Fact type | When |
| --- | --- |
| `Proposition is of Fact Type` | A reading of a fact type that may be stated has its words. |
| `Proposition is outside the readings` | None has. |
| `Proposition gives Value for Role` | What it says at each role. |
| `Proposition is held` | The app holds the fact. |
| `Proposition is contradicted at Role by Value` | The app holds another value there, where a uniqueness constraint allows only one. The Value is what the app holds. |
| `Proposition is contradicted` | As above, or the app doesn't hold the fact and every object type in it is [closed-world](08-federation.md#what-isnt-known). |
| `Proposition is undecided` | It is neither held nor contradicted. |
| `Proposition is open for Role` | It asks for the value there. |
| `Proposition is answered by Value for Role` | It asks for that value alone, and the app holds a fact with that Value and with what the Proposition gives at each other role. |

They follow the facts. When a price changes, a statement that was held is contradicted from then on, and the answer to a question changes with it.

A rule can compare two sentences as well. `that Statement2 answers that Statement1` holds where the first gives a value at each place that the second asks for, and says the same in the same words otherwise. A `Statement` is the text that identifies a `Proposition`.

What a question asks at two places at once isn't looked up. A reply can still answer it.

## Rules for what is said

What a reply must and must not do are constraints like any other:

```forml2
Reply answers Proposition. *
* Reply answers Proposition1 iff that Reply responds to some Message and that Message asks that Proposition1 and that Proposition1 is identified by some Statement1 and that Reply states some Proposition2 and that Proposition2 is identified by some Statement2 and that Statement2 answers that Statement1.
Reply passes over Proposition. *
* Reply passes over Proposition iff that Reply responds to some Message and that Message asks that Proposition and that Proposition is answered and it is not true that that Reply answers that Proposition.

It is forbidden that some Reply states some Proposition that is contradicted.
It is forbidden that some Reply passes over some Proposition.
```

A reply that breaks one is kept, and the answer of the write names the constraint. See [Constraints](03-constraints.md). A question that no fact answers needs a person:

```forml2
Message waits for a person. *
* Message waits for a person iff that Message asks some Proposition and it is not true that that Proposition is answered.
```

[tools/lean-host/examples/statements](../tools/lean-host/examples/statements) is a whole app of this kind, with a conversation that shows each answer.

## Letting a model translate

Ask a service for the sentences as a [call](08-federation.md#calling-a-service) does. Give it the words of the readings that may be stated, and let it answer with a list of texts. `Fact Type may be stated`, `Fact Type has Reading` and `Reading is worded as Text` say which those are, so a rule can give each message the list, and a body template can [write it out](08-federation.md#calling-a-service).

One path reads the whole answer:

```forml2
Function 'readMessage' yields Role 'MessageAsksProposition.2' from JSON Path 'content.*.input.asks.*'.
```

A model can get a sentence wrong. Then the sentence is outside the readings, or it is contradicted, and the app says so. It can't make a statement hold.

A sentence that is outside the readings shows what your readings don't cover yet. That is where the next reading comes from.
