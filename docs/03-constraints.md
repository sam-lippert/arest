# Constraints

A constraint says what a population of facts may be. Every write is judged against the constraints on the facts it touches, and the answer names a violated constraint by its own sentence.

## What must hold, and what ought to

An **alethic** constraint must hold. A write that breaks it is refused, and nothing of it is stored.

```forml2
Each Order was placed by exactly one Customer.
```

A **deontic** constraint ought to hold. A write that breaks it is stored, and its answer carries a warning.

```forml2
It is obligatory that each Order has some Amount.
It is forbidden that some Order is returned.
```

Use the first for what can't be otherwise, and the second for rules that people sometimes break. Any constraint below can be said after `It is obligatory that`.

The sentence of a deontic constraint is also stored as its text, in `Constraint has Text`. A rule can read it, for example to list what a reviewer has to check.

## Uniqueness and mandatory roles

```forml2
Order has Amount.
  Each Order has at most one Amount.
Order was placed by Customer.
  Each Order was placed by some Customer.
```

`at most one` is a uniqueness constraint, `some` a mandatory role, and `exactly one` is both. From the other side:

```forml2
Badge identifies Employee.
  For each Employee, at most one Badge identifies that Employee.
```

With three roles or more, name the ones that determine the rest, or say that only the whole combination is unique:

```forml2
Employee earned Salary in Year.
  For each Employee and Year, that Employee earned at most one Salary in that Year.
Employee visited Customer in Year.
  Each Employee, Customer, Year combination occurs at most once in the population of Employee visited Customer in Year.
Employee reports to Employee in Year.
  Each Employee, Employee combination occurs at most once in the population of Employee reports to Employee in Year.
```

A combination that names fewer roles than the fact type has names each of its nouns as often as the reading does, so
the roles it means are all the roles of those nouns: `Employee, Employee` above is both Employee roles, and one
`Employee` alone would not say which.

A uniqueness can span two fact types:

```forml2
For each Building and Room Number, at most one Room is in that Building and has that Room Number.
```

You can also say that a role isn't unique. That constrains nothing, and tells a reader that it was considered:

```forml2
It is possible that some Employee visited more than one Customer and that more than one Employee visited the same Customer.
It is possible that for some Region1, more than one Region2 borders that Region1.
```

One of several roles can be required:

```forml2
Each Person has some Email Address or has some Phone Number.
```

## How often and how many

```forml2
Each Order has at least 2 Order Line.
For each Team and Season, at most 2 Player plays for that Team in that Season.
Each Expert in the population of “Expert reviews Lecture” occurs there at least 2 and at most 3 times.
Each population of President contains at most 2 instances.
For each population of “Prize is withheld”, the number of Prize instances is at most 1.
```

The third sentence is how NORMA says a frequency. It holds of those who occur, so an Expert who reviews nothing breaks nothing, while an Order without an Order Line breaks the first. The last two bound how many there are at a time, of an entity type and in one role.

Where it takes several facts to be enough, enter them in one write. The compiler counts in a derived fact type that it declares beside yours, here `Expert occurs in expert reviews lecture Occurrence Count times`. You can ask for it like any other.

## What may become of a value

A constraint holds of every state. Some rules hold of a change instead: a salary never goes down, and an adult never becomes a child again. Such a sentence names the old value and the new one (Balsters and Halpin 2008):

```forml2
For each Employee, new salary >= old salary.
For each Citizen, in case old ageStatus = 'child': new ageStatus = 'adult' end cases.
It is obligatory that for each Project, new budget <= old budget.
```

A write that takes a value away and gives another in its place is judged by them. The first value breaks nothing, and neither does taking a value away. The cases are all the changes there may be, so a value that no case names can't change. Here nobody stops being an adult.

There is an old value only where a role holds one value at a time. So declare the uniqueness too, such as `Each Employee has at most one Salary.` Without it the compiler refuses the sentence. `validate` doesn't ask these rules, because a state doesn't say how it came about.

## Order

What stands in an order has a position in it. That each position is taken once is a uniqueness, and that the positions follow one another from the first is said of their values (Halpin 2001, section 9.7):

```forml2
Message belongs to Chat.
Message has Position.
  For each Chat and Position, at most one Message belongs to that Chat and has that Position.
  For each Chat, message.position values are sequential from 0.
Paper was authored by Person in Rank.
  For each Paper and Rank, that Paper was authored by at most one Person in that Rank.
  For each Paper, Rank values are sequential from 1.
```

`message.position` is the Position that a Message of the Chat has. Where one fact type says both, as for a Paper, the values are named alone. They start at 0 or at 1. A write that leaves a gap is refused, so a member in the middle is taken away in one write with those after it moved up. The compiler counts the positions in a derived fact type that it declares beside yours, here `Chat places message by position Occurrence Count times`.

An entity's page and the lists of its facts show the members in this order.

## Exclusion

```forml2
For each Person, at most one of the following holds: that Person is active; that Person is suspended.
For each Person, exactly one of the following holds: that Person is active; that Person is suspended.
For each Person and Paper, at most one of the following holds: that Person reviews that Paper; that Person writes that Paper.
It is impossible that some Order is shipped and that Order is returned.
{Tutor, Student} are mutually exclusive subtypes of Person.
```

## Subset and equality

`If` says that one set of facts is part of another, and `if and only if` that they are the same:

```forml2
If some Person reviews some Paper then that Person knows some Topic where that Paper is about that Topic.
Person is registered if and only if that Person has some Email Address.
```

`iff` is short for `if and only if`. Where the fact type in the consequence is entered, this is a check: a write that leaves the consequence out is refused. Where it is marked as [derived](05-derivation-rules.md), the same sentence supplies the facts.

## Ring constraints

These are for a fact type that relates a type to itself. `Employee reports to Employee is irreflexive.` says the same as the first sentence here, and the other kinds can be named the same way.

| Kind | Sentence |
| --- | --- |
| irreflexive | `No Employee reports to itself.` |
| asymmetric | `If Employee1 reports to Employee2 then it is impossible that Employee2 reports to Employee1.` |
| symmetric | `If Region1 borders Region2 then Region2 borders Region1.` |
| transitive | `If Region1 contains Region2 and Region2 contains Region3 then Region1 contains Region3.` |
| intransitive | `If Employee1 reports to Employee2 and Employee2 reports to Employee3 then it is impossible that Employee1 reports to Employee3.` |
| antisymmetric | `If Set1 includes Set2 and Set1 is not Set2 then it is impossible that Set2 includes Set1.` |
| purely reflexive | `Person equals Person is purely reflexive.` |
| strongly intransitive | `Person is a parent of Person is strongly intransitive.` |
| acyclic | `No Employee may cycle back to itself via one or more traversals through Employee reports to Employee.` |

Strongly intransitive says that there is no way around: where one leads to another directly, no longer path leads there too.

A cycle can have any length. So an acyclic constraint declares a derived fact type beside it, here `Employee reports to Employee via traversals`, with a row for each pair of which one leads to the other. A write that closes a cycle is refused, and the violation names who leads back to themselves.

## Values

```forml2
The possible values of Severity are 'error', 'warning', 'info'.
The possible values of Rating are 1 to 5.
The possible values of Score are 0, 5, at least 10 to at most 20, above 100.
The possible values of Height in Person has Height are at least 20 to at most 270.
```

A range includes its ends, except where `above` or `below` leaves one out. The last sentence is about one role: the Height of anything else can be any. The values that identify an entity type are named by its reference mode, as in NORMA: `Gender_code` for `Gender(.code)` and `CelsiusValue` for `Temperature(Celsius:)`.

A data type is a constraint too. Where a value type is said to be a number, a date or a time, a fact with any other value is refused:

```forml2
The data type of Amount is decimal.
The data type of Order Id is integer.
```

| Data type | Its values |
| --- | --- |
| `integer`, `smallInteger`, `largeInteger`, `autoCounter` | digits, a minus sign before them or none |
| `unsigned`, `unsignedTiny`, `unsignedSmall`, `unsignedLarge` | digits |
| `decimal`, `money`, `singleFloat`, `doubleFloat` | a number, with a fraction or none, or a power of ten, as `1.5e3` |
| `date` | `2026-11-01`, a day that its month can have |
| `time` | `09:30`, `09:30:15.25`, or with a zone after it, as `Z` or `+05:30` |
| `dateTime`, `autoTimestamp` | a date alone, or with a time after a `T` or a space |

Any other data type takes every text. Where the value type identifies an entity type, as `Order Id` does in `Order(.Order Id) is an entity type.`, its data type and its possible values are those of the identifier.

A comparison is a constraint between two roles. The clauses before `then` join them, and the last clause says how their values compare:

```forml2
For each Project, if that Project has some Start Date and that Project has some End Date then that Start Date is before that End Date.
```

Where the compared roles have the same value type, tell the values apart by a subscript:

```forml2
If some Failure occurred right after some Violation then that Violation occurred at some Timestamp1 and that Failure occurred at some Timestamp2 where that Timestamp1 is before that Timestamp2.
```

Halpin's short form, `For each Project, existing endDate >= startDate.`, says the first of these two with `or equal`.

A row that lacks one of the two values breaks nothing.

| Comparison | Words |
| --- | --- |
| less than | `is less than`, `is fewer than`, `is before`, `is earlier than`, `<` |
| less than or equal | `is less than or equal to`, `is at most`, `is no more than`, `is no later than`, `<=` |
| greater than | `is greater than`, `is more than`, `exceeds`, `is after`, `is later than`, `>` |
| greater than or equal | `is greater than or equal to`, `is at least`, `is no less than`, `is no earlier than`, `>=` |
| equal | `is equal to`, `=` |
| not equal | `is not equal to`, `<>` |

Two numerals compare by what they count, so `1.0` is equal to `1`. Any other two values compare as text, which puts ISO dates in their order. The compiler names a comparison of two kinds of data, such as a number with a date.

Of two entities, only whether they are one thing can be asked: `is the same as` or `=`, and `is different from` or `<>`. Here a letter and a digit of an identifier count as they are written, so Order `1` and Order `1.0` are two orders:

```forml2
It is impossible that some Referee1 judges some Match and some Referee2 coaches some Team that plays in that Match and that Referee1 is the same as that Referee2.
```

A constraint that asks which of two entities is greater is refused. To say how many there are of an entity, use a count or a uniqueness.

A value is compared with a literal by naming the literal. In a rule these say the same:

```forml2
* Order is large iff that Order has some Item Count where that Item Count is at least 5.
* Order is large iff that Order has some Item Count that is at least 5.
* Order is large iff that Order has Item Count >= 5.
```

A condition can also apply one of the [functions](05-derivation-rules.md#calculated-values) that a rule calculates with:

```forml2
It is impossible that some Parcel bears some Label and that Label is dashed.
If some Parcel has some Tracking Code then that Tracking Code starts with Value 'TR-'.
```

The compiler declares a derived fact type for what such a constraint finds, and the constraint says that there is none.

## In other words

NORMA, Halpin and Curland say one constraint in more than one way. Each way that [metamodel/verbalization.md](../metamodel/verbalization.md) lists under this heading is read as the sentence it stands for, and a violation is still answered with the sentence you wrote. Some of them:

| Said | Read as |
| --- | --- |
| `Country is independent (it may have instances that play no other roles).` | `Country is independent.` |
| `It is impossible that any Tool was built in no Country.` | `Each Tool was built in some Country.` |
| `Student passed Course only if Student enrolled in Course.` | `Student enrolled in Course if Student passed Course.` |
| `It is forbidden that some Order is shipped unless that Order is paid.` | `It is obligatory that if some Order is shipped then that Order is paid.` |
| `Each Order is paid unless that Order is free.` | `For each Order, that Order is paid or that Order is free.` |
| `Each Tutor has some Phone or has some Email Address.` | `For each Tutor, at least one of the following holds: that Tutor has some Phone; that Tutor has some Email Address.` |
| `Each Person that is a Tutor has some Age.` | `Each Tutor has some Age.` |
| `If some Order is shipped then that Order is paid unless that Order is free.` | `If some Order is shipped and it is not true that that Order is free then that Order is paid.` |
| `For each Parcel, all or none of the following hold: that Parcel has some Weight; that Parcel has some Width.` | `For each Parcel, that Parcel has some Weight if and only if that Parcel has some Width.` |
| `No Person authored and reviewed the same Book.` | `It is impossible that some Person authored some Book and that Person reviewed that Book.` |
| `Task precedes Task is asymmetric, transitive.` | one sentence for each of the two |
| `Each Advisor who serves in a Country also speaks a Language that is used by that Country.` | `If some Advisor serves in some Country then that Advisor speaks some Language that is used by that Country.` |
| `Given any Room and Hour, that Room at that Hour is booked for at most one Activity.` | `For each Room and Hour, that Room at that Hour is booked for at most one Activity.` |

A sentence that is none of these and says no declaration is named by the compiler, and declares nothing.

## What is read but not checked

- Single values that identify an entity type, beside a range, as in `The possible values of Grade_code are 'A' to 'F', 'X'`, or in an obligation.
- A least number of instances in a population, such as `Each population of President contains at least 1 instance`.

The compiler lists each such sentence among those that it can't read or that hold less than they say. A rule in free text, such as `each Order ships within 48 hours`, isn't a constraint and isn't read. State the facts it is about, and compare them.

## How a violation is answered

```json
["refused", [["Each Order was placed by exactly one Customer.",
              [[["ord-1", "acme"], ["ord-1", "other"]], [["ord-1", "other"], ["ord-1", "acme"]]]]]]
```

Each violation is the sentence, then the facts that make it one. A warning has the same form. It ends the answer of a write that was committed: `["warnings", ...]`.

Next: [State machines](04-state-machines.md)
