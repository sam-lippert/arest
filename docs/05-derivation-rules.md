# Derivation rules

A derivation rule says which facts follow from others. A write derives what follows from it before it is judged, and withdraws what no longer follows. So a derived fact is never out of date, and a constraint can speak of it like any other fact.

## Marking a derived fact type

The mark after a fact type says whether its facts are derived. The same mark opens each of its rules.

| Mark | Facts are |
| --- | --- |
| none | entered |
| `*` | derived, and nobody can enter one |
| `**` | derived, and kept in a table |
| `+` | derived or entered |
| `++` | derived or entered, and kept |

Keeping facts changes what a question costs, never its answer.

Where a `+` fact type allows one value, the rule gives a default. An entered value takes its place, and the default is back when that value is withdrawn:

```forml2
Order has Shipping Cost. +
  Each Order has at most one Shipping Cost.
+ Order has Shipping Cost '5' if that Order has some Amount.
```

Where it allows several, the entered and the derived facts stand side by side. A fact that is both entered and derived stays when the rule no longer gives it, until somebody withdraws it.

## Writing a rule

`if` gives a condition that suffices, and a fact type can have several such rules. `iff` says that the condition is the only one.

```forml2
Person is a grandparent of Person. *
* Person1 is a grandparent of Person3 iff Person1 is a parent of some Person2 and that Person2 is a parent of Person3.
```

Each `some` introduces an instance, and `that` refers to it again: in `that Message answers some Message`, the second message is another one. Where a sentence introduces two instances of one type and refers to one of them, a subscript has to say which. `and` adds a clause to the same condition. Predicates of one subject may be joined by it, where each part says a declared fact type and the whole says none: `that Worker is trained and holds some Tool` is two clauses.

Every role of the fact that is derived must be named in the condition. A rule combines what there is, and never makes up a new entity. A sentence whose conclusion names something the condition doesn't is read as a constraint: `If some Order is confirmed then that Order has some Shipping Address` says that such an order must have one.

```forml2
Employee sees Folder. +
+ Employee sees Folder if that Employee owns some Team and some Workspace is run by that Team and that Folder is in that Workspace.
+ Employee sees Folder if that Employee belongs to some Team and some Workspace is run by that Team and that Folder is in that Workspace.
```

Here a folder is seen where either rule applies, and can be shared by hand as well.

A condition can deny a fact:

```forml2
Person is unreachable. *
* Person is unreachable iff that Person is active and it is not true that that Person has some Email Address.
```

`exists` says that there is an instance, whether or not a fact says more about it:

```forml2
Worker lacks Tool. *
* Worker1 lacks Tool1 iff Worker1 exists and Tool1 exists and it is not true that Worker1 holds Tool1.
```

`or` gives another condition. `and` binds closer than `or`, so each side is a condition of its own:

```forml2
Worker has Grade. *
* Worker has Grade iff Worker is some Foreman and Grade = 'A' or Worker is some Newcomer and Grade = 'B'.
```

It is read as one rule with `if` for each condition, so only a sentence with a derivation mark may say it. Without a mark, `iff` also says which facts may be entered.

`Grade = 'A'` names the value that the rule concludes. A rule that concludes a value nothing names, such as `* Worker has Score iff that Worker is retired and Score > 5`, concludes nothing, and the compiler lists it among the sentences that hold less than they say.

A rule may read what other rules derive, and may refer to itself:

```forml2
Region reaches Region. *
* Region1 reaches Region2 if Region1 contains Region2.
* Region1 reaches Region3 if Region1 contains Region2 and Region2 reaches Region3.
```

The compiler refuses rules that lead in a circle to something one of them denies, since they have no order to apply them in. It names the circle.

## Counting and adding up

```forml2
Order has Line Count. *
  Each Order has at most one Line Count.
* Order has Line Count iff Line Count is the count of Order Line where Order has Order Line.
Order has Order Total. *
  Each Order has at most one Order Total.
* Order has Order Total iff Order Total is the sum of Line Total where Order has some Order Line and that Order Line has that Line Total.
```

`the average of` gives the sum over the number of values, to fourteen digits. `the max of` and `the min of`, or `the greatest of` and `the least of`, give the greatest and the least of a group. A count, a greatest and a least take each value of the group once. A sum and an average take one for each way the clauses hold, so two lines of the same amount both count. The greatest and the least go by the order that [comparisons](03-constraints.md#values) use, with a number before any other text.

A count of nothing is 0: an Order without an Order Line has Line Count 0. Every instance of the object type that the count is for has a number, and every combination of instances where it is for several things. The instances of a value type are the values that occur in some fact. A sum, an average, a greatest and a least of nothing have no value, so the rule derives none.

Put a condition before the count to say whose count it is. Here an Order that isn't placed has no Line Count at all, and one that is placed has a number, 0 too.

```forml2
* Order has Line Count iff that Order is placed and Line Count is the count of Order Line where that Order has that Order Line.
```

A condition after `where` says what is counted instead. The compiler declares a fact type beside yours for some of these, such as `Order is counted for in order has line count`, and you can ask for it like any other.

A condition can say how many there are:

```forml2
Person is a cosmopolitan. *
* Person is a cosmopolitan iff that Person is a citizen of at least 2 Country.
Person is a homebody. *
* Person is a homebody iff that Person was born in some Country and that Person is a citizen of at most one Country.
If some Person is a cosmopolitan then that Person drives at most one Vehicle.
```

It takes `at least`, `at most`, `exactly` and `more than`. `At most one` is also true of a Person who is a citizen of none, so another condition has to say which Person is meant, as the birth does here. The third sentence is a constraint: it refuses a second Vehicle for a cosmopolitan.

## Calculated values

A rule calculates by reading a fact type that carries a function. [metamodel/functions.md](../metamodel/functions.md) declares these:

| Fact type | Answers |
| --- | --- |
| `Value is Value plus Value.`, and `minus`, `times`, `divided by` | arithmetic, exact to fourteen significant digits |
| `Value is Value rounded to Scale decimals.` | the number rounded, a half away from zero |
| `Value is Value to the power of Value.` | a power by a whole number, one over the power where that is below zero, and nothing where it has more than 400 digits after the point |
| `Value is the square root of Value.` | the square root |
| `Value is Value followed by Value.` | two texts joined |
| `Value starts with Value.`, and `ends with`, `contains` | a test of two texts |
| `Value is Value days after Value.`, and `hours`, `minutes`, `seconds` | a date or an instant shifted |
| `Value is Value days before Value.` | a date or an instant shifted back |

A date is written `2026-11-01` and an instant `2026-11-01T10:00:00Z`. An instant may say another offset from UTC, as `2026-11-01T10:00:00+05:30` does, and its answer is then in UTC. A date that the calendar doesn't have, such as 2026-02-30, has no days after it.

In a rule, a value type of your own stands where the fact type says `Value`. A literal keeps the word, as in `Value '100'`.

```forml2
Order Line has Line Total. *
  Each Order Line has at most one Line Total.
* Order Line has Line Total iff that Order Line has some Unit Price and that Order Line has some Quantity and that Line Total is that Unit Price times that Quantity.
Customer has Full Name. *
  Each Customer has at most one Full Name.
* Customer has Full Name iff that Customer has some First Name and that Customer has some Last Name and that Full Name is that First Name followed by that Last Name.
```

The other clauses of the rule bind the values that the function reads. Several calculations can stand in one rule, and one can read what another answers.

- Mark the fact type `*`, so nobody enters what is calculated.
- A calculation reads values. To sum or count over several facts, give the total a rule of its own, as above.
- Where the function has no value, as with a division by zero or the square root of a number below zero, the rule derives nothing.
- `Object Type 'Line Total' has Scale '2'.` rounds what is calculated to two decimals.

You can give a predicate a function of your own. Name the function by its fact type's key, as here, or by its reading. The implementation is a form in Backus's algebra over the definitions of `lambda/base`, applied to the values of the other roles in their order. The uniqueness constraint says which role the function answers. Without one, the function is a test.

```forml2
Value is Value with tax. *
  For each Value, at most one Value is that Value with tax.
Function 'ValueIsValueWithTax' has Implementation 'S(A("COMP"), A("value:times"), S(A("CONS"), N(1), K(A("1.19"))))'.
```

## Subtypes

A rule can say who a subtype's instances are. Halpin ("Subtyping Revisited", section 3) has three kinds: a subtype is asserted, derived, or semi-derived.

```forml2
Large Order is a subtype of Order.
* Each Large Order is an Order that has some Order Total that exceeds 1000.
```

`*` derives every instance, so nobody enters an order as large. A fact that says something of a large order needs it to be one, so a write that would leave such a fact about an order of 900 is refused. What is declared of every order is said of the order, `Order '7' has Customer 'Ann'`, and not of the large order. `+` derives some of them, and others may be entered:

```forml2
+ Each Case is a Message that is a first mail.
```

What the instances are may also follow `where`, in clauses of their own:

```forml2
* Each Newcomer is a Worker where it is not true that that Worker is trained.
```

A clause may say of a subtype what is declared of its supertype, among the conditions or as what the rule derives. The fact is the supertype's:

```forml2
Person accepts Terms Of Service. +
Customer is a subtype of Person.
Subscription is under Terms Of Service.
+ Customer accepts Terms Of Service if that Customer has some Subscription and that Subscription is under that Terms Of Service.
```

Two clauses that speak of one instance under two names are joined by saying so. `that Message is that Case` holds where both are the same message:

```forml2
* Message opens Case iff that Message is a first mail and that Message is that Case.
```

Two entity types that are no subtypes of each other need a fact type that says it, such as `Case is Thread. *`, with a rule for it.

## Asking why

`explain` works back from a fact through the rules to the events it can follow from. `consequences` goes the other way, and says what the rules would derive from example facts. Neither stores anything. See [MCP verbs](09-mcp-verbs.md#reasoning) and [Abduction](14-induction.md).

Next: [The compile](06-compile-pipeline.md)
