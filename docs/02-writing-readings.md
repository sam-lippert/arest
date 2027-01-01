# Writing readings

A reading is one sentence of FORML 2. An app's sentences stand in markdown files in the `readings/` folder of its package. Their order doesn't matter, and neither do headings, indentation and `<!-- comments -->`, so arrange them for whoever reads them.

```markdown
# Orders

Domain 'orders' has Description 'Orders from placement to shipping.'.

## Entity Types

Order(.Order Id) is an entity type.
Customer(.Name) is an entity type.

## Fact Types

Order was placed by Customer.
```

An app can build on the readings of another package. Name that package in the app's `package.json` as a dependency on a folder, as in `"shipping": "file:../shipping"`.

When you compile, the compiler names each sentence that it can't read or that has no effect. Read that list first when an app doesn't do what you wrote.

## Entity types

An entity is a thing with an identity. The parentheses name what identifies it:

```forml2
Order(.Order Id) is an entity type.
Customer(.Name) is an entity type.
Product(.SKU) is an entity type.
```

The identifying value needs no declaration of its own. Where the readings also declare it as a value type, such as `Order Id is a value type.` to give it a data type or its possible values, identifying the entity is that value type's use: the identifier is unpacked into the entity's key, so the value type is not reported as unused though no fact type of its own names it.

Leave the parentheses out where an instance simply has an identifier:

```forml2
Session is an entity type.
```

A measure is identified by the number of its unit. Say the unit with a colon. A mode with a name of its own stands without the dot:

```forml2
Weight(kg:) is an entity type.
Site(URL) is an entity type.
```

Several values can identify an entity together. Each part becomes a fact type of its own, and no two instances may have the same combination:

```forml2
Student is a value type.
Subject is a value type.
Enrollment(.Student, .Subject) is an entity type.

Enrollment 'e-1' has Student 'Ann'.
Enrollment 'e-1' has Subject 'Logic'.
```

## Value types

A value has no identity beyond itself. Say its data type where it has one, and its possible values where they are few:

```forml2
Amount is a value type.
  The data type of Amount is decimal.
Severity is a value type.
  The possible values of Severity are 'error', 'warning', 'info'.
```

A fact with any other severity is refused.

## Fact types

A fact type is a sentence about object types. Most have two:

```forml2
Order has Amount.
Order was placed by Customer.
Employee reports to Employee.
```

One states a property, and three or more are possible:

```forml2
Order is completed.
Employee earned Salary in Year.
```

Keep a fact type elementary: if it can be split into smaller sentences without losing information, split it.

Say how often a fact can hold as well, in a constraint beneath it. Without one, `Order has Amount` allows an order many amounts. [Constraints](03-constraints.md) shows how.

A slash gives a fact type a second reading, from the other side. Facts and constraints can use either:

```forml2
Customer purchases Product / Product is purchased by Customer.
Person was born in Country / the birth of Person occurred in Country.
```

The first reading names the fact type and gives its roles their order, so leave it as it is. To say a fact type in other words, add a reading after a slash. No table changes, and a compile takes only seconds for it. An adjective bound with a hyphen is different, because it names a column.

Two sentences without the slash are two fact types.

A predicate can also carry a function, as in `Value is Value times Value`. Its facts are calculated and not stored. See [calculated values](05-derivation-rules.md#calculated-values).

## Facts

Facts that belong to the app itself, such as a list of topics, stand in the readings. Each instance is quoted after its type:

```forml2
Order 'ord-1' was placed by Customer 'acme'.
Order 'ord-1' has Amount '42.00'.
```

They are the store's first write. Facts of daily work are entered while the app runs, over [MCP](09-mcp-verbs.md), HTTP or a screen.

A fact is stored under a name made from its reading, each word capitalized: `OrderWasPlacedByCustomer`. That is the name the verbs use.

## Subtypes

```forml2
Employee is a subtype of Person.
Manager is a subtype of Employee.
```

Every manager is an employee and a person, and plays the roles of both. To say that subtypes exclude each other, or that they also cover the supertype:

```forml2
For each Party, at most one of the following holds: that Party is an Individual; that Party is an Organization.
For each Party, exactly one of the following holds: that Party is an Individual; that Party is an Organization.
```

A constraint can be said of a subtype alone, about what its supertype does. Of any other person this asks nothing:

```forml2
Each Manager has some Phone Number.
Each Employee works in at most one Office.
```

Here the phone number and the office are facts of Person.

A rule can say who belongs to a subtype. See [derived subtypes](05-derivation-rules.md#subtypes).

A subtype's columns stand in its supertype's table. That suits an app that asks about both together. Where the instances are mostly dealt with as their supertype, give the subtype a table of its own:

```forml2
Fact Type 'ManagerIsASubtypeOfEmployee' has Assimilation Absorption Choice 'Separate'.
```

The supertype's table then holds what is known of every employee, the subtype's table what is known of them as managers, and both share the identifier. The facts and the verbs stay the same.

A table has at most 100 columns. Where a supertype's table would have more, the compiler separates its widest subtypes. The choice `Absorb` keeps a subtype where it is.

## Facts about facts

A fact type can become an object type and play roles itself:

```forml2
Student is enrolled in Course.
  Each Student, Course combination occurs at most once in the population of Student is enrolled in Course.
Course Place objectifies "Student is enrolled in Course".
Course Place has Grade.
```

From then on the fact type goes by the new name: enter the fact as `CoursePlace`, with the student and the course. The instance is identified by those values joined with a dot, such as `s-1.maths`. State the grade of that.

A Course Place is one of those facts, and nothing else is. The compiler reads the objectification as the sentences that say so, one group for each role:

```forml2
Course Place involves Student / Student is involved in Course Place. *
  Each Course Place involves exactly one Student.
* Course Place involves Student if and only if that Student is enrolled in some Course and that Course Place names that Student and that Course.
```

So a grade for `s-1.physics` is refused while nobody has enrolled that student in physics, and the enrolment can't be taken back while the grade stands. The page of a Course Place links to its student and its course, and theirs to it. Where one object type plays two of the roles, the links tell them apart: `Parenthood involves first Person` and `Parenthood involves second Person`.

Do this only where no smaller part of the fact type is unique. Where a student has at most one course, the grade belongs to the student. The compiler names an objectification that breaks this rule (Halpin, "Objectification and Atomicity").

## Names

Write the names of object types with capitals and the words between them without. A name may have several words, and the longest declared name wins: `State Machine Definition` is read before `State`.

A name can't begin with a word that opens a constraint, such as `Each` or `No`. `Each Way Bet` and `No Show Fee` aren't read. Inside a name such words do no harm.

Next: [Constraints](03-constraints.md)
