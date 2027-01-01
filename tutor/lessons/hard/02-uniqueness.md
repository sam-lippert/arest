# Lesson H2: How many

**Goal:** Say how many of one thing go with another.
**Before:** H1

A fact type joins object types by a verb. By itself it allows any number on either side. A sentence for each side says what holds:

- **many to one:** `Each Order was placed by at most one Customer.`
- **one to one:** that, and `For each Customer, at most one Order was placed by that Customer.`
- **many to many:** `In each population of Product is made from Material, each Product, Material combination occurs at most once.`

`exactly one` is `at most one` and `some` together. So it also says that the fact must be there.

## Do it

~~~ readings
Warehouse(.Warehouse Code) is an entity type.
Warehouse Code is a value type.
Product is kept in Warehouse.
  Each Product is kept in at most one Warehouse.
~~~

~~~ assert
["Product 'w-1' is kept in Warehouse 'north'."]
~~~

~~~ assert refused
["Product 'w-1' is kept in Warehouse 'south'."]
~~~

## Check

~~~ expect
Product 'w-1' is kept in what Warehouse?
= north
~~~

**Next:** [H3: A fact about three things](03-ternary.md)
