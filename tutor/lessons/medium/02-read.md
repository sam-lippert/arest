# Lesson M2: Read it back

**Goal:** Know the three ways to read, and when each fits.
**Before:** M1

- `resource` answers a page: a collection, or an entity with its facts, its links and what can be done with it. A screen shows this.
- `get` answers every fact that an identifier plays a role in, by fact type.
- `query` answers the rows of a question or of a recipe. A report uses this.

## Do it

~~~ resource
[["Order"]]
~~~

~~~ resource
[["Order", "globex-1"]]
~~~

~~~ get
["globex-1"]
~~~

~~~ query
[["sel", "OrderWasPlacedByCustomer", 2, "globex"]]
~~~

## Check

~~~ expect
what Order was placed by what Customer and has some Amount that is at least 200?
= acme-1, acme
= globex-1, globex
~~~

**Next:** [M3: See what you can do](03-actions.md)
