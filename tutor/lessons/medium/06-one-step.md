# Lesson M6: Several facts in one step

**Goal:** Add two orders and place one of them in a single write.
**Before:** M4

`assert` takes a list of facts and judges them together. A fact is the name of its fact type and a value for each role. Either all of them hold afterwards or none does, so you never have to clean up after half a write. A second list takes facts back in the same step: that is how a value is replaced.

## Do it

~~~ assert
[[["OrderWasPlacedByCustomer", "globex-2", "globex"], ["OrderHasAmount", "globex-2", "100"],
  ["OrderWasPlacedByCustomer", "initech-1", "initech"], ["OrderHasAmount", "initech-1", "200"],
  ["OrderIsConfirmed", "globex-2"]]]
~~~

One fact of these breaks a constraint, since the order has an amount already. So none is stored:

~~~ assert refused
[[["OrderHasAmount", "globex-2", "9"], ["OrderIsConfirmed", "initech-1"]]]
~~~

Take the old amount back in the same step, and the new one stands:

~~~ assert
[[["OrderHasAmount", "globex-2", "9"]], [["OrderHasAmount", "globex-2", "100"]]]
~~~

## Check

~~~ expect
Order 'globex-2' is currently in what Status?
= Placed
Order 'initech-1' is currently in what Status?
= Draft
Order 'globex-2' has what Amount?
= 9
~~~

**Next:** [H1: Declare an entity type](../hard/01-entity-type.md)
