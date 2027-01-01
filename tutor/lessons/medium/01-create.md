# Lesson M1: Create an entity

**Goal:** Add an order with `create`, and see what happens when a fact is missing.
**Before:** the easy track

`create` takes one object: the collection with the new identifier, and a fact type with a value for each other fact. The write is one step. The rules derive what follows from it, the constraints judge the result, and then it is stored whole or refused whole.

## Do it

~~~ create
[{"Order": "globex-1", "OrderWasPlacedByCustomer": "globex", "OrderHasAmount": "400"}]
~~~

An order without a customer is refused, and the answer is the sentence that it breaks:

~~~ create refused
[{"Order": "nobody-1", "OrderHasAmount": "400"}]
~~~

## Check

~~~ expect
Order 'globex-1' has what Amount?
= 400
what Order was placed by Customer 'globex'?
= globex-1
~~~

**Next:** [M2: Read it back](02-read.md)
