# Lesson E2: Ask a question

**Goal:** Enter two orders and ask about them in the words of the readings.
**Before:** E1

A question uses the same words as the sentences that describe the app. Each `what` is a column of the answer. Nobody guesses what you mean: where the words fit no fact type, the answer says which clause it is and what the nearest reading is.

## Do it

~~~ create
[{"Order": "acme-1", "OrderWasPlacedByCustomer": "acme", "OrderHasAmount": "250"}]
~~~

~~~ create
[{"Order": "acme-2", "OrderWasPlacedByCustomer": "acme", "OrderHasAmount": "40"}]
~~~

~~~ query
["what Order was placed by Customer 'acme' and has what Amount?"]
~~~

## Check

~~~ expect
what Order was placed by Customer 'acme' and has what Amount?
= acme-1, 250
= acme-2, 40
Order 'acme-1' was placed by Customer 'acme'?
= yes
~~~

**Next:** [E3: Get a summary](03-synthesize.md)
