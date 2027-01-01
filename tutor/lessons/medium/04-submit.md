# Lesson M4: Take a step

**Goal:** Follow a link that `actions` offered.
**Before:** M3

`submit` takes the arguments of the link: the object type, the entity and the transition. It states the fact that triggers the transition and answers the page of the order in its new status. A link that is no longer offered answers with the status 409, and changes nothing.

## Do it

~~~ submit
["Order", "globex-1", "place", []]
~~~

## Check

~~~ expect
Order 'globex-1' is currently in what Status?
= Placed
next Order 'globex-1'
= ship: Order is shipped. To Shipped.
~~~

**Next:** [M5: Ask why](05-explain.md)
