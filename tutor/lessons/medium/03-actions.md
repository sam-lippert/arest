# Lesson M3: See what you can do

**Goal:** Ask the app which steps an order may take now.
**Before:** M2

An answer carries the links that lead on from it. `actions` gives those that would change something: the transitions that leave the order's status, each with the call that takes it and the fields that are still to be filled in. A client shows them as buttons and needs no copy of the state machine, so it can't offer a step that the app would refuse.

## Do it

~~~ actions
["globex-1"]
~~~

## Check

~~~ expect
next Order 'globex-1'
= place: Order is confirmed. To Placed.
next Order 'acme-1'
= ship: Order is shipped. To Shipped.
~~~

**Next:** [M4: Take a step](04-submit.md)
