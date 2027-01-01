# Lesson M5: Ask why

**Goal:** Find out what a fact follows from, and what would follow from one.
**Before:** M4

`explain` works back from what you observe to the events that it can follow from. `consequences` goes the other way: it says what the rules would conclude from facts that you only suppose. Neither stores anything, so you can ask before you act.

## Do it

~~~ explain
[[["OrderIsConfirmed", "globex-1"]]]
~~~

~~~ consequences
["OrderIsShipped", [["globex-1"]]]
~~~

## Check

Nothing has been shipped by asking:

~~~ expect
Order 'globex-1' is shipped?
= no
~~~

**Next:** [M6: Several facts in one step](06-one-step.md)
