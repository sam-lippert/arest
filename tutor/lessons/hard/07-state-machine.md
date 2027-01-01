# Lesson H7: A state machine

**Goal:** Write a machine with a guard, and see it hold a step back.
**Before:** H6

A machine is about one object type. Its sentences say where an instance starts, and for each transition the status it leaves, the status it reaches and the fact that triggers it. A guard names a fact that must be there when the trigger is stated. Without it the trigger is stored, and moves nothing.

## Do it

~~~ readings
Return(.Return Number) is an entity type.
Return Number is a value type.
Return is of Order.
  Each Return is of exactly one Order.
Return has arrived.
Return is paid back.
State Machine Definition 'Return' is for Object Type 'Return'.
Status 'Announced' is initial in State Machine Definition 'Return'.
Transition 'pay back' is from Status 'Announced'.
Transition 'pay back' is to Status 'Settled'.
Transition 'pay back' is triggered by Event Type 'Return is paid back'.
Status 'Settled' is terminal in State Machine Definition 'Return'.
Guard 'goods are here' guards Transition 'pay back'.
Guard 'goods are here' references Fact Type 'Return has arrived'.
~~~

~~~ assert
["Return 'r-1' is of Order 'acme-1'.", "Return 'r-2' is of Order 'acme-2'.", "Return 'r-2' has arrived."]
~~~

~~~ assert
["Return 'r-2' is paid back."]
~~~

## Check

Only the return that has arrived can be paid back, and the other isn't offered the step:

~~~ expect
what Return is currently in what Status?
= r-1, Announced
= r-2, Settled
next Return 'r-1'
= none
~~~

**Next:** [H8: Change a running app](08-change-a-running-app.md)
