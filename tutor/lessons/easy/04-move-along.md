# Lesson E4: Move an order along

**Goal:** Give orders a life cycle and take one a step further.
**Before:** E3

An order is placed, and then it is shipped. A state machine says so in sentences too: which status an order begins in, and which fact moves it from one to the next. The fact is the event. Stating that an order is confirmed is what moves it.

## Do it

~~~ readings
Order is confirmed.
Order is shipped.
State Machine Definition 'Order' is for Object Type 'Order'.
Status 'Draft' is initial in State Machine Definition 'Order'.
Transition 'place' is from Status 'Draft'.
Transition 'place' is to Status 'Placed'.
Transition 'place' is triggered by Event Type 'Order is confirmed'.
Transition 'ship' is from Status 'Placed'.
Transition 'ship' is to Status 'Shipped'.
Transition 'ship' is triggered by Event Type 'Order is shipped'.
~~~

Say it in words, and the order moves:

~~~ assert
["Order 'acme-1' is confirmed."]
~~~

## Check

~~~ expect
Order 'acme-1' is currently in what Status?
= Placed
Order 'acme-2' is currently in what Status?
= Draft
~~~

**Note:** The orders were there before the machine was. They stand in its first status.

**Next:** [M1: Create an entity](../medium/01-create.md)
