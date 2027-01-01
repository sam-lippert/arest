# Order Management

<!-- Exercises: state machines, transitions, guards, event types, deontic constraints,
derivation rules, subset constraints with autofill, ternary fact types,
fact-driven events, Mealy/Moore verb semantics. -->

## Entity Types

Order(.Order Number) is an entity type.
Customer(.Email) is an entity type.
LineItem(.id) is an entity type.
Shipment(.Tracking Number) is an entity type.
Payment(.Payment Id) is an entity type.
Coupon(.Coupon Code) is an entity type.

## Value Types

Order Number is a value type.
Name is a value type.
Email is a value type.
Tracking Number is a value type.
Payment Id is a value type.
Coupon Code is a value type.
Quantity is a value type.
Amount is a value type.
Discount Percent is a value type.
Discount is a value type.
Net Amount is a value type.
Shipping Address is a value type.
Billing Address is a value type.
Payment Method is a value type.
  The possible values of Payment Method are 'credit_card', 'debit_card', 'paypal', 'bank_transfer', 'crypto'.
Order Note is a value type.
Cancellation Reason is a value type.

## Readings

### Customer

Customer has Name.
  Each Customer has exactly one Name.

Customer has Shipping Address.
  Each Customer has at most one Shipping Address.

Customer has Billing Address.
  Each Customer has at most one Billing Address.

### Order

Order is placed by Customer.
  Each Order is placed by exactly one Customer.

Order has Amount. *
  Each Order has at most one Amount.

<!-- A default: the customer's address, unless the order is given one of its own. -->

Order has Shipping Address. +
  Each Order has at most one Shipping Address.

Order is confirmed.
Order is paid.
Order is shipped.
Order is delivered.
Order is cancelled.
Order is refunded.

Order has Order Note.
  Each Order has at most one Order Note.

Order has Cancellation Reason.
  Each Order has at most one Cancellation Reason.

### Line Item

LineItem belongs to Order.
  Each LineItem belongs to exactly one Order.

LineItem is for Product.
  Each LineItem is for exactly one Product.

LineItem has Quantity.
  Each LineItem has exactly one Quantity.

LineItem has Amount.
  Each LineItem has exactly one Amount.

### Coupon

Coupon has Discount Percent.
  Each Coupon has exactly one Discount Percent.

Coupon is applied to Order.
  Each Coupon is applied to at most one Order.
  For each Order, at most one Coupon is applied to that Order.

### Payment

Payment is for Order.
  Each Payment is for exactly one Order.

Payment has Amount.
  Each Payment has exactly one Amount.

Payment has Payment Method.
  Each Payment has exactly one Payment Method.

Payment is authorized.
Payment is captured.
Payment is declined.

### Shipment

Shipment is for Order.
  Each Shipment is for exactly one Order.

Shipment has Shipping Address.
  Each Shipment has exactly one Shipping Address.

## Constraints

It is obligatory that for each Order, some LineItem belongs to that Order.
It is obligatory that if some LineItem has some Quantity then that Quantity is greater than 0.
It is forbidden that some Coupon has some Discount Percent that is greater than 100.
It is forbidden that some Coupon has some Discount Percent that is less than 0.

<!-- A subset: what is shipped is an order that is paid. -->

If some Shipment is for some Order then that Order is paid.

## Derivation Rules

+ Order has Shipping Address if that Order is placed by some Customer that has that Shipping Address.

* Order has Amount1 iff Amount1 is the sum of Amount2 where some LineItem belongs to that Order and that LineItem has that Amount2.

<!-- A calculation: each step is a fact type of its own, so each can be asked for and explained. -->

Order has Discount. *
  Each Order has at most one Discount.
* Order has Discount iff some Coupon is applied to that Order and that Coupon has some Discount Percent and that Order has some Amount and some Value1 is that Amount times that Discount Percent and that Discount is that Value1 divided by Value '100'.

Order has Net Amount. *
  Each Order has at most one Net Amount.
* Order has Net Amount iff that Order has some Amount and that Order has some Discount and that Net Amount is that Amount minus that Discount.

## Instance Facts

### Order State Machine

State Machine Definition 'Order' is for Object Type 'Order'.
Status 'Draft' is initial in State Machine Definition 'Order'.
Status 'Cancelled' is terminal in State Machine Definition 'Order'.
Status 'Refunded' is terminal in State Machine Definition 'Order'.

Transition 'place' is defined in State Machine Definition 'Order'.
Transition 'place' is from Status 'Draft'.
Transition 'place' is to Status 'Placed'.
Transition 'place' is triggered by Event Type 'Order is confirmed'.

Transition 'pay' is defined in State Machine Definition 'Order'.
Transition 'pay' is from Status 'Placed'.
Transition 'pay' is to Status 'Paid'.
Transition 'pay' is triggered by Event Type 'Order is paid'.

Transition 'ship' is defined in State Machine Definition 'Order'.
Transition 'ship' is from Status 'Paid'.
Transition 'ship' is to Status 'Shipped'.
Transition 'ship' is triggered by Event Type 'Order is shipped'.

Transition 'deliver' is defined in State Machine Definition 'Order'.
Transition 'deliver' is from Status 'Shipped'.
Transition 'deliver' is to Status 'Delivered'.
Transition 'deliver' is triggered by Event Type 'Order is delivered'.

Transition 'cancel-draft' is defined in State Machine Definition 'Order'.
Transition 'cancel-draft' is from Status 'Draft'.
Transition 'cancel-draft' is to Status 'Cancelled'.
Transition 'cancel-draft' is triggered by Event Type 'Order is cancelled'.

Transition 'cancel-placed' is defined in State Machine Definition 'Order'.
Transition 'cancel-placed' is from Status 'Placed'.
Transition 'cancel-placed' is to Status 'Cancelled'.
Transition 'cancel-placed' is triggered by Event Type 'Order is cancelled'.

Transition 'refund' is defined in State Machine Definition 'Order'.
Transition 'refund' is from Status 'Delivered'.
Transition 'refund' is to Status 'Refunded'.
Transition 'refund' is triggered by Event Type 'Order is refunded'.
<!-- A guard: an order is placed when it is confirmed, if somebody is to get it. -->

Guard 'somebody orders' guards Transition 'place'.
Guard 'somebody orders' references Fact Type 'Order is placed by Customer'.

### Payment State Machine

State Machine Definition 'Payment' is for Object Type 'Payment'.
Status 'Pending' is initial in State Machine Definition 'Payment'.
Status 'Captured' is terminal in State Machine Definition 'Payment'.

Transition 'authorize' is defined in State Machine Definition 'Payment'.
Transition 'authorize' is from Status 'Pending'.
Transition 'authorize' is to Status 'Authorized'.
Transition 'authorize' is triggered by Event Type 'Payment is authorized'.

Transition 'capture' is defined in State Machine Definition 'Payment'.
Transition 'capture' is from Status 'Authorized'.
Transition 'capture' is to Status 'Captured'.
Transition 'capture' is triggered by Event Type 'Payment is captured'.

Transition 'fail' is defined in State Machine Definition 'Payment'.
Transition 'fail' is from Status 'Pending'.
Transition 'fail' is to Status 'Failed'.
Transition 'fail' is triggered by Event Type 'Payment is declined'.
