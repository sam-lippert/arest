# The order example of the paper (section 1) and of arest's README

Order(.Order Id) is an entity type.
Customer(.Name) is an entity type.

Order was placed by Customer.
  Each Order was placed by exactly one Customer.
Order is confirmed.
Order is shipped.

State Machine Definition 'Order' is for Object Type 'Order'.
Status 'In Cart' is initial in State Machine Definition 'Order'.
Transition 'place' is defined in State Machine Definition 'Order'.
Transition 'place' is from Status 'In Cart'.
Transition 'place' is to Status 'Placed'.
Transition 'place' is triggered by Event Type 'Order is confirmed'.
Transition 'ship' is defined in State Machine Definition 'Order'.
Transition 'ship' is from Status 'Placed'.
Transition 'ship' is to Status 'Shipped'.
Transition 'ship' is triggered by Event Type 'Order is shipped'.
