# The small declaration of the paper, section 1

Order(.OrderId) is an entity type.
Customer(.Name) is an entity type.
Order is placed by Customer / Customer places Order.
Each Order is placed by at most one Customer.
Customer ships Order.
State Machine Definition 'Order' is for Object Type 'Order'.
Status 'In Cart' is initial in State Machine Definition 'Order'.
Transition 'place' is from Status 'In Cart'.
Transition 'place' is to Status 'Placed'.
Transition 'place' is triggered by Fact Type 'Customer places Order'.
Transition 'ship' is from Status 'Placed'.
Transition 'ship' is to Status 'Shipped'.
Transition 'ship' is triggered by Fact Type 'Customer ships Order'.
