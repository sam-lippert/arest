# An order desk with users: each control is offered only to who may take it

Order(.Order Id) is an entity type.
Customer(.Name) is an entity type.

Order was placed by Customer.
  Each Order was placed by exactly one Customer.
Order is confirmed.
Order is shipped.
Customer has Phone Nr.
  Each Customer has at most one Phone Nr.
Phone Nr is a value type.
Priority is a value type.
Order has Priority. +
  Each Order has at most one Priority.
+ Order has Priority 'normal' if that Order was placed by some Customer.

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
Order is to be packed. *
* Order is to be packed iff that Order is currently in Status 'Placed'.

Access Role 'clerk' is authorized for Permission 'create' on Function 'Order'.
Access Role 'clerk' is authorized for Permission 'read' on Function 'Order'.
Access Role 'clerk' is authorized for Permission 'update' on Function 'Order'.
Access Role 'clerk' is authorized for Permission 'create' on Function 'Customer'.
Access Role 'clerk' is authorized for Permission 'read' on Function 'Customer'.
Access Role 'packer' is authorized for Permission 'read' on Function 'Order'.
Access Role 'packer' is authorized for Permission 'create' on Function 'OrderIsShipped'.
Object Type 'Status' has Permission 'read'.
User 'cleo' has Access Role 'clerk'.
User 'paco' has Access Role 'packer'.
User 'cleo' is authenticated.
User 'paco' is authenticated.
User 'eve' is authenticated.
User 'ann' is authenticated.

# A customer reads the orders that they placed, and no one else's customer page.
Customer signs in as User.
  Each Customer signs in as at most one User.
+ User is authorized for Permission 'read' on Function 'Customer' if some Customer signs in as that User.
