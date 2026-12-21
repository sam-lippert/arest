Domain 'Service desk' has Description 'Support cases and the work available on each case.'.

Support Case(.id) is an entity type.
Case Title is a value type.
Case Priority is a value type.
Case Topic is a value type.
Support Case has Case Title / Case Title names Support Case.
  Each Support Case has at most one Case Title.
Support Case has Case Priority.
  Each Support Case has at most one Case Priority.
Support Case concerns Case Topic.
  Each Support Case, Case Topic combination occurs at most once in the population of Support Case concerns Case Topic.
Support Case is assigned.
Support Case is closed.
Case Resolution is a value type.
Case Resolution resolves Support Case.
  For each Support Case, at most one Case Resolution resolves that Support Case.

State Machine Definition 'Case handling' is for Object Type 'Support Case'.
Status 'New' is initial in State Machine Definition 'Case handling'.
Status 'Closed' is terminal in State Machine Definition 'Case handling'.
Transition 'Assign case' is defined in State Machine Definition 'Case handling'.
Transition 'Assign case' is from Status 'New'.
Transition 'Assign case' is to Status 'Assigned'.
Transition 'Assign case' is triggered by Event Type 'Support Case is assigned'.
Transition 'Close case' is defined in State Machine Definition 'Case handling'.
Transition 'Close case' is from Status 'Assigned'.
Transition 'Close case' is to Status 'Closed'.
Transition 'Close case' is triggered by Event Type 'Support Case is closed'.
Transition 'Resolve with a note' is defined in State Machine Definition 'Case handling'.
Transition 'Resolve with a note' is from Status 'Assigned'.
Transition 'Resolve with a note' is to Status 'Closed'.
Transition 'Resolve with a note' is triggered by Event Type 'Case Resolution resolves Support Case'.

Support Case 'SC-1042' has Case Title 'Change the delivery address'.
Support Case 'SC-1042' has Case Priority 'High'.
Support Case 'SC-1042' concerns Case Topic 'Delivery'.
Support Case 'SC-1042' concerns Case Topic 'Address change'.
Support Case 'SC-1043' has Case Title 'Request a copy of an invoice'.
Support Case 'SC-1043' has Case Priority 'Normal'.
Support Case 'SC-1043' concerns Case Topic 'Billing'.
Support Case 'SC-1043' is assigned.
Support Case 'SC-1044' has Case Title 'Confirm an order cancellation'.
Support Case 'SC-1044' has Case Priority 'Normal'.
Support Case 'SC-1044' concerns Case Topic 'Orders'.
Support Case 'SC-1044' is assigned.
Support Case 'SC-1044' is closed.
