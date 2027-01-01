# Counts of facts that are things, and of things whose facts the store may lack

Domain 'counts-known' has Description 'Whose number is known.'.

Person(.Name) is an entity type.
Club(.Name) is an entity type.
Badge(.Nr) is an entity type.
Guest(.Name) is an entity type.
Client(.Name) is an entity type.
Size is a value type.
  The data type of Size is integer.

Person is a member of Club.
Membership objectifies "Person is a member of Club".
Membership earned Badge.

Membership has Size. *
  Each Membership has at most one Size.
* Membership has Size iff Size is the count of Badge where that Membership earned that Badge.

## A Guest may wear more Badges than the store knows of: a count is of those that are known

Object Type 'Guest' is declared open-world.
Person knows Guest.
Guest wears Badge.

Guest has Size. *
  Each Guest has at most one Size.
* Guest has Size iff Size is the count of Badge where that Guest wears that Badge.

## Another system says what a Client is billed for

Object Type 'Client' is backed by Federation 'billing'.
Person serves Client.
Client is billed for Badge.
Client is read.

Client is known to have Size. *
  Each Client is known to have at most one Size.
* Client is known to have Size iff Size is the count of Badge where that Client is billed for that Badge.

Client has Size. *
  Each Client has at most one Size.
* Client has Size iff that Client is read and Size is the count of Badge where that Client is billed for that Badge.
