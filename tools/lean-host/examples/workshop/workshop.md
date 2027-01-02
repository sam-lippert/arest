# The forms of Halpin's definitions, said of a workshop

Domain 'workshop' has Description 'Workers, the tools they hold, the towns they come from and the jobs they charge for.'.

Worker(.Name) is an entity type.
Tool(.Tag) is an entity type.
  Tool is independent.
Region(.Code) is an entity type.
Town(.Name) is an entity type.
Job(.Nr) is an entity type.
Grade(.Code) is an entity type.
  The possible values of Grade are 'A', 'B', 'C'.
Mark(.Nr) is an entity type.
Population is a value type.
  The data type of Population is integer.
Quantity is a value type.
  The data type of Quantity is integer.
Euros is a value type.
  The data type of Euros is decimal.

Worker holds Tool.
Worker is trained.
Worker is retired.
Worker comes from Town.
  Each Worker comes from at most one Town.
Town is in Region.
  Each Town is in at most one Region.
Town has Population.
  Each Town has at most one Population.
Job has Quantity.
  Each Job has exactly one Quantity.
Job has unit- Euros.
  Each Job has exactly one unit- Euros.

## Two predicates of one subject

Worker is trusted. *
* Worker is trusted iff that Worker is trained and holds some Tool.

## What is there, whether or not a fact says more of it

Worker lacks Tool. *
* Worker1 lacks Tool1 iff Worker1 exists and Tool1 exists and it is not true that Worker1 holds Tool1.

## Who belongs to a subtype

Newcomer is a subtype of Worker.
* Each Newcomer is a Worker where it is not true that that Worker is trained.
Foreman is a subtype of Worker.
* Each Foreman is a Worker that is trained and is not retired and that holds some Tool.
Big Town is a subtype of Town.
* Each Big Town is a Town that is in Region 'N' and has Population >= 1000000.

## One condition or another

Worker has Grade. *
* Worker has Grade iff Worker is some Foreman and Grade = 'A' or Worker is some Newcomer and Grade = 'B' or that Worker is retired and Grade = 'C'.
Worker is welcome. *
* Worker is welcome iff that Worker is more or less known or that Worker comes from some Big Town.
Worker is more or less known.

## Two values of one type

Job has total- Euros. *
* Job has total- Euros1 iff that Job has some Quantity and that Job has some unit- Euros2 and that Euros1 is that Quantity times that Euros2.

## A list with numbers

Worker judged Worker to have Mark with Tool.
  For each Worker1, Worker2 and Tool, that Worker1 judged that Worker2 to have at most one Mark with that Tool.
