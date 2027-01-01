# What is said of a subtype alone, about the facts of its supertype

Domain 'subtypes' has Description 'Constraints that hold for the instances of a subtype, and for no others of its supertype.'.

Person(.Name) is an entity type.
Tutor is a subtype of Person.
Visitor is a subtype of Person.
Age is a value type.
  The data type of Age is integer.
City(.Name) is an entity type.
Subject(.Code) is an entity type.

Person has Age.
Person lives in City.
Person knows Person.
Person is paid.
Person is an owner.
Tutor teaches Subject.
Visitor signed in.

Each Tutor has some Age.
Each Tutor lives in at most one City.
For each City, at most one Tutor lives in that City.
No Tutor knows itself.
No Visitor is an owner.

## Other wordings

It is impossible that the same Tutor teaches the same Subject more than once.
{Cat, Dog} are mutually exclusive subtypes of Animal.
Animal(.Name) is an entity type.
Animal is tame.
Animal is kept in City / City is home of Animal.
Dog fetches Thing.
Thing(.Name) is an entity type.

## A subtype that a rule gives the instances of

Old Animal is a subtype of Animal.
* Each Old Animal is an Animal that is tame.
Old Animal guards City.
