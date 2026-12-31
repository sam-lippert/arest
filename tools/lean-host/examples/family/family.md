# Derivation: negation, counts, sums and recursion, and obligations

Person(.Name) is an entity type.
Task(.Name) is an entity type.
Hours is a value type.
  The data type of Hours is integer.
Child Count is a value type.

Person is a parent of Person / Person is a child of Person.
  No Person is a parent of itself.
Person is an ancestor of Person. *
* Person1 is an ancestor of Person2 if Person1 is a parent of Person2.
* Person1 is an ancestor of Person3 if Person1 is a parent of some Person2 and that Person2 is an ancestor of Person3.
No Person is an ancestor of itself.

Person is retired.
Person is childless. *
* Person is childless iff that Person is retired and it is not true that that Person is a parent of some Person2.
Person has Child Count. **
** Person1 has Child Count iff Child Count is the count of Person2 where Person1 is a parent of Person2.

Task needs Hours.
  Each Task needs at most one Hours.
Task is done by Person.
  Each Task is done by at most one Person.
Person works Hours. *
* Person works Hours1 iff Hours1 is the sum of Hours2 where some Task is done by that Person and that Task needs Hours2.
Person is busy. **
** Person is busy if that Person works some Hours and that Hours is greater than 40.

It is obligatory that each Task is done by some Person.
It is forbidden that some Person is retired and that Person is busy.
Each Person is a parent of at most 3 instances of Person.
