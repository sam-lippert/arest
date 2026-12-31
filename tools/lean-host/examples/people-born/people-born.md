# The people of Halpin 2001, section 2.2, each with a year of birth

Domain 'people' has Description 'Halpin 2001, section 2.2.'.

Person(.FirstName) is an entity type.
City(.Name) is an entity type.
Year(.AD) is an entity type.
Child Count is a value type.

Person lives in City.
  Each Person lives in some City.
  Each Person lives in at most one City.
Person was born in Year.
  Each Person was born in at most one Year.
  Each Person was born in some Year.
Person is a brother of Person.
  No Person is a brother of itself.
Person is a parent of Person.
  No Person is a parent of itself.
Person is an uncle of Person. *
* Person1 is an uncle of Person2 iff Person1 is a brother of some Person3 and that Person3 is a parent of Person2.
Person has Child Count. *
* Person1 has Child Count iff Child Count is the count of Person2 where Person1 is a parent of Person2.
