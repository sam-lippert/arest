# Rules without an end

Person(.Name) is an entity type.
Task(.Name) is an entity type.
Hours is a value type.

Person is a person.
Person is lucky. *
Person is unlucky. *
* Person is lucky iff that Person is a person and it is not true that that Person is unlucky.
* Person is unlucky iff that Person is a person and it is not true that that Person is lucky.

Hours is given.
Task takes Hours. *
* Task takes Hours3 if some Hours1 is given and that Task takes some Hours2 and Hours3 is Hours2 plus Hours1.
