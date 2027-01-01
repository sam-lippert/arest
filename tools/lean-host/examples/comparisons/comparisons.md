# Values compared, in a rule and in a question

Domain 'comparisons' has Description 'Orders with amounts, and the customers who placed them.'.

Customer(.Name) is an entity type.
Order(.Number) is an entity type.
Amount is a value type.
  The data type of Amount is decimal.
Order Count is a value type.
  The data type of Order Count is integer.

Order was placed by Customer.
  Each Order was placed by exactly one Customer.
Order has Amount.
  Each Order has exactly one Amount.

Order is big. *
* Order is big iff that Order has some Amount that is at least 200.

Customer has Order Count. *
  Each Customer has at most one Order Count.
* Customer has Order Count iff Order Count is the count of Order where that Order was placed by that Customer and that Order has some Amount that is at least 200.
