# Lesson H4: A rule

**Goal:** Let a fact follow from others.
**Before:** H3

Nobody enters that a customer is premium. It follows from their orders. A rule says from what, and every write derives its conclusions again, so they are never out of date.

The mark after a fact type says where its facts come from, and each rule opens with the same mark:

| Mark | Facts are |
| --- | --- |
| none | entered |
| `*` | derived, and nobody can enter one |
| `**` | derived, and kept in a table |
| `+` | derived or entered |
| `++` | derived or entered, and kept |

`iff` says that the condition is the whole definition. `if` gives one way of several.

## Do it

~~~ readings
Order Count is a value type.
Customer has Order Count. *
  Each Customer has at most one Order Count.
* Customer has Order Count iff Order Count is the count of Order where that Order was placed by that Customer.
Customer is premium. *
* Customer is premium iff that Customer has some Order Count that is at least 2.
~~~

A derived fact can't be entered by hand:

~~~ assert refused
["Customer 'initech' is premium."]
~~~

## Check

~~~ expect
what Customer has what Order Count?
= acme, 2
= globex, 2
= initech, 1
what Customer is premium?
= acme, globex
~~~

**Note:** Take one of acme's orders back, and acme is no longer premium. A conclusion stands as long as what it follows from does.

**Next:** [H5: An obligation](05-obligation.md)
