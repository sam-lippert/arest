# Navigation

Nobody writes an app's menus or links. They follow from the fact types and their uniqueness constraints, and `resource` answers them with every entity.

## The links of one entity

An entity offers the transitions it may take now, and the way to what it is related to. For the second, the uniqueness constraints of each fact type it plays a role in say what is on the other side:

| Uniqueness | Example | On the other side |
| --- | --- | --- |
| on the entity's role alone | each order was placed by one customer | that customer, a **peer** |
| on the other role alone | the same fact type, seen from the customer | the customer's orders, its **children** |
| on each role alone | an employee has one badge, and a badge one employee | both |
| only on the two together | a student is enrolled in many courses, and a course has many students | the **collection** of the related |

In an answer of `resource`:

- `references` are the peers.
- `links` are the collections of the fact types that have a table of their own and begin with the entity's type.
- `actions` are the transitions.

The children that stand in another type's table aren't linked yet: an order leads to its customer, but the customer doesn't lead to its orders. `get` with the customer's identifier answers them.

An object type has a collection if something is recorded about it. One of which only the name is known is shown as a value.

The answers leave out what the caller isn't authorized to see or do. An entity whose facts have been taken back offers nothing.

## The hierarchy of the object types

The same constraints order the object types. A type is a child of another if a fact type joins them and gives each instance of the first at most one of the second, as each order has one customer. This is the foreign key of the relational map.

Take away the types that are nobody's child, then those that are nobody's child among the rest, and so on. Each round is a rank. Types that are children of each other in a circle share the rank at which this stops.

The paper reads an app's views off this order: the collections of the first rank at the start, and each entity's links leading further down. The hosts don't start there yet. The root lists the collection of every table, those of the metamodel among them, and the links lead on from any of them.

## Asking for it

- `resource` with `[[]]` answers the root, with `[["Order"]]` a collection, and with `[["Order", "ord-1"]]` an entity.
- `navigate` answers the same as panes, for a client that draws them.
- `nav` answers the address patterns of all tables.

The paper gives the definitions and proofs: Theorem *Generated-control representation* and Corollary *The view hierarchy*.

Back to [the index](README.md)
