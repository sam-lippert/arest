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
- `links` are its children and its collections: one link for each fact type in which it has facts that aren't on its own row.
- `actions` are the transitions.

A fact type is stored once, in the table of the role that keys it, so an order's row holds its customer. Read from the customer, the same fact type has pages of its own, named by the fact type and the number of the role they begin with: `/OrderWasPlacedByCustomer.2/acme` lists the orders of acme.

An object type has a collection if something is recorded about it. One of which only the name is known is shown as a value.

The answers leave out what the caller isn't authorized to see or do. An entity whose facts have been taken back offers nothing.

## The hierarchy of the object types

The same constraints order the object types. A type is a child of another if a fact type joins them and gives each instance of the first at most one of the second, as each order has one customer. This is the foreign key of the relational map.

Take away the types that are nobody's child, then those that are nobody's child among the rest, and so on. Each round is a rank. Types that are children of each other in a circle share the rank at which this stops.

An app's views follow this order. The root lists the collections of the first rank, and each entity's links lead further down. Types that only a circle reaches have no first rank above them, so the root lists those too. Every collection is on the root or is reached from it, and that is proved (`Core/Pages.lean`).

Somebody who may read only a part of the app starts with every collection they may read, because the type that leads to one of them may be a type they can't read.

## Asking for it

- `resource` with `[[]]` answers the root, with `[["Order"]]` a collection, and with `[["Order", "ord-1"]]` an entity.
- `navigate` answers the same as panes, for a client that draws them.
- `nav` answers the address patterns of all pages.

The paper gives the definitions and proofs: Theorem *Generated-control representation* and Corollary *The view hierarchy*.

Back to [the index](README.md)
