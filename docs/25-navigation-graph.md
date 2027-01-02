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

- `fields` are what is known of the entity, each by its type. This is what a page draws (see [below](#what-an-entitys-page-says)).
- `references` are the peers, and the lists that the entity is in.
- `links` are its children and its collections: one link for each fact type in which it has facts that aren't on its own row, and one for each fact type with a table of its own in which a fact about it can be entered. That list may still be empty. Its page has the form for a new fact, with the entity already filled in.
- `actions` are the transitions.

A fact type is stored once, in the table of the role that keys it, so an order's row holds its customer. Read from the customer, the same fact type has pages of its own, named by the fact type and the number of the role they begin with: `/OrderWasPlacedByCustomer.2/acme` lists the orders of acme.

An object type has a collection if something is recorded about it. One of which only the name is known is shown as a value.

A unary fact type divides a collection: some orders are paid, and the others aren't. So does a subtype. Each has a page that is the collection held to those entries, such as `/OrderIsPaid`. The collection links to it, and so does each order that is paid.

A subtype can also be stored in a table of its own, beside its supertype's. An entity of it then has a page for each, and the two link to each other.

An entry of a list shows more than its name. `items` holds what each entry has: a `Text`, a `Subtext`, a `DateText` and a `MessageText`, the properties of an iFactr list item. No reading asks for them. They are filled by the names of the values on the entity's own row and its supertypes':

| Property | Filled by a value whose name is, or ends with |
| --- | --- |
| `Text` | Title, Subject, Name, Label, Text |
| `Subtext` | Subtext, Subtitle; otherwise whom it is from and to, as in *Letter has from Address* |
| `DateText` | Timestamp, Date |
| `MessageText` | Body, Description, Summary |

A name that is just the word comes first, so *Letter has Subject* wins over *Letter has File Name*. If the first has no value for an entity, the next one fills in. An entity that no text names is called by what it is for: *Refund is for Email Address*. Its own identifier stands before that, as in `17 · ada@example.com`, since one address may have several refunds. A longer date name, such as *Due Date*, counts only if it's the only date. Longer texts are cut to one line.

The answers leave out what the caller isn't authorized to see or do. An entity whose facts have been taken back offers nothing.

### What an entity's page says

An entity's page shows its fields, and never its facts as sentences or its fact types as links. Each entry of `fields` is a name and the properties of the field:

| Property | What it holds |
| --- | --- |
| `Text` | What the field is called |
| `Type` | The object type of its values. A unary fact has none |
| `Control` | How a value is shown and edited: `textbox`, `textarea`, `datepicker`, `timepicker`, `selectlist`, `switch`, `passwordbox` and so on |
| `ConceptualDataType`, `JSONType`, `JSONFormat`, `Format`, `TextAlignment` | What the readings say of the data type |
| `Value` | The value, for a field of one value |
| `Called`, `Path` | What the entity that the value names is called, and the address of its page |
| `List` | The address of the page that holds the values, for a field of many |
| `Rules` | The rules that the value follows from |

A field is called by the noun of its value: *Order was placed on Date* is `Date`. A hyphen in the reading adds its word, so *Order has shipping- Address* is `Shipping Address`. A fact of more roles names each of them, so *Order contains Product in Quantity* is `Product · Quantity`, and a value of it is `Lamp · 2`. Where an entity has two fields of a noun, each is called by what its reading says: *Order is handled by Employee* and *Order was checked by Employee* are `Handled by Employee` and `Checked by Employee`. So are the two ends of one fact type: of *Plan upgrades to Plan*, the one plan has `Upgrades to Plan` and the other `Plan upgrades to`. The form that edits an entity and the lists that it has use the same words.

The uniqueness constraints say how many values a field has. Each order is for at most one customer, so its `Customer` is a field with that value. An order contains many products, so that field has a `List`. A page shows the values of a list in the field, and the whole list on a page of its own if it is long.

A page stands in the order in which a person asks for it:

1. What the entity is called, its status and its fields. An entity that has a `Text` is called by it.
2. What was said before it, its own text, and then its other fields whose values have a date or a text of their own, each under its name. The messages of a chat stand in the order of their dates, whole.
3. What the caller may do. An action that asks for nothing but who does it is a button. Who does it is the caller, and isn't asked for.
4. Under *Add*, the forms for new facts about it, and under *Edit* the form for its fields.
5. In a window, under *More*, what the app does by itself and what is shown elsewhere on the page.

Where one list says something about the entity and another, and the caller may enter a fact about the two, the entry leads to the form for it, which says it again. So a rule that holds a letter for a reason leads to the form in which a person says that the letter keeps the rule.

The readings can name an action and say how it looks:

```forml2
Event Label is a value type.
Transition has Event Label.
  Each Transition has at most one Event Label.
Event Style is a value type.
Transition has Event Style.
  Each Transition has at most one Event Style.
Transition 'send' has Event Label 'Send to {To}'.
Transition 'send' has Event Style 'primary'.
```

`{To}` and `{From}` are whom the entity is to and from, as its page says. The styles are `primary`, `neutral`, `secondary`, `success`, `warning` and `danger`. If some actions have a label, one without a label is the app's own to take, and stands under *More*.

## The hierarchy of the object types

The same constraints order the object types. A type is a child of another if a fact type joins them and gives each instance of the first at most one of the second, as each order has one customer. This is the foreign key of the relational map.

Take away the types that are nobody's child, then those that are nobody's child among the rest, and so on. Each round is a rank. Types that are children of each other in a circle share the rank at which this stops.

An app's views follow this order. The root lists the collections of the first rank, and each entity's links lead further down. Types that only a circle reaches have no first rank above them, so the root lists those too. Every collection is on the root or is reached from it, and that is proved (`Core/Pages.lean`).

A store also holds the metamodel and what the app's readings import, and few people want to start there. So an app can say what it displays, and the order above gives where it starts. The metamodel derives that order as `Object Type is child of Object Type`, and two rules use it:

```forml2
App displays Object Type.
App leads to Object Type. *
App lists Object Type. +
App lists Object Type in Position.
* App leads to Object Type1 iff that App displays Object Type1 and Object Type1 is child of some Object Type2 and that App displays that Object Type2.
+ App lists Object Type if that App displays that Object Type and it is not true that that App leads to that Object Type.
+ App lists Object Type if that App lists that Object Type in some Position.
```

The root then has the collections of `App lists Object Type`, and a client that can draw tabs shows them as its tabs too. Those with a `Position` come first, in its order. That way an app can start with a list that people work from, wherever else its entries are found, such as a subtype with the letters that wait for somebody: `App 'desk' lists Object Type 'Held Letter' in Position 2.` All other pages stay where they are, and links lead to them. Displayed types that are children of each other in a circle, with no parent outside it, aren't listed yet.

Somebody who may read only a part of the app starts with every one of its collections they may read, because the type that leads to one of them may be a type they can't read.

## Asking for it

- `resource` with `[[]]` answers the root, with `[["Order"]]` a collection, and with `[["Order", "ord-1"]]` an entity. `[[], "desk"]` is the root of the app `desk`.
- `navigate` answers the same as panes, for a client that draws them.
- `nav` answers the address patterns of all pages.

The paper gives the definitions and proofs: Theorem *Generated-control representation* and Corollary *The view hierarchy*.

Back to [the index](README.md)
