# State machines

A state machine says which statuses an instance goes through and what moves it from one to the next. You declare it in readings, about one object type.

## Declaring a machine

```forml2
Order is confirmed.
Order is shipped.

State Machine Definition 'Order' is for Object Type 'Order'.
Status 'In Cart' is initial in State Machine Definition 'Order'.
Transition 'place' is from Status 'In Cart'.
Transition 'place' is to Status 'Placed'.
Transition 'place' is triggered by Event Type 'Order is confirmed'.
Transition 'ship' is from Status 'Placed'.
Transition 'ship' is to Status 'Shipped'.
Transition 'ship' is triggered by Event Type 'Order is shipped'.
Status 'Shipped' is terminal in State Machine Definition 'Order'.
```

A transition names the status it leaves, the status it reaches and its trigger. It belongs to the machine whose statuses it joins, starting from the initial one. The statuses follow from the transitions, so only the initial and terminal ones need a sentence of their own.

An object type has at most one machine. Where an order has a payment and a delivery that each go their own way, make `Payment` and `Delivery` object types with a machine each. Two machines may use the same status name. A transition that leaves such a status names its machine:

```forml2
Transition 'ship' is defined in State Machine Definition 'Order'.
```

## Facts are events

A transition's trigger is a fact type. When a write states a fact of it, the instance that the fact names takes the transition, if it stands in the status the transition leaves:

```json
{ "name": "assert", "arguments": { "args": [[["OrderIsShipped", "ord-1"]]] } }
```

The event is the write, not the row. Stating a trigger again is an event again, though the store already holds the fact. A replaced entity's other facts, stated unchanged, are no events.

An event needs no time. Where it matters when it happened, give the trigger a role for it, as in `Order is shipped at Timestamp`. A caller that leaves the time out means now (see [What a caller is offered](#what-a-caller-is-offered)). There is no separate log of events: the fact that moved an instance is the event, and the store has it with everything it says.

The status is stored, and so is each transition an instance has passed. A write reads the status the instance has and none of its history.

A rule reads the status as a fact like any other. Every instance is an Object Type Instance, of which the metamodel says `Object Type Instance is currently in Status`, so an Order can be said to be in one:

```forml2
Order is to be packed. *
* Order is to be packed iff that Order is currently in Status 'Placed'.
```

- **One trigger takes one step.** Triggers stated in one write have no order among themselves. They are taken in the order of the machine's transitions, so one write can take an instance several steps.
- **A trigger with no transition to take moves nothing,** then or later. Its fact is stored.
- **Withdrawing the trigger of the last step takes that step back,** where a write stated it. Withdrawing an earlier one leaves the instance where it stands. A step that a derived fact triggered stands when the fact no longer follows, since the condition held when the step was taken.

A fact that arrives from [another system](08-federation.md) is an event like any other.

## A status that holds a machine

A status can hold a machine of its own:

```forml2
State Machine Definition 'ticket' is for Object Type 'Ticket'.
Status 'open' is initial in State Machine Definition 'ticket'.
Status 'open' has sub-machine State Machine Definition 'open ticket'.
Status 'received' is initial in State Machine Definition 'open ticket'.
```

A new ticket stands in `received`. It can take the transitions of the inner machine, and those that leave `open`, whichever inner status it stands in. An inner status that no inner transition leaves is an end of the inner machine: the event that takes a ticket there takes it on by the outer transition from that status, if the same fact type triggers one.

## Guards

A guard says what must hold for a transition to be taken:

```forml2
Order is paid.
Guard 'payment' guards Transition 'ship'.
Guard 'payment' references Fact Type 'Order is paid'.
```

It is asked when the trigger is stated, over the facts that the event finds: those of the store and those stated with it, and not what rules conclude from the event. So an action that a page offers is an action that is taken. An order that is shipped before it is paid stays where it is, and paying it moves nothing. State the shipping again to take the step.

To take a step as soon as a condition holds, make the condition the trigger, as a derived fact type:

```forml2
Order is paid.
Order is packed.
Order is settled. *
* Order is settled if that Order is paid and that Order is packed.
Transition 'ship' is triggered by Event Type 'Order is settled'.
```

The write that makes `Order is settled` true is the event. Where the rule reads a status, one step can lead to the next in the same write.

A write can state one trigger and make a rule conclude another. The stated one is taken first, and the concluded one is then judged from the status that the instance has reached.

## Doing something on a transition

A predicate can be performed during one transition, or in a status, which means during every transition that enters it:

```forml2
Predicate 'send receipt' is performed during Transition 'place'.
Predicate 'notify carrier' is performed in Status 'Shipped'.
```

What a predicate does is a call to another system, which [Federation](08-federation.md#calling-a-service) describes. The host makes the call after the write is committed. Until it is made, the store holds the fact that it is owed.

## A process doesn't loop

No status may be reached again. The metamodel says so of every machine:

> It is impossible that some Status is reached again in some State Machine Definition.

Whatever would have looped is an instance of its own. A retry is another attempt, a revision another version.

In return, every run ends: it takes at most as many transitions as its machine has statuses, less one. From the status an instance is in follow the transitions it may still take and the statuses it may still reach, so what is left of a process is known while it runs and can be held to a deadline.

## The end of a process

An instance in a status that no transition leaves offers no further step. It stays in its collection with its facts. To remove an entity and its facts, use `retract`.

## What a caller is offered

`actions` answers the transitions that an instance may take now and that the caller is allowed to take, each with its link. Of the transitions that one fact type triggers it answers the one the event would take:

```json
[[["transition", "ship"], ["fact type", "OrderIsShipped"], ["role", 1], ["to", "Shipped"],
  ["submit", ["submit", "Order", "ord-1", "ship"]], ["fields", []]]]
```

A client that follows only these links can't take a wrong step. An offer that has gone stale is refused when it is submitted.

`fields` are the other roles of the event, each with its position and its object type. One of them is the caller's own, and has their value as a third member:

- the role that a constraint has the writer fill,
- or else the first role that a User plays,
- or that an instance plays which the readings give each user at most one of, as in `For each User, at most one Clerk has that User`.

So if a clerk accepts an order, the caller is offered `[["1", "Clerk", "ann@example.com"]]`. A submission can leave that field out, or name another clerk.

A role for a time has `now` as its third member. So where a clerk accepts an order at a time, a submission that leaves it out means the moment it is made. Another time can be given.

Next: [Derivation rules](05-derivation-rules.md)
