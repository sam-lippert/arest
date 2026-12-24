# 04 · State Machines

A state machine describes how an entity transitions between statuses. In arest, state machines are first-class FORML 2: you declare them in readings, the compiler produces a transition function, and every write that states a trigger takes the instance one step from the status it holds.

## Declaring a machine

An SM declaration names the noun it tracks, its initial status, and each transition's state-machine membership, source status, and target status. Statuses reached by transitions are recognized from those transition facts, so you only need separate `Status is defined in State Machine Definition` facts for statuses that are not reached by a transition.

```forml2
State Machine Definition 'Order' is for Noun 'Order'.
Status 'In Cart' is initial in State Machine Definition 'Order'.
Transition 'place' is defined in State Machine Definition 'Order'.
Transition 'place' is from Status 'In Cart'.
Transition 'place' is to Status 'Placed'.
Transition 'ship' is defined in State Machine Definition 'Order'.
Transition 'ship' is from Status 'Placed'.
Transition 'ship' is to Status 'Shipped'.
```

### Mealy and Moore semantics

Both are supported. `Verb is performed during Transition X` attaches a verb action to a transition (Mealy: output depends on transition). `Verb is performed in Status X` attaches a verb action to a status (Moore: output depends on current state).

```forml2
Verb 'notify' is performed during Transition 'place'.
Verb 'send reminder' is performed in Status 'Placed'.
```

## Facts as events

The paper section *Facts as Events* describes how creating a fact fires an event whose type is the fact type. A transition that declares its trigger as a fact type is taken when a write states such a fact.

```forml2
Transition 'place' is triggered by Event Type 'Order Placed'.
Event Type 'Order Placed' is created by Verb 'place'.
```

The current status is a stored fact, and so is each transition passed. A write takes the instance its trigger names from the status it holds to the transition's target, and reads none of its history. The event is the write, not the row: stating a trigger again is an event again, though the store holds the fact already. A fact that a replaced row states unchanged is no event.

One trigger takes one step. A write is a set of facts, so triggers stated together have no order of their own: they are taken in the order of the machine's transitions, and an entity can go from its initial status to its terminal one in a single write.

Withdrawing the trigger of the step taken last takes that step back. Withdrawing an earlier one leaves the entity where it stands.

External events (a webhook, a peer message, a Kafka topic) enter the same stream. The machine does not care whether the event came from a local write or an outside source; both are elements of the event sequence `E`.

## Transition = condition chain

The transition function is a chain of conditions (Backus 11.2.4). Given `⟨status, event⟩`, it checks each declared transition in order. The first whose predicate matches returns the target status; if none match, the current status is returned unchanged.

```
transition(s, e) = (p₁ → s'₁ ; (p₂ → s'₂ ; ... ; s)) : ⟨s, e⟩
```

An event with no transition to take does not raise an error. Its fact is stored and the state stays as it is, then and later. A recompile carries each status to the new store, so no event is applied twice.

## Guards

A guard says what has to hold for a transition to be taken. It is asked when the trigger is stated: each guard of the transition needs, for every fact type it references, a fact that names one of the trigger's players first.

```forml2
Guard 'payment' guards Transition 'ship'.
Guard 'payment' references Fact Type 'Order is paid'.
```

An order whose shipping is stated before it is paid stays where it is, and paying it moves nothing. State the shipping again to take the step.

To take a step when a condition comes to hold, make the condition the trigger, as a derived fact type:

```forml2
Order is settled. *
* Order is settled if that Order is paid and that Order is packed.
Transition 'ship' is triggered by Event Type 'Order is settled'.
```

The write that makes the rule give `Order is settled` is the event. Where such a rule reads a status, the step one trigger takes can give the next, and both are taken in the same write.

## Terminal states and deletion

A status with no outgoing transitions is terminal. Corollary: Deletion says that an entity in a terminal state has `links(s) = ∅` and is excluded from query results by restriction.

```forml2
Status 'Archived' is terminal in State Machine Definition 'Order'.
Transition 'archive' is defined in State Machine Definition 'Order'.
Transition 'archive' is from Status 'Shipped'.
Transition 'archive' is to Status 'Archived'.
```

Tenants who prefer soft-delete declare an Archived status; those who want hard-delete can `retract` the facts directly.

## Multiple statuses, one SM per noun

Each noun has at most one SM definition. If you need several concurrent workflows on the same entity (an Order has both a payment status and a shipping status), either:

1. Model the combinations as a single SM with product statuses (`Paid-Pending-Shipment`, `Paid-Shipped`, etc.). Works but explodes.
2. Model the distinct aspects as sub-entities (Payment and Shipment each tied to an Order), each with its own SM. Usually cleaner.

The alethic constraint `For each Noun, at most one State Machine Definition is for that Noun.` is in the metamodel and will reject multiple SMs on one noun.

## Shared status names across SMs

Two SMs on different nouns may declare the same status name (e.g. both `Domain Change` and `Merge` have a `Proposed`). The engine disambiguates by the explicit `State Machine Definition is for Noun` binding — `Status 'Proposed'` lives in `DomainChangeSM` for Domain Change entities and in `MergeSM` for Merge entities. They do not collide.

The disambiguation only works when each SM declares the binding explicitly. A reading like `Initial Merge Status is 'Proposed'` (without a `State Machine Definition is for Noun 'Merge'` line) leaves the noun unbound — `compile_sm_init_for` is per-noun, so no SM init derivation fires for unbound entities. Pinned by `compile_picks_dc_sm_for_domain_change_noun_despite_shared_status` and `compile_picks_merge_sm_for_merge_noun_despite_shared_status` in `crates/arest/src/compile.rs`.

## A process does not loop

A status no transition of its machine can lead back to is a process that goes forward. The metamodel says so:

> It is impossible that some Status is reached again in some State Machine Definition.

What would have looped is an instance of its own: a retry is an attempt, a revision a new design. So an instance takes each transition at most once.

## HATEOAS

Transition links are part of Theorem 4: HATEOAS as Projection. The response for an entity includes only the transitions whose `from` status matches the current one (plus any supertype-inherited transitions).

```json
{
  "id": "ord-1",
  "status": "Placed",
  "_links": {
    "ship": { "href": "/orders/ord-1/transition", "method": "POST", "event": "ship" }
  }
}
```

An agent consuming this response sees exactly the valid next moves. Attempting an event whose link was not listed moves nothing, by the transition chain, so safety is preserved even when the client is confused.

## What's next

State machines describe change over time. [Derivation rules](05-derivation-rules.md) describe what else follows from the current facts.
