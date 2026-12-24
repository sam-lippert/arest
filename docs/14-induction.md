# Abduction

Deduction asks what follows from the facts. Abduction asks the reverse: which events would explain what was observed? An observation is what follows from consistent events. So the verb `explain` looks for events from which the observation follows, and that no constraint rules out together with the facts there are.

## Writing readings that can explain

The readings need no hypotheses and no list of suspects. Say the domain:

- the event, as a fact type that is entered;
- what the event leaves behind, by rules whose conclusions are marked `+`, so that a trace can also be entered where it is observed;
- what can happen, as constraints.

```forml2
Species killed Person.
  For each Person, at most one Species killed that Person.
Species is venomous.
Species can cross Opening.
Opening leads into Room.
Person slept in Room.
Species reaches Room. *
* Species reaches Room iff that Species can cross some Opening and that Opening leads into that Room.

If some Species killed some Person then that Species reaches some Room where that Person slept in that Room.

Person died without a wound. +
+ Person died without a wound if some Species killed that Person and that Species is venomous.
```

Say that the store knows of a cat, a venomous adder and a venomous spider. The guest slept in the east room, which has only a ventilator, and only the adder can cross it.

## Asking

```json
{ "name": "explain", "arguments": { "args": [[["PersonDiedWithoutAWound", "guest"]]] } }
```

```json
[["explains", [["SpeciesKilledPerson", "adder", "guest"]], [["PersonDiedWithoutAWound", "guest"]], []]]
```

The rule needs a venomous killer. The store knows two, so there are two events to judge. The subset constraint leaves the one that reaches the room. A new fact, such as a second opening, changes the answer the next time you ask.

Each row holds the events, the observed facts that follow from them, and what else follows. The observed facts are left out while the events are judged, so none explains itself. Nothing is stored.

## What it looks for

`explain` works back through the rules, so its cost grows with the rules and the missing facts on the way, and not with every combination of values. It looks for one event, and for two where no single event explains the observation. To judge other events, name them in a second argument.

It doesn't rank the explanations. If several remain, look for a fact that tells them apart.

It also doesn't find new rules. The metamodel has a vocabulary for candidate rules ([metamodel/induction.md](../metamodel/induction.md)), but no verb searches for them.

Back to [Derivation rules](05-derivation-rules.md)
