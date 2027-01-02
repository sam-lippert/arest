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
[["explains", [["SpeciesKilledPerson", "adder", "guest"]], [["PersonDiedWithoutAWound", "guest"]], [],
  [[[["SpeciesKilledPerson", "adder", "guest"], ["SpeciesIsVenomous", "adder"]],
    "+ Person died without a wound if some Species killed that Person and that Species is venomous",
    ["PersonDiedWithoutAWound", "guest"]]], []]]
```

The rule needs a venomous killer. The store knows two, so there are two events to judge. The subset constraint leaves the one that reaches the room. A new fact, such as a second opening, changes the answer the next time you ask.

Each row holds the events, the observed facts that follow from them, what else follows, the inferences those facts rest on, and the obligations that the events would break. An obligation rules no event out. The observed facts are left out while the events are judged, so none explains itself. Nothing is stored.

An implication alone asserts neither what it reads nor what it concludes. An inference is the implication with both asserted: the facts hold, the rule holds, and so the fact it concludes from them holds, "p, therefore q". The metamodel names the form `E, therefore F.` among its inference patterns. Each inference is a list of those three, and together they lead from an observed fact down to facts that were entered.

## What it looks for

`explain` works back through the rules, so its cost grows with the rules and the missing facts on the way, and not with every combination of values. It looks for one event, and for two where no single event explains the observation. To judge other events, name them in a second argument.

It doesn't rank the explanations. If several remain, look for a fact that tells them apart.

It also doesn't find new rules. The metamodel has a vocabulary for candidate rules ([metamodel/induction.md](../metamodel/induction.md)), but no verb searches for them.

## Laws as rules

A law of logic is written like any other rule, and `explain` tries every law that could conclude what was observed. Say what a proposition implies, what is given and what is rejected. `Proposition` is an [entity type of the metamodel](12-statements.md), so you don't declare it:

```forml2
Proposition implies Proposition.
Proposition is given.
Proposition is rejected.

Proposition is asserted. *
* Proposition is asserted if that Proposition is given.
* Proposition2 is asserted if Proposition1 is asserted and Proposition1 implies Proposition2.

Proposition is refuted. *
* Proposition is refuted if that Proposition is rejected.
* Proposition1 is refuted if Proposition1 implies Proposition2 and Proposition2 is refuted.

It is impossible that some Proposition is asserted and that Proposition is refuted.
```

The second rule of `is asserted` is inference, the second rule of `is refuted` is transposition, and the constraint says that nothing is both. Say that `it rained` and `the sprinkler ran` each imply `the grass is wet`, which implies `the shoes are wet`, that `the sprinkler ran` implies `the tap was open`, and that `the tap was open` is rejected. Asked what explains that the shoes are wet, `explain` answers three events: that it rained, that the grass is wet, or that the shoes are wet is given. It leaves the sprinkler out, because giving it would assert what transposition refutes. The row for the rain names its chain, link by link:

```json
[[[["PropositionIsAsserted", "the grass is wet"], ["PropositionImpliesProposition", "the grass is wet", "the shoes are wet"]],
  "* Proposition2 is asserted if Proposition1 is asserted and Proposition1 implies Proposition2",
  ["PropositionIsAsserted", "the shoes are wet"]],
 [[["PropositionIsAsserted", "it rained"], ["PropositionImpliesProposition", "it rained", "the grass is wet"]],
  "* Proposition2 is asserted if Proposition1 is asserted and Proposition1 implies Proposition2",
  ["PropositionIsAsserted", "the grass is wet"]],
 [[["PropositionIsGiven", "it rained"]],
  "* Proposition is asserted if that Proposition is given",
  ["PropositionIsAsserted", "it rained"]]]
```

Back to [Derivation rules](05-derivation-rules.md)
