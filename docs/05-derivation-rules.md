# 05 · Derivation Rules

A derivation rule says "when these facts are present, this fact is also present." The rule is forward-chained on every `create` until the population reaches a fixed point at which no new derived facts are produced. Derivation is monotonic (rules only add facts, never remove them) and terminating (the population is finite).

## Syntax

A derived fact type has two things: a **mode** that declares how the derivation relates to assertion, and a **rule body** that specifies the condition.

### Mode (marker on the fact type)

Halpin ORM 2 uses three graphical markers on derived fact types. In FORML 2 textual form the marker is a separate token, whitespace-separated, suffixed to the reading in `## Fact Types` and prefixed to the rule in `## Derivation Rules`.

| Marker | Mode | Semantics |
|---|---|---|
| `*` | fully derived | The fact type is always computed from the rule. Asserting directly is a violation. |
| `**` | derived and stored | Same as `*`, but materialized for performance (e.g., a SQL trigger produces the stored column). |
| `+` | semi-derived | The fact type can be computed from the rule, AND may be asserted directly. Used where the rule is a sufficient condition but not the only path. Where a constraint allows one value, what the rule gives is the default: an asserted value takes its place, and the default is back when that value is retracted. Where no rule is given, the fact type holds what is asserted, and another rule may deny it (`it is not true that`). |

The parser translates the marker into a `Fact Type has Derivation Mode` instance fact against the metamodel (see `readings/core.md`). Downstream generators read the mode and decide whether to emit storage, a trigger, or a view.

### Rule body (iff for full, if for partial)

The body uses `iff` for a full derivation (the rule is both necessary AND sufficient) or `if` for a partial derivation (the rule is sufficient; other paths may also populate the fact). Halpin ORM 2 (ORM2.pdf, p. 8): "Iff-rules are used for full derivation, and if-rules for partial derivation."

```forml2
## Fact Types
Customer has Full Name. *

## Derivation Rules
* Customer has Full Name iff Customer has First Name and Customer has Last Name.
```

Partial derivation pairs `+` with `if`:

```forml2
## Fact Types
Person is Grandparent. +

## Derivation Rules
+ Person1 is Grandparent if Person1 is parent of some Person2 and that Person2 is parent of some Person3.
```

The conditional form `If ... then ...` is also recognized for rules whose consequent introduces a new entity:

```forml2
If some User authenticates and that User does not own any Organization then that User owns some Organization.
```

`:=` is removed. It came from pre-ORM 1 BNF-style grammar derivations and is no longer recognized by the parser. Use the marker + iff/if form.

## Anaphora

The word `that` inside a rule is anaphoric: it refers to an instance introduced earlier by `some`. The rule's join keys are the nouns appearing after `that`.

```forml2
* A has C iff A has some B and that B has some C.
```

Here `B` is the join key: the rule fires when you can find an `A has B` fact and a `B has C` fact sharing the same `B` value.

Multiple anaphors are allowed; the more you use, the tighter the join becomes.

## Kinds of derivation

The compiler classifies rules and emits different Func shapes. All of them lower to the same three compile-functions — `compile_explicit_derivation`, `compile_join_derivation`, `compile_aggregate_derivation` — with no dedicated per-kind implementations.

- **Modus ponens** applies when there is no join key and a single antecedent. The compiler lifts every antecedent tuple into the consequent shape.
- **Join** applies when there is one or more `that` anaphor. The compiler computes an equi-join on the shared nouns, then derives the consequent.
- **Subtype inheritance** fires for every (subtype, super-fact-type) pair implied by the schema. Each pair is materialized as a `DerivationRuleDef` whose antecedent source is `InstancesOfNoun(subtype)` and whose consequent cell is the super-fact-type id — one standard 1-antecedent rule per pair, routed through `compile_explicit_derivation`.
- **Transitivity** of binary fact types (`A → B` and `B → C` sharing a join noun) is **not eagerly materialized**. Synthesizing a 2-antecedent Join rule per chaining pair would materialize `_transitive_<ft1>_<ft2>` closure cells every forward-chain round that no consumer reads (SM validation joins the explicit `Transition_is_from/to_Status` cells, not a closure). See `readings/core/derivation.md`. (A user-authored transitive *ring constraint* `TR` is a separate enforcement feature.)
- **SS auto-fill** fires for every Subset Constraint whose span carries `subset_autofill: true`. Each such constraint materializes a standard 1-antecedent `DerivationRuleDef` copying facts from the antecedent FT to the consequent FT.
- **CWA negation** is **not eagerly materialized**. A derivation, for each (CWA noun, FT) pair where the noun plays a role, into a separate `_cwa_negation:<ft_id>` complement cell carrying every instance that doesn't participate in the FT at that role would be an unconsumed eager materialization: every cell consumer would filter those cells out as noise. Per whitepaper §305 the closed-world assumption is an evaluation-time semantics scoped by each noun's `world_assumption`: a fact absent from the population is resolved as false (`Disproven`) under CWA and unknown under OWA, lazily by `evaluate::prove_from_state` at the point a negation is queried. See `readings/core/derivation.md`.

The compile-time loops that enumerate the eager kinds (per-subtype-pair, per-SS-constraint) are pure schema enumeration, not domain logic — they feed a single pipeline. (Transitivity and CWA negation no longer enumerate any such loop; see above.)

## Examples

### Grandparent (semi-derived)

```forml2
## Fact Types
Person is Grandparent. +

## Derivation Rules
+ Person1 is Grandparent if Person1 is parent of some Person2 and that Person2 is parent of some Person3.
```

Classified as Join (shared `Person2`, `Person3`). The `+` mode lets you ALSO assert Grandparent directly when the parent chain is not in the population.

### Access control (semi-derived)

```forml2
## Fact Types
User accesses Domain. +

## Derivation Rules
+ User accesses Domain if User owns Organization and App belongs to that Organization and Domain belongs to that App.
+ User accesses Domain if User administers Organization and App belongs to that Organization and Domain belongs to that App.
+ User accesses Domain if User belongs to Organization and App belongs to that Organization and Domain belongs to that App.
```

Three partial derivations unioned into the same consequent. Semi-derived because the access check fires whenever any one path holds; no single path is necessary.

A fourth arm such as `+ User accesses Domain if Domain has Access 'public'.` is the example of what a body may not do: it binds Domain and leaves the head's `User` role bound by no leg. Every role of the consequent must be bound by some leg of the antecedent, and a role you can only bind by pairing the whole population of one type with the whole population of another is telling you the fact belongs to one of them alone. Public access is a fact about the Domain; `Domain has Access` holds it, and a reader deciding visibility reads both populations.

### Arity (fully derived, aggregate)

```forml2
## Fact Types
Fact Type has Arity. *

## Derivation Rules
* Fact Type has Arity iff Arity is the count of Role where Fact Type has Role.
```

Aggregate form with `count of ... where ...`. Fully derived: arity is never asserted, only computed.

`is the sum of`, `is the max of` and `is the min of` fold a group the same way. A count, a greatest and a least take each value of the group once; a sum takes one for each way the clauses hold, so two order lines of the same amount both count. The greatest and the least go by the order a comparison uses: numbers by value, dates and other text as text, and a number before any other text.

### Calculated values

A rule calculates by reading a fact type that carries a function. `metamodel/functions.md` declares these:

| Fact type | Answers |
|---|---|
| `Value is Value plus Value.`, and `minus`, `times`, `divided by` | arithmetic, exact to fourteen significant digits |
| `Value is Value rounded to Scale decimals.` | the number rounded, a half away from zero |
| `Value is Value followed by Value.` | two texts joined |
| `Value starts with Value.` | a test of two texts |
| `Value is Value days after Value.`, and `hours`, `minutes`, `seconds` | a date or an instant shifted |
| `Value is Value days before Value.` | a date or an instant shifted back |

In a rule, a value type of your own stands where the fact type says `Value`. A literal keeps the word, as in `Value '100'`.

```forml2
Order Line has Line Total. *
  Each Order Line has at most one Line Total.
* Order Line has Line Total iff that Order Line has some Unit Price and that Order Line has some Quantity and that Line Total is that Unit Price times that Quantity.
```

The other clauses of the rule bind the values the function reads. Several calculations can stand in one rule, and one can read what another answers. The rules are:

- The consequent's fact type is marked `*`, so nobody enters what is calculated.
- A calculation reads values. To sum or count over several facts, give the total a rule of its own, as in the arity example above.
- Where the function has no value, as with a division by zero, the rule derives nothing.
- `Object Type 'Line Total' has Scale '2'.` rounds what is calculated to two decimals.

You can give a verb a function of your own. Name the function by its fact type's key, as here, or by its reading. The implementation is a form in Backus's algebra over the definitions of `lambda/base`, applied to the values of the other roles in their order. The uniqueness constraint says which role the function answers; without one, the function is a test.

```forml2
Value is Value with tax. *
  For each Value, at most one Value is that Value with tax.
Function 'ValueIsValueWithTax' has Implementation 'S(A("COMP"), A("value:times"), S(A("CONS"), N(1), K(A("1.19"))))'.
```

### Subtypes

A rule can say who a subtype's instances are. Halpin ("Subtyping Revisited", section 3) has three kinds: a subtype is asserted, derived, or semi-derived.

```forml2
Large Order is a subtype of Order.
* Each Large Order is an Order that has some Order Total that exceeds 1000.
```

`*` derives every instance: nobody enters an order as large. `+` derives some of them, and others may be entered:

```forml2
+ Each Case is a Message that is a first mail.
```

A clause may say of a subtype what is declared of its supertype, among the conditions or as what the rule derives. The fact is the supertype's:

```forml2
Person accepts Terms Of Service. +
Customer is a subtype of Person.
+ Customer accepts Terms Of Service if that Customer has some Subscription.
```

Two clauses that speak of one instance under two names are joined by saying so. `that Message is that Case` holds where both are the same message:

```forml2
* Message opens Case iff that Message is a first mail and that Message is that Case.
```

Two entity types that are no subtypes of each other need a fact type that says it, such as `Case is Thread. *`, with a rule for it.

A definition costs one derived fact type, a fact for each instance of the subtype.

### Derivation chain

Rules can reference facts that are themselves derived. The forward chainer runs every derivation once per iteration; any rule whose antecedent now includes a newly-derived fact fires in the next iteration.

The metamodel asserts:

> No Derivation Rule depends on itself.
> If Derivation Rule 1 depends on Derivation Rule 2, then Derivation Rule 2 does not depend on Derivation Rule 1.

Cyclic derivations are rejected at compile time.

## Fixed point

On every `create`, the derivation engine runs all relevant derivation rules over the current population, adding new facts. It repeats until no rule produces a new fact (the least fixed point). The paper guarantees this exists and is unique (Theorem 3: Completeness).

In practice the compiler gates by noun: only rules whose antecedent or consequent fact types involve the noun being created (plus their transitive dependents) run. This is the `derivation_index:{noun}` cell compiled per-noun. See [compile pipeline](06-compile-pipeline.md) for details.

## Explaining a derived fact

Call `explain` on a fact to see what it can follow from:

```json
{ "name": "explain", "arguments": { "args": [[["UserAccessesDomain", "alice", "core"]]] } }
```

It works back through the rules and answers the entered facts that lead to this one, and what else follows from them. No authorization decision is a black box. [MCP verbs](09-mcp-verbs.md#explain) shows the answer's form, and `consequences` previews a rule in the forward direction.

## SQL triggers for derivations

When a SQL generator is opted in (see [generators](07-generators.md)), the compiler emits `CREATE TRIGGER` statements that materialize derived facts into their own tables. This moves the forward-chain from the engine into the database, which is often faster at scale.

The `**` marker explicitly requests this: a fact type declared `derived and stored` gets a materialized column backed by a trigger. `*` and `+` modes leave the storage decision to the generator's defaults.

The engine detects SQL triggers at compile time and gates its own forward-chain accordingly: only SM-related derivations (the ones needed for status auto-advance) still run in Rust. Everything else is the database's job.

## What's next

You have declared types, constraints, workflows, and inferences. [The compile pipeline](06-compile-pipeline.md) shows what happens when you hand all that to arest.
