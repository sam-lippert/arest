# 14 · Induction

Induction is a first-class API in arest. The platform Func `induce` enumerates candidate populations for a given fact-type shape, gates them by alethic constraints, optionally requires them to forward-chain to a target set of observed facts, and emits a ranked list of Hypothesis Candidate facts. It is the inductive complement to deduction (which the forward chainer already does on every `create`).

## Why induction is a first-class API

Inductive logic is a whole branch of logic apart from deductive logic. Induction proposes candidate populations for a given outcome and calculates the most likely population. Deduction concludes from known premises; induction asks "which premises would explain the observations?" Both belong inside the algebra rather than outside it as an LLM call.

Per the whitepaper Domain Change SM section, the CSDP loop closes when the system can self-modify in response to constraint violations, error patterns, or feature requests. `induce` is the missing primitive in that loop. The system that asserts a constraint violation can also propose the candidate populations whose addition would resolve it, and route that proposal through the standard Domain Change state machine (see [10-self-modification](10-self-modification.md)).

This is also how AREST will go up against ARC-AGI-3: enumerate candidates over the finite domain, gate by constraints, rank by user-declared scoring rules. No black-box LLM in the inner loop.

## Distinct from abduction

- **Induction (rule extraction)** supposes a rule: observed examples go in, and the candidates are general rules whose closure covers them.
- **Abduction (observation → events)** supposes events: an observation goes in, and the answer is the events it follows from. This is the verb `explain` ([09-mcp-verbs](09-mcp-verbs.md)).

A reading needs nothing extra for abduction. It names no hypothesis and lists no candidate. It says the domain: the event, a fact type that is only entered; what the event leaves behind, by rules whose consequents are semi-derived, so that a trace can be entered where it is observed; and the constraints on what can happen.

```forml2
Species killed Person.
  For each Person, at most one Species killed that Person.
Person died unexplained. +

If some Species killed some Person then that Species reaches some Room where that Person slept in that Room.

+ Person died unexplained if some Species killed that Person.
```

A hypothesis is a point in the candidate fact space, the product of the values each role can take. `explain` reaches the points worth judging by working back from the observation through the rules, so its cost is one indexed statement for each rule and set of missing facts on the way, and one judged write for each point, not one for each member of the product. It looks for one event, and for two where no one event explains the observation. Events it does not look for can still be judged by naming them.

## The input/output shape

Invoke as a Func application:

```text
apply Func::Platform("induce") to <<ft_id, "FactType_id">,
                                   <to_explain, <fact₁, fact₂, …>>>
```

- `ft_id` names the relation to enumerate candidates over (e.g. `Coin_has_Side`, or in a mystery schema, `Suspect_committed_Crime`). The engine reads the FactType + Role cells to determine the role positions and noun types.
- `to_explain` is a list of observed facts the candidate must derive after forward-chain LFP. May be empty for unconstrained enumeration (every constraint-satisfying candidate is emitted).

Output: `Seq<Object>` of Hypothesis Candidate facts per the schema in `readings/core/induction.md`. Each Hypothesis Candidate carries:

```json
{
  "id": "hyp-Coin_has_Side-0",
  "Hypothesis_Candidate_has_hidden__Fact": [
    { "Coin": "c1", "Side": "heads" }
  ],
  "Hypothesis_Candidate_explains_Fact": [
    { "Coin": "c1", "Side": "heads" }
  ]
}
```

The `id` is deterministic on `(ft_id, idx)` so re-running the same search produces stable ids — useful for de-dup across successive scoring passes. `hidden-Fact` carries the candidate's projected per-FT atom; `explains-Fact` carries one pointer per `to_explain` entry (empty when `to_explain` is empty).

The Confidence Score binding is attached separately by Scoring Rule firings (see below) so ranking is data, not engine code.

## Search semantics

`run_search` (in `crates/arest/src/induce.rs`) does three things in order, per candidate:

1. **Enumerate** every fact of shape `ft_id` over the finite domain of each role (`enumerate_candidates_for_fact_type`). For value-typed roles the domain comes from the EnumValues cell; for entity-typed roles, from the existing population. The cartesian product across roles produces the candidate list. An empty domain at any role collapses the product to empty.
2. **Gate by alethic constraints** (`candidate_passes_constraints`). Push the candidate into the per-FT cell, run the existing `validate` def, drop candidates that surface any violation. Same path the compile-rejection harness uses for alethic constraints.
3. **Require forward-chain coverage** (`candidate_derives`). Push the candidate into state, run `forward_chain_defs_state` to LFP, confirm every fact in `to_explain` appears in post-state cells. Skipped when `to_explain` is empty.

This is a ρ-application over `P` per Theorem 4 (HATEOAS as Projection): the result is derivable from the existing population plus the candidate, never invented from outside the algebra.

## How scoring rules are user-extensible

Per "readings as source code" — scoring is data, not code. Each Scoring Rule is itself a derivation rule expressed in user readings. Drop a new rule into your app's readings; it ranks candidates without engine changes.

```forml2
## Fact Types
Hypothesis Candidate has Confidence Score. +
Scoring Rule applies to Hypothesis Candidate.

## Derivation Rules
+ Hypothesis Candidate has Confidence Score 'High' if
    Hypothesis Candidate explains some Fact and
    that Fact has Evidence Weight 'Strong'.

+ Hypothesis Candidate has Confidence Score 'Low' if
    Hypothesis Candidate explains some Fact and
    that Fact has Evidence Weight 'Weak'.
```

The engine's `forward_chain_defs_state` evaluates these on the post-search state; rules emit `Hypothesis Candidate has Confidence Score` facts. Callers sort the search result by Confidence Score before presentation. Adding a new heuristic is an `apply propose` against the schema, not a Rust patch.

## A mystery, by abduction

The readings say what an event leaves behind and what has to be so for it to happen. They name no suspect.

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

What was observed is a fact like any other. `explain` is asked what it follows from:

```json
{ "args": [[["PersonDiedWithoutAWound", "p1"]]] }
```

The rule needs a killer who is venomous. The store holds which species are, so the killing is what is missing, and each venomous species is a point. The subset constraint leaves those that reach the room, and the judge refuses what any other constraint does not allow. What is left is the answer, however many species the store holds. A new fact, such as an opening found shut, changes the answer the next time it is asked.

## Whitepaper alignment

- §3 (Algebra of Definitions): `induce` is a Func like any other. The platform name lives in `apply_platform`'s dispatch (`crates/arest/src/ast.rs`).
- §5.2 (Domain Change SM): induction closes the CSDP loop. A constraint violation can propose a Domain Change whose body is the highest-Confidence-Score candidate.
- Theorem 4 (HATEOAS as Projection): the result is a function of `P` plus the candidate, never invented.
- Theorem 5 (Closure Under Self-Modification): a Hypothesis Candidate that becomes an applied Domain Change is itself a fact in `P`, audit-trail intact.

## What's next

State machines describe change over time. Derivation rules describe what else follows from the current facts. Induction proposes which facts could have been there to begin with. With these three plus self-modification, the system is closed under its own evolution — no external code path is required to keep up with the schema.
