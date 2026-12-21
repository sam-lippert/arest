# AREST State: Behavioral Entities

<!-- Layer: AREST-extension vocabulary end to end —
     Harel statecharts carried through ORM (SMD, Status, Transition,
     Guard, Stream). Not part of Halpin's metamodel; the ORM-canonical
     vocabulary it consumes (Object Type, Predicate, Fact Type,
     Constraint) is declared in core.md. -->

## Entity Types

Status is an entity type.
Status is a subtype of Object Type Instance.
<!-- WAS `subtype of Object Type`, and that made every Status an OBJECT TYPE.
     csdp.md states the established pattern while citing this very type as
     precedent for itself - "the schema-entity-as-Object Type Instance pattern
     (core.md: Event Type, Status, Constraint, Derivation Rule are Object Type
     Instance subtypes)" - so Domain Change followed the pattern and the type it
     was following did not.

     It was invisible until a mandatory could be checked. state:otpops
     materializes inclusion up the subtype chain, so every Status, and every
     State Machine Definition through the subtype link below, landed in the
     Object Type population: 24 of them, including `step5-mandatory` and
     `step7-final-checks`, which are CSDP steps. `Each Object Type is of exactly
     one Object Kind` (core.md) and `Each Object Type has exactly one World
     Assumption` then reported 24 violations each - 48 of the 59 the first
     mandatory run surfaced - all of them phantoms asking a workflow step which
     kind of object type it is.

     A Status is a value a machine can be in, not an object type of the modelled
     domain. The metamodel already has clear differentiation between value
     and entity types; reading a Status as an Object Type takes the
     instance level for the type level. -->
<!-- A State Machine Definition is NOT a subtype of Status. That subtype
     would make every machine a Status, so a top-level machine
     (CSDP, Domain Change, Rmap, every app's) would be a Status no
     Transition could reach, against `For each Status, some Transition is
     from that Status or some Transition is to that Status`.
     A machine is a Status only by nesting:
     a composite Status has its sub-machine, and that Status is defined in its
     parent machine like any other. -->

State Machine Definition is an entity type.
State Machine Definition is a subtype of Object Type Instance.
Status has sub-machine State Machine Definition.
  For each State Machine Definition, at most one Status has sub-machine that State Machine Definition.
Transition is an entity type.
Transition is a subtype of Object Type Instance.
Guard is an entity type.
Guard is a subtype of Object Type Instance.

Stream is an entity type.
Stream is a subtype of Function.

## Value Types

<!-- A Transition's ESTIMATE, attached to the edge, which is where Halpin puts
     it: a process definition is, among other purposes, how cost and latency
     are estimated, and what is estimated is what each step costs and how long
     it takes. The unit is NOT fixed here. The metamodel consumes core.md only
     and money and time belong to the app's own vocabulary, so an app states
     them through core.md's 'Object Type is measured in Unit' (as
     business-metrics.md does for Amount: "Object Type 'Amount' is measured in
     Unit 'USD'"), here "Object Type 'Estimated Cost' is measured in Unit 'USD'"
     and "Object Type 'Estimated Latency' is measured in Unit 'millisecond'".
     Named apart from the observed side (Cost, Latency Milliseconds,
     Response Time) so an app composing both never reads an estimate as an
     actual. -->
Estimated Cost is a value type.
  The data type of Estimated Cost is decimal.
Estimated Latency is a value type.
  The data type of Estimated Latency is decimal.

## Readings

### State Machine Definition
State Machine Definition is for Object Type.
  Each State Machine Definition is for at most one Object Type.

### Status
Predicate is performed in Status.
  Each Predicate is performed in at most one Status.
  For each Status, at most one Predicate is performed in that Status.
Status has HTTP Method.
  Each Status has at most one HTTP Method.

### Transition
Transition is defined in State Machine Definition.
  Each Transition is defined in exactly one State Machine Definition.
Transition is from Status.
  Each Transition is from exactly one Status.
Transition is to Status.
  Each Transition is to exactly one Status.
Transition is triggered by Event Type.
  Each Transition is triggered by exactly one Event Type.
<!-- There is no internal uniqueness constraint on a predicate being
     performed during transitions: the same predicate just cannot be on two
     transitions from the same status. `Each Predicate is
     performed during at most one Transition` would contradict the
     Moore rule below: a state action is performed during EVERY
     transition into its status, so a drafting predicate
     performed in Draft, which several transitions all
     enter, would break it by construction, and every create that closed the
     machine's facts again would be refused on it. What a
     machine cannot mean is one predicate on two transitions LEAVING the same
     status, which is the external uniqueness below. The per-transition
     uniqueness stays: it is the one the Moore rule keeps as the conflict detector. -->
Predicate is performed during Transition. +
  For each Transition, at most one Predicate is performed during that Transition.
  For each Status and Predicate, at most one Transition is from that Status and that Predicate is performed during that Transition.
<!-- ONE ESTIMATE PER TRANSITION, OPTIONAL. Each is a single figure, not a
     range and not a probability-weighted expectation, and each is at most one
     because a Transition is one edge of one machine. Optional because most
     machines are declared before anyone has priced them; an unestimated
     Transition is unknown, not free, so no mandatory and no zero default. -->
Transition has Estimated Cost.
  Each Transition has at most one Estimated Cost.
Transition has Estimated Latency.
  Each Transition has at most one Estimated Latency.

### Status
Status is initial in State Machine Definition.
Status is defined in State Machine Definition. **
  Each Status, State Machine Definition combination occurs at most once in the population of Status is defined in State Machine Definition.
Status is terminal in State Machine Definition.
  <!-- DECLARED, NOT DERIVED. Whether a Status ends the work is a modeling statement:
       a machine says which of its Statuses are terminal, and an entity in one is retired from
       orientation then (orient:retired). Derived as the Statuses no Transition exits, it would
       make every sink finished whether or not anyone meant it, and an app could not declare
       its own against a fully derived (*) fact type, which takes no assertion. -->
  Each Status, State Machine Definition combination occurs at most once in the population of Status is terminal in State Machine Definition.

Transition exits Status in State Machine Definition. **
  Each Transition, Status, State Machine Definition combination occurs at most once in the population of Transition exits Status in State Machine Definition.

Status is entered in State Machine Definition. *
  Each Status, State Machine Definition combination occurs at most once in the population of Status is entered in State Machine Definition.
Status is rooted in State Machine Definition. *
  Each Status, State Machine Definition combination occurs at most once in the population of Status is rooted in State Machine Definition.
Status is effective initial in State Machine Definition. *
  Each Status, State Machine Definition combination occurs at most once in the population of Status is effective initial in State Machine Definition.
Status is leaf initial in State Machine Definition. *
  Each Status, State Machine Definition combination occurs at most once in the population of Status is leaf initial in State Machine Definition.
<!-- Where a machine starts an entity: its effective initial, or, where that Status is
     composite, the leaf initial of its sub-machine, as Harel enters a composite state
     (the idle status is the leaf, not the composite). An idle Request
     stands at Received, the leaf of Open. lambda`s main:leaf_initial walks the
     same descent. -->
<!-- The resolved seed status of a machine. The cardinality
     gate ("exactly one rooted ⇒ initial, else empty") is a non-monotonic
     predicate FORML 2 cannot express (count+`=1` does not compose as a same-rule
     filter; `no Status is initial` is not an antecedent kind — derivation.md
     193-223 / 414-422). So this `*` cell's deriver is an EVALUATOR-PHASE
     OBLIGATION: a definition that prefers an explicit
     `Status is initial in State Machine Definition` and else applies the
     cardinality gate over `Status is rooted in State Machine Definition`.

     THE DEFINITION IS PRESENT. The cell is populated by a present
     deriver, not an open debt, and no Rust effective-initial helper is
     the reference behavior.
     Both branches are ORDINARY RULES under "## Derivation Rules" below:
     the explicit one, and the cardinality gate as an anti-join against
     `Status is initial`.
     They are compiled into the app's own recipes,
     and they FIRE.
     Booting an app's module from its store.db the way a server does, this
     cell holds one row per State Machine Definition the app declares, beside
     the narrower `Status is initial in State Machine Definition` and `Status
     is rooted in State Machine Definition`. What a machine
     instance seeds from is one layer down, in `State Machine is for Object
     Type Instance` and `State Machine is currently in Status`
     (instances.md): with no rows there,
     no machine instance exists to seed,
     and the whole answer is invisible.

     The seed-branch rule for `State Machine is currently in Status` joins
     against this cell. This is the one deliberate, documented
     non-monotonic remnant — retained, not newly added. -->

### Effective Transition (post-Harel available-transition relation)
<!-- The post-Harel <from, to, event> available-transition
     relation, multi-valued. Rule 1 is the DIRECT declared edge; rule 2 is the
     INHERITED (Harel) edge: a composite Status has its sub-machine (`Status has
     sub-machine State Machine Definition`), so a Transition whose single `from`
     Status is the composite induces an effective transition out of every child
     Status defined in its sub-machine. Override-suppression (a child's own <event> edge shadowing the
     inherited one) is NOT expressible as a rule (negation is not an antecedent
     kind, and it would recurse through negation over this same FT) — the union
     deliberately over-emits and consumer-side firing precedence prefers the
     DIRECT row. The rules are under "## Derivation Rules". -->
Status has effective Transition to Status on Event Type. *
  Each Status, Transition, Status, Event Type combination occurs at most once in the population of Status has effective Transition to Status on Event Type.

### What may come next (the forecast's edges)
<!-- A Transition may follow another in a machine where it exits the Status the other enters, by the relation
     the step takes a Transition by (`exits`, which counts the Transitions of a machine nested in this one and
     those that leave a composite Status); or where the other enters a composite Status and it exits the leaf
     initial of that Status's sub-machine, which is where an entity entering the composite stands. Both
     Transitions exit a Status in the one machine, so a Status two machines share a name for joins nothing
     across them. A Status leads to another in a machine where a Transition that exits it there enters the
     other, or the leaf initial of a composite it leads to, closed over both. `reaches` above is the closure
     over a definition's own Transitions, which the liveness obligation reads; `leads to` is over the
     Transitions an entity standing at the Status can take, which is what a forecast is of.
     With the estimates above, this is what a forecast is read from: what a step leads to, what may come
     next, and what each of those is estimated to cost and to take.
     NO SUM IS DERIVED ALONG IT. A path that is data, said step by step by whoever lays it out, has its
     total as an aggregate over its steps, and that is the reader's to say of its own paths. A least cost
     over every path of a machine would be a rule that adds a value each time round a cycle of rules, which
     AREST.tex's Finiteness lemma does not admit (no value-introducing rule on a cycle), so it is not said
     here. -->
Transition may follow Transition in State Machine Definition. *
  Each Transition, Transition, State Machine Definition combination occurs at most once in the population of Transition may follow Transition in State Machine Definition.
Status leads to Status in State Machine Definition. *
  Each Status, Status, State Machine Definition combination occurs at most once in the population of Status leads to Status in State Machine Definition.
<!-- A PROCESS DOES NOT LOOP. A Status no Transition of its machine can lead back to is a process that goes forward:
     what would have looped is an instance of its own (a retry an attempt, a round a message awaiting its answer, a
     revision a new design) or a derived fact (escalated while an escalation stands). A Status that leads to itself
     in its machine is impossible: a definition that loops is refused at its check, and so is a write of a Transition
     that would close a loop. -->
Status is reached again in State Machine Definition. *
  Each Status, State Machine Definition combination occurs at most once in the population of Status is reached again in State Machine Definition.

### Guard

<!-- TRANSITION GROUNDEDNESS holds by construction here, so no deontic is
     declared for it. The paper states the condition: "an add or delete may
     not occur under negation or disjunction, and each disjunctive branch
     must carry a positive event; negation may guard a transition but never
     supplies its effect."
     This decomposition separates the two structurally. A Transition's
     EFFECT is carried by `Transition is triggered by Event Type` — exactly
     one, asserted positively — while a Guard only `references Fact Type`
     and `guards Transition`. A Guard therefore has no way to supply an
     effect, and there is no branch of a Transition lacking a positive
     event, because every Transition has exactly one. Negation can only ever
     appear inside a Guard's role path, which is precisely where the paper
     permits it.
     Recorded so the condition is not re-derived and added as a missing
     obligation: written as a deontic it would name no populatable
     violation, the same failure validation.md documents for Subtype
     Constraint Declaration. See core.md's Negation section for the two
     negations themselves. -->
<!-- For one positive event, every attached guard must name a condition.
     Each fact type it references must be the event type itself or hold a
     fact whose first role is filled by a player of that event. All the
     references must hold for the same event. The condition can itself be
     derived, including by a rule with a denied leg. The machine's subject
     occupies the role its object type plays in the event reading. -->
Guard references Fact Type.
  It is possible that some Guard references more than one Fact Type and that for some Fact Type, more than one Guard references that Fact Type.
  Each Guard, Fact Type combination occurs at most once in the population of Guard references Fact Type.
Guard guards Transition.
  Each Guard guards at most one Transition.
  It is possible that more than one Guard guards the same Transition.

## Derivation Rules

<!-- Moore and Mealy are two views of one
     operation. Moore -> Mealy is the monotone direction (an action
     attached to a status is performed by every transition entering it),
     so the Mealy relation is semi-derived (+): directly assertable for
     genuine per-edge actions AND populated from Moore assertions by the
     rule below. The reverse direction needs universal quantification —
     out of the monotone fragment. The per-transition uniqueness doubles
     as a conflict detector between an edge's own asserted action and its
     target status's derived action.
     By the datalog-paper convention, a semi-derived rule states a
     SUFFICIENT condition only — "if", never "iff". The iff reading is the
     closed-world closure over all rules of a fully derived fact type; a `+`
     derived fact type has asserted rows no closure can claim. -->

+ Predicate is performed during Transition if that Transition is to some Status and that Predicate is performed in that Status.

<!-- Moore and Mealy are two views of one machine and both are
     first-class: a state action is asserted `Predicate is performed in Status`
     (the rule above derives its edge view), a genuine edge action is asserted
     `Predicate is performed during Transition` and is NOT performed in the
     transition's target status. Mixing the two styles in ONE machine is a
     style smell, not an error, so it is flagged deontically -- the write still
     succeeds. The negated clause is what separates a real edge action from a
     derived edge row: a derived row IS in the target status, so a pure-Moore
     machine never trips this and a pure-Mealy machine has no state action to
     trip it -- only a machine doing both flags. -->
<!-- DECIDED BY A FUNCTION. The sentence below builds nothing as a
     constraint on its own:
     its sides are chains of five clauses over subscripted players, which the
     set-comparison reader declines rather than guess a join path.
     decide:moore_mealy in lambda answers
     each Transition of a State Machine Definition that has a state action
     whose edge action is not performed in the Status the Transition is to.
     The sentence is kept, word for word, as the constraint's Text. -->
Constraint 'edge-action-in-target' has Text 'It is obligatory that if some Predicate1 is performed in some Status1 and that Status1 is defined in some State Machine Definition and some Predicate2 is performed during some Transition and that Transition is defined in that State Machine Definition and that Transition is to some Status2 then Predicate2 is performed in Status2'.
Constraint 'edge-action-in-target' has modality of Modality Type 'Deontic'.
Constraint 'edge-action-in-target' is of Constraint Type 'DO_pop'.
Constraint 'edge-action-in-target' spans Role 'PredicateIsPerformedDuringTransition.2'.
Constraint Span 'edge-action-in-target.PredicateIsPerformedDuringTransition.2' has Sequence Number 1.
Constraint Span 'edge-action-in-target.PredicateIsPerformedDuringTransition.2' has Position 1.
Constraint 'edge-action-in-target' is decided by Predicate 'decide:moore_mealy'.
Predicate 'decide:moore_mealy' has Module Path 'arest'.
Predicate 'decide:moore_mealy' has Symbol Name 'decide:moore_mealy'.

** Status is defined in State Machine Definition if some Transition is defined in that State Machine Definition and that Transition is from that Status.

** Status is defined in State Machine Definition if some Transition is defined in that State Machine Definition and that Transition is to that Status.

** Transition exits Status in State Machine Definition if that Transition is defined in that State Machine Definition and that Transition is from that Status.

** Transition exits Status1 in State Machine Definition1 if that Transition exits that Status1 in some State Machine Definition2 and some Status2 has sub-machine that State Machine Definition2 and that Status2 is defined in that State Machine Definition1.

** Transition exits Status1 in State Machine Definition1 if that Status1 is defined in some State Machine Definition2 and some Status2 has sub-machine that State Machine Definition2 and that Transition exits that Status2 in that State Machine Definition1.

<!-- A SUB-MACHINE ENDS AT A TERMINAL STATUS OF ITS OWN OR IS LEFT FROM
     OUTSIDE, AND ITS END MAY MOVE THE MACHINE THAT NESTS IT. A sub-machine
     may naturally flow to a
     terminal state, or it may be exited by the external machine. The
     equivalent but more verbose way of achieving the same thing is to use one
     machine with transitions from every open status to the other states.
     And the terminal status event of a sub-machine may be the transition
     event of its parent, i.e. a closed terminal status in the sub-machine
     transitioning to the Closed status in the parent.
     So a Status is terminal in a sub-machine when nothing of the sub-machine
     leaves it, whatever the machine that nests it does. A rule carrying a
     composite's exit into the sub-machine
     as well would leave no Status of a sub-machine its parent can leave
     terminal there. The exit from outside is counted where it decides
     something, by 'cycle-has-exit' below. And an event that takes an entity
     into a Status terminal in a sub-machine takes it on by the first
     Transition the same Event Type triggers that leaves that Status, so the
     end's event is the parent's Transition event (lambda, store:step_chain):
     a Request's `Open` may end at Merged on `Admin merges Request`,
     and the Request's `close-merged`, on the same event, takes
     the request from Merged to Closed. -->


<!--
  Normalized SM derivation rules. Together with the transition-driven
  derivation above, they populate a machine's statuses from instance
  facts by derivation.

    Pass 1: instance facts of the form
      `State Machine Definition 'X' is for Noun 'Y'`
    already register the SM record by virtue of the FT itself; no
    derivation rule needed.

    Pass 2: an `initial in` declaration entails
    that the same Status is defined in the same SM. The rule below
    fires whenever the parser captures the initial-marking fact,
    populating `Status is defined in State Machine Definition` so
    downstream consumers see initial Statuses.

    Pass 2b: a non-initial
      `Status 'S' is defined in State Machine Definition 'X'`
    instance fact is a direct assertion the parser already routes
    into the same cell; no derivation rule needed (Status is defined
    in SM is `**` in the FT declaration above for the transition-driven
    derivation, but assertable instance facts still land in the cell
    per the parser's normal instance-fact pathway).
-->

** Status is defined in State Machine Definition if that Status is initial in that State Machine Definition.

** Status1 is defined in State Machine Definition1 if that Status1 is defined in some State Machine Definition2 and some Status2 has sub-machine that State Machine Definition2 and that Status2 is defined in that State Machine Definition1.
<!-- THE HAREL NESTING, WHICH THE FLAT RULES DO NOT CARRY. A
     composite Status has its sub-machine (`Status has sub-machine State
     Machine Definition`), so an app groups states by declaring one: `Status 'Open'
     is initial in State Machine Definition 'Request'` and then
     `Status 'Received' is initial in State Machine Definition 'Open'`, with
     Draft, Responded and Escalated defined in 'Open' too. The three rules
     above are all FLAT — a Status is defined in the machine whose own
     transitions or initial name it — so by them alone 'Draft' is defined in
     'Open' and in nothing else, and the Request machine's own list of statuses
     is <Resolved, Merged, Open>.

     That is invisible while no machine instance exists. The moment one
     does, a Request in Draft is an instance of the 'Request' definition,
     and Draft is not among the statuses that definition defines.

     The containment is transitive and this says so, in the shape `Status
     reaches Status in State Machine Definition` below already uses. It is
     also carried in lambda's rules:metamodel, which is a store-independent
     constant: an app's compiled recipes come from ITS carrier, and a carrier
     written before this line refuses writes the moment the machines appear,
     which is every app until it re-checks. When a regenerated carrier
     carries it too, derive:all_rules holds both and derives the same rows. -->

* Status is effective initial in State Machine Definition if that Status is initial in that State Machine Definition.

* Status is effective initial in State Machine Definition if that Status is rooted in that State Machine Definition and no Status is initial in that State Machine Definition.

* Status is leaf initial in State Machine Definition1 if that Status is effective initial in that State Machine Definition1 and it is not true that that Status has sub-machine some State Machine Definition2.

* Status1 is leaf initial in State Machine Definition1 if some Status2 is effective initial in that State Machine Definition1 and that Status2 has sub-machine some State Machine Definition2 and that Status1 is leaf initial in that State Machine Definition2.
<!-- residue fix: the effective-initial rules
     (the marker's named debt): the declared initial when present,
     else the graph-derived root — the Pass-4 source-never-target fold the
     comment below documents. Recipes in the lambda's rules:metamodel: the
     second rule is minus over a joinon (rooted rows in SMDs that declare
     no initial), stratified. -->

<!--
  Pass 4: the graph-derived initial Status, the source-never-target
  topology fold.

  A Status is "rooted" in a SM iff it is the source of some Transition
  in that SM and no Transition in that SM has it as target. The
  consumer side (`compile_state_machine`) promotes a single
  rooted Status to `is initial in` ONLY when the rooted set has
  cardinality 1; ambiguity (multiple rooted, zero rooted, or cycles)
  leaves the SM without an inferred initial.

  The uniqueness gate is the one thing the rule does not express on
  its own, so the consumer side applies it: "exactly one rooted Status
  per SM" is a cardinality predicate, not a join, so the rule emits
  every candidate and the consumer applies cardinality. A Status is
  entered in a State Machine Definition when some Transition of it is
  to that Status, a fact type of its own, and rooted negates it: a
  negated clause is a declared fact type, negated whole (Halpin,
  Curland et al., Mapping ORM to Datalog, sec. 3), a set difference
  over a lower stratum (AREST.tex lem:finite, stratified).


-->

* Status is entered in State Machine Definition iff some Transition is defined in that State Machine Definition and that Transition is to that Status.
* Status is rooted in State Machine Definition iff some Transition is defined in that State Machine Definition and that Transition is from that Status and it is not true that that Status is entered in that State Machine Definition.

<!-- Post-Harel effective-transition relation. Rule 1 is the
     DIRECT declared edge (the literal Transition from its single `from` Status).
     Rule 2 is the INHERITED / Harel edge: a composite Status has its
     sub-machine (`Status has sub-machine State Machine Definition`), so a
     Transition whose single `from` Status is the composite induces an
     effective transition out of every child Status that is defined in that
     sub-machine. The two from-roles never collapse: rule 2 fires ONLY when the
     from-Status has a sub-machine, and the child clause then ranges over that
     machine's members via the already-derived `Status is defined in State
     Machine Definition` cell. Noun-scoping is
     intrinsic (the join is through the SMD), so shared status
     names never cross-attach. The union over-emits a child's overridden edge
     (direct + inherited); firing precedence (consumer-side) picks the direct
     row, the affordance path tolerates the extra legal row. -->

* Status1 has effective Transition1 to Status2 on Event Type if Transition1 is from Status1 and Transition1 is to Status2 and Transition1 is triggered by Event Type.

<!-- RULE 2 (Harel inherited edge), ENABLED. A composite Status has
     its sub-machine, so a Transition whose single `from` Status is the
     composite induces an effective transition out of every child Status
     defined in its sub-machine. Noun-scoping is intrinsic (the
     join threads through the SMD), so shared status names never
     cross-attach. The union over-emits a child's overridden edge (direct +
     inherited); consumer-side firing precedence picks the direct row. -->
* Status1 has effective Transition1 to Status2 on Event Type if Transition1 is from Status3 and Status3 has sub-machine State Machine Definition1 and Transition1 is to Status2 and Transition1 is triggered by Event Type and Status1 is defined in State Machine Definition1.

<!-- Transitive reachability over declared transitions,
     feeding the Liveness obligation under ## Constraints. -->

* Status1 reaches Status2 in State Machine Definition if some Transition is defined in that State Machine Definition and that Transition is from Status1 and that Transition is to Status2.

* Status1 reaches Status3 in State Machine Definition if Status1 reaches Status2 in that State Machine Definition and Status2 reaches Status3 in that State Machine Definition.

<!-- What may come next: the forecast's edges. For each, the first rule is the plain case and the second the
     entry into a composite Status, whose first Transitions are those that exit the leaf initial of its
     sub-machine; `leads to` is then closed. -->

* Transition1 may follow Transition2 in State Machine Definition if Transition2 exits some Status1 in that State Machine Definition and Transition2 is to some Status2 and Transition1 exits that Status2 in that State Machine Definition.

* Transition1 may follow Transition2 in State Machine Definition1 if Transition2 exits some Status1 in that State Machine Definition1 and Transition2 is to some Status2 and that Status2 has sub-machine some State Machine Definition2 and some Status3 is leaf initial in that State Machine Definition2 and Transition1 exits that Status3 in that State Machine Definition1.

* Status1 leads to Status2 in State Machine Definition if some Transition exits Status1 in that State Machine Definition and that Transition is to Status2.

* Status1 leads to Status2 in State Machine Definition1 if Status1 leads to some Status3 in that State Machine Definition1 and that Status3 has sub-machine some State Machine Definition2 and Status2 is leaf initial in that State Machine Definition2.

* Status1 leads to Status3 in State Machine Definition if Status1 leads to some Status2 in that State Machine Definition and that Status2 leads to Status3 in that State Machine Definition.
* Status is reached again in State Machine Definition iff that Status leads to that Status in that State Machine Definition.
It is impossible that some Status is reached again in some State Machine Definition.



## Constraints

For each Object Type, at most one State Machine Definition is for that Object Type.
For each State Machine Definition, at most one Status is initial in that State Machine Definition.
  <!-- worded per the no-guessing rule: a phrasing like ("has
       exactly one initial Status") matches no declared reading and rides
       the fit-scorer onto is-initial-in; the sentence speaks the
       declared reading's own direction. At-most-one: the initial status
       is optional at declaration (effective-initial falls back to the
       root), so the old "exactly one" overstated the model. -->
It is obligatory that if some State Machine Definition is for some Object Type then some Status is terminal in that State Machine Definition.
<!-- CONDITIONAL ON AN OBJECT TYPE. "It is obligatory that for each
     State Machine Definition, some Status is terminal in that State Machine
     Definition" would hold a sub-machine to a terminal Status of its own.
     A sub-machine may naturally flow to a terminal
     state, or it may be exited by the external machine. So the machine held
     to it is the one an entity runs, the one for its Object Type, whose
     terminal Statuses already count those of the machines nested in it (the
     Harel rules above). A sub-machine that neither flows to a terminal
     Status nor is exited from outside has a cycle that no Transition leaves,
     which 'cycle-has-exit' below answers. The conditional builds a deontic
     subset: StateMachineDefinitionIsForObjectType in
     proj(StatusIsTerminalInStateMachineDefinition, [2]). -->

### Liveness (AREST.tex, after Thm 2)

Status reaches Status in State Machine Definition. *
  Each Status, Status, State Machine Definition combination occurs at most once in the population of Status reaches Status in State Machine Definition.

<!-- DECIDED BY A FUNCTION, for the reason the
     Moore and Mealy obligation is: the sentence builds nothing as a
     constraint on its own. decide:cycle_exit in lambda answers each State Machine
     Definition with a Status that reaches itself when no Transition that
     exits a Status of that cycle in the machine goes to a Status that does
     not reach back. The machine answers, not the Status, since one Status is
     defined in many machines.
     AND THE EXIT IS THE ONE THE PROCESS TAKES. The verbalization follows
     the actual process: a sub-machine may naturally flow to a terminal
     state, or it may be
     exited by the external machine. "some Transition is
     defined in that State Machine Definition and that Transition is from
     Status2" would see only the machine's own Transitions, so `Open`, whose
     cycle `resolve` and `merge` leave from `Request`, would answer.
     The sentence reads `exits`, the relation the step and the performer take a
     Transition by (the rules above), which counts a Transition of a machine
     nested in this one, and, named in the sentence, a Transition that exits
     this machine itself from the machine that nests it. -->
Constraint 'cycle-has-exit' has Text 'It is obligatory that if some Status1 reaches Status1 in some State Machine Definition then some Status2 reaches Status1 in that State Machine Definition and Status1 reaches Status2 in that State Machine Definition and some Transition exits Status2 in that State Machine Definition or exits that State Machine Definition in some State Machine Definition, and that Transition is to some Status3 and it is not true that Status3 reaches Status2 in that State Machine Definition'.
Constraint 'cycle-has-exit' has modality of Modality Type 'Deontic'.
Constraint 'cycle-has-exit' is of Constraint Type 'DO_pop'.
Constraint 'cycle-has-exit' spans Role 'StatusReachesStatusInStateMachineDefinition.3'.
Constraint Span 'cycle-has-exit.StatusReachesStatusInStateMachineDefinition.3' has Sequence Number 1.
Constraint Span 'cycle-has-exit.StatusReachesStatusInStateMachineDefinition.3' has Position 1.
Constraint 'cycle-has-exit' is decided by Predicate 'decide:cycle_exit'.
Predicate 'decide:cycle_exit' has Module Path 'arest'.
Predicate 'decide:cycle_exit' has Symbol Name 'decide:cycle_exit'.
<!-- Fidelity over improvement: the paper's sentence is
     "the deontic obligation that each cycle carry some exit transition"
     (AREST.tex, after Thm 2), formalized at status granularity: a cyclic
     Status (one that reaches itself) shares a mutually-reaching component
     with some Status2 that has a Transition to a Status3 that does not
     reach back — an edge leaving the strongly connected component.
     Trap-freedom exactly; no termination demand. The single negated
     clause is constraint-side (evaluated, never chained; Lem 1
     untouched). A stricter policy — every cyclic status reaches some
     terminal Status — remains available as an app-level deontic. -->

## Instance Facts

<!-- In the organizations vocabulary: Domain 'state' has Access 'public'. -->
Domain 'state' has Description 'Status, Transition and Guard as a Mealy machine over Object Type Instances: a State Machine Definition is for an Object Type, and an Event Type causes a Transition whose Guard decides it.'.

<!-- The HATEOAS destructive-affordance
     rule, as a reading. A transition whose target Status has a declared HTTP
     Method surfaces with that method; all others default to GET.
     No generic `Status 'deleted' has HTTP Method 'DELETE'` is declared:
     it would be a Status no machine reaches, against core.md's `For each
     Status, some Transition is from that Status or some Transition is to
     that Status`, and would leave every
     store alethically dirty. The rule stands without it: an app's own
     Status that declares HTTP Method 'DELETE' and has a Transition into it
     surfaces as DELETE, and a soft delete is that app's Status. -->
