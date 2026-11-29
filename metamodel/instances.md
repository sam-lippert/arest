# AREST Instances: Runtime Entities

<!-- Layer: AREST-extension vocabulary end to end —
     the runtime side (Object Type Instance, State Machine, Event, Fact instances,
     Guard Run, User, Citation). ORM canon models schemas; populations
     here are Thm 1's FILE cell made addressable. Every instance homes under
     Object Type Instance, itself a Function subtype (FFP: one root). An event
     is not an instance: it has no state, it fires a transition,
     so Event homes under Function directly. -->

## Entity Types

Object Type Instance is an entity type.
  Object Type Instance is a subtype of Function.
<!-- NORMA-grounded: Object Type Instance is not a subtype of Noun (that was a
     GraphDL "Graph Schema is a Noun" artifact). In NORMA's own metamodel
     (ORMCoreMetaModel.orm) ObjectType and FactType are DISJOINT SIBLINGS —
     both <: ORMNamedElement, and FactType is NEVER a subtype of ObjectType.
     Halpin: subtyping holds only between object types; a fact type is
     "predicate + its object types", not an object type. Because Fact Type <
     Event Type < Object Type Instance, the old `Object Type Instance < Noun` made every fact type a
     Noun by population inclusion, tripping the mandatory noun-classification
     facts (Object Type / World Assumption) on 494 fact types. Reparenting
     Object Type Instance under Function (beside Noun, mirroring ObjectType/FactType both
     under ORMNamedElement) makes Fact Type a sibling of Noun, not a subtype.
     Category stays instance-of: `Object Type Instance is instance of Noun` below is a
     genuine instance-of fact between disjoint types, most-specific per
     NORMA's ObjectTypeHasObjectTypeInstance (Multiplicity One) with
     WalkSupertypes delegation for supertype-walking consumers. -->
Event is an entity type.
  Event is a subtype of Function.
<!-- Events are not object type instances either: instances get state machines,
     and events have no states, they power the machine transitions. An Object Type
     Instance is what may have a state
     machine and a status; an Event is what moves one. So Event is a Function,
     in the one id space, beside Transition and Event Type, and not an
     Object Type Instance; a Fact, being an Event, is not one either. -->
Fact is an entity type.
  Fact is a subtype of Event.
State Machine is an entity type.
State Machine is a subtype of Object Type Instance.
Guard Run is an entity type.
Guard Run is a subtype of Object Type Instance.
Citation is an entity type.
Citation is a subtype of Object Type Instance.
User is an entity type.
User is a subtype of Object Type Instance.

## Value Types

Email is a value type.
  The data type of Email is text.
Value is a value type.
  The data type of Value is text.
Retrieval Date is a value type.
  The data type of Retrieval Date is date.

Cell Name is a value type.
  The data type of Cell Name is text.
Cell Version Id is a value type.
  The data type of Cell Version Id is text.

Authority Type is a value type.
  The possible values of Authority Type are 'Constitutional', 'Statute', 'Regulation', 'Case', 'Rule-of-Court', 'Executive-Order', 'Treaty', 'Agency-Guidance', 'Industry-Standard', 'Administrative-Ruling', 'Runtime-Function', 'Federated-Fetch', 'Storage-Pin'.
  The data type of Authority Type is text.

## Readings

### Citation
Citation has Text.
  Each Citation has exactly one Text.
Citation has URI.
  Each Citation has at most one URI.
Citation has Retrieval Date.
  Each Citation has at most one Retrieval Date.
Citation has Authority Type.
  Each Citation has at most one Authority Type.
  It is possible that more than one Citation has the same Authority Type.
Citation is backed by Federation.
  Each Citation is backed by at most one Federation.
  It is possible that more than one Citation is backed by the same Federation.
Citation pins Cell Name.
  Each Citation pins at most one Cell Name.
  It is possible that more than one Citation pins the same Cell Name.
Citation pins Cell Version Id.
  Each Citation pins at most one Cell Version Id.
  It is possible that more than one Citation pins the same Cell Version Id.

### Fact
Fact is of Fact Type.
  Each Fact is of exactly one Fact Type.
Fact is of Function. *
  Each Fact, Function combination occurs at most once in the population of Fact is of Function.
  <!-- ns-2 (ns-derive-population-domains): the single-sourcing BRIDGE for a
       Fact's domain. A Fact Type IS a Function (Fact Type < Event Type < Function;
       same identity, same id), so this fully-derived FT re-labels
       the Fact Type a Fact is of as that same Function. It stores NO domain —
       it only re-projects the existing `Fact is of Fact Type` value under a
       `Function` role so the domain rule below can JOIN on `Function` (the
       role `Function belongs to Domain` carries), exactly as Violation/Failure
       join on the Function they are against. See the rule under
       "## Derivation Rules". -->
Fact belongs to Domain. **
  Each Fact belongs to at most one Domain.
  <!-- ns-2 (ns-derive-population-domains): a Fact does NOT store its own
       domain — it DERIVES it from its Fact Type, keeping domain single-sourced
       on Function (a Fact Type is a subtype of Function via Event Type; core.md
       "Function belongs to Domain"). The `**` marks this Fact Type as fully
       derived and stored; the rule is under "## Derivation Rules" below.
       Fact never stored a domain, so nothing is removed — this only adds the
       derivation so a Fact's domain is the domain of its Fact Type. -->
Fact is completed.
Fact is example.
<!-- A Fact cites a Citation through `Function cites Citation`: citation lives
     on the supertype so that it is not redeclared for every
     type. A Fact is an Event and so a
     Function; the role it plays is inherited. See the
     Citation section below. -->


### Event
Event is of Event Type. +
  Each Event is of exactly one Event Type.
Event occurred at Timestamp.
  Each Event occurred at at most one Timestamp.
  <!-- Events depend on ordering, not necessarily on timestamps. An Event
       need not have occurred at a known time; what orders the events of a store is the order
       its writes are committed in, `Event has Position` (Position being the
       autoCounter value type). So the Timestamp is optional, and a Fact a reading declares,
       a Fact being an Event, is not refused for having none. -->
Event is created by State Machine.
  Each Event is created by at most one State Machine.
  It is possible that more than one Event is created by the same State Machine.
Transition occurred at Timestamp. *
  Each Transition, Timestamp combination occurs at most once in the population of Transition occurred at Timestamp.
  <!-- value-comparison increment: outcomes.md references this fact type, so
       it is declared here, against the silent-Replacement
       defect class. A Transition (a definition-level edge) has no clock of
       its own: it occurred at every Timestamp at which some Event caused it,
       so the fact type is fully derived (rule below; recipe in the lambda's
       rules:metamodel), leaves the stored schema per Codd 1.5, and carries
       the roles the value-comparison constraint's join path grounds on. -->

### Event Type
Event Type publishes to Stream.
  Each Event Type publishes to at most one Stream.
  It is possible that more than one Event Type publishes to the same Stream.
Event Type can be created by Predicate.
  It is possible that some Event Type can be created by more than one Predicate and that more than one Event Type can be created by the same Predicate.
  For each combination of Event Type and Predicate, that Event Type can be created by that Predicate at most once.

### Citing an Authority
### One fact type on the supertype: every element that cites an authority is a
### Function (an Object Type and a Constraint are; a Fact Type is through Event
### Type; a Fact is through Event), so each kind plays
### the role by population inclusion instead of declaring its own fact type. The
### cited element's kind is read from `Object Type Instance is instance of Object
### Type`. NORMA has the same general form: besides each element's own Note,
### ModelNoteReferencesModelElement (ORMCore.dsl:5279) is a note that refers to
### any element rather than being owned by it, and a Citation is that kind of
### reference. A subject that names neither a declared fact type nor a declared
### object type is refused with its sentence.
Function cites Citation.
  For each combination of Function and Citation, that Function cites that Citation at most once.
  It is possible that some Function cites more than one Citation.
  It is possible that more than one Function cites the same Citation.

### Object Type Instance
Object Type Instance is instance of Object Type.
  Each Object Type Instance, Object Type combination occurs at most once in the population of Object Type Instance is instance of Object Type.
  Each Object Type Instance is instance of some Object Type.
<!-- 'exactly one Noun' is NON-CANONICAL (verified
     against Halpin, "Subtyping Revisited", NORMA): in ORM subtyping is
     population inclusion — "all instances of one type are also instances
     of a more encompassing type" — so an entity is legitimately an
     instance of its subtype AND every supertype (Patient 101 is in both
     the MalePatient and Patient populations). Membership is transitive;
     there is no single type per entity. The old uniqueness fired alethic
     on every subtype/multi-typed id on recompile. Mandatory only now
     (every Object Type Instance has some type). 'inherited' in ORM is PROPERTY reuse
     (a subtype plays the supertype's roles because it IS a supertype
     instance), not a separate membership relation — so the over-broad
     mirror (instance of every role-noun, supertypes included) is the
     CORRECT transitive membership, and 'Object Type Instance is inherited instance
     of Noun' is a non-canonical crutch (retire separately). -->

Object Type Instance is properly of Object Type. **
  Each Object Type Instance, Object Type combination occurs at most once in the population of Object Type Instance is properly of Object Type.
Object Type Instance is most specifically of Object Type. **
  Each Object Type Instance, Object Type combination occurs at most once in the population of Object Type Instance is most specifically of Object Type.
  <!-- AN INSTANCE'S DOMAIN IS ITS MOST SPECIFIC TYPE'S. The
       membership above is transitive, and rightly so: a Customer is an
       instance of Customer and of User, where an app declares
       Customer a subtype of User. A bridge relating an instance to
       EVERY type it is an instance of would, with Customer in database-routing
       and User in instances, derive two domains per customer, against `Each
       Object Type Instance belongs to at most one Domain`. The compiled store
       would carry one and every runtime closure re-derive two, so after the
       first write every write would be refused. An instance is
       PROPERLY of a type when it is an instance of some subtype of it, and
       MOST SPECIFICALLY of the types it is an instance of and not properly of.
       Direct subtype links are enough, because the membership already holds
       every ancestor. The bridge reads the most specific types, which is
       how reflect:fbd already files an instance's own Function. A spelling
       typed by several unrelated value types -- '1' as a Pane Weight and as a
       Priority -- is several values that share a key, since the store keys an
       instance by its text; it is not one value whose readings conflict. -->

Object Type Instance has Value.
  Each Object Type Instance has at most one Value.
Object Type Instance is created by User.
  Each Object Type Instance is created by at most one User.
Object Type Instance is required orientation.
  <!-- What an agent reads first when it re-orients, after a compact
       or when it starts. orient answers the facts of each instance in scope
       that holds this, beside each Domain's Description, so a memory, a working rule or
       a task can orient an agent and lambda never names an app's fact type. -->

### Fact uses Object Type Instance for Role
Fact fills Role.
  Each Fact, Role combination occurs at most once in the population of Fact fills Role.
  Each Fact fills some Role.
RoleInstance objectifies "Fact fills Role".
RoleInstance is a subtype of Function.
RoleInstance uses Object Type Instance.
  Each RoleInstance uses exactly one Object Type Instance.
  <!-- Halpin's nesting transformation of
       `Fact uses Object Type Instance for Role` (compound key Fact+Role): the
       filled-role pair objectifies, its resource rides functionally
       (exactly one — a filling IS a usage), and the compound-key ternary
       leaves the schema. -->
<!-- Halpin, "Objectification and Atomicity", 2020-04-28: no
     `Object Type Instance Role` objectification. Its UC would span
     {Fact, Role} — two of three roles — and the note restricts
     objectification to fact types with a SPANNING uniqueness constraint
     (the ORM 2 any-fact-type relaxation is retracted; flattened, a
     non-spanning objectification violates the n-1 rule, so populated
     facts against it are non-atomic conjunctions). An association
     sentence claiming the full triple as the identification scheme would
     also contradict the declared UC. Nothing plays a
     role against such an objectification, which is exactly the note's prescription
     case: the objectified type hosts no other roles, so prefer the
     unnested schema. The ternary stays as the plain fact type above. -->

### User
User has Email.
  Each User has at most one Email.
  For each Email, at most one User has that Email.
  <!-- Not User(.Email): an email is
       mutable data, not identity; identification inherits Function(.id)
       and the email survives as an optional 1:1 secondary reference. A User
       is a role an agent or an organization may play, and not every one has
       a mailbox. -->

User is human.
  <!-- Human is an attribute of a user.
       A User is a role over the one id space, and an agent or an
       organization may play it (core.md, the party kinds); this says the
       user is a person. It replaces core's `Human` kind, which no fact type
       used and no store populated. -->

### State Machine (runtime instance of State Machine Definition)
State Machine is instance of State Machine Definition. **
  Each State Machine is instance of exactly one State Machine Definition.
State Machine is instance of Object Type.
  Each State Machine, Object Type combination occurs at most once in the population of State Machine is instance of Object Type.
  Each State Machine is instance of some Object Type.
<!-- 'exactly one Noun' is relaxed here too,
     the SAME non-canonical case as Object Type Instance (see the Object Type Instance note). This
     ft is a REFLECTION cell like
     Object Type Instance_is_instance_of_Noun, populated by schema self-description,
     so an SMD reflects as an instance of Noun AND State Machine
     Definition via SMD < Status < Noun (deliberate — the Harel nesting,
     state.md). Transitive membership is correct; the uniqueness was not.
     The sibling 'exactly one State Machine Definition' (line above) is
     NOT a reflection cell and stays exactly-one pending its own
     disambiguation. -->

<!-- junk-writer-3: the SM seed writes this
     triple at runtime (is instance of, is for Object Type Instance, is
     currently in Status). Undeclared, the fact type
     would be an orphan — cor:closure's orphan GC would drop the population at
     every compile and the next SM init re-mint it, forever.
     Declaring the engine's own
     vocabulary makes the population legal, persistent, queryable
     (a 3NF table), and subject to validate — the substrate-derived
     rule: complete the self-description, never scope it. -->
State Machine is for Object Type Instance.
  Each State Machine is for exactly one Object Type Instance.
  For each Object Type Instance, at most one State Machine is for that Object Type Instance.
<!-- AND IT HAS A DERIVER. Without one this cell holds 0 rows, so no
     State Machine instance exists, so `State Machine is currently
     in Status` is empty too and the store can answer no question about
     what state anything is in — the three rules that stand on them (the
     instance-of-definition rule, the seed rule and the Object Type Instance
     projection below) are correct and starved: 0 machines and 0 statuses
     beside thousands of registered Object Type Instances and every
     State Machine Definition's effective-initial row.
     An application whose purpose is a workflow then has
     no worklist,
     and only a human notices.

     The deriver is lambda's, not a rule's, and it is an EVALUATOR-PHASE
     OBLIGATION of exactly the standing `Status is effective initial in State
     Machine Definition` already has (state.md): reflect:machines, in
     reflect:cells, which the host materialises at load and again whenever the
     store changes. For each Object Type Instance of an Object Type a State
     Machine Definition is for, one machine, at the status main:status_pop
     answers — the effective initial advanced by the fired-transition fold,
     which is the same computation `actions` answers a menu from, so the
     stored fact and the menu cannot disagree because they are one
     computation. It needs no write path and cannot drift.

     IT IS NOT MARKED `*` AND THAT IS DELIBERATE. A fully derived fact type
     leaves the stored schema (Codd 1970 1.5) and so carries no descriptor;
     derive:pop looks a source up BY descriptor, so marking it would make the
     one query this whole change exists for — which requests are in a given
     status — unanswerable by `query`. The marker would be honest about
     provenance and dishonest about reach.

     THE IDENTITY IS MINTED, because a State Machine is an entity and the
     Object Type Instance it is for is another. `sm.<instance id>`, by
     implode on a dot: the convention reflect:role_one already uses for role
     ids and system:refmode_r1 for reference modes, and distinct from both
     (a role id begins with a fact type name, a reading id with `r`). The
     instance-level projection below is where an instance's own status is
     read; a caller who wants requests rather than machines joins through
     this cell, which is what that projection means. -->
<!-- No `State Machine is for Object Type Instance. *` here: a fully-derived
     marker with no rule (see the note below) would declare meaning the readings
     cannot deliver, while the real writers are the SM seed and the for-instance
     backfill. The asserted fact type above is the truth. -->

<!-- [NOT DECLARED: board-derived-layer poisoning] The rule
     `* State Machine is for Object Type Instance iff Object Type Instance is instance of Noun
     and some State Machine Definition is for that Noun.` is
     UNDERSPECIFIED: it cannot bind WHICH State Machine, so it emits
     one-role partial tuples. Once
     `Object Type Instance is instance of Noun` is populated, by
     the membership reflection, the
     partials land first in the Object Type Instance-keyed cell and
     KeyConflict-displace every real SM-for-Object Type Instance fact, emptying
     the entire Task derived layer downstream (status bridge,
     recommendation markers). The REAL writers are the SM seed
     and the for-Object Type Instance backfill; the
     chain-side arity-completeness guard is the defense-in-depth. -->


### State (projected from SM via State Machine is for Object Type Instance × State Machine is currently in Status)
<!-- The canonical SM status
     lives in State_Machine_is_currently_in_Status, keyed by the
     SM entity id; the per-Object Type Instance projection materialises via the
     SM-for-Object Type Instance role chain. Object Type Instance is an abstract noun so
     RMAP cannot absorb the status into an Object Type Instance cell -- there
     IS no Object Type Instance cell. The explicit projection is
     "Object Type Instance is currently in Status iff some State Machine is
     for that Object Type Instance and that State Machine is currently in
     that Status."  -->
Object Type Instance is currently in Status. *
  Each Object Type Instance is currently in at most one Status.
<!-- AND THIS ONE IS COMPUTED BESIDE THE MACHINE
     (reflect:otistatus). The rule below says what the population MEANS and
     stays; what it could not do is stay single-valued, for the seed-rule
     reason recorded beside `State Machine is currently in Status`
     below. It
     is the same walk over the same main:status_pop, so an instance's status,
     its machine's status and the menu `actions` offers are one answer. -->

<!-- Key the
     SM-keyed status projection so it stays single-valued. A transition
     write AND the SM event-fold both write
     `State_Machine_is_currently_in_Status`; without this UC the cell is
     un-keyed, so the chain folds it by full tuple and the event-fold
     (which emits one status per triggered event) ACCUMULATES every
     historical status, a readback artifact. Keyed by State
     Machine, keyed-upsert collapses the per-resource emits to
     last-write-wins (the latest transition target, in transition_table
     declaration order). -->
State Machine is currently in Status. **
  Each State Machine is currently in exactly one Status.
  <!-- DERIVED AND STORED: Status is derived from the event stream and the
       transitions, and storing it means the whole stream need not be replayed. The seed rule below
       gives the leaf initial to a machine no Event caused a Transition in; a machine an
       Event moved stands where the step put it, and the step writes the Event and its
       cause beside the move, so the closure and a read keep the stored row instead of
       replaying the stream (derive:step_heads). -->
  <!-- AND THE MOVE IS A FOLD, NOT AN ASSERTION.
       A fire in this repo asserts the TRIGGER FACT and
       nothing else (lambda ui:apply, "a fire is an event fact asserted"), and
       the status is the fold over those facts — so the population is a
       function of rows that are already durable, and a restart recomputes it
       rather than reading back a copy. reflect:mstatus is that fold, the same
       main:status_pop the machine above is walked from and `actions` answers
       from. (The marker is `**`, above.)

       THE SEED RULE READS THE LEAF. Joining `Status is effective initial in
       State Machine Definition` directly would name a COMPOSITE status where
       one is declared, while main:leaf_initial descends to the leaf; and
       derive:closed applies the semi-derived fact type`s keyed merge only to its
       OWN output, so a rule reading this cell INSIDE the fixpoint would see the
       unmerged union: two rows for one machine, a composite and its leaf, against
       an at-most-one uniqueness. So the seed rule reads `Status is
       leaf initial in State Machine Definition` (state.md), the leaf a
       composite initial descends to, and emits one row. -->

### Forecast (what an instance may take next, and what it may come to)
<!-- Read off where the instance stands. It may take each Transition that exits its Status in the machine of
     its Object Type, the same relation the step takes a Transition by, so what is forecast and what is
     afforded are one answer; and it may reach each Status its own leads to in that machine (state.md,
     `Status leads to Status in State Machine Definition`, where the closure is taken once over the machine
     and not again for each instance). An instance no Event has moved has no machine and still stands at its
     leaf initial (the rule beside `Object Type Instance is currently in Status`), so it has a forecast
     too. Whether a guard would let a Transition be taken is not asked here: a forecast is of what the
     process admits. What a Transition is estimated to cost and to take is the Transition's own fact
     (state.md), so a forecast with its estimates is this joined to that, and no value is introduced. -->
Object Type Instance may take Transition. *
Object Type Instance may reach Status. *

### Event caused Transition in State Machine
Event caused Transition in State Machine.
  In each population of Event caused Transition in State Machine, each Event, Transition, State Machine combination occurs at most once.
  <!-- NOT OBJECTIFIED. As `Event Caused Transition` it
       plays no role outside its own link fact types -- asked of SYSTEM,
       `sel ObjectTypePlaysRole 1 EventCausedTransition` -- so it is not used
       as a noun, and an objectified fact type exists only to be
       one. The UC above spans all three roles, so Halpin 2008 10.3
       step 1 keys it on them; its name is its own reading's now. -->

## Subset Constraints

If some Event caused some Transition in some State Machine then that Event is of some Event Type
  where that Transition is triggered by that Event Type.


### Guard Run
Guard Run is for Guard.
  Each Guard Run is for exactly one Guard.
Guard Run references Fact.
  It is possible that some Guard Run references more than one Fact and that some Fact is referenced by more than one Guard Run.
  For each combination of Guard Run and Fact, that Guard Run references that Fact at most once.
Guard Run has Result.
  Each Guard Run has at most one Result.

## Derivation Rules

<!-- ns-2 (ns-derive-population-domains): instance-level populations DERIVE
     their home Domain from their associated Function-subtype, keeping domain
     single-sourced on Function (core.md "Function belongs to Domain"). These
     rules FIRE through forward-chain (mirroring the outcomes.md Violation /
     Failure rules), via a single-sourcing FUNCTION BRIDGE.

     WHY THE BRIDGE: the forward-chaining JOIN that propagates the Domain value
     only forms when the relating Fact Type and `belongs to Domain` share a
     role NOUN-NAME, and the relating clause must resolve to a declared FT (the
     SchemaCatalog is keyed by role noun-SET). The outcomes rules join directly
     because `is against Function` and `Function belongs to Domain` both carry a
     `Function` role. An Object Type Instance's natural relating fact is `is instance of
     Noun` and a Fact's is `is of Fact Type` — those carry a `Noun` / `Fact
     Type` role, and a clause `that Noun belongs to Domain` neither resolves to
     the Function-keyed `Function belongs to Domain` FT (noun-set `[Domain,
     Noun]` is not declared) nor shares its `Function` role, so no join forms.

     A Noun IS a Function and a Fact Type IS a Function (Fact Type < Event
     Type < Function), with the SAME identity / id. So the fully-derived bridge
     FT `Fact is of Function` (declared above)
     re-label that same value under a `Function` role — a 1-antecedent
     ModusPonens with a computed-binding rename (`Function is Noun` /
     `Function is Fact Type`); they STORE NO domain. The domain rules then relate
     via `is of Function` and JOIN on `Function` with `Function belongs to
     Domain` — byte-for-byte the Violation / Failure shape — and the Domain
     value propagates onto the Fact consequent. Domain stays
     single-sourced on Function throughout (the only Domain-valued fact lives on
     the Function; Fact and the bridge store none). An Object Type Instance has no
     Domain of its own: it is its type`s, by inheritance.

     An engine fix that
     resolves a subtype-subject `belongs to Domain` clause to the Function FT
     and widens the join across the subtype lattice would let the relating
     clause be the natural `is instance of Noun` / `is of Fact Type` directly
     and retire the bridge; until then the bridge is the readings-only form
     that materialises the single-sourced domain. -->

<!-- The four bridge rules are LIVE.
     A "convergence-cycle ... absorbed-Function self-reference"
     is a defect of the killed host's
     deriver, never of the math — these are stratified positive joins with
     no value introduction (Lem 1), and the readings above wore `*`
     markers that nothing delivered: drift wearing a derivation mark. The
     one reference scheme makes the cast clause literal: one id space,
     so "some Object Type that is that Function" binds by identity.
     Evaluator-phase gate obligation: prove convergence on
     subtype-identity joins before claiming these cells. -->
** Object Type Instance is properly of Object Type1 iff that Object Type Instance is instance of some Object Type2 and that Object Type2 is subtype of that Object Type1.

** Object Type Instance is most specifically of Object Type iff that Object Type Instance is instance of that Object Type and it is not true that that Object Type Instance is properly of that Object Type.

<!-- `Fact is of Fact Type` is a BASE fact type, populated by population
     reflection (the evaluator reflects each populated fact-type cell)
     — every populated row of a fact-type
     cell IS a Fact of that fact type, the instance-object mirror of
     `Object Type Instance is instance of Noun`. It is VALIDATED, not derived, by the
     subset constraint in core.md (`If some Fact uses some Object Type Instance for some
     Role then that Fact is of some Fact Type that has that Role`). -->
* Fact is of Function iff that Fact is of some Fact Type that is that Function.

<!-- A FACT IS OF THE EVENT TYPE ITS FACT TYPE IS. A Fact is an Event and a Fact Type is an Event Type
     (core.md), so the Event Type a Fact is of is the Fact Type it is of, as `Fact is of Function` re-projects
     the same value under Function. Marked +: an Event that is not a Fact still has its Event Type entered.
     A Fact a reading declares is not refused for having none. -->
+ Event is of Event Type if that Event is some Fact that is of some Fact Type that is that Event Type.


** Fact belongs to Domain iff that Fact is of some Function that belongs to that Domain.

<!-- SM/Object Type Instance status projections as reading-level derivations
     rather than imperative Rust.

     (1) instance-of-definition (noun-scoped): replaces the compile-time-baked
         definition_id / compile_sm_instance_of_definition_backfill_for. A State
         Machine is an instance of the SM Definition that governs the Noun its
         Object Type Instance is an instance of. 3-antecedent equi-join, derivation.md
         shape 6. NOTE: `State Machine is for Object Type Instance` (the WHICH-SM binding)
         is NOT lifted — the `same entity as` identity equi-binding the safe
         rule would need is NOT supported by the parser (verified: no
         `same entity as` lowering in parse_forml2), and the underspecified
         partial-tuple form is not declared, for KeyConflict-displacing
         real facts (instances.md 155-167). So compile_sm_for_resource_backfill_for
         is RETAINED.

     (2) Object Type Instance-is-currently-in-Status projection: lifts the per-app
         projection to core, in place of an
         imperative maintenance of Object Type Instance is currently in Status.
         2-antecedent equi-join (derivation.md shape 6),
         single-valued.

     (3) SM seed branch: a fresh / eventless SM instance sits at its
         Definition's effective-initial status. 1-antecedent + effective-initial
         join. This is the ONLY authorable half of the current-status producer;
         the ADVANCE branch (last-applicable-transition fold over the
         occurred-ordered trigger-event history) has NO authorable shape (no
         ordered-foldl-into-the-same-cell antecedent in derivation.md 255-368)
         AND requires derived-cell retraction, so the live advance fold
         (compile_sm_reconstruction_fold) stays engine-synthesised. The keyed UC
         on State_Machine_is_currently_in_Status (instances.md 184-193) collapses
         the seed emit and the fold emits to last-write-wins. -->

** State Machine is instance of State Machine Definition iff that State Machine is for some Object Type Instance and that Object Type Instance is instance of some Object Type and that State Machine Definition is for that Object Type.

* Object Type Instance is currently in Status if some State Machine is for that Object Type Instance and that State Machine is currently in that Status.

* Object Type Instance is currently in Status if that Object Type Instance is instance of some Object Type and some State Machine Definition is for that Object Type and that Status is leaf initial in that State Machine Definition and no State Machine is for that Object Type Instance.

** State Machine is currently in Status iff that State Machine is instance of some State Machine Definition and that Status is leaf initial in that State Machine Definition and no Event caused some Transition in that State Machine.

* Object Type Instance may take Transition iff that Object Type Instance is currently in some Status and that Object Type Instance is instance of some Object Type and some State Machine Definition is for that Object Type and that Transition exits that Status in that State Machine Definition.

* Object Type Instance may reach Status2 iff that Object Type Instance is currently in some Status1 and that Object Type Instance is instance of some Object Type and some State Machine Definition is for that Object Type and that Status1 leads to Status2 in that State Machine Definition.

* Transition occurred at Timestamp iff some Event caused that Transition in some State Machine and that Event occurred at that Timestamp.

## Instance Facts

<!-- The instance level belongs to core: an entity is of the Domain of its type, and a
     value has no Domain. -->
Domain 'core' has Description 'Extracted from NORMA ORM2 model (design/html/). The canonical FORML 2 metamodel against which every user domain is a subtype binding.'.
