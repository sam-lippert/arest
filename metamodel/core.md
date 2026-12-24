# AREST Core Metamodel

<!-- The metamodel is canonical
     FORML/ORM/Halpin. Legacy GraphDL vocabulary is renamed in all operative
     sentences: Noun -> Object Type, the old {entity, value} enum -> Object Kind
     (Halpin Fig 13.29: "each EntityType is an ObjectType that is of OTkind
     'Entity'"), Verb -> Predicate, Reference Scheme -> Reference Mode.
     Some comments below keep the legacy names.

     Two amendments:

     (1) The enum is Object Kind, not OT Kind. `OTkind` is Halpin's label on
     Figure 13.29 — a diagram label, abbreviated for space on a figure, not
     a verbalization. A reading is the sentence a domain expert validates,
     so an abbreviation is the one thing that cannot go there: "Object Type
     is of Object Kind 'value'" reads aloud, "is of OT Kind" does not. The
     quotation of Halpin above is left verbatim because it is a quotation;
     the departure is from his figure label, not from his model.

     (2) The note's last clause was backwards and is removed. It claimed
     lambda cell names still carried the old vocabulary. In fact the lambda
     held three legacy strings total (`State_Machine_Definition_is_for_Noun`
     and two copies of the reading fragment "is for Noun"), while `Noun`
     survived in 91 live places across the READINGS. Both are now clean;
     the stale artifacts are the serialized stores, which are keyed by the
     old cell names until regenerated. -->

<!-- Layer map: two vocabularies share this file.
     ORM-canonical — echoes of Halpin's metamodel (Fig 13.29) and NORMA's
     ORM2Core: Object Type, Object Kind, Entity Type, Value Type, Fact Type,
     Predicate, Reading, Role, Constraint, Constraint Type, Derivation
     Rule, Reference Mode, Value Range/Bound/Facet, Unit/Dimension, Conceptual Data Type/Data
     Type Group. AREST-extension: Function (the FFP root and DEFS cell),
     Object Type Instance, Event Type as Fact Type supertype, Definition Origin, Type
     Expression, Domain, Migration, Language/Format, Federation,
     schema:Thing, and the HTTP/API/JSON/SQL projection vocabulary.
     state.md (Harel SMDs) and instances.md (runtime) are AREST layers
     end to end and carry their own head notes. -->


## Entity Types

Function(.id) is an entity type.
  <!-- The ONLY declared reference
       mode in the metamodel. Book (2nd-ed text) §6.7: "By default, a
       subtype inherits the primary reference scheme of the root
       supertype; in this case the reference scheme is not displayed on
       the subtype" — and §10.4 marks a subtype-own scheme as the
       advanced case ("shown if and only if the subtype has at least one
       direct supertype with a DIFFERENT primary reference scheme"),
       mapped via total tables and "extremely complex reference
       constraints". Per-kind modes ((.id)/(.Name)/(.code)/
       (.Email)/(.Reference)) would be exactly that case, mapped as
       dual-identity bridge columns on this root's table, so none is
       declared: every subtype identifies through Function(.id) — a
       Def 9 definition's name IS its identity, one id space in D.
       An Object Type Instance is identified by its id, and no
       further fact restates that id. Natural keys survive as data where they
       carry information beyond identity (User has Email, an optional 1:1
       secondary reference). -->
Object Type is a subtype of Function.
  Entity Type is a subtype of Object Type.
  Value Type is a subtype of Object Type.
  For each Object Type, exactly one of the following holds:
      that Object Type is an Entity Type;
      that Object Type is a Value Type.
  <!-- The two defining conditions are declared
       below as derived rules, and the subtypes themselves are declared
       here, so both rules have derived fact types naming types the model
       contains. Halpin's Fig 13.29 compresses this into the OTkind
       attribute; the later editions spell out the partition.

       The verbalization is NORMA's, not a shorthand: the
       ForEachIndentedQuantifier snippet ("for each {0},") composed with
       GroupExclusiveOr ("exactly one of the following holds:") and the
       CompoundList separators. GroupExclusiveOr is exclusion AND
       exhaustion in one, which is why no separate totality line appears —
       an earlier draft of this block carried one and it was redundant.
       Plain exclusion without exhaustion is GroupExclusion, "at most one
       of the following holds", which is what the other eight partitions in
       this corpus needed. -->

<!-- Abstractness is deliberately NOT declared here. An
     Object Type is abstract when it is a supertype that does not absorb
     its subtypes — one table per subtype, none for the supertype. That is
     a consequence of the Rmap absorption outcome, so it derives; asserting
     it would be modeling the symptom.

     What it would derive FROM does not exist yet. csdp.md models Rmap as a
     machine whose step 0 is absorption, but as an event that advances the
     procedure ('Relational Mapping absorbs subtypes'), never as a per-type
     outcome — there is no `Subtype is absorbed into Object Type` fact.
     Given one, this is a one-line derived unary:

       *Object Type is abstract if and only if some Object Type is a
        subtype of that Object Type and is not absorbed into it.

     Until then, note the live consequence: forml2-grammar.md accepts
     `is abstract` as a Trailing Marker and classifies it, but
     the metamodel has no derived fact type for it, which is why the grammar carries
     'abstract' as a third value in its Object Kind column. That third
     value is the symptom of this same gap, not a kind. -->

  Event Type is a subtype of Function.
  Fact Type is a subtype of Event Type.
  Subtype Fact is a subtype of Fact Type.
  <!-- ORMCore (NORMA's own metamodel, canonical
       here): SubtypeFact derives from FactType (ORMCore.dsl:712),
       its two roles a SubtypeMetaRole and a SupertypeMetaRole
       (ORMCore.dsl:2437, :2443), its reading `{0} is a subtype of {1}`
       and its name `{0}IsASubtypeOf{1}` (ORMModel.resx). The oracle
       reflects every subtype fact on its own reading-shaped surface
       (system:subtypefacts), so its roles, players and reading follow at
       boot like any fact type's, and lists it as an instance of Subtype
       Fact (Object Type Instance is instance of Object Type). The meta
       roles are the reading's positions 1 and 2, which is also how NORMA
       finds them when the role class is absent (SubtypeFact.cs:100-136);
       they are not declared as Role subtypes here because nothing attaches
       to them. The links themselves are Halpin's fact type below, `Object
       Type is subtype of Object Type`. -->

  For each Function, at most one of the following holds:
      that Function is an Event Type;
      that Function is a Constraint;
      that Function is a Derivation Rule.
  <!-- One root (FFP). Everything the metamodel
       names is a cell in D; the ORM spelling is a subtype edge to
       Function (schema content) or to Object Type Instance (runtime instances, itself
       a Function subtype). Backus has no lattice — atoms and sequences,
       kind by head atom — so these edges are fragment R's per-type
       statement of rho's totality, the same way the spanning UCs state
       Def 3's set semantics per fact type. Schema elements surface as
       addressable Object Type Instances by reflection (instance-of), never by a second
       subtype path. -->
  <!-- Neither State Machine Definition nor Status is in the
       exclusive list. Each is a subtype of Object Type Instance (state.md),
       and a machine nests in a Status by `Status has sub-machine State
       Machine Definition`, not by subtyping. Each identifies through
       Function(.id), as every Object Type Instance does; schema elements
       surface as Object Type Instances by reflection (`Object Type Instance
       is instance of Object Type`, instances.md). -->


Reading is an entity type.
Reading is a subtype of Function.

Role is an entity type.
Role is a subtype of Function.

Predicate is a subtype of Object Type Instance.
  HTTP Method is a subtype of Predicate.

Constraint is an entity type.
  Constraint is a subtype of Function.
* Each Set Comparison Constraint is a Constraint that is of Constraint Type 'SS'.
* Each Set Comparison Constraint is a Constraint that is of Constraint Type 'XC'.
* Each Set Comparison Constraint is a Constraint that is of Constraint Type 'EQ'.
<!-- A SET COMPARISON CONSTRAINT IS A SUBSET, AN EXCLUSION OR AN EQUALITY
     (Halpin ch. 6; NORMA SetComparisonConstraint: Subset, Equality,
     Exclusion), over role sequences of one Argument Length. An inclusive-or
     (OR) is a disjunctive mandatory (NORMA MandatoryConstraint over several
     roles), and an exclusive-or (XO) is an exclusion and a disjunctive
     mandatory over the same roles (NORMA ExclusiveOrConstraintCoupler), so
     neither is a set comparison. The subtype is read off the Constraint Type
     itself: XC, SS and EQ share their family with no other type, but the
     subtype is the three types, whatever their family. -->
* Each Frequency Constraint is a Constraint that is of some Constraint Type that has Constraint Type Family 'frequency'.
* Each Cardinality Constraint is a Constraint that is of some Constraint Type that has Constraint Type Family 'cardinality'.
* Each Ring Constraint is a Constraint that is of some Constraint Type that has Constraint Type Family 'ring'.
<!-- Ring Constraint is SPOKEN of by two deontic sentences (the ring
     obligations of Check-Readings Layers 2 and 3 below); declared nowhere, both obligations would resolve to no type and
     be enforced by nothing — meaning present in the text, absent from the
     machinery. Declared as a DERIVED subtype. Its predicate ties it to
     Constraint Type Family 'ring' through a chain, and the chained arm
     expresses that, so THE TIE IS THE DEFINITION and no separate
     obligation ties the two: such an obligation would
     restate the
     predicate word for word, which is
     one meaning in two places. NORMA's RingConstraint is a CLASS subtype
     (RingConstraint : SingleChildSequenceConstraint) carrying a ring-type
     attribute, and Halpin's "Subtyping Revisited" Sec 3 permits asserted,
     derived and semi-derived alike -- so deriving it is the choice that removes
     the duplication, not the only legal one. Sec 3 also fixes the consequence:
     only an ASSERTED subtype needs its exclusion declared "since it is not
     derivable". Deliberately NOT added to the exclusion set above:
     both exclusion declarations in this metamodel are 3-element and a 4-element
     one is unprecedented here, so widening it is a separate decision with its own
     evidence, not a silent rider on a declaration fix. -->

Constraint Type is an entity type.
Constraint Type is a subtype of Object Type Instance.

Derivation Rule is an entity type.
  Derivation Rule is a subtype of Function.

Modality Type is a value type.
  The possible values of Modality Type are 'Alethic', 'Deontic'.
  The data type of Modality Type is text.

World Assumption is a value type.
  The possible values of World Assumption are 'closed', 'open'.
  The data type of World Assumption is text.

Language is an entity type.
Language is a subtype of Function.

schema:Thing is an entity type.
schema:Thing is a subtype of Function.

Federation is an entity type.
Federation is a subtype of Object Type Instance.

Domain is an entity type.
Domain is a subtype of Object Type Instance.
  <!-- Domain is the namespace unit `Function
       belongs to Domain` requires, declared schema-side under
       Function. Access and Scope are organization-domain vocabulary per
       Cor 2 (authorization is a derivation over User/Organization facts,
       never an enum stored on Domain); both stay out of core, and the
       Access instance facts stay comments here: they belong to the
       organization readings. -->

<!-- The party kinds (per Halpin's Subtyping
     Revisited 4 and the Party pattern): Human and Organization are
     RIGID kinds - an instance belongs for its whole
     existence. Function's one id space is the Party scheme ("a
     simple global identification scheme for all parties").
     Declared in core so the kind anchors before any
     alphabetically-earlier app file can infer a kind from usage.
     Agent is the same pattern and is declared by the agents module
     (the shared agents vocabulary), entity type and subtype link
     together, because an agent is something this metamodel
     describes rather than part of the metamodel's own vocabulary
     (Agent belongs in a module, not in core);
     no core fact type uses it.

     User is NOT a subtype of any one kind. Subtyping Revisited 4
     asks the paper's own
     remodel question - "if our business domain includes (now or
     possibly later) some people or organizations that are not
     customers, then we do need to remodel" - and agent users and
     company users are real. So User is a
     ROLE subtype of Object Type Instance, the mixin, exactly as Fig. 11 hangs
     Customer off Party rather than off Person: a role type over the
     one id space, migration permitted, open to every kind. Any
     facts specific to one kind of user belong on an intersection
     subtype (Fig. 11's PersonalCustomer/CorporateCustomer), not on
     User itself.
     HUMAN IS AN ATTRIBUTE OF A USER, not a kind. As a kind (`Human is an
     entity type`, a subtype of Object Type Instance) it plays no role in
     any fact type and has no instance in any store; what the rules that
     mention a human need to know is whether the user acting is a person.
     That is the unary
     `User is human` (instances.md), beside the user's other facts. -->
Organization is an entity type.
Organization is a subtype of Object Type Instance.

## Value Types

URL is a value type.
  The data type of URL is text.
Secret Reference is a value type.
  The data type of Secret Reference is text.
Reference Mode is a value type.
  The data type of Reference Mode is text.
Reference Mode Type is a value type.
  The possible values of Reference Mode Type are 'popular', 'unit-based', 'general'.
  The data type of Reference Mode Type is text.

<!-- The bare id/code value types are not declared. As
     reference-mode vocabulary they would have no fact role,
     and a roleless value type maps to a degree-1 relation,
     which is just the active domain (Codd 1970 2.3) — derived, never stored.
     Only an INDEPENDENT object type earns a standalone table (Halpin), and
     none of these is one. The same holds for Data
     and Confidence (outcomes.md, superseded by Confidence Score). -->
Position is a value type.
  The data type of Position is autoCounter.
  <!-- AUTO-INCREMENT, AND AN ASSERTED VALUE STANDS. Position is auto-incremented, and an
       asserted value is honored. A write that states a Position keeps it, as every
       reading that numbers a role does; a write that leaves it out is given the next one after the greatest
       held by the facts that agree with it on the other roles of the uniqueness spanning it, the next message
       in its thread. -->

Sequence Number is a value type.
  The data type of Sequence Number is integer.
  <!-- Which argument sequence of a constraint a span belongs to. Paired
       with Position it gives the 1.1 / 1.2 / 2.1 numbering.

       The number is family-neutral; what the pair MEANS is the Constraint
       Type's. Subset reads 1 as included in 2, so sequence 1 is the
       antecedent and the consequent is sequence 2. Equality compares
       the projections in both directions. A rule can supply the facts
       of a derived consequent when the antecedent binds its arguments.
       A converse involving an existential witness cannot in general
       supply that witness. Exclusion requires disjoint projections. -->

Min Occurrence is a value type.
  The data type of Min Occurrence is integer.
Max Occurrence is a value type.
  The data type of Max Occurrence is integer.
Name is a value type.
  The data type of Name is text.
Plural is a value type.
  The data type of Plural is text.
Object Kind is a value type.
  The possible values of Object Kind are 'entity', 'value'.
  The data type of Object Kind is text.
<!-- `Format` was a value type here (legacy widget Format: 'text', 'date',
     'boolean'). It is PROMOTED to a first-class, extensible entity type
     `Format(.Name)` in the NORMA Value Domain section below (alongside
     `Conceptual Data Type`), so new presentation Formats are added by
     declaring instances rather than editing a closed enumeration. The
     `Noun has Format` binary above is unchanged in surface syntax but is
     now an entity-valued refinement link (Noun -> Format entity). No live
     reading or app ever populated `Noun has Format`, so the promotion is
     data-safe. See "## NORMA Value Domain" -> Format. -->
Enum Values is a value type.
  The data type of Enum Values is text.
Minimum is a value type.
  The data type of Minimum is decimal.
Maximum is a value type.
  The data type of Maximum is decimal.
Exclusive Minimum is a value type.
  The data type of Exclusive Minimum is decimal.
Exclusive Maximum is a value type.
  The data type of Exclusive Maximum is decimal.
Multiple Of is a value type.
  The data type of Multiple Of is decimal.
Min Length is a value type.
  The data type of Min Length is integer.
Max Length is a value type.
  The data type of Max Length is integer.
Pattern is a value type.
  The data type of Pattern is text.
Description is a value type.
Local Name is a value type.
  The data type of Local Name is text.
  The data type of Description is text.
Text is a value type.
  The data type of Text is text.
URI is a value type.
  The data type of URI is text.
Prefix is a value type.
  The data type of Prefix is text.
Header is a value type.
Header Value is a value type.
  The data type of Header is text.
Credential Encoding is a value type.
  The possible values of Credential Encoding are 'base64'.
Kind is a value type.
  The data type of Kind is text.
Timestamp is a value type.
  The data type of Timestamp is datetime.
Argument Length is a value type.
  The data type of Argument Length is integer.
Declaration Order is a value type.
  The data type of Declaration Order is integer.
Arity is a value type.
  The data type of Arity is integer.
Span Size is a value type.
  The data type of Span Size is integer.
  <!-- Not the bare Order — too generic, and
       it collides with the first test app entity. This is the ordinal
       position of a fact type in its declaration source. -->
Result is a value type.
  The data type of Result is text.
Title is a value type.
  The data type of Title is text.

Permission is a value type.
  The possible values of Permission are 'create', 'read', 'update', 'delete', 'list', 'versioned', 'login', 'rateLimit'.
  The data type of Permission is text.

Role Relationship is a value type.
  The possible values of Role Relationship are 'many-to-one', 'one-to-many', 'many-to-many', 'one-to-one'.
  The data type of Role Relationship is text.


<!-- In the organizations vocabulary, not core:
Scope is a value type.
  The possible values of Scope are 'organization', 'public'. -->

Derivation Mode is a value type.
  The possible values of Derivation Mode are 'fully-derived', 'derived-and-stored', 'semi-derived', 'semi-derived-and-stored'.
  The data type of Derivation Mode is text.
  <!-- THE FOUR MARKINGS ARE TWO CHOICES (Halpin, sec. 3.5 and 5.3).
       Completeness: a fact type is fully derived when its rule's main
       operator is iff, and partly (semi-) derived when it is if, its
       population then the facts entered of it together with the facts its
       rules derive.
       Storage: a derived fact type that is not stored is derived on query,
       lazy evaluation, so the derived information is computed only when it
       is requested; one that is also stored is derived on update, eager
       evaluation, chosen because it offers better performance.
         *   fully derived, derived on query
         **  fully derived and stored, derived on update
         +   semi-derived, derived on query
         ++  semi-derived and stored, derived on update
       Storage decides when a derivation runs, never what it answers: the
       stored rows are its rules' rows, a cache, never a record that differs
       from them. Nothing evaluates eagerly here -- a derivation runs when
       its entity is read -- so every marking is read
       through its rules. What the rules of a semi-derived fact type give
       is its default. In a field with one value an entered value takes the
       default's place, and the default is back once that value is
       withdrawn (Halpin 2001, sec. 9.7). Where several facts can stand, the
       entered and the derived stand side by side, and every constraint
       applies to both together (Halpin 1989, sec. 5.3).
       NORMA models the two choices as two enums, completeness crossed with
       storage, which this value type flattens into four values. -->


Constraint Type Label is a value type.
  The data type of Constraint Type Label is text.

Constraint Type Family is a value type.
  The possible values of Constraint Type Family are 'ring', 'uniqueness', 'mandatory', 'frequency', 'value-comparison', 'set-comparison', 'deontic', 'cardinality'.
  The data type of Constraint Type Family is text.

Constraint Match Keyword is a value type.
  The data type of Constraint Match Keyword is text.

Value Comparison Operator is a value type.
  The possible values of Value Comparison Operator are 'LessThan', 'LessThanOrEqual', 'GreaterThan', 'GreaterThanOrEqual', 'Equal', 'NotEqual'.
  The data type of Value Comparison Operator is text.

## Fact Types

### Object Type
Object Type is of Object Kind.
  Each Object Type is of exactly one Object Kind.

<!-- Halpin Fig 13.29, verbatim shape: the kinds as
     derived subtypes — "each EntityType is an ObjectType that is of
     OTkind 'Entity'". -->
* Each Entity Type is an Object Type that is of Object Kind 'entity'.
* Each Value Type is an Object Type that is of Object Kind 'value'.
Object Type has Plural.
  Each Object Type has at most one Plural.
<!-- `Object Type has value-type- Name` (the
     GLOBAL uniqueness of value-type names, keyed on the Name role, which
     would be the whole Name absorption table) is not declared: tenancy supersedes it:
     names denote per store (Backus 14.7; the whitepaper's tenant-isolation
     proposition makes cross-store name comparison ill-formed), and the
     per-store statement is the external uniqueness over Domain and Local
     Name above. -->
Object Type has Format.
  Each Object Type has at most one Format.
Object Type has Enum Values.
  Each Object Type has at most one Enum Values.
Object Type has Minimum.
  Each Object Type has at most one Minimum.
Object Type has Maximum.
  Each Object Type has at most one Maximum.
Object Type has Pattern.
  Each Object Type has at most one Pattern.
Object Type has Exclusive Minimum.
  Each Object Type has at most one Exclusive Minimum.
Object Type has Exclusive Maximum.
  Each Object Type has at most one Exclusive Maximum.
Object Type has Multiple Of.
  Each Object Type has at most one Multiple Of.
Object Type has Min Length.
  Each Object Type has at most one Min Length.
Object Type has Max Length.
  Each Object Type has at most one Max Length.
Object Type has Permission.
  Each Object Type, Permission combination occurs at most once in the population of Object Type has Permission.
Entity Type has Reference Mode.
  Each Entity Type has at most one Reference Mode.
Reference Mode is of Reference Mode Type.
  Each Reference Mode is of at most one Reference Mode Type.
  <!-- NORMA's ReferenceModeType: a popular mode (.id, .Code, .Nr) names a
       value type after the entity type that uses it; a unit-based mode (cm,
       kg) names a unit; a general mode names a value type of its own. The
       popular modes are the instance facts below; the general ones are
       asserted until a rule derives them from the types a mode names. -->
  <!-- Halpin, ORM metamodel (Fig 13.29): the reference mode is a fact about
       an entity type -- a value type is identified by its values and has
       none -- and a subtype is identified by its supertype's scheme rather
       than by a reference mode of its own; a composite preferred identifier
       is a uniqueness constraint, not a reference mode. Declared on Entity
       Type, not Object Type: an object type has no reference mode
       directly, the entity subtype does. The population is
       the reflection: each entity type with the reference mode it declares. -->
<!-- Halpin 13.8 (p.705): "you can capture subtype links by adding the fact
     type ObjectType is a subtype of ObjectType" -- this is that fact type.
     Its population is the direct links, one row per NORMA SubtypeFact
     (ORMCore.dsl:712), written by the oracle from the model it built; the
     fact type of each link, with its two roles and its reading `{0} is a
     subtype of {1}`, is reflected as a Subtype Fact (see Fact Type). An
     indirect subtype is not a row: subtypehood is transitive (6.5), the rows
     are the graph's edges, so the rings below are irreflexive and asymmetric
     and not transitive. -->
Object Type is subtype of Object Type.
  Each Object Type, Object Type combination occurs at most once in the population of Object Type is subtype of Object Type.
Object Type descends from Object Type. *
  Each Object Type, Object Type combination occurs at most once in the population of Object Type descends from Object Type.
  <!-- The indirect subtype (Halpin 6.5). The rows above are the graph's edges and
       this is every path through them, derived (Derivation Rules, What a model
       implies), so what a subtype inherits is read and no reader walks for it. -->
Object Type is described to AI by prompt Text.
  Each Object Type, Text combination occurs at most once in the population of Object Type is described to AI by prompt Text.
Object Type has World Assumption. +
  Each Object Type has exactly one World Assumption.
Object Type is declared open-world.
  <!-- HOW A MODEL OVERRIDES THE DEFAULT. One rule below says only what is not true of an Object Type, so it is tried
       on each role an Object Type plays, and this fact type gives it one. A fact type that depends on itself has no
       default an entered value can replace: an asserted `Object Type 'Right' has World Assumption 'open'` beside a
       derived 'closed' one is two, and the uniqueness above refuses it. A model says instead that a type is declared
       open-world, which opens a type no Federation backs, and the closed default for such a type holds only where it
       is not declared. A type a Federation backs takes its assumption from the Federation whatever a model declares:
       open where it is not compiled, closed where it is, since then its population is whole. -->
  <!-- SEMI-DERIVED: the default world assumption is
       closed unless the type comes from an external
       system. The mandatory says every Object Type has exactly one;
       with no default and no row asserted, the constraint would be
       unsatisfiable by construction. The default is what
       satisfies it.

       `+` AND NOT `*`, which is the whole point of the marker: a default
       that can be overridden is derived OR asserted. Fully derived would
       say no author may ever state a world assumption, and an author must
       be able to — the default is a default, not a law. The same marker
       and the same reason as `State Machine is currently in Status`
       (instances.md) and `Predicate is performed during Transition`
       (state.md).

       A DEFAULT IS NOT DATA either: one row per Object Type would put a
       rule in 147 places and let them drift. The derivation is closed
       unless the type is backed by a Federation, which is the
       paper's own line — §355, "An object type backed by an external system
       sits on this line: its population is fetched by a registered function,
       and its facts enter under the open-world assumption", with §309
       pairing an alethic constraint over a closed-world object type against a
       deontic one over an open-world object type. The predicate it turns on is
       declared above: `Object Type is backed by Federation`.

       NOT AN iff RULE, and the two iff shapes show why. A literal in
       the DERIVED FACT TYPE (`has World Assumption 'open' iff ...`) names no declared
       fact type and the oracle refuses it outright; moving the value into
       the condition (`iff World Assumption is 'open' and ...`) resolves the
       derived fact type, reads badly, and lands among the 22 rules no arm accepts. The
       shape this wants is a SEMIDERIVATION RULE for each case, `+ ... if ...`,
       written with the World Assumption definition (open if the
       function source is external, closed otherwise),
       each a declarative statement about
       populations rather than a recipe, written beside the definition
       it derives. Each negation is said `it is not true that`, the
       pattern library's form, so it denies a fact rather than a verb. -->
+ Object Type has World Assumption 'open' if that Object Type is backed by some Federation and it is not true that that Federation is compiled.
+ Object Type has World Assumption 'open' if that Object Type is declared open-world and it is not true that that Object Type is backed by some Federation.
+ Object Type has World Assumption 'closed' if it is not true that that Object Type is backed by some Federation and it is not true that that Object Type is declared open-world.
+ Object Type has World Assumption 'closed' if that Object Type is backed by some Federation and that Federation is compiled.
  <!-- KEYED ON THE FETCHER'S ORIGIN, NOT ON THE BACKING ALONE. §355's line
       is that a population "fetched by a registered function" enters under the open world;
       eq:boundary is Filter(origin = registered):DEFS. A population lambda fetches for itself is
       not across that line: the reflection is a Federation pointed at lambda,
       its Fetcher reflect:schema is compiled, and what it answers is the schema describing
       itself, which is closed. So the exception is the compiled Federation, and a backed
       Object Type whose Federation declares no Fetcher stays open: its rows come over the
       boundary by the HTTP read, whose Fetcher 'fetch' is registered (federation.md). The
       rule is keyed on the origin and never on a URL, which a Federation need not have and
       lambda could be given. Lambda carries the three as rules:metamodel's two
       ObjectTypeHasWorldAssumption recipes. -->
  <!-- TWO RULES, NOT ONE: no conclusion is drawn from an open
       population, so the default needs a twin rule for
       non-external populations. Stating only
       the exception and taking closed as implied by being an Object
       Type would be a conclusion drawn from ABSENCE, which is wrong
       twice over.

       As modelling: §355 says a noun backed by an external system has its
       population fetched by a registered function and "its facts enter
       under the open-world assumption", and that under the open world
       "the absence of a violation guarantees nothing". Not finding a type
       in a population is not a fact about that type.

       As mechanism: a constraint executed by filling its empty leg only
       ever produces rows for a leg some rule NAMES. With the exception
       stated alone, nothing derives 'closed' -- the default would be a
       default in prose and an empty population in fact, which is exactly
       the state this reading was in before any of this.

       So the default is a rule, and the pair is exhaustive and disjoint
       over one predicate, which is what makes `exactly one` hold by
       derivation rather than by assertion.

       KNOWN LIMITATION, stated rather than discovered later: NORMA files
       both of these as `textual constraint (model note: conditional)`
       because its two-clause chain builder does not accept a consequent
       carrying a VALUE literal, and the second also needs a negated
       binary antecedent, which the subset form has no spelling for beyond
       the negated-unary case. NORMA is a modelling tool and rendering a
       derivation as a note is reasonable there; AREST is what has to
       execute it. -->
Object Type is independent.
  <!-- Halpin §6.3. An instance can be recorded with its identifier alone.
       Its fact roles are collectively optional. Identification and any
       expressly declared mandatory constraints still apply. The uniqueness
       spanning an objectified fact concerns its identity. -->
Object Type is of schema:Thing.
  Each Object Type is of at most one schema:Thing.
  It is possible that more than one Object Type is of the same schema:Thing.
Object Type plays Role.
  It is obligatory that each Object Type plays some Role.
  For each Role, exactly one Object Type plays that Role.
  It is possible that some Object Type plays more than one Role.

### Reading
Reading has Text.
  Each Reading has exactly one Text.
  It is possible that more than one Reading has the same Text.
Reading is used by Predicate.
  Each Reading is used by exactly one Predicate.
  It is possible that some Predicate is used by more than one Reading.
Reading is localized for Language.
  Each Reading is localized for at most one Language.
  It is possible that more than one Reading is localized for the same Language.
Reading is primary.
Role has Position in Reading / Reading has Role at Position.
  Each Reading, Position combination occurs at most once in the population of Role has Position in Reading.
  Each Role, Reading combination occurs at most once in the population of Role has Position in Reading.
  Each Role has some Position in some Reading.
  <!-- A role has a Position in each reading of its fact type, the
       place {Position - 1} of the reading's text, so alternate readings
       in any role order are readings of the same fact type (NORMA's
       ReadingOrderHasRole, a reading order's ordered roles). A Reading
       needs no Role: Halpin relates the role to the predicate, and the
       predicate to the reading text. A Reading a Domain Change retires
       outlives the Fact Type and the Roles it created. -->

### Fact Type (subtype of Object Type)
Fact Type has Title.
  Each Fact Type has at most one Title.
Fact Type has Reading.
  Each Fact Type has some Reading.
  For each Reading, at most one Fact Type has that Reading.
  <!-- At most, not exactly: a Reading a Domain Change
       retired outlives the Fact Type it created (Domain
       Change retires Reading). -->
  It is possible that some Fact Type has more than one Reading.
Fact Type has Role.
  Each Fact Type has some Role.
  For each Role, exactly one Fact Type has that Role.
  It is possible that some Fact Type has more than one Role.
Fact Type has Arity. *
  Each Fact Type has at most one Arity.
  <!-- Halpin: the arity of a fact type is the number of its roles. Derived. -->
Fact Type has Declaration Order.
  Each Fact Type has at most one Declaration Order.
Fact Type has Role Relationship.
  Each Fact Type has at most one Role Relationship.
Fact Type has Derivation Mode.
  Each Fact Type has at most one Derivation Mode.
Object Type objectifies Fact Type.
  Each Object Type objectifies at most one Fact Type.
  For each Fact Type, at most one Object Type objectifies that Fact Type.
Fact Type is implicitly objectified.
  <!-- NORMA can introduce an implicit nesting for relational mapping.
       Naming the objectification in a model or giving it an ordinary
       fact role makes it explicit. The mapping convention supplies no
       assertion about whether its instances must play other roles. -->
Subtype Fact provides preferred identifier.
<!-- ORMCore SubtypeFact.ProvidesPreferredIdentifier, shown as
     IdentificationPath (ORMCore.dsl:731): the subtype link along which the
     subtype takes its supertype's reference scheme, the identifying path of
     "a subtype inherits the primary reference scheme of the root" (the note
     at Entity Type has Reference Mode). The oracle writes it from the model
     it built. NORMA's IsPrimary (ORMCore.dsl:726, not browsable) is a display
     choice and is not reflected. -->

### Role
Constraint spans Role / Role is spanned by Constraint.
  Each Constraint, Role combination occurs at most once in the population of Constraint spans Role.
  It is possible that more than one Constraint spans the same Role.
  It is possible that some Constraint spans more than one Role.
  It is obligatory that each Constraint spans some Role.
  <!-- An obligation, not a mandatory: a constraint has
       multiple spans because of subsets, equality, other comparators, etc.
       A constraint with unfilled roles carries a deontic warning, but it is
       valid to keep the constraint and span it across
       different roles after a delete. As the alethic "Each Constraint
       spans some Role." it would make the retract of a Constraint's last span, or
       of the Role that span named, take the Constraint with it
       (main:rc_mand). Instead the Constraint stays, and while it spans no Role
       it carries this violation, a warning. A Constraint that spans some
       Role but leaves a role of its sequences unfilled is
       'constraint-roles-filled' (Check-Readings Deontic Obligations, Layer
       4). The objectification below renames this fact type, so the mark
       this sentence compiles to must name the objectified fact type: a
       mark naming the link fact type would check nothing, since no
       population holds that type.

       NORMA keeps a set comparison constraint whose role sequence lost its
       last role, and reports TooFewRoleSequencesError, but deletes a set
       constraint (uniqueness, mandatory, frequency, ring, value comparison)
       with its last role, since that constraint is its one role sequence
       (ConstraintRoleSequenceHasRoleDeletedRule, Constraint.cs). Here every
       constraint is kept. -->
Constraint Span objectifies "Constraint spans Role".
Constraint Span is a subtype of Function.
Constraint Span has Sequence Number.
  Each Constraint Span has exactly one Sequence Number.
Constraint Span has Position.
  Each Constraint Span has exactly one Position.
  <!-- The subset is sequence 1, with roles
       numbered 1.1, 1.2, etc., and the superset is sequence 2. Without these the span
       would be a pure Constraint x Role pair, recording WHICH roles a constraint
       spans but never in what sequence or order — so for a set-comparison
       constraint nothing would say which spanned roles belonged to which
       argument sequence, and the ordered arguments of a compound span would be
       unordered. Sequence Number and Position are that numbering: 1.1 is
       Sequence Number 1, Position 1. The families read the sequences
       differently (see Sequence Number); the span only numbers them.

       A position shared by several roles in a sequence binds the same
       value. The Argument Length counts positions shared between the
       sequences. A larger position is local to its sequence. A literal
       uses a singleton Value Range on its span. A constraint can supply
       a derivation directly from these facts. The consequent Fact Type
       carries its Derivation Mode.

       NORMA models this as a Role Sequence with Position. Numbering the span
       directly is Halpin's form: a Constraint spans a Role in a Position of a
       sequence, the Sequence Number being the argument, flattened as
       1.1/1.2. -->
  <!-- objectification legal per Halpin, "Objectification and Atomicity"
       (2020-04-28): the UC above spans both roles. Identity is
       through the one id space (the subtype), and the
       spanning UC is the pairhood uniqueness; no association
       provides identification. -->

Role is functional. *
  <!-- Halpin: a functional role is one a simple uniqueness constraint spans, so each
       object that plays it plays it once, and the fact type is a function of that
       role's player. Derived from the alethic uniqueness constraints. -->
Role is mandatory. *
  <!-- NORMA's Role IsMandatory: a simple mandatory role constraint spans it. The
       mandatory an object type implies over its roles together is not one (Object
       Type implies mandatory Constraint). Derived. -->

### Predicate
<!-- A Predicate has no Name: Halpin's predicate has no
     name property. Halpin identifies it by a number, and "number" is an
     id: the compile files each Reading as used by Predicate 'p<fact type>',
     and nothing compares the ids, only the relations. One Predicate carries
     every Reading of its fact type (NORMA supports reverse
     readings, and localizations are added the same way): a reverse
     reading or a localization is another Reading of the same Predicate, as
     rReadingUsesRole is below. A bound function's name is its Function
     Name. -->
Fact Type is activated by Predicate.
  In each population of Fact Type is activated by Predicate, each Fact Type, Predicate combination occurs at most once.
API objectifies "Fact Type is activated by Predicate".
API is a subtype of Function.
  <!-- objectification legal per Halpin, "Objectification and Atomicity"
       (2020-04-28): the UC above spans both roles. Identity is
       through the one id space. -->
Fact is referenced by Predicate.
  Each Fact, Predicate combination occurs at most once in the population of Fact is referenced by Predicate.
  It is possible that some Fact is referenced by more than one Predicate.
  It is possible that more than one Fact is referenced by the same Predicate.
<!-- Moore/Mealy action attachment lives in
     state.md, single home; the Mealy relation is semi-derived there
     (Moore folds into it on entry). -->

### Function
Function has Name.
  Each Function has at most one Name.
Function has Description.
  Each Function has at most one Description.
  <!-- ONE DESCRIPTION, ON THE ROOT. Domain,
       Object Type, Predicate and JS Package are all
       subtypes of Function, and so is a served verb
       (an Operation), so this one `has Description` lets each say what it
       does. `Domain 'core' has Description '...'` supplies a Description
       for the Function 'core' and identifies 'core' as a Domain. One id
       space makes a Domain and an Operation of the same name one Function
       with one Description. In resolution.md, rmap, nav and derive are both.
       Keep this predicate on the root. A subtype declaration of its own
       would take precedence and split the descriptions between fact types.
       For an inherited reading the population reader requires a unique
       most specific match across all roles. -->
Function has callback- URI.
  Each Function has at most one callback URI.
Function is called with HTTP Method.
  Each Function is called with at most one HTTP Method.
  <!-- THE PATH WITHOUT THE METHOD IS HALF AN ADDRESS. `Function has callback
       URI` says WHERE and this says
       WITH WHAT, so a performer assembling the call never chooses the method in host
       code, which is the one thing a host must never decide. Status has HTTP
       Method already (state.md) for the route a lifecycle step answers on;
       this is the same value type on the other side of the boundary, for the
       call the store MAKES rather than the one it serves. At most one, because
       a Function with two methods is two Functions.

       AND IT IS `is called with`, NOT `has`, BECAUSE `has` STOLE. Written the
       obvious way -- `Function has HTTP Method` -- this fact type captured
       `Status 'deleted' has HTTP Method 'DELETE'` outright: Status is a subtype
       of Function here, so the instance sentence matches both readings and the
       newer one wins. StatusHasHTTPMethod went from its one row to EMPTY and
       the oracle reported no errors; only reading the population showed it.
       A different predicate cannot capture it, and it is the truer sentence
       besides: a Status HAS the method it answers on, a Function IS CALLED WITH
       the one that invokes it.

       A mail-sending Function with a callback URI and a Federation at an
       HTTPS URL shows it: the method is the only piece of the line the model
       cannot otherwise supply. -->
Function is idempotent. +
  <!-- APPLIED TWICE, IT DOES WHAT IT DOES APPLIED ONCE. A call that fails can then be made again: where no answer came
       back nobody can say whether it arrived, and it makes no difference. HTTP says it of its methods (RFC 9110,
       9.2.2), and a call that sends an Idempotency-Key is one the service itself makes once. An app states it of a
       Function whose call is idempotent for another reason. A call of no such Function is made again only while it is
       certain that it never arrived. -->
+ Function is idempotent if that Function is called with some HTTP Method and that HTTP Method is idempotent.
+ Function is idempotent if that Function sends some Role to Header 'Idempotency-Key'.
Function sends Header.
  Each Function, Header combination occurs at most once in the population of Function sends Header.
  <!-- `has`, HERE, STEALS FROM Federation. Under `Function has Header`,
       every row of FunctionHasHeader on a store with federations has a
       Federation for its subject, cross-checked against FederationHasURL,
       while FederationHasHeader carries NONE. Federation is a subtype of
       Function; with both readings `{0} has Header {1}`, the general one
       takes every sentence the specific one is written for. None of those
       rows is a fact about a Function, so nothing is lost by keeping this
       fact type off `has`.

       THE SAME COLLISION AS `Function has HTTP Method` against `Status has
       HTTP Method`, and the same remedy: the specific subject
       keeps the plain verb, the general one takes a predicate that cannot
       capture. Under `has` this one fails silently: every connector's
       headers are misfiled for as long as both
       declarations exist, so a credential a Federation sends
       as a Header cannot
       reach the store, and widening Federation has Header to carry a
       value changes nothing on its own. -->
<!-- In the organizations vocabulary, not core:
Function has Scope.
  Each Function has at most one Scope. -->
Function belongs to Domain.
  Each Function belongs to at most one Domain.

Function has Local Name.
  Each Function has at most one Local Name.

For each Domain and Local Name, at most one Function belongs to that Domain and has that Local Name.
  <!-- NAMESPACING
       IS TENANCY. A Domain is a tenant — a cell whose contents is
       another entire store (Backus 14.7; the paper: a tenant is a
       sub-store and a tenant's tenants are sub-sub-stores). A Function
       belongs to a Domain means its cell LIVES IN that domain's
       sub-store, and its Local Name is its cell name THERE, so
       similarly-named objects in different domains never collide: they
       are different cells in different stores. Resolution is fetch
       walking the path — up-arrow 'theta' answers a store, up-arrow
       'dedup' within it answers the cell — and the colon notation
       (theta:dedup) DENOTES that path, not a flat prefixed string. This
       external uniqueness, spanning belongs-to and has-local-name
       through their shared Function, is the relational statement of
       per-store name uniqueness; path uniqueness follows inductively
       from it plus the containment tree below. The sub-store is equally
       the restriction Restrict(store, domain) — containment and
       restriction are the materialized and derived views of the same
       tenant. -->

Function is declared in Domain.
  Each Function, Domain combination occurs at most once in the population of Function is declared in Domain.
  <!-- THE DOMAIN DEONTIC.
       `Function belongs to Domain` holds at most
       one Domain per Function, so when two Domains declare one name a
       second declaration has no row to be: the reflection keeps the
       first and the other vanishes. `Function is declared in Domain`
       is many-to-many and holds one row per Domain that declares the
       Function, reflected from the reader's record (state:localnames)
       at the level the cascade reads last, and never asserted. The
       obligation below is the rule over it. It is written as the
       Constraint's Text and decided by `decide:declared_once`, so a
       collision is a deontic violation that warns and commits, never
       an alethic refusal; written as a bare sentence it would also be
       read as a deontic uniqueness, and every collision would be
       reported twice. -->

Constraint 'function-declared-in-one-domain' has Text 'It is obligatory that each Function is declared in at most one Domain'.
Constraint 'function-declared-in-one-domain' has modality of Modality Type 'Deontic'.
Constraint 'function-declared-in-one-domain' is of Constraint Type 'DO_pop'.
Constraint 'function-declared-in-one-domain' spans Role 'FunctionIsDeclaredInDomain.1'.
Constraint Span 'function-declared-in-one-domain.FunctionIsDeclaredInDomain.1' has Sequence Number 1.
Constraint Span 'function-declared-in-one-domain.FunctionIsDeclaredInDomain.1' has Position 1.
Constraint 'function-declared-in-one-domain' is decided by Predicate 'decide:declared_once'.
Predicate 'decide:declared_once' has Module Path 'arest'.
Predicate 'decide:declared_once' has Symbol Name 'decide:declared_once'.

Domain is contained in Domain.
  Each Domain is contained in at most one Domain.
  Domain is contained in Domain is acyclic.

Domain reaches Domain. *
  Each Domain, Domain combination occurs at most once in the population of Domain reaches Domain.

No Domain reaches itself.
  <!-- DIRECTION, by the use cases (each app compiles
       with a shared library yet keeps its own database, and an
       organization may sublet to a child that never administers its parent
       unless granted). Reaching is data addressing, parent into child, as
       AREST.tex sub-tenancy says: a parent reaches into its children because
       their stores are cells in its own. A child reaching its parent is a
       grant, not a derivation. Names do not travel by containment; they
       travel by use, below. -->

Domain uses Domain.
  Each Domain, Domain combination occurs at most once in the population of Domain uses Domain.
  Domain uses Domain is acyclic.
  <!-- A library import, for names only: a Domain that uses another may
       name what that Domain declares, and shares none of its data. A name
       resolves in its own Domain, then in the Domains it draws on. -->

Domain draws on Domain. *
  Each Domain, Domain combination occurs at most once in the population of Domain draws on Domain.

No Domain draws on itself.
  <!-- SUB-TENANCY: domains nest, and the nesting is a tree — at most
       one parent, and the derived reachability closure is irreflexive,
       which gives acyclicity in the fragment (the state.md reaches
       pattern). A multi-segment path (a:b:c) is a walk down the tree:
       store a, then its sub-store b, then cell c. -->
Constraint 'function-in-some-domain' has Text 'It is obligatory that each Function that is not some Object Type Instance belongs to some Domain'.
Constraint 'function-in-some-domain' has modality of Modality Type 'Deontic'.
Constraint 'function-in-some-domain' is of Constraint Type 'DO_pop'.
Constraint 'function-in-some-domain' spans Role 'FunctionBelongsToDomain.1'.
Constraint Span 'function-in-some-domain.FunctionBelongsToDomain.1' has Sequence Number 1.
Constraint Span 'function-in-some-domain.FunctionBelongsToDomain.1' has Position 1.
Constraint 'function-in-some-domain' is decided by Predicate 'decide:in_domain'.
Predicate 'decide:in_domain' has Module Path 'arest'.
Predicate 'decide:in_domain' has Symbol Name 'decide:in_domain'.

Definition Origin is a value type.
  The possible values of Definition Origin are 'compiled', 'registered'.
  The data type of Definition Origin is text.
Function has Definition Origin.
  Each Function has at most one Definition Origin.
  <!-- Def 9 — a definition is ⟨name, dom, cod, origin,
       impl⟩ with origin ∈ {compiled, registered}; Eq 5 filters DEFS on
       origin = 'registered', Cor 5 identifies that restriction with the
       decidability frontier, and Cor 1 reads rule bodies as data. Without
       an origin fact the boundary is not a query over P — it lived only in
       host kernels (the 17 boundary atoms were undeclared in-lambda; the
       rebuild's manifest DEF is the ready salvage). At-most-one rather
       than exactly-one: Function's population includes runtime Object Type Instances
       (instances.md) that carry no definition; origin is mandatory exactly
       for DEFS entries. Signature (dom/cod) facts follow when the lambda
       manifest lands. -->

Type Expression is a value type.
  The data type of Type Expression is text.
Function accepts Type Expression.
  Each Function accepts at most one Type Expression.
Function yields Type Expression.
  Each Function yields at most one Type Expression.
  <!-- Def 9's dom and cod — accepts is dom,
       yields is cod. Values are lexical type expressions: an Object Type
       name where the signature is simple, an FFP shape expression where
       structured. Carried exactly for DEFS entries, like Definition
       Origin; population arrives with the lambda manifest (the rebuild's
       SALVAGE transcribed dom/cod for the five boundary primitives). -->

Function is inverted by Function.
  Each Function is inverted by at most one Function.
  Function is inverted by Function is symmetric.
  <!-- THE PAIR IS A FACT ABOUT THE FUNCTIONS, NOT A CONVENTION OVER THEIR
       TYPE EXPRESSIONS. An encrypt/decrypt
       function is a pair, and `Object Type is stored through Function`
       below names only one end of it, so the other end has to be findable.
       Matching type expressions would make the inverse of an encryption
       the Function whose accepts-type is what it yields. MEASURED, that
       resolves to nothing. crypt:encrypt yields `ciphertext`, crypt:decrypt
       accepts `key-and-ciphertext`, and NO Function in the model accepts
       `ciphertext`; `key-and-` occurs on 2 of the 112 accepts/yields rows,
       which is two functions agreeing, not a convention. Matching them
       would mean lambda taking a prefix off an identifier to discover a
       fact -- grepping a name for something the model should say.

       NO RING CONSTRAINT, and both are deliberate. Irreflexive would be
       false: an involution is its own inverse. Symmetric would be true and
       the oracle reads no symmetric ring (Irreflexive, Asymmetric and
       Transitive are the three it knows), so the honest substitute is to
       assert both rows and let the at-most-one keep each end single. -->

Implementation is a value type.
  The data type of Implementation is text.
Function has Implementation.
  Each Function has at most one Implementation.
  <!-- Def 9's impl: SYMBOLIC
       function definitions in Backus's functional forms (1978 Turing
       lecture, 11.2.4) — composition, construction, condition, constant,
       insert (fold), apply-to-all (alpha), selectors — serialized the way
       the lambda's intersection vocabulary writes them (DEF/A/N/K/PHI()/
       S1..S9 over double-quoted atoms). The paper's Lem 1 claim "the
       bodies are data" gets its home here: a compiled definition's
       Implementation is rho(o) in symbolic form. Registration and
       resolution of ANY function already work (the Def 9 origin split;
       a registered prewritten module just implements the invocation), so
       lambda-in-the-host is the uninteresting, solved part. The
       interesting area — the reason this cell exists — is registering
       the alpha/fold-class combinators through FFP/AST so that fact
       types, facts, objects, CSDP, and RMAP are themselves DEFINED
       symbolically at the arest-arest level: the algebra of programs
       over the fact algebra. Population arrives with the lambda
       manifest. -->


### Function supersession

<!-- THE MEMORY DOMAIN. Function is the one id space over every definition, so
     retirement is one ring over the space that already names everything: a fact whose truth is a
     function of the store, retracted when it stops holding, where a count or a description would rot.
     Passive on purpose (the retired name reads first), and no date or rationale role: a modeling
     act's account is the Schema Design that proposed it. Spanning, with no narrower uniqueness: a
     retirement may have more than one successor (Signal Source split in two), and one successor may
     retire several. -->
Function is superseded by Function.
  Each Function, Function combination occurs at most once in the population of Function is superseded by Function.

### Constraint
Constraint has modality of Modality Type.
Constraint has Declaration Order.
  Each Constraint has at most one Declaration Order.
  <!-- When several uniqueness constraints can key a table, RMAP chooses the first declared.
       This order is independent of the positions of the roles in any reading or span. -->
Constraint has Text.
  Each Constraint has at most one Text.
Constraint is semantic. **

<!-- WHICH DECIDER OWNS THIS CONSTRAINT. The deontic rules
     for messaging split into deterministic ones that may be determined by a
     rule such as a regex, population check, or other custom function, and
     ones to be determined by an LLM, having to do with tone or policy;
     a violation is a trigger to regenerate the message with the
     corrections, before human approval. The model must say WHICH kind a
     rule is: with both in one bucket (26 in one store, 36 in another,
     12 more in a third) the runtime cannot
     route what the model does not say.

     A Predicate is already a bound function (has Name, Module Path, Symbol
     Name), so naming one IS the deterministic case. Its absence is the judged
     case, made explicit as a derivation rather than left as an implication of
     silence. `Object Type is described to AI by prompt Text` is the hook the
     judged side already has, and `Constraint Type has Violation Template` is
     the corrections text a regeneration is handed.

     AND `Constraint is semantic` above IS the judged case: the deontic
     constraints are split between the deterministic ones that
     may be calculated by function and the semantic ones requiring
     judgment. Alethic constraints refuse a write, so a malformed entity
     never reaches the store; a deontic one records its violation, and since
     facts are events a violated deontic raises an event. It derives as a
     deontic that has a Text and is not machine-decidable (below), not as a
     deontic spanning a role whose object type has no instances
     -- an empty population, not a judgment. The Text is what the judge
     reads. -->
Constraint is decided by Predicate.
  Each Constraint is decided by at most one Predicate.
Constraint is machine-decidable. *

Constraint has Constraint Match Keyword.
  Each Constraint, Constraint Match Keyword combination occurs at most once in the population of Constraint has Constraint Match Keyword.
  It is possible that some Constraint has more than one Constraint Match Keyword.

<!-- A VALUE COMPARISON COMPARES BY ITS OPERATOR. NORMA`s
     ValueComparisonConstraint carries an Operator (ORMCore.dsl,
     ValueComparisonOperator: LessThan, LessThanOrEqual, GreaterThan,
     GreaterThanOrEqual, Equal, NotEqual) beside the two roles it spans;
     a Constraint of Constraint Type VC says it here. The two roles
     compared are at Position 1 of its two sequences, one each. The roles
     the path joins them on follow, each player of the path at a Position
     of its own from 2: those of the compared role's own fact type in its
     sequence, and those of the fact types between the two in the first.
     A role both sequences read is spanned where it is read first. The
     whole path is a Role Path of Path Kind prohibition named after the
     constraint, its rows the ones whose two values do not compare. The
     words that say the operator follow the compared type: is before and
     is after for a temporal one, is less than and is greater than for a
     number. -->
Constraint compares by Value Comparison Operator.
  Each Constraint compares by at most one Value Comparison Operator.

<!-- AN IMPLIED MANDATORY IS THE OBJECT TYPE`S. An object type that is not
     independent plays at least one of its roles, and NORMA keeps that
     disjunctive mandatory apart from the ones a modeler declares: a
     MandatoryConstraint IsImplied, and the relationship
     ObjectTypeImpliesMandatoryConstraint (ORMCore.dsl), at most one each
     way. Over the same roles a declared mandatory and an implied one are
     two constraints, and only this fact tells them apart. -->
Object Type implies mandatory Constraint.
  Each Object Type implies mandatory at most one Constraint.
  For each Constraint, at most one Object Type implies mandatory that Constraint.

Constraint has Span Size. *
  Each Constraint has at most one Span Size.
Constraint is simple. *
  <!-- Halpin's simple constraint, one that spans a single role, beside a compound
       uniqueness or a disjunctive mandatory. Both derived from Constraint spans Role. -->

### Constraint Type (NORMA ConstraintType — one classifier carrying code, Name, Label, Family, and Violation Template)
Constraint is of Constraint Type.
  Each Constraint is of exactly one Constraint Type.
<!-- Without this fact type nothing joins Constraint to Constraint
     Type, so every sentence of the form "Constraint of Constraint Type
     'IR'" (validation.md) would name a path that does not exist. The
     cardinality is not a preference: NORMA raises
     RingConstraintTypeNotSpecifiedError when the type is left unset, i.e. the
     typing is MANDATORY, which gives exactly one. The shape is the metamodel's
     own precedent for a kind-attribute,
     `Object Type is of Object Kind. / Each Object Type is of exactly one Object Kind.` -->
<!-- `Constraint Type has Name. / Each Constraint Type has at most one Name.`
     is RETIRED for the same reason as Data Type Group has Name below: the
     rows are already in FunctionHasName — ["UC","Uniqueness"],
     ["MC","Mandatory"], ["IR","Irreflexive"] and the rest of the 24 — because
     Constraint Type is Function-rooted and `has Name` resolves to the root.
     ConstraintTypeHasName sat at 0 rows while ConstraintTypeHasConstraintTypeLabel
     carried all 24, which is the tell: the label fact type has a distinct
     predicate and gets reached, the naming one does not.

     `at most one` meant this never showed up as a mandatory violation, so
     unlike its sibling it was costing nothing — it was simply a declaration
     nothing could ever satisfy or contradict. -->
Constraint Type has Constraint Type Label.
  Each Constraint Type has exactly one Constraint Type Label.
Constraint Type has Constraint Type Family.
  Each Constraint Type has at most one Constraint Type Family.
  <!-- THE FAMILIES ARE HALPIN'S. A set comparison is a subset, an equality
     or an exclusion (Halpin ch. 6; NORMA SetComparisonConstraint), so SS, EQ
     and XC are 'set-comparison'; an inclusive-or is a disjunctive mandatory
     (NORMA MandatoryConstraint over several roles), so OR is 'mandatory' with
     MC. An exclusive-or is an exclusion and a disjunctive mandatory over the
     same roles (NORMA ExclusiveOrConstraintCoupler): its family follows from
     those two, so XO has none of its own, and a Constraint Type has at most
     one. A violation reads the template of its own Constraint Type
     (main:vz_tpl), so types that share a family keep their own. -->

### Set Comparison Constraint (subtype of Constraint)
Set Comparison Constraint has Argument Length.
  Each Set Comparison Constraint, Argument Length combination occurs at most once in the population of Set Comparison Constraint has Argument Length.

### Frequency Constraint (subtype of Constraint)
Frequency Constraint has Min Occurrence.
  Each Frequency Constraint has exactly one Min Occurrence.
Frequency Constraint has Max Occurrence.
  Each Frequency Constraint has at most one Max Occurrence.

### Cardinality Constraint (subtype of Constraint)
<!-- Def 2 lists cardinality among the constraint kinds —
     a bound on the SIZE of a type's population (NORMA CardinalityConstraint),
     distinct from frequency's per-value occurrence bound. Cor 2 leans on the kind directly: "a rate limit is a
     cardinality constraint over timestamped request facts"; §3's slack
     discussion tunes CAP posture by a cardinality constraint's distance
     from its bound. -->
Cardinality Constraint has Min Occurrence.
  Each Cardinality Constraint has at most one Min Occurrence.
Cardinality Constraint has Max Occurrence.
  Each Cardinality Constraint has at most one Max Occurrence.

### Constraint Span (objectification of "Constraint spans Role")
<!-- No `Constraint Span autofills from
     superset` unary: it would be a stored boolean where the mechanism
     belongs. A constraint that materializes its consequent does so by
     PROVIDING a derivation: see `Derivation Rule is provided by
     Constraint` under the Derivation Rule readings. Constraint Span is
     now a pure objectification. -->

### Constraint occurrences and role paths

<!-- A single constraint can be declared more than once. The order of its
     occurrences determines the order of answers to a refused write.
     A fact type can likewise be asserted in more than one declaration.
     Its writable roles, including those of subtypes, give the population
     over which a mandatory constraint quantifies. -->
Fact Type is asserted at Declaration Order.
  Each Fact Type, Declaration Order combination occurs at most once in the population of Fact Type is asserted at Declaration Order.
Constraint occurs at Declaration Order.
  Each Constraint, Declaration Order combination occurs at most once in the population of Constraint occurs at Declaration Order.

<!-- Positions identify shared values. Variable numbers and the order of
     visits preserve a join's evaluation order and the order of the
     bindings that explain a violation. All three ordinals start at one. -->
Variable Number is a value type.
  The data type of Variable Number is integer.
Constraint binds Position to Variable Number.
  Each Constraint, Position combination occurs at most once in the population of Constraint binds Position to Variable Number.
Constraint visits Fact Type at Declaration Order.
  Each Constraint, Declaration Order combination occurs at most once in the population of Constraint visits Fact Type at Declaration Order.

<!-- A role can occur twice in a path, as when one transition follows
     another. The identity of the step distinguishes the two visits.
     A path is itself a step whose arguments project the result. The
     name of a result can also be the reading of an external uniqueness
     or the label of a violated condition. -->
Role Path is an entity type.
Path Step is an entity type.
Role Path is a subtype of Path Step.
Path Kind is a value type.
  The data type of Path Kind is text.
  The possible values of Path Kind are 'implication', 'prohibition', 'external uniqueness', 'subset', 'superset', 'aggregate'.
Role Path has Path Kind.
  Each Role Path has exactly one Path Kind.
Role Path has Name.
  Each Role Path has exactly one Name.
Role Path has Declaration Order.
  Each Role Path has exactly one Declaration Order.
Role Path visits Path Step at Position.
  Each Role Path, Position combination occurs at most once in the population of Role Path visits Path Step at Position.
Path Step has Arity.
  Each Path Step has exactly one Arity.
Path Step reads Fact Type.
  Each Path Step reads at most one Fact Type.
Path Step tests values of Object Type.
  Each Path Step tests values of at most one Object Type.
Path Step is negated.
Path Step compares by Value Comparison Operator.
  Each Path Step compares by at most one Value Comparison Operator.
Path Step binds Variable Number at Position.
  Each Path Step, Position combination occurs at most once in the population of Path Step binds Variable Number at Position.
Path Step takes Lexical Value at Position.
  Each Path Step, Position combination occurs at most once in the population of Path Step takes Lexical Value at Position.

<!-- A fold projects the grouping key followed by the value folded and
     any further bindings. The result occupies the indicated head role. -->
Aggregate Operator is a value type.
  The data type of Aggregate Operator is text.
  The possible values of Aggregate Operator are 'count', 'sum', 'max', 'min'.
Role Path applies Aggregate Operator.
  Each Role Path applies at most one Aggregate Operator.
Role Path groups by Argument Length.
  Each Role Path groups by at most one Argument Length.
Role Path folds into Position.
  Each Role Path folds into at most one Position.
<!-- A calculation applies a function to the values each row of the path binds after its key, and the answer occupies
     the indicated head role. -->
Role Path calculates by Implementation.
  Each Role Path calculates by at most one Implementation.
Value Range has Declaration Order.
  Each Value Range has at most one Declaration Order.

### Stream
Stream has Name.
  Each Stream has exactly one Name.
  It is possible that more than one Stream has the same Name.

### API (objectification of "Fact Type is activated by Predicate")
API accepts Object Type as parameter.
  Each API, Object Type combination occurs at most once in the population of API accepts Object Type as parameter.

## Constraints

Each Constraint has modality of exactly one Modality Type.
It is possible that more than one Constraint has modality of the same Modality Type.

## Disjunctive Mandatory Constraints

For each Status, some Transition is from that Status or some Transition is to that Status.


## Subset Constraints

If some Role has some Position in some Reading where some Fact Type has that Reading then that Fact Type has that Role.
If some Fact is referenced by some Predicate and that Fact is of some Fact Type then some Reading is used by that Predicate where that Fact Type has that Reading.
If some Guard Run is for some Guard and that Guard Run references some Fact then that Guard references some Fact Type where that Fact is of that Fact Type.
<!-- exec (canonical alignment): both sentences above were
     phrased through INVERSE readings never declared ("Predicate uses
     Reading" for `Reading is used by Predicate`; "Fact Type defines
     Fact" for `Fact is of Fact Type`) — parseable by charity only.
     Reworded to the declared reading directions; both now build as real
     NORMA subset constraints with join paths. A third, that an Object Type
     Instance that is a Fact is instance of an Object Type that is its Fact
     Type, is gone: no Fact is declared an Object Type Instance, and no Fact
     Type an Object Type, so it named no join. -->
If some API accepts some Object Type1 as parameter and some Object Type2 is subtype of that Object Type1 then that API accepts that Object Type2 as parameter.
<!-- exec-4 adjudication: the two Format subset sentences
     that stood here are retired — built as real NORMA SubsetConstraints,
     NORMA proved both redundant: "implied by a simple mandatory
     constraint on the superset role" (EqualityOrSubsetImpliedByMandatory
     / NotWellModeledSubsetAndMandatory). Each Object Type with a Format
     has a Conceptual Data Type because `Each Format is built on exactly
     one Conceptual Data Type` and the Format link already carries it;
     the mandatory is the one home. Retired forms:
       If some Object Type has some Format then that Object Type has some Conceptual Data Type.
       If some Object Type has some Format then that Format is built on some Conceptual Data Type. -->

## Ring Constraints

If Function1 is superseded by Function2 then it is impossible that Function2 is superseded by Function1.
<!-- Acyclic is the true property; asymmetry is its consequence at path length two, and implies that no
     Function is superseded by itself and no Object Type is subtype of itself, so neither is said again
     (Halpin and Morgan, section 7.3: omit irreflexive if asymmetric applies). The two roles being disjoint
     (every chain one hop) is the law supersession-resolves. -->

If Object Type1 is subtype of Object Type2 then it is impossible that Object Type2 is subtype of Object Type1.
<!-- The population of `Object Type is subtype of Object Type` is the DIRECT
     links, one row per NORMA SubtypeFact, so the transitive
     ring that stood here -- "If Object Type1 is subtype of Object Type2 and
     Object Type2 is subtype of Object Type3, then Object Type1 is subtype of
     Object Type3" -- would have made every chain of two links a violation.
     Subtypehood is transitive (Halpin 6.5: an indirect subtype), the stored
     links are the graph's edges, and the graph is acyclic; the oracle reads
     no acyclic ring form yet, so irreflexive and asymmetric are what is
     declared. -->

<!-- No ring constraint here: irreflexive + intransitive, or
     irreflexive + asymmetric, would contradict Lem 1 and
     each other. Lem 1 licenses arbitrary recursion — self- and mutual
     recursion included (transitive closure is a legitimate rule) — and
     forbids exactly one shape: a VALUE-INTRODUCING rule on a dependency
     cycle. Intransitivity would even forbid legitimate dependency diamonds
     (DR1→DR2→DR3 with DR1→DR3). Cor 1 makes the true check a query over
     the dependency graph; the faithful constraint follows. -->

Derivation Rule introduces values.
  <!-- NO `+`, BECAUSE IT WOULD BE A CLAIM ABOUT A RULE
       THAT IS NOT THERE. Halpin: "Derivation rules should normally be
       biconditionals (i.e., their main operator is iff). If their main
       operator is if, the fact type is only partly derived." So `+` says
       a rule EXISTS and is one-directional — it does not say "a rule is
       owed". The note below is right that assertion is the only
       population source until the evaluator phase lands, and that
       sentence is the definition of a BASE fact type. Marked `+`, this
       would fail softly and invisibly: the
       asserted half populates, so the derived fact type looks alive while the derived
       half silently never arrives. The marker
       comes back with the rule.
       Cor 1: value introduction is syntactic — a rule body applies a
       definition with origin 'registered' (the Eq 5 boundary) or a
       value-constructing base operation (arithmetic, length, dynamic
       application); every other operation rearranges atoms already in
       adom(P) or quoted in the rule. Deriving it from the
       body's clause shapes is an EVALUATOR-PHASE OBLIGATION (the earlier
       Rust host's compile pass is the reference behavior); an author may also assert it
       directly, and until the evaluator lands that is the only
       population source. -->

Derivation Rule reaches Derivation Rule. *
  Each Derivation Rule, Derivation Rule combination occurs at most once in the population of Derivation Rule reaches Derivation Rule.
If Derivation Rule1 reaches Derivation Rule2 and Derivation Rule2 reaches Derivation Rule3 then Derivation Rule1 reaches Derivation Rule3.
  <!-- ring adjudication (derived): reaches is the transitive
       closure of depends-on (base + step rules below), and the closure of
       any relation is transitive — by induction on the base-side
       derivation, the step rule closes every composite. The TR ring is
       that theorem declared, Halpin's practice for derived ring fact
       types (ancestorOf); it is the ONLY listed ring property that holds:
       irreflexivity and acyclicity are correctly absent, because the
       closure must be able to hold cycles for Cor 1 to refuse the
       value-introducing ones. test:rules witnesses the theorem by
       execution: the chain of the derived closure minus the closure is
       empty. -->

Derivation Rule is circular. *
* Derivation Rule is circular iff that Derivation Rule reaches that Derivation Rule.
For each Derivation Rule, at most one of the following holds: that Derivation Rule introduces values; that Derivation Rule is circular.
  <!-- Lem 1's hypothesis as an alethic constraint, refused like any other
       (Cor 1: "refused like any alethic violation"; the rebuild SPEC called
       it G7 and ran it on every DEFS change). -->
  <!-- reclassified: the second clause is a SELF-JOIN
       ("reaches THAT Derivation Rule" — the diagonal), and the
       single-column exclusion NORMA was holding silently overstated it
       ("introduces values and reaches ANYTHING") — masked only by empty
       populations. The content is the stratification theorem: it
       EXECUTES as test:finiteness (Cor 6 — a value-introducing rule
       reaching its own target is refused) and as derive:layers at every
       derivation; per Codd 1970 1.5, an
       executing law needs no restating constraint. The oracle defers
       self-join impossibility clauses to this note class rather than
       misbuild them. -->

### Federation
Federation has URL.
  Each Federation has at most one URL.
  <!-- AT MOST ONE, NOT EXACTLY ONE. A Federation is where a population is
       fetched from, and not every one is reached at a URL: a MongoDB Atlas source is a
       mongodb+srv address, a file or an OS read has none, and the reflection is a Federation
       pointed at lambda, fetched by a compiled Function and addressed by
       none. Whether its population is open or closed is not read off the URL either, but off
       its Fetcher's Definition Origin (`Federation is compiled`, below). -->
Federation has Header.
  Each Federation, Header combination occurs at most once in the population of Federation has Header.
Federation has Header with Header Value.
  Each Federation, Header combination occurs at most once in the population of Federation has Header with Header Value.
  <!-- A TERNARY, NOT AN OBJECTIFIED BINARY PLUS AN ATTRIBUTE, because the
       Header Value is functionally dependent on the System and the Header
       together, and because the ternary is the sentence a connector naturally
       writes -- `Federation 'mail' has Header 'Authorization' with
       Header Value 'Bearer'`. The model
       should hold the sentence a reader naturally writes, not make the corpus
       restate it in two. -->
Federation authenticates with Header.
  Each Federation authenticates with at most one Header.
  <!-- A SYSTEM HAS MORE THAN ONE HEADER AND THEY CARRY VALUES, which a binary
       with `at most one` and no Header Value type cannot say. A connector
       writes what it needs anyway --
       `Federation 'mail' has Header 'Authorization' with Header Value
       'Bearer'` plus a User-Agent and an `authenticates via` line -- and
       without these fact types ALL THREE fall through silently:
       FederationHasHeader holds 0 rows, and neither
       FederationHasHeaderWithHeaderValue nor
       FederationAuthenticatesViaHeader exists as a fact type at all, while the
       oracle reports no errors. This is the same shape as the unquoted
       rotation limit and `Resource (.Name)` with a space: well-formed English
       the model cannot hold.

       The authenticating header is named separately because WHICH header
       carries the credential is not something a caller should infer from the
       name. `with`, not `via`, because `Customer authenticates via Cookie Name`
       already exists and a shared predicate steals. -->
Federation has Credential Encoding.
  Each Federation has at most one Credential Encoding.
  <!-- THE CREDENTIAL AS ITS SCHEME WANTS IT. ClickHouse's HTTP
       interface takes `Authorization: Basic` over base64(user:password), and
       an app keeps that credential as user:password, the way it was
       issued. Sent exactly as it comes out of the store,
       a Basic header would go out unencoded. This says how a system wants its
       credential written. The host applies it to the decrypted secret, the one
       place the plaintext exists, and lambda says whether and how
       (perform:credential_encoding_of). Absent means as stored, which is every
       Bearer system. -->
Federation has Prefix.
  Each Federation has at most one Prefix.
Federation has Kind.
  Each Federation has at most one Kind.
Object Type is backed by Federation.
  Each Object Type is backed by at most one Federation.
Function is backed by Federation.
  Each Function is backed by at most one Federation.
Federation is compiled. *
  <!-- A FEDERATION IS COMPILED WHEN LAMBDA FETCHES IT. A Connector backed by the Federation
       fetches with a Fetcher, and the Fetcher is a Function with a Definition Origin (Def 9).
       Compiled is the reflection's case: the Federation 'lambda' and its Fetcher
       'reflect:schema' (federation.md). The World Assumption rules turn on it. -->
* Federation is compiled iff some Connector is backed by that Federation and that Connector fetches with some Fetcher and that Fetcher has Definition Origin 'compiled'.
Function reaches its subject through Fact Type.
  Each Function reaches its subject through at most one Fact Type.
  <!-- THE FACTS A CALL SENDS AND RECORDS ARE OFTEN NOT ABOUT THE ENTITY THAT
       FIRED IT. main:performed answers <predicate, entity, may-create> where the
       entity is the one whose STATUS MOVED -- a Response, say -- while the body it
       sends and the receipt it records are facts of that response's EMAIL MESSAGE.
       One declared functional step apart, and with nothing to
       say which step, perform:body_val could read the entity or the function
       and neither of those is the subject.

       A NARROW SPECIAL CASE OF A ROLE PATH, LIMITED TO ONE STEP ON PURPOSE. A
       multi-step subject is a role path, which a derivation rule states and the
       rule reader reads. One functional step covers every caller that exists,
       and is decided by the uniqueness constraint on the named fact type
       rather than by a search.

       ABSENT MEANS THE ENTITY ITSELF, which is what every Function without a
       federated subject wants, and is why this is optional rather than one more
       mandatory that nothing can satisfy. -->
JSON Path is a value type.
Function yields Fact Type with Role from JSON Path.
  Each Function, Fact Type, Role combination occurs at most once in the population of Function yields Fact Type with Role from JSON Path.
  It is possible that some Function yields more than one Fact Type.
  It is possible that more than one Function yields the same Fact Type.
  <!-- ONE DECLARATION FOR EVERY ANSWER THAT LANDS. A payload that ARRIVES
       unbidden (a webhook, whose kind is the Function), the rows a federated
       read answers (federation.md), and the answer to a call the app itself
       made, where a send receipt comes back, are each a Function's answer, and
       this says where in it each role's value is found. `Function sends ... to
       JSON Path` below covers the body that LEAVES. `Function yields Type Expression` is the
       signature's return type, not a projection, and was the near-miss that
       made this look already modelled.

       ONE ROLE PER ROW, AND THE OTHER ROLES ARE NOT ALWAYS THIS FACT TYPE'S
       JOB. A Function that no machine performs is all there is: its payload
       arrives on its own, so every Role of the Fact Type it yields must be
       found in it ('yield-covers-roles' below). A performed call is not: it
       was made ABOUT something, so the entity role is already bound by
       `main:performed`'s row and only the values the service returned come
       from the body, and the obligation is scoped to the Functions performed
       in no Status and during no Transition.

       AND IT MAY NOT MINT. What a performed predicate is permitted to assert
       is `Event Type can be created by Predicate`, the may-create ceiling,
       which is the Thm 1 boundary. This says WHERE a value is found in the
       answer; it never widens WHAT may be written. -->
<!-- Decided by a function. A sentence quantifying over every Role of a Fact
     Type builds no constraint, so decide:yield_coverage answers each Function
     performed in no Status and during no Transition that yields a Fact Type
     without mapping every Role of it. The coverage is per Function, because
     each role is filled from that Function's own answer. -->
Constraint 'yield-covers-roles' has Text 'It is obligatory that each Function that yields some Fact Type and is performed in no Status and during no Transition maps every role of that Fact Type from some JSON path'.
Constraint 'yield-covers-roles' has modality of Modality Type 'Deontic'.
Constraint 'yield-covers-roles' is of Constraint Type 'DO_pop'.
Constraint 'yield-covers-roles' spans Role 'FunctionYieldsFactTypeWithRoleFromJSONPath.1'.
Constraint Span 'yield-covers-roles.FunctionYieldsFactTypeWithRoleFromJSONPath.1' has Sequence Number 1.
Constraint Span 'yield-covers-roles.FunctionYieldsFactTypeWithRoleFromJSONPath.1' has Position 1.
Constraint 'yield-covers-roles' is decided by Predicate 'decide:yield_coverage'.
Predicate 'decide:yield_coverage' has Module Path 'arest'.
Predicate 'decide:yield_coverage' has Symbol Name 'decide:yield_coverage'.
Function asserts Fact Type on success.
  Each Function, Fact Type combination occurs at most once in the population of Function asserts Fact Type on success.
  <!-- WHAT A SUCCESSFUL CALL KNOWS AND DOES NOT RETURN. A yield
       reads a value the service RETURNED. Some facts are established by the call
       succeeding at all, and no answer states them: `Email Message
       is sent via Send Tool` is the case, since a mail service answers an id and never "this
       went out through me", and a guard on an `approve` may wait on exactly that
       fact. So a Function names the fact types a successful call asserts. Success is a
       2xx answer. The subject (`reaches its subject through`) fills the fact type's
       first role, and for a binary the name of the Federation the Function is
       backed by fills the second -- for a mail-sending Function, its mail Federation, which
       is also the Send Tool's value. A call that does not succeed asserts none of them, and a dry
       run reports them without asserting. The may-create ceiling still decides, as it
       does for a yield. -->
Function sends Fact Type with Role to JSON Path.
  Each Function, Fact Type, Role combination occurs at most once in the population of Function sends Fact Type with Role to JSON Path.
  It is possible that some Function sends more than one Fact Type.
  It is possible that more than one Function sends the same Fact Type.
  <!-- THE MIRROR OF `Function yields Fact Type with Role from JSON Path`.
       That says how an arriving payload becomes facts; nothing said how facts become a LEAVING one, so a request
       body could not be assembled from the model at all and every outbound call
       had to carry its shape in host code.

       THE OBLIGATION IS NOT MIRRORED, deliberately. Inbound, every Role of a
       yielded Fact Type must be fillable or the fact cannot be built, and
       'yield-covers-roles' makes that obligatory. Outbound the opposite is normal: a call
       sends ONE role of a fact type and leaves the rest -- `to` is filled from
       the Email Address role of Request has Email Address and the
       Request role is the subject being sent, not a field. Copying the
       inbound constraint here would refuse every real request body. -->
Function lists Fact Type at JSON Path.
  For each Function and JSON Path, that Function lists at most one Fact Type at that JSON Path.
  <!-- A PART OF A BODY THAT IS A LIST. `Function sends Fact Type with Role to JSON Path` carries one value to a
       path, the one the subject has, so a call could say one thing about one entity and never a sequence of them:
       a conversation given turn by turn, the lines of an order, the recipients of a notice. A Function names the
       fact type whose facts about its subject are the list at a path: the subject fills its first role and each
       fact's second role is one element. A path the Function sends to that holds a * step after the list's path
       is filled once for each element, from that element's own fact, the * being the element's place counted
       from 0: with the Messages of a request listed at 'messages', `messages.*.content` is each Message's own
       text in turn. A path with no * step is filled from the subject as it was. An element that has no fact to
       fill a path is a hole there, and the call is refused, as for any path. -->
Function orders JSON Path by Fact Type.
  For each Function and JSON Path, that Function orders that JSON Path by at most one Fact Type.
  <!-- AND THE ORDER OF A LIST IS SAID, NOT FOUND. A population is a set, and a list a call sends has an order
       the receiver reads: a conversation is read first turn first. The elements of the list at the path are
       put in the order of the value each has in this fact type, least first, as text is ordered, which for an
       ISO 8601 instant in UTC is the order of time. A list no fact type orders is sent as its population is
       read. -->
Body Template is a value type.
  The data type of Body Template is text.
Function fills JSON Path with Body Template.
  Each Function, JSON Path combination occurs at most once in the population of Function fills JSON Path with Body Template.
  <!-- A FIELD COMPOSED FROM THE OTHERS, WORDED BY THE APP: the LLM does not
       format the email with the original message body; the sending call
       formats the email to contain the original message. `Function sends Fact
       Type with Role to JSON Path` carries one role's value to each path, so a reply that
       quotes the message it answers would have no declared shape, and the quote could only be pasted
       into the draft -- where the approved text and the text on the wire stop being the same
       reply. A template names how one path is composed from the values the Function sends to
       the others; the draft stays the reply alone and the call carries the quote.

       THE PLACEHOLDERS: {name} is the value sent to JSON Path 'name'; {name|quoted} prefixes
       each of its lines with '> '; {name|date} and {name|time} are the date and the HH:MM of
       an ISO 8601 instant in UTC, and an instant at another offset is refused rather than
       printed beside the word UTC; {?name}...{/name} is kept only when 'name' has a value,
       which is how a reply to nothing goes out alone; a backslash escapes the next character,
       and a backslash followed by n is a line break, which a value in a reading cannot hold.
       A JSON Path a template names is consumed by it and is not sent as a field of its own,
       except the path the template fills. A value is never read as a template: what a
       placeholder inserts is inserted as written.

       A LIST OF FACTS FILLS A SLOT. {#Fact Type} names a fact type, by its reading as
       written or by its name ({#Order is drafted with Line Item} and
       {#OrderIsDraftedWithLineItem} are one), asserted or derived, and is filled
       with every fact of it whose first role the call's subject plays, each said as a FORML
       sentence: Order 'q1' is drafted with Line Item 'paper'. Where the slot
       stands says what it is. With other text around it the slot is inside a JSON string,
       and its facts are text, one a line, no fact being the empty text, which
       {?#Fact Type}...{/#Fact Type} keeps out. A template that is the slot alone is the
       value at its JSON Path, and its facts are an array, element i at 'path.i', no fact
       being no element; {#Fact Type|quoted} is text again. A fact type no reading says
       cannot be said and is a hole, refusing the call naming the slot, or its path where
       the slot stands alone. The fields are written as the Function's system declares
       its Content-Type (Federation has Header 'Content-Type' with Header Value): JSON, or
       application/x-www-form-urlencoded with a path's later steps in brackets
       (items.0.price is items[0][price]); lambda's perform:body_text is that text.

       A HOLE IS STILL A REFUSAL, as it is for every declared path: a placeholder that must be
       filled and cannot be refuses the call naming that path, and a malformed template
       refuses naming the path it fills. validation.md's Violation Template is the precedent
       for {name}; lambda's tpl:fill is the
       one filler. -->

Object Type has URI.
  Each Object Type has at most one URI.

### Domain Connection
Domain connects to Federation.
  Each Domain, Federation combination occurs at most once in the population of Domain connects to Federation.
DomainConnectsToFederation objectifies "Domain connects to Federation".
DomainConnectsToFederation is a subtype of Function.
Send Mode is a value type.
  The possible values of Send Mode are 'dry', 'live'.
DomainConnectsToFederation has Send Mode.
  Each DomainConnectsToFederation has at most one Send Mode.
  <!-- WHETHER BYTES LEAVE IS IN THE MODEL TOO. Everything about
       an outbound call is declared -- the Federation's URL, the Function's
       callback URI and HTTP Method, the headers and which carries the credential,
       the body's JSON Paths, the may-create ceiling, the subject and the
       response projection. Arming by an environment variable would put
       a configuration key beside a fact-based configuration system, for
       the most consequential decision of the lot.

       IT RIDES THE CONNECTION because that is what is or is not live: the same
       objectified `Domain connects to Federation` that carries the Secret
       Reference, and a connection with no credential cannot send anyway. Not the
       Function -- one Function reaches one system, but a store may connect to a
       system it is not yet allowed to call.

       ABSENT MEANS NOT PERFORMED AT ALL, which is the safe default and needs no
       row: 'dry' resolves the call and records what it would send without sending,
       'live' sends. Three states out of two values plus absence, matching what the
       environment variable expressed by being unset, 'dry', or anything else.

       THE MASTER KEY STAYS OUTSIDE and is the only thing that can. It decrypts the
       Secret Reference, so it cannot live in the store it protects; hook:read
       already takes it as an argument rather than reading it. -->
DomainConnectsToFederation carries Secret Reference.
  Each DomainConnectsToFederation carries at most one Secret Reference.
  <!-- Halpin's nesting transformation of
       `Domain connects to Federation with Secret Reference`
       (compound key Domain+Federation): the connection objectifies —
       this is the "Domain Connection" the connectors note anticipated —
       and the per-connection secret rides functionally. -->

### Derivation Rule

Derivation Rule has Text.
  Each Derivation Rule has at most one Text.
Derivation Rule is provided by Constraint.
  Each Derivation Rule is provided by at most one Constraint.
  For each Constraint, at most one Derivation Rule is provided by that Constraint.
  <!-- The derivation a
       materializing constraint supplies. A provided rule carries no
       authored Text — its content compiles from the providing
       constraint's role sequences. Optional both ways: most rules are
       authored, most constraints only restrict.

       The link identifies the constraint that supplies the rule. For an
       alethic implication, a missing consequent is a violation when its
       Fact Type is asserted only. When that Fact Type has a Derivation
       Mode, the same constraint supplies the missing facts. Its numbered
       spans determine their values in either case. -->
Derivation Rule has antecedent Fact Type.
  Each Derivation Rule, Fact Type combination occurs at most once in the population of Derivation Rule has antecedent Fact Type.
Derivation Rule produces Fact Type.
  Each Derivation Rule produces exactly one Fact Type.
Derivation Rule depends on Derivation Rule. *
  Each Derivation Rule, Derivation Rule combination occurs at most once in the population of Derivation Rule depends on Derivation Rule.

## Derivation Rules

<!-- sub-tenancy closure: reachability over
     domain containment, the acyclicity carrier for the tenant tree. -->

* Domain1 reaches Domain2 if Domain2 is contained in Domain1.

* Domain1 reaches Domain3 if Domain1 reaches Domain2 and Domain2 reaches Domain3.

* Domain1 draws on Domain2 if Domain1 uses Domain2.

* Domain1 draws on Domain3 if Domain1 draws on Domain2 and Domain2 draws on Domain3.


* Derivation Rule1 depends on Derivation Rule2 iff Derivation Rule1 has antecedent Fact Type and Derivation Rule2 produces that Fact Type.
<!-- No "some other Derivation Rule" in this rule:
     it would filter self-loops out of the dependency graph, so a
     value-introducing self-recursive rule (a 1-cycle Lem 1 must refuse)
     would be invisible to the Cor 1 check. Self-dependency is a legitimate,
     recordable edge. -->

* Derivation Rule1 reaches Derivation Rule2 if Derivation Rule1 depends on Derivation Rule2.

* Derivation Rule1 reaches Derivation Rule3 if Derivation Rule1 depends on Derivation Rule2 and Derivation Rule2 reaches Derivation Rule3.



### What a model implies

<!-- What every reader of a model works out before it can use one: which types a type
     is under, how many roles a fact type has, which roles are functional and which
     mandatory. Worked out in a reader, each is worked out again by the next reader
     and may be worked out otherwise; said here, it is a fact type of every store,
     which the store derives and any reader reads. -->

* Object Type1 descends from Object Type2 if Object Type1 is subtype of Object Type2.

* Object Type1 descends from Object Type3 if Object Type1 is subtype of Object Type2 and Object Type2 descends from Object Type3.

* Fact Type1 has Arity iff Arity is the count of Role1 where Fact Type1 has Role1.

* Constraint1 has Span Size iff Span Size is the count of Role1 where Constraint1 spans Role1.

* Constraint is simple iff that Constraint has Span Size 1.

* Role is functional iff some Constraint spans that Role and that Constraint is simple and that Constraint is of Constraint Type 'UC' and that Constraint has modality of Modality Type 'Alethic'.

* Role is mandatory iff some Constraint is of Constraint Type 'MC' and that Constraint has modality of Modality Type 'Alethic' and that Constraint is simple and that Constraint spans that Role and it is not true that some Object Type implies mandatory that Constraint.

** Constraint is semantic iff Constraint has modality of Modality Type 'Deontic' and Constraint has some Text and it is not true that Constraint is machine-decidable.

* Constraint is machine-decidable iff Constraint is decided by some Predicate and that Predicate is bound.

## Implicit Derivation Rules

<!--
The four derivations below are currently materialised by the
compiler's `compile_derivations` synthesis pass (per-subtype, per-SS,
per-noun-FT, per-binary-pair fan-out). Expressing them as rules in the
metamodel closes the loop: the parser will drive them straight from
these readings once it supports anaphora + subscript + metamodel-cell
push; until then the Rust synthesis continues to cover them.
-->

### Subtype inheritance

<!-- Prose, not readings (read as readings it parses into
     garbage fact types): Every fact that binds a subtype also binds the
     supertype: if Noun1 is a subtype of Noun2, whatever plays a role of Noun1 is
     also an instance of Noun2. In ORM this IS `Object Type Instance is instance of Noun` —
     subtyping is population inclusion (Halpin, "Subtyping Revisited"), so
     instance-of is transitive: the store keeps the types whose roles an
     instance plays, and that it is an instance of their supertypes follows from
     the subtype links. Inheritance proper is PROPERTY reuse, not a
     distinct membership relation. -->

<!-- NOT DECLARED (NORMA-verified): `Object Type Instance is
     inherited instance of Noun` is a non-canonical relation — ORM has
     no separate "inherited membership", and it would only prop up
     the (also non-canonical, relaxed) `instance of exactly one
     Noun`. Nothing reads it.
* Object Type Instance is inherited instance of Noun iff Object Type Instance is instance of some subtype of that Noun. -->


### Derivations provided by constraints

<!-- In place of an autofill flag or an SS auto-fill
     pass: a Subset Constraint that is to
     be MATERIALIZED provides a Derivation Rule. The rule needs no
     authored body — its content compiles from the constraint's own role
     sequences (the antecedent sequence is the projection, the consequent
     sequence the head; a joined sequence contributes its join path), so
     the constraint is satisfied by construction wherever it provides.
     This is the constraint-to-restriction compilation of section 5.2 run
     in the derivation direction, and it generalizes: any constraint
     whose satisfaction can be established by producing facts (subset,
     equality) may provide; refusal-only families (uniqueness, exclusion)
     never provide. Evaluator-phase obligation: compile a provided rule
     from its providing constraint's sequences and hold it to the same
     Lem 1 discipline as authored rules. The old SS auto-fill sketch
     ("Fact is in consequent Fact Type iff some Subset Constraint has
     autofill 'true' ...") is superseded by this modeling. -->

Fact is in consequent Fact Type. *
  Each Fact, Fact Type combination occurs at most once in the population of Fact is in consequent Fact Type.

<!-- audit-B re-entry: the demoted sketch's head, declared
     at last and restated in the provided-by vocabulary (the autofill
     flag it leaned on is retired). The relation records which facts
     feed a provided consequent — provenance before materialization.
     Recipe #37 of rules:metamodel: a joinon chain over is-provided-by /
     produces / has-antecedent, closed through the Fact is of Function
     cast (one id space makes the antecedent Fact Type literally the
     Function the fact is of). -->

* Fact is in consequent Fact Type1 iff some Derivation Rule is provided by some Constraint and that Derivation Rule produces Fact Type1 and that Derivation Rule has antecedent some Fact Type2 and that Fact is of some Function that is that Fact Type2.


## Check-Readings Deontic Obligations

<!--
Layers 2 and 3 are ring-constraint validity and completeness, stated
as deontic constraints, so a violation of either reaches authors through
the Def 6 / Thm 1 violation path, the standard violation surface.
-->

### Layer 2: ring validity — same-object type spans

<!-- A ring constraint (IR, AS, AT, SY, IT, TR,
     AC, RF) must span roles whose Nouns are identical. A ring across mixed
     nouns is nonsensical — "No Customer is-subtype-of Address" has nothing
     to forbid. The deontic form below states that invariant.

     DECIDED BY A FUNCTION. The sentence "It
     is obligatory that each Ring Constraint spans two Roles and both Roles
     are played by the same Object Type" builds no constraint: it
     counts the Roles a constraint spans and compares their players, which no
     reading says. It is a deterministic deontic, so it is declared as one:
     decide:ring_same_type in lambda answers the ring constraints that break
     it, and each is reported as a deontic violation of the constraint
     below. -->

Constraint 'ring-spans-one-type' has Text 'It is obligatory that each ring constraint spans two roles and both roles are played by the same object type'.
Constraint 'ring-spans-one-type' has modality of Modality Type 'Deontic'.
Constraint 'ring-spans-one-type' is of Constraint Type 'DO_pop'.
Constraint 'ring-spans-one-type' spans Role 'ConstraintSpan.1'.
Constraint Span 'ring-spans-one-type.ConstraintSpan.1' has Sequence Number 1.
Constraint Span 'ring-spans-one-type.ConstraintSpan.1' has Position 1.
Constraint 'ring-spans-one-type' is decided by Predicate 'decide:ring_same_type'.
Predicate 'decide:ring_same_type' has Module Path 'arest'.
Predicate 'decide:ring_same_type' has Symbol Name 'decide:ring_same_type'.

### Layer 3: ring completeness — declare the ring on a same-object type binary

<!-- A binary Fact Type whose two Roles share the
     same Noun almost always wants an explicit ring constraint — without
     one, nothing prevents the self-reference cycle the schema is
     implicitly modelling, and the obligation points at the missing
     "is acyclic." / "is irreflexive." annotation.

     Merged: "It is obligatory that each binary
     Fact Type whose Roles are played by the same Object Type has some Ring
     Constraint spanning it" says what validation.md's Ring Constraint
     Completeness says. That sentence is the one kept, because it names the
     ring types and is scoped to asserted fact types. -->

### Layer 4: span filling — a constraint fills the roles it constrains

<!-- A constraint with unfilled roles carries a deontic warning,
     but it is valid to keep the constraint and
     span it across different roles after a delete. A retract keeps a
     Constraint whose spans or Roles went (the note at Constraint spans
     Role), so what a delete leaves behind is warned of here.

     A Constraint that spans no Role at all is the obligation at Constraint
     spans Role. DECIDED BY A FUNCTION. A span is numbered by its Sequence
     Number and Position (1.1, 1.2, 2.1), and decide:unfilled_roles in
     lambda answers each Constraint that spans some Role and whose numbered
     spans leave a hole,
     a sequence below its highest or a position below the highest of its
     sequence; one of whose sequences lacks a position the next or the one
     before it has, since every sequence of a constraint holds as many roles
     as the others; that is a subset, equality or exclusion constraint with
     fewer than two sequences; or that is a value comparison, exclusive-or
     or inclusive-or constraint spanning one Role. These are NORMA's
     TooFewRoleSequencesError and
     ExternalConstraintRoleSequenceArityMismatchError (ORMCore.dsl). A ring
     constraint's two roles are Layer 2's. -->

Constraint 'constraint-roles-filled' has Text 'It is obligatory that no constraint that spans some role leaves a role unfilled: it spans a role at every position of the role sequences it numbers, a subset, equality or exclusion constraint has at least two role sequences, and a value comparison, exclusive-or or inclusive-or constraint spans at least two roles'.
Constraint 'constraint-roles-filled' has modality of Modality Type 'Deontic'.
Constraint 'constraint-roles-filled' is of Constraint Type 'DO_pop'.
Constraint 'constraint-roles-filled' spans Role 'ConstraintSpan.1'.
Constraint Span 'constraint-roles-filled.ConstraintSpan.1' has Sequence Number 1.
Constraint Span 'constraint-roles-filled.ConstraintSpan.1' has Position 1.
Constraint 'constraint-roles-filled' is decided by Predicate 'decide:unfilled_roles'.
Predicate 'decide:unfilled_roles' has Module Path 'arest'.
Predicate 'decide:unfilled_roles' has Symbol Name 'decide:unfilled_roles'.

## Derivation Storage and Absorption

<!-- The rule reader reads a rule's text as a role path over declared fact
     types (AREST.tex def:fragment). Where a constraint provides the rule,
     the path is that constraint's role sequences, a negated step a negated
     span (Constraint Span is negated); a rule no constraint provides keeps
     its recipe as its head's Implementation. -->

### Value types

Clusivity is a value type.
  The possible values of Clusivity are 'inclusive', 'exclusive'.
  The data type of Clusivity is text.

Assimilation Absorption Choice is a value type.
  The possible values of Assimilation Absorption Choice are 'Absorb', 'Partition', 'Separate'.
  The data type of Assimilation Absorption Choice is text.
<!-- NORMA'S OWN NAMES AND NORMA'S OWN THREE LITERALS, verbatim from
     RelationalModel/OialDcilBridge/OialDcilBridge.dsl:398 -- Absorb pulls all
     assimilations into the supertype's table, Partition gives each subtype its
     own table with the supertype's data duplicated, Separate gives each
     subtype its own table with the supertype's data in a separate referenced
     table. The literals keep NORMA's capitalisation because they are NORMA's
     enumeration and not a spelling of ours. -->

### Fact types

Fact Type has Assimilation Absorption Choice.
  Each Fact Type has at most one Assimilation Absorption Choice.
<!-- WHY THE CHOICE HANGS ON A FACT TYPE AND NOT AN OBJECT TYPE. NORMA carries
     it as AssimilationMapping.AbsorptionChoice, joined to its fact type by
     AssimilationMappingCustomizesFactType at ZeroOne (OialDcilBridge.dsl:57,
     :147), so the customised thing is the SUBTYPING, not the subtype: `Customer
     is a subtype of User` and `Customer is a subtype of Party` can be answered
     differently. The AssimilationMapping class hosts no other role, so Halpin's
     own preference for the unnested schema applies and this is the plain
     binary rather than an objectification of it.

     ABSENCE IS NOT 'Absorb'. GetDefaultAbsorptionChoice (AssimilationMapping.cs
     :429) answers Absorb for a subtype fact or an objectification-implied fact
     type and Separate for anything else, so a fact type with no row here takes
     the structural default and a row OVERRIDES it. That is why this is `at most
     one` and not mandatory: writing Absorb on every subtyping would say nothing
     and cost a row per subtyping.

     Under the default every declared subtyping absorbs, so a subtype such as
     User, Event, State Machine, Fact or Object Type Instance has no table of
     its own and a type with no supertype does. Absorption is
     configurable, as in NORMA. -->

<!-- THE SUBTYPES OF THIS METAMODEL THAT HAVE A TABLE OF THEIR OWN. Everything here is a Function, so absorbing
     every subtype puts the roles of all of them in one table, where a row fills a few of some three hundred columns.
     These carry the most roles of their own. Separated, no table of the metamodel has more than a hundred columns,
     the most a Durable Object's database takes, and what is read of one instance is read from narrow rows. -->
Fact Type 'ObjectTypeIsASubtypeOfFunction' has Assimilation Absorption Choice 'Separate'.
Fact Type 'EventTypeIsASubtypeOfFunction' has Assimilation Absorption Choice 'Separate'.
Fact Type 'ConstraintIsASubtypeOfFunction' has Assimilation Absorption Choice 'Separate'.
Fact Type 'ObjectTypeInstanceIsASubtypeOfFunction' has Assimilation Absorption Choice 'Separate'.
Fact Type 'PredicateIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'SchemaDesignIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'StateMachineIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'StateMachineDefinitionIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'StatusIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'TransitionIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'VerbalizationPatternIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'ResponseIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'ViolationIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.
Fact Type 'FailureIsASubtypeOfObjectTypeInstance' has Assimilation Absorption Choice 'Separate'.

## Negation

<!--
There are TWO negations here, and conflating them is what left the model
with none. NORMA carries both, and the paper names both.

(1) PATH NEGATION — inference from absence. NORMA holds it as a boolean at
    three positions in a role path, declared as DomainProperty entries in
    ORMCore.dsl:
      LeadRolePath.IsNegated   "Indicates a negated path root."
      PathedRole.IsNegated     "Indicates that this step in the path is
                                negated."
      RolePath.SplitIsNegated  "Indicates if the tail split in its entirety
                                should be treated as a negation."
    The paper names the same three: negation is admitted "inside derivation
    role paths, where a step, a root, or a branch may be negated."

    Negation is ORTHOGONAL to join flavour: NORMA has no 'anti' join kind,
    and an anti-join is how a negated step EVALUATES, not what it is ("a
    negated role path ... evaluates as a finite anti-join against a
    completed lower stratum"). A rule's role path is the role sequences of
    the constraint that provides it, so a negated step is a negated span of
    that constraint (Constraint Span is negated), NORMA's own flag on the
    pathed role, and never a flag on a Fact Type, whose negatability is the
    pairing below.

(2) EXPLICIT NEGATION — epistemic falsity, never inferred from absence:
    "An epistemic falsity, verbalized 'it is known to be false that,' enters
    P as an explicit negation fact." Definition 2 puts it in the SCHEMA, not
    the evaluator: the fact domain F "includes the paired explicit-negation
    type of each negatable fact type." So negatability is not a flag — a
    Fact Type is negatable exactly when it has a pair.

    The three-valued reading follows from the pairing instead of being
    stored: a ground fact is true if it is in P, false if its pair is in P,
    unknown otherwise, and under the closed-world assumption on an object
    type unknown collapses to false. That is a reading of the CANDIDATE fact
    space, not a property of a Fact — every Fact in P is trivially true — so
    no `Fact has Truth Value` is declared.

    Def 2's consistency condition ("excludes a ground fact and its pair from
    occurring together") compares two facts tuple-wise: the same value in
    each corresponding role. FORML 2 has no quantifier over corresponding
    roles, so the condition is NOT written here as an
    obligation against vocabulary that cannot carry it — the same
    adjudication validation.md made for Subtype Constraint Declaration. The
    evaluator enforces it; the schema owns the pairing below.

The verbalization sign axis ("it is not true that" / "it is known to be
false that" / "it is not known to be false that") is a third thing again,
and it is already modelled: validation.md's Constraint Invertibility carries
NORMA's positive/negative form pairing.
-->

Explicit Negation Fact Type is a subtype of Fact Type.

Explicit Negation Fact Type negates Fact Type.
  Each Explicit Negation Fact Type negates exactly one Fact Type.
  For each Fact Type, at most one Explicit Negation Fact Type negates that Fact Type.

<!-- NO ¬¬ PROHIBITION IS DECLARED, and the omission is deliberate.
     A sentence forbidding an Explicit Negation Fact Type from negating an
     Explicit Negation Fact Type was drafted here and withdrawn on three
     counts. It is unsourced: neither Def 2 nor NORMA forbids it. It is
     probably FALSE under the very reading this section adopts — double
     negation does not eliminate in a three-valued open-world logic, so
     "it is known to be false that it is known to be false that P" is not P,
     and a modeller may have cause to say it. And it mis-modelled: the
     compiler mints a fact type per deontic body, so the sentence produced
     `an_Explicit_Negation_Fact_Type_negates_an_Explicit_Negation_Fact_Type`
     — a SECOND predicate for what `negates` already says, and the only
     article-prefixed same-object-type binary in M, which then owes a ring
     constraint under Layer 3 above.
     The 1:1 pairing above already carries what "paired" means. Recorded so
     the prohibition is not re-derived and re-added. -->

## Antecedent Clause Shape

<!--
Every clause inside a derivation-rule antecedent should parse into a
recognised `Clause Shape`. If the compiler can't attach a shape (the
clause didn't match any known pattern — Fact-Type literal, Antecedent
Role bind, Negation, Comparison, …) the rule is unsafe to chain and
the validator surfaces the violation. Expressing this as a deontic
constraint lets the runtime emit the diagnostic through the Def 6 /
Thm 1 violation path rather than a hard-coded check pass.
-->

Antecedent Clause is an entity type.
Antecedent Clause is a subtype of Function.
Clause Shape is a value type.
  The possible values of Clause Shape are 'fact-type-literal', 'antecedent-role', 'negation', 'comparison', 'conjunction', 'quantified', 'unresolved'.
  The data type of Clause Shape is text.

Derivation Rule has Antecedent Clause.
  <!-- A derivation is a constraint in its completing mode, so Derivation Rule is a constraint type and
       redeclaring its role relations by hand is wrong: a constraint's spans already say which roles it reads
       and which it fills (Constraint Span has Sequence Number and Position). No mandatory makes a Derivation
       Rule restate its roles here, and the relation goes once Derivation Rule is a Constraint Type. -->
  For each Antecedent Clause, exactly one Derivation Rule has that Antecedent Clause.

Antecedent Clause has Clause Shape.
  Each Antecedent Clause has at most one Clause Shape.

It is obligatory that each Antecedent Clause has some Clause Shape.

<!-- No naming deontic here (such as "It is
     forbidden that each Object Type has a name that ends with 'ies'."):
     it would be misplaced (Antecedent Clause section), malformed
     (forbidding a universal is satisfied by one counterexample), and
     over-broad (it would forbid Series/Species). validation.md's Singular
     Naming rule — plural-form names forbidden — is the one home and
     subsumes the intent. -->

## Migration

### Rationale
<!-- Population-level rewriting when a schema
     evolves. Cor 4 (cor:closure) stages migration as derivation rules /
     transition triggers / deontic rules; none is shaped for "rewrite facts
     of one Fact Type into facts of another," so Migration names it
     directly. Firing a rule emits a MigrationApplication;
     visible_population projects out migrated sources, keeping P
     monotonic. -->

Migration is an entity type.
Migration is a subtype of Function.
Migration Rule Text is a value type.
  The data type of Migration Rule Text is text.

Migration has Fact Type as source.
  Each Migration, Fact Type combination occurs at most once in the population of Migration has Fact Type as source.

Migration produces Fact Type as target.
  Each Migration, Fact Type combination occurs at most once in the population of Migration produces Fact Type as target.
  Each Migration produces some Fact Type as target.

Migration has Migration Rule Text.
  Each Migration has at most one Migration Rule Text.

Migration has Timestamp.
  Each Migration has exactly one Timestamp.

## Migration Application

### Rationale
<!-- Migration firing emits a Migration
     Application per source fact touched, recording which target facts were
     produced and when. Prop 3 (prop:derive)
     holds because Migration Application is itself a fact: the
     visible_population projection reads it to filter out migrated
     sources without a destructive write, so population monotonicity is
     preserved and Cor 4 (cor:closure) survives. -->

Migration Application is an entity type.
Migration Application is a subtype of Object Type Instance.

Migration Application has Migration.
  Each Migration Application has exactly one Migration.

Migration Application has Fact as source.
  Each Migration Application, Fact combination occurs at most once in the population of Migration Application has Fact as source.

Migration Application produces Fact.
  Each Migration Application, Fact combination occurs at most once in the population of Migration Application produces Fact.
  Each Migration Application produces some Fact.
  It is possible that some Migration Application produces more than one Fact.

Migration Application has Timestamp.
  Each Migration Application has exactly one Timestamp.

## Migration Application ordering

<!--
### Rationale
Two deontics compose migration chains and make federation convergence
constructive. The at-most-one obligation rules out direct v1 → v3
shortcuts: competing MAs for the same source row would flag, forcing
the chain through v2 via a paired Migration + MA. The distinct-Timestamp
obligation is what lets two peers replay the same Migration + MA stream
and converge by the §3 consensus paragraph
— timestamps establish the total order the
replay needs, and visible_population is a function of the replayed
set, so partial replays up to any T agree across peers.
-->

Migration Application doubles Migration Application. *
* Migration Application1 doubles Migration Application2 iff Migration Application1 has some Fact as source and Migration Application2 has that Fact as source and Migration Application1 has some Migration1 and Migration Application2 has some Migration2 and Migration1 produces some Fact Type as target and Migration2 produces that Fact Type as target and Migration Application1 is less than Migration Application2.
It is forbidden that some Migration Application1 doubles some Migration Application2.
  <!-- one Migration Application per source Fact and target Fact Type: a
       chained-leg external uniqueness, said as the pair that breaks it. It
       rules out direct v1 -> v3 shortcuts per the ordering rationale above. -->

For each Timestamp, it is obligatory that at most one Migration Application has that Timestamp.

## NORMA Value Domain

### Entity types

Bound is an entity type.
Bound is a subtype of Function.
Value Range is an entity type.
Value Range is a subtype of Function.
Facet is an entity type.
Facet is a subtype of Function.
<!-- No reified Value entity (NORMA-correct):
     NORMA's ValueRange carries MinValue/MaxValue lexically and
     has no Value instance entity. Bounds carry Lexical Value directly.
Value(.id) is an entity type. -->
Unit is an entity type.
Unit is a subtype of Function.
Dimension is an entity type.
Dimension is a subtype of Function.
Conceptual Data Type is an entity type.
Conceptual Data Type is a subtype of Object Type Instance.
Data Type Group is an entity type.
Data Type Group is a subtype of Object Type Instance.
Format is an entity type.
Format is a subtype of Object Type Instance.
Textual Constraint is a subtype of Constraint.

### Value types

Regex Pattern is a value type.
  The data type of Regex Pattern is text.
Lexical Value is a value type.
  The data type of Lexical Value is text.
Alias is a value type.
  The data type of Alias is text.
Length is a value type.
  The data type of Length is integer.
Binary Precision is a value type.
  The data type of Binary Precision is integer.
Digit Count is a value type.
  The data type of Digit Count is integer.
Precision is a value type.
  The data type of Precision is integer.
Scale is a value type.
  The data type of Scale is integer.
JSON Type is a value type.
  The data type of JSON Type is text.
JSON Format is a value type.
  The data type of JSON Format is text.
Abstract SQL Type is a value type.
  The data type of Abstract SQL Type is text.

### Fact types

Value Range has lower- Bound.
  Each Value Range has at most one lower Bound.

Value Range has upper- Bound.
  Each Value Range has at most one upper Bound.

Bound has Lexical Value.
  Each Bound has exactly one Lexical Value.

Bound has Clusivity.
  Each Bound has exactly one Clusivity.

Object Type has Value Range.
  Each Object Type, Value Range combination occurs at most once in the population of Object Type has Value Range.
  It is possible that more than one Object Type has the same Value Range.

<!-- A value range also restricts a role where a constraint spans it, as NORMA
     keeps a value constraint on a role or a pathed role (RoleHasValueConstraint,
     PathedRoleHasValueConstraint; ORM 2 allows a value constraint on a role): a
     rule's constant is a value range on the span of the role it fixes. -->
Constraint Span has Value Range.
  Each Constraint Span, Value Range combination occurs at most once in the population of Constraint Span has Value Range.
  It is possible that more than one Constraint Span has the same Value Range.

<!-- A step of a constraint's role sequences may be negated, as NORMA negates a
     pathed role (PathedRole.IsNegated, "this step in the path is negated",
     ORMCore.dsl:6652) in the join path a constraint role sequence owns
     (ConstraintRoleSequenceJoinPath is a RolePathOwner, ORMCore.dsl:1398; only
     the automatic join path is kept positive, Constraint.cs). The negated span
     is the role by which the step enters its fact type, where NORMA opens "it
     is not true that" (Verbalization.cs, the negated chain pushed at the entry
     pathed role), as Halpin, Curland et al. map ORM to Datalog: the path "negates
     its entry into the drives predicate". The step is the fact type that role
     is in: the rule `H iff P and it is not true that Q` is provided by a
     constraint whose antecedent spans P's roles and Q's, Q's entry role
     negated. A Position only the negated step's roles take is quantified
     inside the negation (their Existential Placement rule), so
     `it is not true that that Status has sub-machine some State Machine Definition2`
     needs no second Status. A negation over more than one fact type is read
     through a derived fact type, first derived and then negated, as the same
     paper does for a negated conjunction. -->
Constraint Span is negated.

Object Type has Facet.
  Each Object Type, Facet combination occurs at most once in the population of Object Type has Facet.
  It is possible that more than one Object Type has the same Facet.

Facet has Length.
  Each Facet has at most one Length.

Facet has Binary Precision.
  Each Facet has at most one Binary Precision.

Facet has Digit Count.
  Each Facet has at most one Digit Count.

Facet has Regex Pattern.
  Each Facet has at most one Regex Pattern.

Unit has Dimension.
  Each Unit has exactly one Dimension.

Object Type is measured in Unit.
  Each Object Type is measured in at most one Unit.

Object Type has Alias.
  Each Object Type, Alias combination occurs at most once in the population of Object Type has Alias.
  It is possible that more than one Object Type has the same Alias.

Fact Type has Alias.
  Each Fact Type, Alias combination occurs at most once in the population of Fact Type has Alias.
  It is possible that more than one Fact Type has the same Alias.

<!-- `Data Type Group has Name. / Each Data Type Group has exactly one Name.`
     is RETIRED. It could never be
     populated. Data Type Group is Function-rooted, so a `has Name` sentence
     routes to the ROOT's fact type, and the eight group names are already in
     FunctionHasName — ["logical","Logical"], ["numeric","Numeric"],
     ["raw","Raw"] and the rest. Two fact types for one predicate, and the
     parser only ever reaches one of them.

     A MANDATORY ON IT READS AS MISSING DATA. `exactly
     one Name` over 8 Data Type Groups against 0 rows reported 8 violations,
     which read as missing data and were nothing of the kind: the data was
     one fact type over. Retiring the reading removes the constraint that
     could not be satisfied and loses no information, because Function has
     Name already holds all of it. -->
Conceptual Data Type is in Data Type Group.
  Each Conceptual Data Type is in exactly one Data Type Group.

Object Type has Conceptual Data Type.
  Each Object Type has at most one Conceptual Data Type.

Object Type has Precision.
  Each Object Type has at most one Precision.

Object Type has Scale.
  Each Object Type has at most one Scale.

<!-- A VALUE TYPE DECLARES THE FUNCTION IT IS STORED THROUGH, and encryption is
     one instance of that rather than the mechanism itself. The generic
     wiring is the reading, and encryption is one Function wired through it,
     the projection a hook does on the way in.
     The Function runs on the way to
     STORAGE; `Function is inverted by Function` gives the way back; a type
     whose Function declares no inverse reads as itself, which is how a ONE-WAY
     store -- hashing, redaction, normalisation -- falls out with no second fact
     type. NOT named a projection: Role Projection is already a distinct concept
     here, and a second meaning for one word is the collision `has HTTP Method`
     shows.

     ENCRYPTION IS THE FIRST CASE: .env should
     read as encrypted fields, and it is the value type for whatever the secret
     is that declares it as using an encrypt/decrypt function. This is the
     Connector move one level down — federation.md's note that a Fetcher and a
     Translator "are DEFINITION NAMES resolved by rho at fetch time, so swapping
     an implementation is a data edit". A value type that names its cipher is
     ciphertext at rest everywhere it is carried, without a single consumer
     knowing, and swapping AES for a KMS handle is an instance fact.

     ONE END, AND THE PAIR LIVES ON THE FUNCTIONS. Only the encryption is
     named here, because a second link on the Object Type could name an encrypt
     and a decrypt that are not each other's inverse and nothing would catch it.
     The decrypt cannot be found as
     the Function whose accepts-type is what the encrypt yields;
     measured, that resolves to nothing (crypt:encrypt yields 'ciphertext',
     crypt:decrypt accepts 'key-and-ciphertext', and no Function accepts
     'ciphertext'), so `Function is inverted by Function` carries the pair --
     one fact, on the two definitions it is actually about.

     The key is NOT here and must not be: a key in the store defeats the store
     being encrypted. AREST.tex puts it outside — "external identity,
     authorization, and transport controls remain deployment concerns" — so one
     key reaches the host from its deployment and every other secret is a fact. -->
Object Type is stored through Function.
  Each Object Type is stored through at most one Function.
  It is possible that more than one Object Type is stored through the same Function.

Conceptual Data Type has JSON Type.
  Each Conceptual Data Type has exactly one JSON Type.

Conceptual Data Type has JSON Format.
  Each Conceptual Data Type has at most one JSON Format.

Conceptual Data Type has Abstract SQL Type.
  Each Conceptual Data Type has exactly one Abstract SQL Type.

Format is built on Conceptual Data Type.
  Each Format is built on exactly one Conceptual Data Type.
  <!-- Format-on-Conceptual-Data-Type (Phase 1). A `Format` is a
       first-class, extensible REFINEMENT layered ON TOP of exactly one
       base Conceptual Data Type. The base CDT supplies the portable
       skeleton — JSON Type, the base JSON Format, and the Abstract SQL
       Type; the Format refines the *presentation* (a narrower JSON
       Format and an optional validation Pattern) without re-deriving the
       skeleton. The legacy widget Formats ('text', 'date', 'boolean',
       'enum') are seeded below as Format instances built on the matching
       CDT leaf. -->

Format has JSON Format.
  Each Format has at most one JSON Format.
  <!-- The Format's own JSON-Schema `format` keyword, REFINING the base
       CDT's JSON Format (`Conceptual Data Type has JSON Format` above).
       Effective JSON Format of a value type = its Format's JSON Format
       when it declares a Format, ELSE its base CDT's JSON Format. -->

Format has Pattern.
  Each Format has at most one Pattern.
  <!-- Optional regex `pattern` keyword for the Format (reuses the core
       `Pattern` value type). Surfaces in the derived JSON Schema
       as `pattern`; absent when the Format imposes no lexical shape. -->

## Instance Facts

### Popular reference modes

<!-- NORMA's popular reference modes (ReferenceMode.cs:336-349): each names a
     value type after the entity type that uses it, Order(.id) identified by
     Order_id and Person(.Name) by Person_Name, whatever value types the schema
     declares. A mode written with a dot that no model mode names is popular too. -->
Reference Mode 'Id' is of Reference Mode Type 'popular'.
Reference Mode 'id' is of Reference Mode Type 'popular'.
Reference Mode 'ID' is of Reference Mode Type 'popular'.
Reference Mode 'UUID' is of Reference Mode Type 'popular'.
Reference Mode 'Uuid' is of Reference Mode Type 'popular'.
Reference Mode 'Name' is of Reference Mode Type 'popular'.
Reference Mode 'name' is of Reference Mode Type 'popular'.
Reference Mode 'Code' is of Reference Mode Type 'popular'.
Reference Mode 'code' is of Reference Mode Type 'popular'.
Reference Mode 'Title' is of Reference Mode Type 'popular'.
Reference Mode 'title' is of Reference Mode Type 'popular'.
Reference Mode 'Nr' is of Reference Mode Type 'popular'.
Reference Mode 'nr' is of Reference Mode Type 'popular'.
Reference Mode '#' is of Reference Mode Type 'popular'.

### Unit-based reference modes

<!-- NORMA's unit-based reference modes (ReferenceMode.cs:350-360): each names
     its value type for the unit, {1}Value, so Mass(kg:) is identified by kgValue.
     A mode written with a trailing colon is unit-based, and one the model already
     has keeps its kind, so Length(.cm) is identified by cmValue. -->
Reference Mode 'kg' is of Reference Mode Type 'unit-based'.
Reference Mode 'mm' is of Reference Mode Type 'unit-based'.
Reference Mode 'cm' is of Reference Mode Type 'unit-based'.
Reference Mode 'km' is of Reference Mode Type 'unit-based'.
Reference Mode 'mile' is of Reference Mode Type 'unit-based'.
Reference Mode 'Celsius' is of Reference Mode Type 'unit-based'.
Reference Mode 'Fahrenheit' is of Reference Mode Type 'unit-based'.
Reference Mode 'USD' is of Reference Mode Type 'unit-based'.
Reference Mode 'AUD' is of Reference Mode Type 'unit-based'.
Reference Mode 'EUR' is of Reference Mode Type 'unit-based'.
Reference Mode 'CE' is of Reference Mode Type 'unit-based'.

<!-- SUPERSESSION, populated from what the repo can be asked: every retired name resolves to
     nothing (no lambda definition, no Definition Origin row). -->
Function 'finiteness_check' is superseded by Function 'derive:stratified'.
Function 'ast:pop_row' is superseded by Function 'ast:pop_exp'.
Function 'journal:overflow' is superseded by Function 'ui:st_long'.
Function 'Signal Source' is superseded by Function 'Signal Kind'.
Function 'Signal Source' is superseded by Function 'Signal is raised by Object Type Instance'.

### Ciphers

<!-- The one value type that is ciphertext at rest. A DomainConnectsToFederation
     carries at most one Secret Reference; with this fact the
     value it carries is encrypted.

     SECRETS NEVER GO IN A .md, ciphertext or not. Encrypting is not a
     reason to move the connection facts into a readings file the oracle
     reads and into git in place of a gitignored .env: that is the unsafe
     thing,
     and it is stated here so no reader does it.
     .env contains compile-time plaintext
     secrets, and they are never put in a .md. .env in arest contains
     atomic fact instance readings itself. The fact types are in the .md
     and specify whether the field is encrypted.

     SO THE ORACLE READS .env: .env is read into the system to make it
     all work in the live db. .env is compile-time, and a db must be
     portable to
     another environment.

     Both sides of reading .env. An app's .env is FORML -- `Domain ...` and
     `DomainConnectsToFederation ...` sentences, not shell assignments -- and
     it sits in no readings directory, so unread, DomainConnectsToFederation
     answers 0 ROWS while `Domain Connects To Federation has Send Mode`, which
     rides that same objectification and lives in a .md, has its row. Then
     perform:conn_of cannot build the 'domain/system' key, and a correctly
     declared and correctly armed performer refuses every send with "this
     connection declares no Send Mode". Read, the .env yields each connection,
     its Secret Reference and its 'domain/system' key, with no NORMA model errors.

     WHERE THE CIPHER APPLIES, since "stored through" names a moment and not a
     file. Plaintext exists at COMPILE time -- in .env and in the carriers the
     oracle writes, both gitignored, both on the machine that compiles. The
     value that reaches the STORE is what hook:write made of it, so the db
     carries ciphertext and travels while the key does not travel in it. -->
Object Type 'Secret Reference' is stored through Function 'crypt:encrypt'.

### Constraint Types

Constraint Type 'UC' has Name 'Uniqueness'.
Constraint Type 'MC' has Name 'Mandatory'.
Constraint Type 'FC' has Name 'Frequency'.
Constraint Type 'SS' has Name 'Subset'.
Constraint Type 'EQ' has Name 'Equality'.
Constraint Type 'XC' has Name 'Exclusion'.
Constraint Type 'OR' has Name 'InclusiveOr'.
Constraint Type 'XO' has Name 'ExclusiveOr'.
Constraint Type 'IR' has Name 'Irreflexive'.
Constraint Type 'AS' has Name 'Asymmetric'.
Constraint Type 'AT' has Name 'Antisymmetric'.
Constraint Type 'SY' has Name 'Symmetric'.
Constraint Type 'IT' has Name 'Intransitive'.
Constraint Type 'TR' has Name 'Transitive'.
Constraint Type 'AC' has Name 'Acyclic'.
Constraint Type 'RF' has Name 'Reflexive'.
Constraint Type 'VC' has Name 'ValueComparison'.

### Conceptual Data Types

<!-- NORMA's portable data-type catalog. Each leaf
     Conceptual Data Type is classified into exactly one of eight Data Type
     Groups. The "is in" facts below are the single source of truth for the
     leaf codes and group membership. A value type opts into a data type
     with "The data type of <ValueType> is <code>." which absorbs
     conceptualDataType onto the Noun cell. The declaration may carry NORMA
     facets in a trailing clause (P4): "The data type of Price is
     decimal with precision 10 and scale 2." These absorb onto the Noun
     cell as precision / scale / maxLength and parameterize the projected
     DDL: DECIMAL(precision, scale), CHARACTER VARYING(length). The Facet
     entity models per-instance facet rows for a future supertype / units
     pass, independent of the absorbed Noun fields. -->

Data Type Group 'text' has Name 'Text'.
Data Type Group 'numeric' has Name 'Numeric'.
Data Type Group 'temporal' has Name 'Temporal'.
Data Type Group 'logical' has Name 'Logical'.
Data Type Group 'raw' has Name 'Raw'.
Data Type Group 'other' has Name 'Other'.
Data Type Group 'unspecified' has Name 'Unspecified'.
Data Type Group 'userDefined' has Name 'User Defined'.

<!-- THE ONE FORMAT THIS MODEL USES, and its base. `Each Format is
     built on exactly one Conceptual Data Type` needs this
     instance fact: Format 'text' exists, from the
     single `Object Type has Format` row, and this says which base it
     refines. Formats map directly to JSON
     schema, so text is varchar-like -- and varchar-like is the CDT named
     `text` in the catalog below, distinct from fixedText (CHARACTER) and
     largeText (CHARACTER LARGE OBJECT). A Format is a refinement layered on
     exactly one base; this names the base. -->
Format 'text' is built on Conceptual Data Type 'text'.

Conceptual Data Type 'text' is in Data Type Group 'text'.
Conceptual Data Type 'fixedText' is in Data Type Group 'text'.
Conceptual Data Type 'largeText' is in Data Type Group 'text'.
Conceptual Data Type 'smallInteger' is in Data Type Group 'numeric'.
Conceptual Data Type 'integer' is in Data Type Group 'numeric'.
Conceptual Data Type 'largeInteger' is in Data Type Group 'numeric'.
Conceptual Data Type 'unsignedTiny' is in Data Type Group 'numeric'.
Conceptual Data Type 'unsignedSmall' is in Data Type Group 'numeric'.
Conceptual Data Type 'unsigned' is in Data Type Group 'numeric'.
Conceptual Data Type 'unsignedLarge' is in Data Type Group 'numeric'.
Conceptual Data Type 'autoCounter' is in Data Type Group 'numeric'.
Conceptual Data Type 'singleFloat' is in Data Type Group 'numeric'.
Conceptual Data Type 'doubleFloat' is in Data Type Group 'numeric'.
Conceptual Data Type 'decimal' is in Data Type Group 'numeric'.
Conceptual Data Type 'money' is in Data Type Group 'numeric'.
Conceptual Data Type 'uuid' is in Data Type Group 'numeric'.
Conceptual Data Type 'date' is in Data Type Group 'temporal'.
Conceptual Data Type 'time' is in Data Type Group 'temporal'.
Conceptual Data Type 'dateTime' is in Data Type Group 'temporal'.
Conceptual Data Type 'autoTimestamp' is in Data Type Group 'temporal'.
Conceptual Data Type 'boolean' is in Data Type Group 'logical'.
Conceptual Data Type 'yesNo' is in Data Type Group 'logical'.
Conceptual Data Type 'fixedRaw' is in Data Type Group 'raw'.
Conceptual Data Type 'raw' is in Data Type Group 'raw'.
Conceptual Data Type 'largeRaw' is in Data Type Group 'raw'.
Conceptual Data Type 'picture' is in Data Type Group 'raw'.
Conceptual Data Type 'oleObject' is in Data Type Group 'raw'.
Conceptual Data Type 'rowId' is in Data Type Group 'other'.
Conceptual Data Type 'objectId' is in Data Type Group 'other'.
Conceptual Data Type 'unspecified' is in Data Type Group 'unspecified'.
Conceptual Data Type 'userDefined' is in Data Type Group 'userDefined'.

<!-- JSON-Schema projection of the catalog
     (P2a). Each leaf carries one JSON Type and, for temporal / binary
     / uuid leaves, a JSON Format; these absorb jsonType / jsonFormat onto
     the Conceptual Data Type cell via RMAP, the same way
     conceptualDataType absorbs onto Noun. The generator's
     JsonTypeMappingTable reads them back; its boot fallback mirrors this
     block one-for-one. -->

Conceptual Data Type 'text' has JSON Type 'string'.
Conceptual Data Type 'fixedText' has JSON Type 'string'.
Conceptual Data Type 'largeText' has JSON Type 'string'.
Conceptual Data Type 'smallInteger' has JSON Type 'integer'.
Conceptual Data Type 'integer' has JSON Type 'integer'.
Conceptual Data Type 'largeInteger' has JSON Type 'integer'.
Conceptual Data Type 'unsignedTiny' has JSON Type 'integer'.
Conceptual Data Type 'unsignedSmall' has JSON Type 'integer'.
Conceptual Data Type 'unsigned' has JSON Type 'integer'.
Conceptual Data Type 'unsignedLarge' has JSON Type 'integer'.
Conceptual Data Type 'autoCounter' has JSON Type 'integer'.
Conceptual Data Type 'singleFloat' has JSON Type 'number'.
Conceptual Data Type 'doubleFloat' has JSON Type 'number'.
Conceptual Data Type 'decimal' has JSON Type 'number'.
Conceptual Data Type 'money' has JSON Type 'number'.
Conceptual Data Type 'uuid' has JSON Type 'string'.
Conceptual Data Type 'date' has JSON Type 'string'.
Conceptual Data Type 'time' has JSON Type 'string'.
Conceptual Data Type 'dateTime' has JSON Type 'string'.
Conceptual Data Type 'autoTimestamp' has JSON Type 'string'.
Conceptual Data Type 'boolean' has JSON Type 'boolean'.
Conceptual Data Type 'yesNo' has JSON Type 'boolean'.
Conceptual Data Type 'fixedRaw' has JSON Type 'string'.
Conceptual Data Type 'raw' has JSON Type 'string'.
Conceptual Data Type 'largeRaw' has JSON Type 'string'.
Conceptual Data Type 'picture' has JSON Type 'string'.
Conceptual Data Type 'oleObject' has JSON Type 'string'.
Conceptual Data Type 'rowId' has JSON Type 'integer'.
Conceptual Data Type 'objectId' has JSON Type 'integer'.
Conceptual Data Type 'unspecified' has JSON Type 'string'.
Conceptual Data Type 'userDefined' has JSON Type 'string'.

Conceptual Data Type 'uuid' has JSON Format 'uuid'.
Conceptual Data Type 'date' has JSON Format 'date'.
Conceptual Data Type 'time' has JSON Format 'time'.
Conceptual Data Type 'dateTime' has JSON Format 'date-time'.
Conceptual Data Type 'autoTimestamp' has JSON Format 'date-time'.
Conceptual Data Type 'fixedRaw' has JSON Format 'byte'.
Conceptual Data Type 'raw' has JSON Format 'byte'.
Conceptual Data Type 'largeRaw' has JSON Format 'byte'.
Conceptual Data Type 'picture' has JSON Format 'byte'.
Conceptual Data Type 'oleObject' has JSON Format 'byte'.

<!--
SQL/DDL projection of the catalog (P2b). NORMA maps a Conceptual
Data Type to SQL in two stages: first to an abstract SQL type (the
DCIL layer — a SQL-standard "predefined type" name), then to the
vendor type per dialect (a shared sql-dialects connector). The
Abstract SQL Type facts below are stage one. They absorb `abstractSqlType`
onto the Conceptual Data Type cell via RMAP, the same way `jsonType`
absorbs (P2a) and `conceptualDataType` absorbs onto Noun (P1). The
generator's `AbstractSqlTypeTable` reads them back; its boot fallback
mirrors this block one-for-one.
-->

<!--
Type-mapping only (P2b): the IDENTITY / auto-increment semantics of
autoCounter / autoTimestamp and the unsigned-range CHECK constraints
of the unsigned* leaves are deferred to a later phase — here they map
to the abstract type that holds their VALUES (autoCounter / rowId /
objectId → INTEGER; the unsigned* leaves → the smallest signed
abstract type that fits, i.e. one width up where needed). uuid maps
to the abstract UUID type; dialects without a native UUID fall back to
CHARACTER in the vendor layer.
-->

Conceptual Data Type 'text' has Abstract SQL Type 'CHARACTER VARYING'.
Conceptual Data Type 'fixedText' has Abstract SQL Type 'CHARACTER'.
Conceptual Data Type 'largeText' has Abstract SQL Type 'CHARACTER LARGE OBJECT'.
Conceptual Data Type 'smallInteger' has Abstract SQL Type 'SMALLINT'.
Conceptual Data Type 'integer' has Abstract SQL Type 'INTEGER'.
Conceptual Data Type 'largeInteger' has Abstract SQL Type 'BIGINT'.
Conceptual Data Type 'unsignedTiny' has Abstract SQL Type 'SMALLINT'.
Conceptual Data Type 'unsignedSmall' has Abstract SQL Type 'INTEGER'.
Conceptual Data Type 'unsigned' has Abstract SQL Type 'BIGINT'.
Conceptual Data Type 'unsignedLarge' has Abstract SQL Type 'BIGINT'.
Conceptual Data Type 'autoCounter' has Abstract SQL Type 'INTEGER'.
Conceptual Data Type 'singleFloat' has Abstract SQL Type 'REAL'.
Conceptual Data Type 'doubleFloat' has Abstract SQL Type 'DOUBLE PRECISION'.
Conceptual Data Type 'decimal' has Abstract SQL Type 'DECIMAL'.
Conceptual Data Type 'money' has Abstract SQL Type 'DECIMAL'.
Conceptual Data Type 'uuid' has Abstract SQL Type 'UUID'.
Conceptual Data Type 'date' has Abstract SQL Type 'DATE'.
Conceptual Data Type 'time' has Abstract SQL Type 'TIME'.
Conceptual Data Type 'dateTime' has Abstract SQL Type 'TIMESTAMP'.
Conceptual Data Type 'autoTimestamp' has Abstract SQL Type 'TIMESTAMP'.
Conceptual Data Type 'boolean' has Abstract SQL Type 'BOOLEAN'.
Conceptual Data Type 'yesNo' has Abstract SQL Type 'BOOLEAN'.
Conceptual Data Type 'fixedRaw' has Abstract SQL Type 'BINARY'.
Conceptual Data Type 'raw' has Abstract SQL Type 'BINARY VARYING'.
Conceptual Data Type 'largeRaw' has Abstract SQL Type 'BINARY LARGE OBJECT'.
Conceptual Data Type 'picture' has Abstract SQL Type 'BINARY VARYING'.
Conceptual Data Type 'oleObject' has Abstract SQL Type 'BINARY VARYING'.
Conceptual Data Type 'rowId' has Abstract SQL Type 'INTEGER'.
Conceptual Data Type 'objectId' has Abstract SQL Type 'INTEGER'.
Conceptual Data Type 'unspecified' has Abstract SQL Type 'CHARACTER VARYING'.
Conceptual Data Type 'userDefined' has Abstract SQL Type 'CHARACTER VARYING'.

### Constraint Types

<!--
Each Constraint Type code below names one kind of constraint. The
Family groups codes that share an evaluation shape (ring,
set-comparison, subset/equality, value, frequency, uniqueness,
mandatory) so tooling — OpenAPI, docs, MCP introspection — can
enumerate the inventory from declared facts.
-->

Constraint Type 'IR' has Constraint Type Label 'Irreflexive Ring'.
Constraint Type 'IR' has Constraint Type Family 'ring'.
Constraint Type 'AS' has Constraint Type Label 'Asymmetric Ring'.
Constraint Type 'AS' has Constraint Type Family 'ring'.
Constraint Type 'SY' has Constraint Type Label 'Symmetric Ring'.
Constraint Type 'SY' has Constraint Type Family 'ring'.
Constraint Type 'AT' has Constraint Type Label 'Antisymmetric Ring'.
Constraint Type 'AT' has Constraint Type Family 'ring'.
Constraint Type 'IT' has Constraint Type Label 'Intransitive Ring'.
Constraint Type 'IT' has Constraint Type Family 'ring'.
Constraint Type 'TR' has Constraint Type Label 'Transitive Ring'.
Constraint Type 'TR' has Constraint Type Family 'ring'.
Constraint Type 'AC' has Constraint Type Label 'Acyclic Ring'.
Constraint Type 'AC' has Constraint Type Family 'ring'.
Constraint Type 'RF' has Constraint Type Label 'Reflexive Ring'.
Constraint Type 'RF' has Constraint Type Family 'ring'.
Constraint Type 'UC' has Constraint Type Label 'Uniqueness'.
Constraint Type 'UC' has Constraint Type Family 'uniqueness'.
Constraint Type 'MC' has Constraint Type Label 'Mandatory'.
Constraint Type 'MC' has Constraint Type Family 'mandatory'.
Constraint Type 'FC' has Constraint Type Label 'Frequency'.
Constraint Type 'FC' has Constraint Type Family 'frequency'.
Constraint Type 'VC' has Constraint Type Label 'Value Comparison'.
Constraint Type 'VC' has Constraint Type Family 'value-comparison'.
<!-- ORMCore separates two things a single 'Value' label would conflate:
     ValueComparisonConstraint is a SetConstraint over a role sequence
     -- `that Order's ship Date is after that Order's order Date`, which the
     oracle builds (Verifier.cs, "value comparison (Codd's inequality theta)")
     -- while ValueConstraint : ORMNamedElement is the allowed values or ranges
     of a value type or role, a different class that is not a constraint over
     roles at all (ORMCore.dsl, ValueComparisonConstraint : SetConstraint;
     ValueConstraint, ValueTypeValueConstraint, RoleValueConstraint). This row
     is NAMED ValueComparison and LABELED 'Value Comparison', so the constraint-type
     table gives one id one meaning and the comparison a name of its own.
     ORMCore's ValueConstraint is not missing from AREST: it is carried as
     facts of the object type it restricts -- `Object Type has Enum Values`,
     `Object Type has Value Range` with its Bounds, `Object Type has Facet` --
     which is where the oracle writes it (ApplyValueEnum), so it needs no
     Constraint Type row and has none. -->
Constraint Type 'XO' has Constraint Type Label 'Exclusive Or'.
Constraint Type 'XC' has Constraint Type Label 'Exclusion'.
Constraint Type 'XC' has Constraint Type Family 'set-comparison'.
Constraint Type 'OR' has Constraint Type Label 'Inclusive Or'.
Constraint Type 'OR' has Constraint Type Family 'mandatory'.
Constraint Type 'SS' has Constraint Type Label 'Subset'.
Constraint Type 'SS' has Constraint Type Family 'set-comparison'.
Constraint Type 'EQ' has Constraint Type Label 'Equality'.
Constraint Type 'EQ' has Constraint Type Family 'set-comparison'.
Constraint Type 'CC' has Name 'Cardinality'.
Constraint Type 'CC' has Constraint Type Label 'Cardinality'.
Constraint Type 'CC' has Constraint Type Family 'cardinality'.

<!-- Actor is the writer: the Role a Constraint of this type spans must be
     filled by the write's authenticated caller. A write naming anyone else
     in that role is refused on every write path (auth:aw_ok), and no fire
     that would name anyone else is offered. -->
Constraint Type 'AW' has Name 'Actor Is The Writer'.
Constraint Type 'AW' has Constraint Type Label 'Actor Is The Writer'.
Constraint Type 'AW' has Constraint Type Family 'value-comparison'.

Constraint Type 'DF_pop' has Constraint Type Label 'Deontic Forbidden (population)'.
Constraint Type 'DF_pop' has Constraint Type Family 'deontic'.
Constraint Type 'DF_cwa' has Constraint Type Label 'Deontic Forbidden (closed-world)'.
Constraint Type 'DF_cwa' has Constraint Type Family 'deontic'.
Constraint Type 'DF_owa' has Constraint Type Label 'Deontic Forbidden (open-world)'.
Constraint Type 'DF_owa' has Constraint Type Family 'deontic'.
Constraint Type 'DO_pop' has Constraint Type Label 'Deontic Obligatory (population)'.
Constraint Type 'DO_pop' has Constraint Type Family 'deontic'.
Constraint Type 'DO_obl' has Constraint Type Label 'Deontic Obligatory'.
Constraint Type 'DO_obl' has Constraint Type Family 'deontic'.
Constraint Type 'DO_sender' has Constraint Type Label 'Deontic Obligatory (sender)'.
Constraint Type 'DO_sender' has Constraint Type Family 'deontic'.


### HTTP Methods

HTTP Method 'GET' has Name 'GET'.
HTTP Method 'POST' has Name 'POST'.
HTTP Method 'PUT' has Name 'PUT'.
HTTP Method 'PATCH' has Name 'PATCH'.
HTTP Method 'DELETE' has Name 'DELETE'.
HTTP Method 'HEAD' has Name 'HEAD'.
HTTP Method 'OPTIONS' has Name 'OPTIONS'.
HTTP Method 'GET' is idempotent.
HTTP Method 'HEAD' is idempotent.
HTTP Method 'OPTIONS' is idempotent.
HTTP Method 'PUT' is idempotent.
HTTP Method 'DELETE' is idempotent.

### Federations

<!-- Federation auth shape instance facts (URL/Header/Prefix/Country Code/Kind) live in the connectors library's readings, which a consuming app composes. Per-app Domain Connection facts carrying Secret References live in each consuming app's gitignored .env file, as TWO sentences -- the connection, then the secret on the objectification, identified <Domain>/<Federation>. -->

<!-- In the organizations vocabulary: Domain 'core' has Access 'public'. -->
Domain 'core' has Description 'Extracted from NORMA ORM2 model (design/html/). The canonical FORML 2 metamodel against which every user domain is a subtype binding.'.
