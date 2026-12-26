# The readings that speak of readings

<!-- What an app may say of its own types, fact types and processes, and the words that many apps share. They are read as those of any app
are, and an app has those of them that its own sentences speak of. -->

## Words for many things

Name is a value type.
Title is a value type.
Description is a value type.
Text is a value type.
Kind is a value type.
Value is a value type.
Result is a value type.
  The data type of Result is text.
Position is a value type.
  The data type of Position is integer.
Version is a value type.
Email is a value type.
URI is a value type.
URL is a value type.
Timestamp is a value type.
  The data type of Timestamp is datetime.
Length is a value type.
  The data type of Length is integer.
Scale is a value type.
  The data type of Scale is integer.
Minimum is a value type.
  The data type of Minimum is decimal.
Maximum is a value type.
  The data type of Maximum is decimal.
Pattern is a value type.
Prefix is a value type.
Alias is a value type.
Plural is a value type.
Confidence Score is a value type.
  The data type of Confidence Score is decimal.
Severity is a value type.
  The possible values of Severity are 'error', 'warning', 'info'.

## Types and fact types

Function(.id) is an entity type.
Object Type Instance is an entity type.
Object Type Instance is a subtype of Function.
Object Type is a subtype of Function.
Entity Type is a subtype of Object Type.
Value Type is a subtype of Object Type.
Event Type is a subtype of Function.
Fact Type is a subtype of Event Type.
Role is an entity type.
Role is a subtype of Function.
Predicate is an entity type.
Reading is an entity type.
Reading is a subtype of Function.
Constraint is an entity type.
Constraint is a subtype of Function.
Constraint Type is an entity type.
Constraint Span is an entity type.
Frequency Constraint is an entity type.
Frequency Constraint is a subtype of Constraint.
Min Occurrence is a value type.
Max Occurrence is a value type.
Sequence Number is a value type.
Derivation Rule is an entity type.
Derivation Rule is a subtype of Function.
Modality Type is a value type.
  The possible values of Modality Type are 'Alethic', 'Deontic'.
Derivation Mode is a value type.
Object Kind is a value type.
Implementation is a value type.
Domain is an entity type.
Domain is a subtype of Object Type Instance.
Schema Design is an entity type.
Migration is an entity type.
Hypothesis Candidate is an entity type.
Language is an entity type.
Format is an entity type.
Conceptual Data Type is an entity type.
Data Type Group is an entity type.
Abstract SQL Type is a value type.
Unit is an entity type.
Unit is a subtype of Function.
Dimension is an entity type.
Dimension is a subtype of Function.
Table is an entity type.
Table is a subtype of Function.
Column is an entity type.
Column is a subtype of Function.
Fact is an entity type.
Event is an entity type.
Event is a subtype of Function.
Violation is an entity type.
Violation is a subtype of Object Type Instance.
Failure is an entity type.
Failure is a subtype of Object Type Instance.
Batch is an entity type.
Signal is an entity type.
Operation is an entity type.

Domain has Description.
  Each Domain has at most one Description.
Domain is contained in Domain.
  Each Domain is contained in at most one Domain.
Function has Name.
  Each Function has at most one Name.
Function has Description.
  Each Function has at most one Description.
Function has Implementation.
Function is superseded by Function.
Object Type is declared open-world.
Object Type has URI.
  Each Object Type has at most one URI.
Object Type has Scale.
Object Type is of Object Kind.
Object Type is measured in Unit.
  Each Object Type is measured in at most one Unit.
Unit has Dimension.
Constraint has Text.
  Each Constraint has at most one Text.
Constraint is of Constraint Type.
  Each Constraint is of at most one Constraint Type.
Constraint has modality of Modality Type.
  Each Constraint has modality of at most one Modality Type.
Constraint is decided by Predicate.
Constraint spans Role / Role is spanned by Constraint.
Constraint is machine-decidable. *
Constraint Span has Sequence Number.
Constraint Span has Position.
Frequency Constraint has Min Occurrence.
Frequency Constraint has Max Occurrence.
Object Type specializes Object Type.
Object Type goes by Name.
Object Type plays Role / Role is played by Object Type.
Fact Type has Role.
Role has Position.
  Each Role has at most one Position.
Fact is of Fact Type.
Violation is of Constraint.
Violation has Text.
Violation occurred at Timestamp.
Violation is triggered by Object Type Instance.
Failure has reason- Text.
Failure occurred at Timestamp.
Failure is triggered by Object Type Instance.
Failure is caused by Violation.
Function belongs to Domain.
Function cites Citation.
Fact Type is activated by Predicate.
Predicate is a subtype of Object Type Instance.
Function has callback- URI.
  Each Function has at most one callback URI.
Object Type Instance is required orientation.
Operation is registrable.
Operation is a subtype of Function.
Operation awaits a driver. *

## What functions calculate

<!-- No one states these. The function that each has gives what follows from what a path knows of it. -->

Value1 is Value2 plus Value3 / Value2 plus Value3 is Value1.
Value1 is Value2 minus Value3 / Value2 minus Value3 is Value1.
Value1 is Value2 times Value3 / Value2 times Value3 is Value1.
Value1 is Value2 divided by Value3 / Value2 divided by Value3 is Value1.
Value is Value rounded to Scale decimals.
Value is Value followed by Value.
Value starts with Value.
Value contains Value.
Value is Value days after Value.
Value is Value hours after Value.
Value is Value minutes after Value.
Value is Value seconds after Value.
Value is Value days before Value.
Function 'Value is Value plus Value' has Implementation 'plus'.
Function 'Value is Value minus Value' has Implementation 'minus'.
Function 'Value is Value times Value' has Implementation 'times'.
Function 'Value is Value divided by Value' has Implementation 'divided'.
Function 'Value is Value rounded to Scale decimals' has Implementation 'rounded'.
Function 'Value is Value followed by Value' has Implementation 'followed'.
Function 'Value starts with Value' has Implementation 'starting'.
Function 'Value contains Value' has Implementation 'containing'.
Function 'Value is Value days after Value' has Implementation 'days-after'.
Function 'Value is Value hours after Value' has Implementation 'hours-after'.
Function 'Value is Value minutes after Value' has Implementation 'minutes-after'.
Function 'Value is Value seconds after Value' has Implementation 'seconds-after'.
Function 'Value is Value days before Value' has Implementation 'days-before'.

## Processes

State Machine Definition is an entity type.
State Machine is an entity type.
Status is an entity type.
Transition is an entity type.
Guard is an entity type.

State Machine Definition is for Object Type.
  Each State Machine Definition is for at most one Object Type.
  For each Object Type, at most one State Machine Definition is for that Object Type.
Status is initial in State Machine Definition.
  For each State Machine Definition, at most one Status is initial in that State Machine Definition.
Status is terminal in State Machine Definition.
Status is defined in State Machine Definition.
Status has sub-machine State Machine Definition.
Transition is defined in State Machine Definition.
Transition is from Status.
  Each Transition is from exactly one Status.
Transition is to Status.
  Each Transition is to exactly one Status.
Transition is triggered by Event Type.
  Each Transition is triggered by at most one Event Type.
Transition is triggered by Fact Type.
  Each Transition is triggered by at most one Fact Type.
Each Transition is triggered by some Event Type or is triggered by some Fact Type.
Transition is automatic.
<!-- A transition is automatic where its event rests on the status it changes. A thing whose statuses led round by such
transitions would never come to rest. -->
Status passes on to Status. *
* Status1 passes on to Status2 if some Transition is automatic and that Transition is from Status1 and that Transition is to Status2.
* Status1 passes on to Status2 if some Transition is automatic and that Transition is from Status1 and that Transition is to some Status3 and that Status3 passes on to Status2.
  No Status passes on to itself.
Guard guards Transition.
Guard references Fact Type.
Object Type Instance is currently in Status. *
Predicate is performed in Status.
Predicate is performed during Transition.

## Who may do what

User is an entity type.
Organization is an entity type.
Access Role is an entity type.
Permission is a value type.

User is human.
User has Email.
  Each User has at most one Email.
User has Access Role.
User is authorized for Permission on Function. +
Access Role is authorized for Permission on Function.
Object Type has Permission.
Fact Type has Permission.
+ User is authorized for Permission on Function if that User has some Access Role and that Access Role is authorized for that Permission on that Function.

## What is kept elsewhere

<!-- Where the things of a type are kept when another system has them, and how a fact is read from its answers. -->

Source is an entity type.
Source is a subtype of Function.
Stream is an entity type.
Stream is a subtype of Function.
Federation is an entity type.
API is a subtype of Function.
DomainConnectsToFederation is a subtype of Function.
Connector is an entity type.
Fetcher is an entity type.
Translator is a value type.
Response is an entity type.
HTTP Method is a subtype of Predicate.
JS Package is an entity type.
JS Package is a subtype of Function.
JSON Path is a value type.
JSON Type is a value type.
Body Template is a value type.
Header is a value type.
Header Value is a value type.
Query Parameter is a value type.
Parameter Value is a value type.
Query Text is a value type.
Condition Value is a value type.
Filter is a value type.
Send Mode is a value type.
  The possible values of Send Mode are 'dry', 'live'.
REST Dialect is a value type.
  The possible values of REST Dialect are 'payload', 'path'.
Secret Reference is a value type.
Credential Encoding is a value type.
Package Manager is a value type.
Module Path is a value type.
Symbol Name is a value type.

Federation has URL.
  Each Federation has at most one URL.
Federation has Kind.
  Each Federation has at most one Kind.
Federation has Prefix.
Federation has Header.
Federation has Header with Header Value.
Federation authenticates with Header.
Federation has Credential Encoding.
Federation speaks REST Dialect.
Object Type is backed by Federation.
  Each Object Type is backed by at most one Federation.
Object Type is identified at JSON Path.
Fact Type is federated at JSON Path.
  Each Fact Type is federated at at most one JSON Path.
Fact Type is written through Filter.
Domain connects to Federation.
DomainConnectsToFederation has Send Mode.
Function is backed by Federation.
  Each Function is backed by at most one Federation.
Function is called with HTTP Method.
  Each Function is called with at most one HTTP Method.
Function has Query Parameter with Parameter Value.
Function fills JSON Path with Body Template.
Function sends Query Text.
Function sends Fact Type with Role to JSON Path.
Function sends Role to Query Parameter.
Function sends Role to Header.
Function reads rows at JSON Path.
Function reads rows where JSON Path equals Condition Value.
Function pages from JSON Path.
Function pages by Query Parameter.
Function pages while JSON Path.
Function yields Fact Type with Role from JSON Path.
Function lists Fact Type at JSON Path.
Function orders JSON Path by Fact Type.
Function asserts Fact Type on success.
Function is read again until its answer yields.
Source has URL.
  Each Source has at most one URL.
Source uses Connector.
  Each Source uses at most one Connector.
Source is read while Fact Type holds.
Connector fetches with Fetcher.
Connector translates with Translator.
Predicate has Module Path.
Predicate has Symbol Name.
Predicate is exported from JS Package.
JS Package has Version.
JS Package has Package Manager.
Event occurred at Timestamp.
Event is of Event Type.
Event Type publishes to Stream.
Event Type can be created by Predicate.
API accepts Object Type as parameter.
Stream has Name.

## Where a rule comes from

Citation is an entity type.
Authority Type is a value type.
  The possible values of Authority Type are 'Constitutional', 'Statute', 'Regulation', 'Case', 'Rule-of-Court', 'Executive-Order', 'Treaty', 'Agency-Guidance', 'Industry-Standard', 'Administrative-Ruling', 'Runtime-Function', 'Federated-Fetch', 'Storage-Pin'.
Retrieval Date is a value type.
  The data type of Retrieval Date is date.

Citation has Text.
  Each Citation has at most one Text.
Citation has URI.
  Each Citation has at most one URI.
Citation has Authority Type.
  Each Citation has at most one Authority Type.
Citation has Retrieval Date.
  Each Citation has at most one Retrieval Date.
