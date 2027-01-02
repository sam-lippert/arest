import LambdaHost.Core.CallPlan
import LambdaHost.Core.NavPolicy
import LambdaHost.Core.Unknown

/-!
The relations a host operation addresses by a fixed key. Each entry specifies
the players the operation expects in primary reading order. The order of two
occurrences of a player is significant, as in the two Status roles below.

These are obligations on the design. They are supplied independently of the
declarations parsed by the census. A key denotes a relation, even if a Lean
definition holding that key has type String. The type of that definition
does not classify any of the relation's players.

Inline strings identify lookups in the named consumers. Keys provided by
optional application packages, the private schema encoding in Core.Root and
the intermediate relations in Core.StratQuery belong to other vocabularies.
Neither arbitrary application names nor the names of Lean helpers are taken
to be facts of the reviewed metamodel.
-/
namespace Core.DomainKeys

abbrev Signature := String × List String

/-- Primary words use Verbalization.BReading.words token spacing, including
the hyphen following the first word of a bound adjective. -/
abbrev Entry := String × List String × String

/-- The seed and the other structural relations in core.md. ConstraintSpan
is the objectification of “Constraint spans Role”. The alternate “Reading
has Role at Position” uses those roles of atPos in order 3, 1, 2. -/
def structureKeys : List Entry :=
  [(hasRole, ["Fact Type", "Role"], "Fact Type has Role"),
   (playedBy, ["Object Type", "Role"], "Object Type plays Role"),
   (atPos, ["Role", "Position", "Reading"], "Role has Position in Reading"),
   (hasReading, ["Fact Type", "Reading"], "Fact Type has Reading"),
   (isPrimary, ["Reading"], "Reading is primary"),
   (spans, ["Constraint", "Role"], "Constraint spans Role"),
   (classified, ["Constraint", "Constraint Type"], "Constraint is of Constraint Type"),
   (modality, ["Constraint", "Modality Type"], "Constraint has modality of Modality Type"),
   (Bootstrap.ftOrder, ["Fact Type", "Declaration Order"], "Fact Type has Declaration Order"),
   (Bootstrap.cOrder, ["Constraint", "Declaration Order"], "Constraint has Declaration Order"),
   (Bootstrap.textOf, ["Reading", "Text"], "Reading has Text"),
   (Bootstrap.uses, ["Reading", "Predicate"], "Reading is used by Predicate"),
   (Bootstrap.sub, ["Object Type", "Object Type"], "Object Type is subtype of Object Type"),
   (Bootstrap.descends, ["Object Type", "Object Type"], "Object Type descends from Object Type"),
   (Bootstrap.absorption, ["Fact Type", "Assimilation Absorption Choice"], "Fact Type has Assimilation Absorption Choice"),
   (Bootstrap.preferred, ["Subtype Fact"], "Subtype Fact provides preferred identifier"),
   (Bootstrap.refMode, ["Entity Type", "Reference Mode"], "Entity Type has Reference Mode"),
   (Bootstrap.identifiedBy, ["Entity Type", "Value Type"], "Entity Type is identified by Value Type"),
   (Bootstrap.independent, ["Object Type"], "Object Type is independent"),
   (Bootstrap.objectKind, ["Object Type", "Object Kind"], "Object Type is of Object Kind"),
   ("ObjectTypeIsDeclaredOpenWorld", ["Object Type"], "Object Type is declared open-world"),
   (Unknown.assumption, ["Object Type", "World Assumption"], "Object Type has World Assumption"),
   ("ConstraintHasText", ["Constraint", "Text"], "Constraint has Text"),
   (Bootstrap.impliesMandatory, ["Object Type", "Constraint"], "Object Type implies mandatory Constraint"),
   (Bootstrap.assertedAt, ["Fact Type", "Declaration Order"], "Fact Type is asserted at Declaration Order")]

/-- Implication, comparison and range reconstruction. The three inline
keys are the provenance populated by Bootstrap.Implication.provenance. -/
def implicationKeys : List Entry :=
  [(Bootstrap.mode, ["Fact Type", "Derivation Mode"], "Fact Type has Derivation Mode"),
   (Bootstrap.sequenceNo, ["Constraint Span", "Sequence Number"], "Constraint Span has Sequence Number"),
   (Bootstrap.spanPos, ["Constraint Span", "Position"], "Constraint Span has Position"),
   (Bootstrap.argLength, ["Set Comparison Constraint", "Argument Length"],
    "Set Comparison Constraint has Argument Length"),
   (Bootstrap.negated, ["Constraint Span"], "Constraint Span is negated"),
   (Bootstrap.hasRange, ["Constraint Span", "Value Range"], "Constraint Span has Value Range"),
   (Bootstrap.lower, ["Value Range", "Bound"], "Value Range has lower - Bound"),
   (Bootstrap.upper, ["Value Range", "Bound"], "Value Range has upper - Bound"),
   (Bootstrap.lexical, ["Bound", "Lexical Value"], "Bound has Lexical Value"),
   (Bootstrap.clusivity, ["Bound", "Clusivity"], "Bound has Clusivity"),
   (Bootstrap.visits, ["Constraint", "Fact Type", "Declaration Order"],
    "Constraint visits Fact Type at Declaration Order"),
   (Bootstrap.binds, ["Constraint", "Position", "Variable Number"],
    "Constraint binds Position to Variable Number"),
   (Bootstrap.comparesBy, ["Constraint", "Value Comparison Operator"],
    "Constraint compares by Value Comparison Operator"),
   ("DerivationRuleIsProvidedByConstraint", ["Derivation Rule", "Constraint"],
    "Derivation Rule is provided by Constraint"),
   ("DerivationRuleProducesFactType", ["Derivation Rule", "Fact Type"],
    "Derivation Rule produces Fact Type"),
   ("DerivationRuleHasAntecedentFactType", ["Derivation Rule", "Fact Type"],
    "Derivation Rule has antecedent Fact Type")]

/-- Role paths and aggregates in core.md. -/
def pathKeys : List Entry :=
  [(Bootstrap.occurs, ["Constraint", "Declaration Order"], "Constraint occurs at Declaration Order"),
   (Bootstrap.pathKind, ["Role Path", "Path Kind"], "Role Path has Path Kind"),
   (Bootstrap.pathName, ["Role Path", "Name"], "Role Path has Name"),
   (Bootstrap.pathOrder, ["Role Path", "Declaration Order"], "Role Path has Declaration Order"),
   (Bootstrap.within, ["Path Step", "Role Path"], "Path Step is in Role Path"),
   (Bootstrap.place, ["Path Step", "Position"], "Path Step has Position"),
   (Bootstrap.readsFt, ["Path Step", "Fact Type"], "Path Step reads Fact Type"),
   (Bootstrap.readsValues, ["Path Step", "Object Type"], "Path Step tests values of Object Type"),
   (Bootstrap.denies, ["Path Step"], "Path Step is negated"),
   (Bootstrap.compares, ["Path Step", "Value Comparison Operator"],
    "Path Step compares by Value Comparison Operator"),
   (Bootstrap.argument, ["Path Step", "Variable Number", "Position"],
    "Path Step binds Variable Number at Position"),
   (Bootstrap.constantValue, ["Path Step", "Lexical Value", "Position"],
    "Path Step takes Lexical Value at Position"),
   (Bootstrap.width, ["Path Step", "Arity"], "Path Step has Arity"),
   (Bootstrap.foldOp, ["Role Path", "Aggregate Operator"], "Role Path applies Aggregate Operator"),
   (Bootstrap.groupBy, ["Role Path", "Argument Length"], "Role Path groups by Argument Length"),
   (Bootstrap.foldAt, ["Role Path", "Position"], "Role Path folds into Position"),
   (Bootstrap.calculates, ["Role Path", "Implementation"], "Role Path calculates by Implementation"),
   (Bootstrap.rangeOrder, ["Value Range", "Declaration Order"], "Value Range has Declaration Order"),
   (Bootstrap.ranges, ["Object Type", "Value Range"], "Object Type has Value Range")]

/-- State and instance relations for Serve.machines, navigation, the walk
and the status fold. The current state of a machine and the status shown
for its governed instance have different first players. -/
def processKeys : List Entry :=
  [("StateMachineDefinitionIsForObjectType", ["State Machine Definition", "Object Type"],
    "State Machine Definition is for Object Type"),
   ("StatusIsInitialInStateMachineDefinition", ["Status", "State Machine Definition"],
    "Status is initial in State Machine Definition"),
   ("StatusIsTerminalInStateMachineDefinition", ["Status", "State Machine Definition"],
    "Status is terminal in State Machine Definition"),
   ("StatusIsDefinedInStateMachineDefinition", ["Status", "State Machine Definition"],
    "Status is defined in State Machine Definition"),
   ("StatusHasSubMachineStateMachineDefinition", ["Status", "State Machine Definition"],
    "Status has sub-machine State Machine Definition"),
   ("StatusIsLeafInitialInStateMachineDefinition", ["Status", "State Machine Definition"],
    "Status is leaf initial in State Machine Definition"),
   ("StatusEndsStateMachineDefinition", ["Status", "State Machine Definition"],
    "Status ends State Machine Definition"),
   ("TransitionExitsStatusInStateMachineDefinition", ["Transition", "Status", "State Machine Definition"],
    "Transition exits Status in State Machine Definition"),
   ("TransitionIsDefinedInStateMachineDefinition", ["Transition", "State Machine Definition"],
    "Transition is defined in State Machine Definition"),
   ("TransitionIsFromStatus", ["Transition", "Status"], "Transition is from Status"),
   ("TransitionIsToStatus", ["Transition", "Status"], "Transition is to Status"),
   ("TransitionIsTriggeredByEventType", ["Transition", "Event Type"],
    "Transition is triggered by Event Type"),
   (Serve.Guard.attaches, ["Guard", "Transition"], "Guard guards Transition"),
   (Serve.Guard.references, ["Guard", "Fact Type"], "Guard references Fact Type"),
   (Bootstrap.instances, ["Object Type Instance", "Object Type"],
    "Object Type Instance is instance of Object Type"),
   ("StateMachineIsCurrentlyInStatus", ["State Machine", "Status"], "State Machine is currently in Status"),
   ("ObjectTypeInstanceIsCurrentlyInStatus", ["Object Type Instance", "Status"],
    "Object Type Instance is currently in Status"),
   ("ObjectTypeInstanceHasPassedTransition", ["Object Type Instance", "Transition"],
    "Object Type Instance has passed Transition"),
   ("ObjectTypeInstanceMayTakeTransition", ["Object Type Instance", "Transition"],
    "Object Type Instance may take Transition")]

/-- Serve.NavPolicy and its navigation index probes. -/
def accessKeys : List Entry :=
  [(Serve.NavPolicy.auth, ["User"], "User is authenticated"),
   (Serve.NavPolicy.grants, ["User", "Permission", "Function"],
    "User is authorized for Permission on Function"),
   (Serve.NavPolicy.publicGrant, ["Object Type", "Permission"], "Object Type has Permission"),
   ("UserHasAccessRole", ["User", "Access Role"], "User has Access Role"),
   ("AccessRoleIsAuthorizedForPermissionOnFunction", ["Access Role", "Permission", "Function"],
    "Access Role is authorized for Permission on Function")]

/-- FieldDesign and SurfacePlan use the conceptual type for the portable
value representation and the format for refinements. A format can supply
its own JSON format independently of the underlying type. TableView names
the SQL type of a column by it, and a value is ordered as a number where
its type is in the numeric group. -/
def fieldKeys : List Entry :=
  [("ObjectTypeHasConceptualDataType", ["Object Type", "Conceptual Data Type"],
    "Object Type has Conceptual Data Type"),
   ("ConceptualDataTypeHasAbstractSQLType", ["Conceptual Data Type", "Abstract SQL Type"],
    "Conceptual Data Type has Abstract SQL Type"),
   ("ConceptualDataTypeIsInDataTypeGroup", ["Conceptual Data Type", "Data Type Group"],
    "Conceptual Data Type is in Data Type Group"),
   ("ObjectTypeHasFormat", ["Object Type", "Format"], "Object Type has Format"),
   ("FormatIsBuiltOnConceptualDataType", ["Format", "Conceptual Data Type"],
    "Format is built on Conceptual Data Type"),
   ("ConceptualDataTypeHasJSONType", ["Conceptual Data Type", "JSON Type"],
    "Conceptual Data Type has JSON Type"),
   ("ConceptualDataTypeHasJSONFormat", ["Conceptual Data Type", "JSON Format"],
    "Conceptual Data Type has JSON Format"),
   ("FormatHasJSONFormat", ["Format", "JSON Format"], "Format has JSON Format"),
   ("FormatHasPattern", ["Format", "Pattern"], "Format has Pattern")]

/-- Serve's orientation, tool descriptions and FORML tutor. -/
def agentKeys : List Entry :=
  [("DomainReachesDomain", ["Domain", "Domain"], "Domain reaches Domain"),
   ("FunctionBelongsToDomain", ["Function", "Domain"], "Function belongs to Domain"),
   ("FunctionHasDescription", ["Function", "Description"], "Function has Description"),
   ("FunctionAcceptsTypeExpression", ["Function", "Type Expression"], "Function accepts Type Expression"),
   ("FunctionYieldsTypeExpression", ["Function", "Type Expression"], "Function yields Type Expression"),
   ("ObjectTypeInstanceIsRequiredOrientation", ["Object Type Instance"],
    "Object Type Instance is required orientation"),
   ("VerbalizationPatternIsInPatternFamily", ["Verbalization Pattern", "Pattern Family"],
    "Verbalization Pattern is in Pattern Family"),
   ("VerbalizationPatternHasPatternForm", ["Verbalization Pattern", "Pattern Form"],
    "Verbalization Pattern has Pattern Form"),
   ("VerbalizationPatternHasPatternExample", ["Verbalization Pattern", "Pattern Example"],
    "Verbalization Pattern has Pattern Example"),
   ("VerbalizationPatternHasPatternNote", ["Verbalization Pattern", "Pattern Note"],
    "Verbalization Pattern has Pattern Note")]

/-- Which fact type's entered facts a compile carries to which other (Census.migrationsOf, Core.Migration). -/
def migrationKeys : List Entry :=
  [("MigrationHasFactTypeAsSource", ["Migration", "Fact Type"], "Migration has Fact Type as source"),
   ("MigrationProducesFactTypeAsTarget", ["Migration", "Fact Type"], "Migration produces Fact Type as target")]

/-- What the rules of a fact type that may be stated ask of a Proposition, and what they conclude of it (Core.Stated). -/
def statementKeys : List Entry :=
  [("PropositionIsOfFactType", ["Proposition", "Fact Type"], "Proposition is of Fact Type"),
   ("PropositionGivesValueForRole", ["Proposition", "Value", "Role"], "Proposition gives Value for Role"),
   ("PropositionIsOpenForRole", ["Proposition", "Role"], "Proposition is open for Role"),
   ("PropositionIsHeld", ["Proposition"], "Proposition is held"),
   ("PropositionIsContradictedAtRoleByValue", ["Proposition", "Role", "Value"],
    "Proposition is contradicted at Role by Value"),
   ("PropositionIsAnsweredByValueForRole", ["Proposition", "Value", "Role"],
    "Proposition is answered by Value for Role")]

/-- Calls.plan, the permission check in CallEffects and the source
compiler in Census. The position of JSON Path is specific to each reading. -/
def callKeys : List Entry :=
  [(Calls.owed, ["Predicate", "Object Type Instance"], "Predicate is owed for Object Type Instance"),
   (Calls.performed, ["Predicate", "Object Type Instance"],
    "Predicate is performed for Object Type Instance"),
   ("PredicateIsPerformedDuringTransition", ["Predicate", "Transition"], "Predicate is performed during Transition"),
   ("API", ["Fact Type", "Predicate"], "Fact Type is activated by Predicate"),
   ("APIAcceptsObjectTypeAsParameter", ["API", "Object Type"], "API accepts Object Type as parameter"),
   ("EventTypeCanBeCreatedByPredicate", ["Event Type", "Predicate"],
    "Event Type can be created by Predicate"),
   ("FunctionHasCallbackURI", ["Function", "URI"], "Function has callback - URI"),
   ("FunctionIsCalledWithHTTPMethod", ["Function", "HTTP Method"], "Function is called with HTTP Method"),
   ("FunctionIsIdempotent", ["Function"], "Function is idempotent"),
   ("FunctionIsReadAgainUntilItsAnswerYields", ["Function"], "Function is read again until its answer yields"),
   ("FunctionIsBackedByFederation", ["Function", "Federation"], "Function is backed by Federation"),
   ("FunctionHasDefinitionOrigin", ["Function", "Definition Origin"], "Function has Definition Origin"),
   ("FunctionReachesItsSubjectThroughFactType", ["Function", "Fact Type"],
    "Function reaches its subject through Fact Type"),
   ("FunctionYieldsRoleFromJSONPath", ["Function", "Role", "JSON Path"], "Function yields Role from JSON Path"),
   ("FunctionSendsRoleToJSONPath", ["Function", "Role", "JSON Path"], "Function sends Role to JSON Path"),
   ("FunctionListsFactTypeAtJSONPath", ["Function", "Fact Type", "JSON Path"],
    "Function lists Fact Type at JSON Path"),
   ("FunctionOrdersJSONPathByFactType", ["Function", "JSON Path", "Fact Type"],
    "Function orders JSON Path by Fact Type"),
   ("FunctionFillsJSONPathWithBodyTemplate", ["Function", "JSON Path", "Body Template"],
    "Function fills JSON Path with Body Template"),
   ("FunctionFillsJSONPathWithBodyNumber", ["Function", "JSON Path", "Body Number"],
    "Function fills JSON Path with Body Number"),
   ("FunctionFillsJSONPathWithBodyTruthValue", ["Function", "JSON Path", "Body Truth Value"],
    "Function fills JSON Path with Body Truth Value"),
   ("FunctionAssertsFactTypeOnSuccess", ["Function", "Fact Type"], "Function asserts Fact Type on success"),
   ("FunctionSendsRoleToHeader", ["Function", "Role", "Header"], "Function sends Role to Header"),
   ("FunctionSendsRoleToQueryParameter", ["Function", "Role", "Query Parameter"],
    "Function sends Role to Query Parameter"),
   ("FunctionHasQueryParameterWithParameterValue", ["Function", "Query Parameter", "Parameter Value"],
    "Function has Query Parameter with Parameter Value"),
   ("FunctionSendsQueryText", ["Function", "Query Text"], "Function sends Query Text"),
   ("FunctionReadsRowsAtJSONPath", ["Function", "JSON Path"], "Function reads rows at JSON Path"),
   ("FunctionReadsRowsWhereJSONPathEqualsConditionValue", ["Function", "JSON Path", "Condition Value"],
    "Function reads rows where JSON Path equals Condition Value"),
   ("FunctionPagesWhileJSONPath", ["Function", "JSON Path"], "Function pages while JSON Path"),
   ("FunctionPagesByQueryParameter", ["Function", "Query Parameter"], "Function pages by Query Parameter"),
   ("FunctionPagesFromJSONPath", ["Function", "JSON Path"], "Function pages from JSON Path")]

/-- The federation, response and storage plans in Census, Fed, Rest and
CallPlan. DomainConnectsToFederation itself plays a role in two readings. -/
def federationKeys : List Entry :=
  [("SourceHasURL", ["Source", "URL"], "Source has URL"),
   ("SourceUsesConnector", ["Source", "Connector"], "Source uses Connector"),
   ("SourceIsReadWhileFactTypeHolds", ["Source", "Fact Type"], "Source is read while Fact Type holds"),
   ("ConnectorFetchesWithFetcher", ["Connector", "Fetcher"], "Connector fetches with Fetcher"),
   ("DomainConnectsToFederation", ["Domain", "Federation"], "Domain connects to Federation"),
   ("DomainConnectsToFederationHasSendMode", ["DomainConnectsToFederation", "Send Mode"],
    "DomainConnectsToFederation has Send Mode"),
   ("DomainConnectsToFederationCarriesSecretReference", ["DomainConnectsToFederation", "Secret Reference"],
    "DomainConnectsToFederation carries Secret Reference"),
   ("FederationHasURL", ["Federation", "URL"], "Federation has URL"),
   ("FederationHasHeaderWithHeaderValue", ["Federation", "Header", "Header Value"],
    "Federation has Header with Header Value"),
   ("FederationAuthenticatesWithHeader", ["Federation", "Header"], "Federation authenticates with Header"),
   ("FederationHasCredentialEncoding", ["Federation", "Credential Encoding"],
    "Federation has Credential Encoding"),
   ("FederationSpeaksRESTDialect", ["Federation", "REST Dialect"], "Federation speaks REST Dialect"),
   ("ObjectTypeIsBackedByFederation", ["Object Type", "Federation"], "Object Type is backed by Federation"),
   ("SourceIsForAnAnswerAlone", ["Source"], "Source is for an answer alone"),
   ("FactTypeIsForACallAlone", ["Fact Type"], "Fact Type is for a call alone"),
   ("ObjectTypeHasURI", ["Object Type", "URI"], "Object Type has URI"),
   ("ObjectTypeIsIdentifiedAtJSONPath", ["Object Type", "JSON Path"],
    "Object Type is identified at JSON Path"),
   ("ObjectTypeIsStoredThroughFunction", ["Object Type", "Function"],
    "Object Type is stored through Function"),
   ("FactTypeIsFederatedAtJSONPath", ["Fact Type", "JSON Path"], "Fact Type is federated at JSON Path"),
   ("FactTypeIsWrittenThroughFilter", ["Fact Type", "Filter"], "Fact Type is written through Filter"),
   ("ResponseAnswersFunction", ["Response", "Function"], "Response answers Function"),
   ("ResponseIsFromURL", ["Response", "URL"], "Response is from URL"),
   ("ResponseHasHTTPStatusCode", ["Response", "HTTP Status Code"], "Response has HTTP Status Code"),
   ("ResponseOccurredAtTimestamp", ["Response", "Timestamp"], "Response occurred at Timestamp")]

/-- The repeated Status example in CsdpTests and the timestamp comparison
in EmitTests exercise actual readings of state.md and outcomes.md. -/
def examples : List Entry :=
  [("StatusLeadsToStatusInStateMachineDefinition", ["Status", "Status", "State Machine Definition"],
    "Status leads to Status in State Machine Definition"),
   ("ViolationOccurredAtTimestamp", ["Violation", "Timestamp"], "Violation occurred at Timestamp"),
   ("FailureOccurredAtTimestamp", ["Failure", "Timestamp"], "Failure occurred at Timestamp"),
   ("FailureOccurredRightAfterViolation", ["Failure", "Violation"],
    "Failure occurred right after Violation")]

def publicationKeys : List Entry :=
  [("FunctionAcceptsInputForFactType", ["Function", "Fact Type"], "Function accepts input for Fact Type"),
   ("FunctionAcceptsInputForEntityType", ["Function", "Entity Type"], "Function accepts input for Entity Type"),
   ("FunctionPermitsAnonymousAccessByDefault", ["Function"], "Function permits anonymous access by default"),
   ("FunctionCanCommitLocally", ["Function"], "Function can commit locally"),
   ("DerivationRuleHasText", ["Derivation Rule", "Text"], "Derivation Rule has Text"),
   ("ObjectTypeObjectifiesFactType", ["Object Type", "Fact Type"], "Object Type objectifies Fact Type")]

def entries : List Entry :=
  structureKeys ++ implicationKeys ++ pathKeys ++ processKeys ++ accessKeys ++
  fieldKeys ++ agentKeys ++ migrationKeys ++ statementKeys ++ callKeys ++ federationKeys ++ publicationKeys

def required : List Signature := entries.map fun (k, ns, _) => (k, ns)
def readings : List (String × String) := entries.map fun (k, _, r) => (k, r)
def exampleKeys : List Signature := examples.map fun (k, ns, _) => (k, ns)

#guard required.length == 171
#guard exampleKeys.length == 4
#guard ((required ++ exampleKeys).map Prod.fst).eraseDups.length == required.length + exampleKeys.length

end Core.DomainKeys
