import LambdaHost.Core.CallSpec

namespace Core.Calls

abbrev Rows := String → List (List String)

/-- The forms of a written reading, including the spaces between its words. -/
def wordsOf (rd : String × List String × String) : String :=
  " ".intercalate ((rd.1 :: rd.2.1 ++ [rd.2.2]).filter (· != ""))

/-- A physical read and its arity come from the same plan as app:load. Every reading
of a fact type names the same plan. Ambiguous text cannot choose between plans. -/
def model (A : Serve.App) (plans : List Obj) (schema : Option Schema := none)
    (aliases : List (String × String) := []) (numbers : String → Bool := fun _ => false) : Model :=
  let wording (k : String) := (A.says.rd.find? (·.1 == k)).map fun (_, h, ms, t, _) => (h, ms, t)
  let readings := (A.says.rd.map fun (k, h, ms, t, _) => (wordsOf (h, ms, t), k)) ++ aliases
  let name (s : String) : Option String := do
    if A.names.contains s then return s
    let [k] := ((readings.filter (·.1 == s)).map Prod.snd).eraseDups | none
    guard (A.names.contains k)
    return k
  let read (k : String) := do
    let (_, ns) ← A.fts.find? (·.1 == k)
    let sql ← plans.findSome? fun r => match r with
      | .q (.a n :: .a stmt :: _) => if k == n then some stmt else none
      | _ => none
    return (sql, ns.length)
  let roles := schema.map fun s => s.fts.flatMap fun f =>
    f.roles.mapIdx fun i p => (p.1, f.name, i)
  let entered := A.enters.map (·.ft)
  let concluded := Std.HashSet.ofList ((ruleHeads A.S.lv).filter (!entered.contains ·))
  let counted := fun k => ((A.fts.lookup k).bind (·[1]?)).any numbers
  { name, read, wording, roles, closed := concluded.contains, counted }

/-- Resolve the identity against the reconstructed primary reading, even if the call
names an alternate. Only standalone packages use the one-based suffix convention. -/
def roleOf (m : Model) (r : String) : Option (String × Nat) := do
  if let some roles := m.roles then
    let [(_, k, i)] := roles.filter (·.1 == r) | none
    let (_, n) ← m.read k
    guard (i < n)
    return (k, i)
  let parts := r.splitOn "."
  let k ← m.name (".".intercalate parts.dropLast)
  let (_, n) ← m.read k
  let p ← parts.getLast?.bind String.toNat?
  if 0 < p && p ≤ n then some (k, p - 1) else none

/-- A mapping with both a fact type and a role must name the role's owner. -/
def boundRole (m : Model) (ft role : String) : Option (String × Nat) := do
  let (k, i) ← roleOf m role
  guard (m.name ft == some k)
  return (k, i)

/-- The declarations of one Function. Missing bindings stay refusals, so an incomplete declaration
cannot silently become a different request. -/
def plan (m : Model) (rows : Rows) (U : List (String × List Nat)) (own : Spec → List (String × Nat))
    (fn fed conn : String) : Spec := Id.run do
  let about (k a : String) := (rows k).filterMap fun r => if r.head? == some a then some r.tail else none
  let fields (k : String) := about k fn
  let one (k a : String) := (about k a).head?.bind List.head?
  let pairs (k a : String) := (about k a).filterMap fun r => match r with
    | [v, w] => some (v, w)
    | _ => none
  let url := (one "FederationHasURL" fed).getD ""
  let uri := (one "FunctionHasCallbackURI" fn).getD ""
  let address := if uri.startsWith "https://" || uri.startsWith "http://" then uri else
    (if url.endsWith "/" && uri.startsWith "/" then String.ofList url.toList.dropLast else url) ++ uri
  let method := (one "FunctionIsCalledWithHTTPMethod" fn).getD ""
  let mut missing : Array String := #[]
  if method.isEmpty then missing := missing.push "HTTP Method"
  if !(address.startsWith "http://" || address.startsWith "https://") then missing := missing.push "URL"
  let mut via := none
  if let some r := one "FunctionReachesItsSubjectThroughFactType" fn then
    via := do
      let k ← m.name r
      let (_, 2) ← m.read k | none
      if U.contains (k, [0]) then some (k, 0)
      else if U.contains (k, [1]) then some (k, 1) else none
    if via.isNone then missing := missing.push r
  let mut sends := #[]
  let mut ys := #[]
  for (declaration, toBody) in [("FunctionSendsFactTypeWithRoleToJSONPath", true),
      ("FunctionYieldsFactTypeWithRoleFromJSONPath", false)] do
    for r in fields declaration do
      if let [ft, role, path] := r then
        match boundRole m ft role with
        | some (k, j) =>
          if path.isEmpty then missing := missing.push role
          else if toBody then sends := sends.push (k, j, path)
          else ys := ys.push (k, j, path)
        | none => missing := missing.push role
  let mut yields := #[]
  for k in (ys.toList.map (·.1)).eraseDups do
    if let some (_, n) := m.read k then
      let paths := (List.range n).map fun j =>
        ((ys.find? fun a => a.1 == k && a.2.1 == j).map (·.2.2)).getD ""
      if (paths.filter String.isEmpty).length > 1 then missing := missing.push k
      yields := yields.push (k, paths)
  let mut queryRoles := #[]
  let mut headerRoles := #[]
  for (declaration, isQuery) in [("FunctionSendsRoleToQueryParameter", true), ("FunctionSendsRoleToHeader", false)] do
    for (role, path) in pairs declaration fn do
      match roleOf m role with
      | some (k, j) =>
        if isQuery then queryRoles := queryRoles.push (k, j, path)
        else headerRoles := headerRoles.push (k, j, path)
      | none => missing := missing.push role
  let mut lists := #[]
  let mut orders := #[]
  for (ft, path) in pairs "FunctionListsFactTypeAtJSONPath" fn do
    match m.name ft with
    | some k => lists := lists.push (k, path)
    | none => missing := missing.push ft
  for (path, ft) in pairs "FunctionOrdersJSONPathByFactType" fn do
    match m.name ft with
    | some k => orders := orders.push (path, k)
    | none => missing := missing.push ft
  let mut success := #[]
  for r in fields "FunctionAssertsFactTypeOnSuccess" do
    if let [ft] := r then
      match m.name ft with
      | some k =>
        if let some (_, n) := m.read k then
          if n == 1 || n == 2 then success := success.push (k, n)
          else missing := missing.push ft
      | none => missing := missing.push ft
  let base : Fed.Spec := {
    src := fn, fn, fetcher := "fetch", conn, address, method,
    registered := one "FunctionHasDefinitionOrigin" "fetch" == some "registered",
    params := pairs "FunctionHasQueryParameterWithParameterValue" fn,
    headers := pairs "FederationHasHeaderWithHeaderValue" fed,
    body := one "FunctionSendsQueryText" fn, yields := yields.toList,
    cred := match one "FederationAuthenticatesWithHeader" fed with
      | some h => [h, (one "FederationHasCredentialEncoding" fed).getD ""]
      | none => [] }
  let spec : Spec := {
    base, federation := fed, via, sends := sends.toList, queryRoles := queryRoles.toList,
    headerRoles := headerRoles.toList, lists := lists.toList, orders := orders.toList,
    fills := pairs "FunctionFillsJSONPathWithBodyTemplate" fn,
    numbers := pairs "FunctionFillsJSONPathWithBodyNumber" fn,
    truths := pairs "FunctionFillsJSONPathWithBodyTruthValue" fn,
    success := success.toList, reread := !(fields "FunctionIsReadAgainUntilItsAnswerYields").isEmpty, missing := missing.toList }
  return { spec with own := own spec }

def owed := Serve.owed
def performed := Serve.performed

/-- What a fact calls: each Predicate that its fact type is activated by, for the player of each role of an object type,
or of one below it, that their API accepts as a parameter. The API is named by the two, as the objectified fact is, and
one that accepts none is called for nothing. -/
def activations (rows : Rows) (A : Serve.App) : List (String × Nat × String) :=
  if !A.enters.any (·.ft == owed) || !A.names.contains performed then [] else
  (rows "API").eraseDups.flatMap fun r => match r with
    | [k, p] =>
      let takes := (rows "APIAcceptsObjectTypeAsParameter").filterMap fun r => match r with
        | [a, t] => if a == k ++ "." ++ p then some t else none
        | _ => none
      ((A.fts.lookup k).getD []).zipIdx.filterMap fun (t, i) =>
        if (t :: (A.up.lookup t).getD []).any takes.contains then some (k, i, p) else none
    | _ => []

/-- The connection belongs to the Function's domain. A Function of no domain, or of one that does not connect to the
Federation, can use the only connection to it: a library's readings declare an object type in a domain of their own,
and the store that reads them connects in its own. Never choose one of several by enumeration order. -/
def connection (rows : Rows) (fn fed : String) : Option String := do
  let ds := (rows "FunctionBelongsToDomain").filterMap fun r =>
    if r.head? == some fn then r[1]? else none
  let cs : List String := (rows "DomainConnectsToFederation").filterMap fun r => match r with
    | [d, f] => if f == fed then some (d ++ "." ++ f) else none
    | _ => none
  let ids := (rows "DomainConnectsToFederationHasSendMode" ++
    rows "DomainConnectsToFederationCarriesSecretReference").filterMap (·.head?)
  let candidates := (if !cs.isEmpty then cs else ids.filter (·.endsWith ("." ++ fed))).eraseDups
  let own := candidates.filter fun c => ds.any fun d => c == d ++ "." ++ fed
  let [c] := (if own.isEmpty then candidates else own) | none
  return c

/-- Two domains connect to inbox and one to depot: a Function takes its own domain's connection, and the only one to a
Federation where its domain has none or it has no domain. -/
private def connectionRows : Rows := fun k => match k with
  | "FunctionBelongsToDomain" => [["read a", "trial"], ["read b", "library"]]
  | "DomainConnectsToFederation" => [["trial", "inbox"], ["standby", "inbox"], ["trial", "depot"]]
  | _ => []
#guard connection connectionRows "read a" "inbox" == some "trial.inbox"
#guard connection connectionRows "read b" "inbox" == none
#guard connection connectionRows "read c" "inbox" == none
#guard connection connectionRows "read b" "depot" == some "trial.depot"
#guard connection connectionRows "read c" "depot" == some "trial.depot"

/-- The object types that a Function is called about: those whose machine has a Transition that performs it, and those
that an API of its takes as a parameter. -/
def subjects (rows : Rows) (fn : String) : List String :=
  let at_ (k : String) (a : String) := (rows k).filterMap fun r => match r with
    | [x, y] => if x == a then some y else none
    | _ => none
  let moved := (at_ "PredicateIsPerformedDuringTransition" fn).flatMap fun t =>
    (at_ "TransitionIsDefinedInStateMachineDefinition" t).flatMap (at_ "StateMachineDefinitionIsForObjectType")
  let taken := (rows "APIAcceptsObjectTypeAsParameter").filterMap fun r => match r with
    | [a, t] => if a.endsWith ("." ++ fn) then some t else none
    | _ => none
  (moved ++ taken).eraseDups

/-- The object types of what a call is about: the subject's own, or where it is reached through a fact, that of the
fact's other role. -/
def aboutOf (A : Serve.App) (types : List String) (s : Spec) : List String :=
  match s.via with
  | some (k, i) => (((A.fts.lookup k).getD [])[1 - i]?).toList
  | none => types

/-- Of the two roles of a binary, the one sent is the subject's own where the type that the call is about can play it and
cannot play the other. Where it can play both, the value is that of the other role. -/
def ownRoles (A : Serve.App) (types : List String) (s : Spec) : List (String × Nat) :=
  let players (k : String) := (A.fts.lookup k).getD []
  let above (t : String) := t :: (A.up.lookup t).getD []
  let about := aboutOf A types s
  let plays (k : String) (i : Nat) := (players k)[i]?.any fun p =>
    about.any fun t => (above t).contains p || (above p).contains t
  ((s.sends ++ s.queryRoles ++ s.headerRoles).map fun x => (x.1, x.2.1)).eraseDups.filter fun (k, i) =>
    (players k).length == 2 && plays k i && !plays k (1 - i)

def plans (m : Model) (rows : Rows) (A : Serve.App) : List Spec :=
  if !A.names.contains owed || !A.names.contains performed then [] else
  (rows "FunctionIsBackedByFederation").eraseDups.filterMap fun r => do
    let [fn, fed] := r | none
    let c ← connection rows fn fed
    return plan m rows A.S.ucs (ownRoles A (subjects rows fn)) fn fed c

end Core.Calls
