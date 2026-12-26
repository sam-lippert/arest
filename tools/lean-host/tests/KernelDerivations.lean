import KernelTable
import LambdaHost.Core.KernelRecipes
import Lean.Data.Json

/-!
The input JSON is the same as kernel-boot. Expected signatures and all
precomputed rule tables are excluded from the input of the compiler.
-/
namespace KernelDerivations
open Core Core.Join Core.KernelRecipes

open KernelTable (defs)

private def ask (k : String) (arg : V) : IO V :=
  IO.ofExcept (Mu.evPure defs givenFuel (.s k) arg)

private def tuple (xs : List String) := V.q (xs.toArray.map V.s)

private def query (d : V) (op : String) (args : List String) :=
  ask "k:rho" (.q #[tuple args, .q #[.s op, d]])

private def rows (label : String) (got : V) (want : List (List String)) : IO Unit := do
  let .q vs := got | throw (IO.userError s!"{label} missing result {(Mu.showV got).take 60}")
  unless vs.toList.isPerm (want.eraseDups.map tuple) do
    throw (IO.userError s!"{label} got {(Mu.showV got).take 250}, expected {repr want}")

-- Use ordinary role identifiers so a witness of a constraint span
-- round-trips through the kernel's reflected role slots unchanged.
private def witness (l : Leg) : Fact :=
  (l.ft,l.args.map fun | .val v => v | .var i => "test." ++ toString (i + 1))

/-- Each recovered clause gets independent inputs. The first witness
satisfies it. Removing a positive leg or supplying a negated witness
eliminates its answer. A rule maintained by the transition step is still
tested through the evaluator but cannot be installed as a read head. -/
private def exercise (reserved : List String) (r : JRule) : IO Unit := do
  let path ← IO.ofExcept (compileRecipe defs r)
  let input ← IO.ofExcept (clause r none (.q #[]))
  let plan : Plan := { groups := [⟨r.head, "full", [input], []⟩] }
  let yes := (r.legs.filter (!·.neg)).map witness
  let no := match r.legs.find? (·.neg) with
    | some l => witness l :: yes
    | none => yes.drop 1
  for (p,success) in [(yes,true),(no,false)] do
    let want := (Join.derive p r).map Prod.snd
    unless !want.isEmpty == success do throw (IO.userError s!"bad witness for {r.head}")
    let d ← if reserved.contains r.head then ask "k:boot" (.q #[.q #[.s "CELL",.s "state:fts",descriptors p]])
      else IO.ofExcept (plan.boot defs p)
    let actual ← if reserved.contains r.head then
        ask "k:rp_eval" (.q #[path,.q #[.q #[],d]])
      else query d "rows" [r.head]
    rows r.head actual want

private def fragments : IO Unit := do
  let r : JRule := ⟨"Visible", [.var 1, .val "ready", .var 1],
    [⟨"Seen", [.var 1,.var 1,.val "online"], false⟩,⟨"Closed",[.var 1,.var 2],true⟩],[]⟩
  let p : List Fact := [("Seen",["a","a","online"]), ("Seen",["a","a","online"]),
    ("Seen",["b","b","offline"]), ("Seen",["c","a","online"]),
    ("Seen",["d","d","online"]), ("Closed",["d","other"])]
  let plan : Plan := { groups := [⟨r.head, "full", [← IO.ofExcept (clause r none (.q #[]))], []⟩] }
  let d ← IO.ofExcept (plan.boot defs p)
  rows "repeated variable, constants, anti-join" (← query d "rows" [r.head]) [["a","ready","a"]]
  if let .ok _ := compileRecipe defs {r with out := [.var 2]} then throw (IO.userError "negative variable escaped")
  let missing ← IO.ofExcept (clause {r with out := [.var 2]} none (.q #[]))
  let broken := {plan with groups := [⟨r.head,"full",[missing],[]⟩]}
  if let .ok _ := broken.boot defs p then throw (IO.userError "kernel omitted an unread recipe without refusal")

private def counts : IO Unit := do
  let args := [Arg.var 1, .var 2, .var 3]
  let join : JRule := ⟨"Count",args,[⟨"Seen",args,false⟩],[]⟩
  let a : Agg.ARule := ⟨"Count",join,1,1,.count⟩
  let p : List Fact := [("Seen",["01","a","x"]), ("Seen",["01","a","x"]),
    ("Seen",["01","a","y"]), ("Seen",["1","a","z"]), ("Seen",["1","b","t"])]
  -- MAP without a placement renders an empty relation. Only the arity
  -- matters for inspecting the generated SQL, no store is opened.
  let sqlDB := V.q #[.q #[.s "CELL",.s "MAP",.q #[.q #[],.q #[],.q #[]]],
    .q #[.s "CELL",.s "ROLES",.q #[tuple ["x","Seen"],tuple ["y","Seen"],tuple ["z","Seen"]]],
    .q #[.s "CELL",.s "RULES",.q #[]]]
  let sql (path : V) : IO String := do
    let .s stmt ← ask "k:rq" (.q #[path,sqlDB]) | throw (IO.userError "expected SQL")
    return stmt
  for (n,pos) in [(0,0),(1,0),(1,1),(2,1),(2,2)] do
    let fold := {a with nkey := n, pos := pos}
    let path ← IO.ofExcept (compileAggregate defs fold)
    let stmt ← sql path
    unless stmt.contains "CAST(count(*) AS TEXT)" && stmt.contains "GROUP BY" do
      throw (IO.userError s!"incorrect count representation in SQL {stmt}")
    let plan : Plan := { groups := [⟨fold.head,"full",[← IO.ofExcept (do clause join none (← foldData fold))],["Seen"]⟩] }
    for source in [p,p.reverse,[]] do
      let d ← IO.ofExcept (plan.boot defs source)
      unless fold.answers source do throw (IO.userError "count did not produce a numeral")
      rows s!"count {n}/{pos}" (← query d "rows" [fold.head]) ((fold.derive source).map Prod.snd)
  for invalid in [{a with op := .sum},{a with nkey := 3},{a with pos := 2}] do
    if let .ok _ := compileAggregate defs invalid then throw (IO.userError "unsupported fold admitted")
  let legacy := V.q #[.s "count",.s "Seen",.n 1]
  let old ← ask "k:boot" (.q #[.q #[.s "CELL",.s "state:fts",descriptors p],
    .q #[.s "CELL",.s "state:rpaths",.q #[.q #[.s "Count", .q #[legacy]]]]])
  let .q results ← query old "rows" ["Count"]
    | throw (IO.userError "missing numeric count")
  unless results.toList.isPerm [V.q #[.s "01",.n 2],V.q #[.s "1",.n 2]] &&
      (← sql legacy).contains "count(*) AS c2" do throw (IO.userError "legacy count changed")
  for n in ([0,1,10,1000000000000005,9223372036854775807] : List Nat) do
    let .s str ← ask "k:txt" (.n n) | throw (IO.userError "expected text for count")
    unless str == toString n do throw (IO.userError s!"inexact count {n} → {str}")

/-- Cache the distinct join rows once. ARule.derive recomputes these for
every key, which is expensive on the full set of declarations. -/
private def recoveredCounts (d : V) (p : List Fact) (s : CSchema) : IO Unit := do
  let folds := s.aggs.filter fun a => (foldData a).isOk
  unless (folds.map (·.head)).isPerm ["FactTypeHasArity","ConstraintHasSpanSize"] do
    throw (IO.userError "reviewed aggregate heads changed")
  let mut source := p
  for a in folds do
    let bindings := a.rows p
    let mut expected := []
    for k in (bindings.map (·.take a.nkey)).eraseDups do
      let vals := (bindings.filter fun r => k == r.take a.nkey).filterMap (·[a.nkey]?)
      let some (.a str) := evF a.fold (.q (vals.map .a)) | throw (IO.userError "unanswered fold")
      expected := a.place k str :: expected
    if expected.isEmpty then throw (IO.userError s!"no groups for {a.head}")
    rows a.head (← query d "rows" [a.head]) expected
    source := (expected.map (a.head,·)) ++ source
    IO.println s!"{a.head} returned {expected.length} counts"
  for head in ["ConstraintIsSimple","RoleIsFunctional","RoleIsMandatory"] do
    let rules := s.rules.filter (·.head == head)
    let deps := rules.flatMap fun r => r.legs.map (·.ft)
    let inputs := source.filter (deps.contains ·.fst)
    let facts := rules.flatMap (Join.derive inputs)
    if facts.isEmpty then throw (IO.userError s!"no witnesses for {head}")
    rows head (← query d "rows" [head]) (facts.map Prod.snd)
    source := facts ++ source
    IO.println s!"{head} returned {facts.eraseDups.length} derived facts"

private def dispatch (plan : Plan) (p : List Fact) (schema : Option CSchema := none) : IO Unit := do
  let heads := plan.recipes.map (·.head)
  let d ← IO.ofExcept (plan.boot defs p)
  let .q installed ← ask "k:cell" (.q #[.s "RULES",d]) | throw (IO.userError "missing RULES cell")
  let actual := installed.toList.filterMap fun
    | .q #[.s head, .q #[.s "k:rule_rp", _]] => some head
    | _ => none
  unless actual.isPerm heads do
    throw (IO.userError s!"installed heads differ, missing {heads.filter (!actual.contains ·)}, extra {actual.filter (!heads.contains ·)}")
  if let some s := schema then recoveredCounts d p s
  let reaches := "JSPackageReachesJSPackage"
  rows "multiple paths" (← query d "rows" [reaches]) [["a","b"],["b","c"],["a","c"]]
  unless Mu.veq (← query d "member" [reaches,"a","c"]) Mu.T &&
      Mu.veq (← query d "member" [reaches,"c","a"]) Mu.F do
    throw (IO.userError "recursive reachability")
  rows "subtraction" (← query d "rows" ["OperationAwaitsADriver"]) [["pending"]]
  rows "entered and derived permissions" (← query d "rows" ["UserIsAuthorizedForPermissionOnFunction"])
    [["casey","read","orders"],["alex","write","orders"]]
  match Mu.evPure (defs.erase "k:rule_rp") givenFuel (.s "k:rho")
      (.q #[tuple [reaches],.q #[.s "rows",d]]) with
  | .error msg => unless msg.startsWith "unresolved atom: k:rule_rp" do throw (IO.userError msg)
  | .ok _ => throw (IO.userError "read bypassed the recipe evaluator")

/-- Use the recovered metamodel's own Fact as an application subject. Its
guard needs a derived function witness, not just the triggering fact.
The caller also supplies stale outputs, which must not survive replay. -/
private def machine (p : List Fact) : IO Unit := do
  let design : List Fact := [
    ("StateMachineDefinitionIsForObjectType",["review","Fact"]),
    ("StatusIsInitialInStateMachineDefinition",["pending","review"]),
    ("TransitionIsDefinedInStateMachineDefinition",["accept","review"]),
    ("TransitionIsFromStatus",["accept","pending"]),
    ("TransitionIsToStatus",["accept","accepted"]),
    ("TransitionIsTriggeredByEventType",["accept","Fact is completed"]),
    ("GuardGuardsTransition",["identified","accept"]),
    ("GuardReferencesFactType",["identified","FactIsOfFunction"])]
  let evidence : Fact := ("FactIsOfFactType",["ready","input"])
  let facts : List Fact := [evidence,
    ("FactIsCompleted",["ready"]),("FactIsCompleted",["waiting"]),
    ("FactIsOfFunction",["waiting","forged"]),
    ("ObjectTypeInstanceIsCurrentlyInStatus",["waiting","accepted"]),
    ("ObjectTypeInstanceHasPassedTransition",["waiting","accept"]),
    ("PredicateIsPerformedDuringTransition",["report","accept"]),
    ("FunctionBelongsToDomain",["input","example"]),
    ("EventIsOfEventType",["entered","other"]),
    ("DerivationRuleIsProvidedByConstraint",["r","c"]),
    ("DerivationRuleProducesFactType",["r","output"]),
    ("DerivationRuleHasAntecedentFactType",["r","input"]),
    ("StateMachineIsForObjectTypeInstance",["fresh-machine","fresh"]),
    ("StateMachineIsForObjectTypeInstance",["moved-machine","moved"]),
    ("FactIsExample",["fresh"]),("FactIsExample",["moved"]),
    ("EventCausedTransitionInStateMachine",["event","accept","moved-machine"]),
    ("StateMachineIsCurrentlyInStatus",["moved-machine","accepted"]),
    ("ObjectTypeIsDeclaredOpenWorld",["remote"]),
    ("ObjectTypeIsBackedByFederation",["local","cache"]),
    (Bootstrap.instances,["local","Object Type"]),(Bootstrap.instances,["remote","Object Type"]),
    (Bootstrap.instances,["Fact","Object Type"]),(Bootstrap.instances,["Connector","Object Type"]),
    (Bootstrap.instances,["Fetcher","Object Type"]),(Bootstrap.instances,["local-source","Connector"]),
    (Bootstrap.instances,["reader","Fetcher"]),
    ("FunctionIsBackedByFederation",["local-source","cache"]),
    ("ConnectorFetchesWithFetcher",["local-source","reader"]),
    ("FunctionHasDefinitionOrigin",["reader","compiled"]),
    ("MigrationApplicationHasFactAsSource",["2","ready"]),
    ("MigrationApplicationHasFactAsSource",["10","ready"]),
    ("MigrationApplicationHasMigration",["2","M"]),
    ("MigrationApplicationHasMigration",["10","M"]),
    ("MigrationProducesFactTypeAsTarget",["M","out"])]
  let plan ← IO.ofExcept (forPopulation defs (design ++ p))
  -- The compiled plan needs its lexical witnesses, not a second copy
  -- of the unrelated declaration rows in this focused population.
  let constants := p.filter fun (k,vs) => plan.literals.any fun (_,src,v) =>
    k == src && vs[1]? == some v
  let input := design ++ constants ++ facts
  let d ← IO.ofExcept (plan.boot defs input)
  let check (ft : String) (want : List (List String)) := do
    rows ft (← query d "rows" [ft]) want
  check "ObjectTypeHasWorldAssumption"
    [["remote","open"],["local","closed"],["Fact","closed"],["Connector","closed"],["Fetcher","closed"]]
  check "MigrationApplicationDoublesMigrationApplication" [["2","10"]]
  check "FactIsOfFunction" [["ready","input"]]
  check "EventIsOfEventType" [["ready","input"],["entered","other"]]
  check "FactIsInConsequentFactType" [["ready","output"]]
  check "FactBelongsToDomain" [["ready","example"]]
  check "StateMachineIsCurrentlyInStatus" [["fresh-machine","pending"],["moved-machine","accepted"]]
  check "ObjectTypeInstanceHasPassedTransition" [["ready","accept"]]
  check "ObjectTypeInstanceIsCurrentlyInStatus"
    [["ready","accepted"],["waiting","pending"],["fresh","pending"],["moved","accepted"]]
  check "ObjectTypeInstanceMayTakeTransition" [["waiting","accept"],["fresh","accept"]]
  check "ObjectTypeInstanceMayReachStatus" [["waiting","accepted"],["fresh","accepted"]]
  check "PredicateIsOwedForObjectTypeInstance" [["report","ready"]]
  unless Mu.veq (← query d "member" ["ObjectTypeInstanceIsCurrentlyInStatus","ready","accepted"]) Mu.T do
    throw (IO.userError "bound status membership diverged from rows")
  let revised ← IO.ofExcept (plan.boot defs (input.erase evidence).reverse)
  rows "withdrawn guard" (← query revised "rows" ["ObjectTypeInstanceHasPassedTransition"]) []
  rows "restored initial" (← query revised "rows" ["ObjectTypeInstanceIsCurrentlyInStatus"])
    [["ready","pending"],["waiting","pending"],["fresh","pending"],["moved","accepted"]]
  if !plan.literals.isEmpty then if let .ok _ := plan.boot defs (design ++ facts) then
    throw (IO.userError "recursive literal without its declared witness was accepted")
  IO.println "Checked twelve groups, explicit and implicit machines, live guards, retraction and initial restoration."

def run (file : String) : IO Unit := do
  fragments
  counts
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let (_,p) : (List (String × List String) × List Fact) ← IO.ofExcept (Lean.fromJson? json)
  let (m,s) ← IO.ofExcept (Bootstrap.replay (Bootstrap.declarations p))
  let reserved ← IO.ofExcept (stepHeads defs)
  let supplied := m.implications.filter (·.fills m.modes)
  unless !supplied.isEmpty && (supplied.map (·.name)).isPerm
      ((ofType p "DerivationRuleIsProvidedByConstraint").filterMap (·[1]?)) do
    throw (IO.userError "reviewed supplying constraints changed")
  for c in supplied do
    try exercise reserved c.rule
    catch err => throw (IO.userError s!"{c.name} {err}")
  let held := supplied.filter (reserved.contains ·.rule.head)
  IO.println s!"{supplied.length} recovered constraints passed positive and negative witnesses, {supplied.length-held.length} via k:rho and {held.length} step-owned via k:rp_eval"
  let plan ← IO.ofExcept (forPopulation defs p)
  IO.println s!"{plan.heads.length} groups, {plan.unavailable.length} withheld"
  for (head,why) in plan.unavailable do IO.println s!"{head} — {why}"
  unless (plan.heads ++ plan.unavailable.map Prod.fst).isPerm (m.modes.map Prod.fst) do
    throw (IO.userError "unreported head")
  -- only what a function gives, the calculated facts, has no recipe
  unless plan.unavailable.all (fun (head,_) => s.rules.all (·.head != head)) do
    throw (IO.userError "the metamodel lost a derivation group")
  machine p
  for g in plan.groups do
    let rules := s.rules.filter (·.head == g.head)
    let folds := s.aggs.filter (·.head == g.head)
    unless rules.length + folds.length == g.clauses.length do throw (IO.userError s!"partially installed {g.head}")
  for (h,_) in plan.unavailable do
    if let .ok _ := prepare m s reserved [h] then throw (IO.userError s!"unavailable head admitted {h}")
  let fixture := [("JSPackageDependsOnJSPackage",["a","b"]),
    ("JSPackageDependsOnJSPackage",["b","c"]),
    ("OperationIsRegistrable",["active"]), ("OperationIsRegistrable",["pending"]),
    ("OperationIsRegistered",["active"]),
    ("UserHasAccessRole",["casey","auditor"]), ("UserHasAccessRole",["riley","visitor"]),
    ("AccessRoleIsAuthorizedForPermissionOnFunction",["auditor","read","orders"]),
    ("UserIsAuthorizedForPermissionOnFunction",["alex","write","orders"])]
  dispatch plan (p ++ fixture) (some s)
  let reversed ← IO.ofExcept (fromRows p.reverse reserved
    ["JSPackageReachesJSPackage","OperationAwaitsADriver","UserIsAuthorizedForPermissionOnFunction"])
  dispatch reversed (p ++ fixture).reverse
  IO.println "Verified installed groups, recursion, membership, negative leg, missing evaluator, and reversed rows."

end KernelDerivations

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "kernel-derivations FILE")
  KernelDerivations.run file
