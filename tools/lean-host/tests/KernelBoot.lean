import Kernel
import LambdaHost.Core.Seed
import LambdaHost.Mu

/-!
A registration-free run of the microkernel as shipped. The only input cell
is the population, grouped by fact type as the carrier requires. There are
no declared players, prebuilt constraint objects, rules or database. Use the
declarations separately as the expected answer to boot.
-/
namespace KernelBoot

abbrev Declarations := List (String × List String)
abbrev Input := Declarations × List Core.Fact

private def defs : Mu.Defs := Std.HashMap.ofList
  (kernelDefs.toList.filter fun (k,_) => k.startsWith "k:" || k == "CONST" || k == "CONS")

private def ask (name : String) (x : V) : IO V := do
  IO.ofExcept (Mu.evPure defs 100000 (.s name) x)

private def tuple (vs : List String) : V := .q (vs.toArray.map V.s)

private def carrier (P : List Core.Fact) : V := Id.run do
  let mut byKey : Std.HashMap String (Array V) := {}
  for (k,row) in P do
    byKey := byKey.insert k ((byKey.getD k #[]).push (tuple row))
  let empty := V.q #[]
  let ds := byKey.toList.map fun (k,vs) =>
    V.q #[.s k, empty, empty, empty, .q vs]
  return .q #[.q #[.s "CELL", .s "state:fts", .q ds.toArray]]

private def request (d : V) (op : String) (xs : List String) : V :=
  .q #[tuple xs,.q #[.s op,d]]

private def check (what : String) (v expected : V) : IO Unit := do
  unless Mu.veq v expected do
    throw (IO.userError s!"{what} got {(Mu.showV v).take 150}, expected {(Mu.showV expected).take 150}")

-- Check the multiset, including multiplicities and the order of values inside each tuple.
private def rows (key : String) (actual : V) (expected : List V) : IO Unit := do
  let .q rs := actual | throw (IO.userError s!"missing relation {key}")
  unless rs.toList.isPerm expected do
    throw (IO.userError s!"{key} differs from the projection ({rs.size} rows, expected {expected.length})")

-- A Role may look like another fact type's second role, or have no
-- numerical suffix at all. The alternate interchanges its positions.
-- Both constraints span the same role, which is second in the primary.
private def trip : List Core.Fact :=
  Core.describe ⟨[⟨"Trip", [("Start.2", "Person"), ("destination", "Station")],
    "forward", [("inverse", ["destination", "Start.2"])]⟩,
    ⟨"Open", [("arrival", "Station")], "open", []⟩],
    [⟨"unique", "Trip", ["destination"]⟩]⟩ ++
  [(Core.classified, ["required", "MC"]), (Core.modality, ["required", "Alethic"]),
    (Core.spans, ["required", "destination"]), (Core.spans, ["required", "arrival"]),
    -- Each alternative begins at Position 1. Alphabetical role order
    -- would put the second sequence first.
    ("ConstraintSpanHasSequenceNumber", ["required.destination", "1"]),
    ("ConstraintSpanHasSequenceNumber", ["required.arrival", "2"]),
    ("ConstraintSpanHasSequenceNumber", ["unique.destination", "1"]),
    ("ConstraintSpanHasPosition", ["required.destination", "1"]),
    ("ConstraintSpanHasPosition", ["required.arrival", "1"]),
    ("ConstraintSpanHasPosition", ["unique.destination", "1"]),
    ("Trip", ["Joe", "Penn"]), ("Trip", ["Ava", "Penn"])]

private def inspectTrip (facts : List Core.Fact) : IO Unit := do
  let d ← ask "k:boot" (carrier facts)
  rows "ROLES" (← ask "k:cell" (.q #[.s "ROLES", d]))
    [.q #[.s "Start.2", .s "Trip", .n 1, .s "Person"],
     .q #[.s "destination", .s "Trip", .n 2, .s "Station"],
     .q #[.s "arrival", .s "Open", .n 1, .s "Station"]]
  for (i, name) in [(1, "Person"), (2, "Station")] do
    check "player by primary position" (← ask "k:player" (.q #[.q #[.s "Trip", .n i], d])) (.s name)
  for key in (facts.map Prod.fst).eraseDups do
    rows key (← ask "k:rho" (request d "rows" [key])) ((Core.ofType facts key).map tuple)
  let constraints ← ask "k:cell" (.q #[.s "CONSTRAINTS", d])
  let destination := V.q #[.s "Trip", .n 2]
  let arrival := V.q #[.s "Open", .n 1]
  let expected := fun id kind span => V.q #[.s id, .s kind, .s "Alethic", .q span, .q #[], .q #[]]
  rows "CONSTRAINTS" constraints [expected "unique" "UC" #[destination],
    expected "required" "MC" #[destination,arrival]]
  let uc ← ask "k:assoc4" (.q #[.s "unique", constraints])
  rows "violating trips" (← ask "k:f_uc" (.q #[uc, d])) ((Core.ofType facts "Trip").map tuple)

private def inspect (declarations : Declarations) (facts : List Core.Fact) : IO Unit := do
  let D ← ask "k:boot" (carrier facts)
  let roles := declarations.flatMap fun (ft, players) =>
    players.mapIdx fun i player =>
      V.q #[.s (ft ++ "." ++ toString (i + 1)), .s ft, .n (i + 1 : Nat), .s player]
  rows "ROLES" (← ask "k:cell" (.q #[.s "ROLES",D])) roles
  let keys := Std.HashSet.ofList (facts.map Prod.fst)
  for key in keys do
    let actual ← ask "k:rho" (request D "rows" [key])
    rows key actual ((Core.ofType facts key).map tuple)
  let yes := request D "member" [Core.hasRole,Core.hasRole,Core.hasRole ++ ".1"]
  let no := request D "member" [Core.hasRole,Core.hasRole,Core.playedBy ++ ".1"]
  check "membership" (← ask "k:rho" yes) Mu.T
  check "wrong role" (← ask "k:rho" no) Mu.F
  check "unknown fact type" (← ask "k:rho" (request D "member" ["?"])) (.s "#")
  -- The type cell must dispatch to the shipped kind, even in the pure run.
  match Mu.evPure (defs.erase "k:ft") 100000 (.s "k:rho") yes with
  | .error e => unless e.startsWith "unresolved atom: k:ft" do throw (IO.userError e)
  | .ok _ => throw (IO.userError "membership bypassed the missing k:ft definition")
  IO.println s!"k:boot and k:rho verified {declarations.length} declarations, {roles.length} roles, {facts.length} rows in {keys.size} relations"

def run (args : List String) : IO Unit := do
  let expected := Core.metaSchema.fts.map fun f => (f.name,f.roles.map Prod.snd)
  inspect expected Core.seed
  inspect expected Core.seed.reverse
  inspectTrip trip
  inspectTrip trip.reverse
  IO.println "Primary role identities, reverse reading, shared spans and conflicting trips verified in both orders"
  -- Compatibility with the original declaration-driven carrier and its implicit readings.
  let withTests := Std.HashMap.ofList kernelDefs.toList
  for test in ["test:k_schema", "test:k_links"] do
    check test (← IO.ofExcept (Mu.evPure withTests 100000 (.s test) (.q #[]))) Mu.T
  if !args.isEmpty then
    let data ← match args with
      | ["--stdin"] => (← IO.getStdin).readToEnd
      | ["--file",file] => IO.FS.readFile file
      | _ => throw (IO.userError "kernel-boot [--stdin | --file FILE]")
    let json ← IO.ofExcept (Lean.Json.parse data)
    let (ds,P) : Input ← IO.ofExcept (Lean.fromJson? json)
    inspect ds P
    inspect ds P.reverse

end KernelBoot

def main := KernelBoot.run
