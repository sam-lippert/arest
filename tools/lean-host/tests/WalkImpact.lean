import KernelTable
import LambdaHost.Core.KernelMotion
import LambdaHost.Mu

/- After lake build kernel-query, run lake env lean --run tests/WalkImpact.lean.
   The specification and generated form agree on ordered rows. The shipped
   kernel indexes subjects by key, so compare its rows with multiplicity. -/
open Core Core.Serve

private def machinesUnderTest : List Serve.Machine :=
  [⟨"Gate", "closed", [⟨"open", "closed", "open", "swipe", 2⟩,
                         ⟨"close", "open", "closed", "shut", 1⟩]⟩]

private def checkWalk (label passed : String) (p expected : List Fact)
    (ms : List Serve.Machine := machinesUnderTest) : IO Unit := do
  let actual := walk "member" "current" ms p passed
  unless actual == expected do
    throw (IO.userError s!"{label} specification returned {repr actual}, expected {repr expected}")
  let f := walkF "member" "current" ms passed
  unless (evF f (popObj p)).any (Obj.beq (popObj expected)) do
    throw (IO.userError s!"{label} generated form disagrees with walk")
  let value ← IO.ofExcept (Mu.evPure coreTable 100000 f.toV (popObj p).toV)
  unless Mu.veq value (popObj expected).toV do
    throw (IO.userError s!"{label} pure μ returned {Mu.showV value}")
  let input := V.q #[.s "member", .s "current", .s passed, KernelMotion.encode ms, (popObj p).toV]
  let result ← IO.ofExcept (Mu.evPure KernelTable.defs 100000 (.s "k:walk") input)
  let .q rows := result | throw (IO.userError s!"{label} k:walk has no rows")
  unless rows.toList.isPerm (expected.map fun r => r.obj.toV) do
    throw (IO.userError s!"{label} k:walk returned {Mu.showV result}, expected {Mu.showV value}")

def main : IO Unit := do
  let a : Fact := ("member", ["a", "Gate"])
  let b : Fact := ("member", ["b", "Gate"])
  let blocked : List Fact := [a, (Guard.attaches, ["g", "open"]),
    (Guard.references, ["g", "valid"]), ("swipe", ["badge", "a"])]
  checkWalk "unmoved" "passed" [a] []
  checkWalk "blocked" "passed" blocked []
  checkWalk "without history" "" blocked [("current", ["a", "closed"])]
  let moved : List Fact := blocked ++ [b, a, ("valid", ["badge"]), ("swipe", ["badge", "b"]),
    ("shut", ["a"])]
  -- a has returned to its start, but has passed both transitions. The
  -- last membership wins for duplicate subjects. b is therefore first.
  let states : List Fact := [("current", ["b", "open"]), ("current", ["a", "closed"])]
  checkWalk "multiple subjects" "passed" moved (states ++
    [("passed", ["b", "open"]), ("passed", ["a", "close"]), ("passed", ["a", "open"])])
  checkWalk "multiple subjects without history" "" moved states
  let opened : List Fact := [("current", ["a", "open"]), ("passed", ["a", "open"])]
  let self : List Fact := [a, ("swipe", ["badge", "a"]), (Guard.attaches, ["g", "open"]),
    (Guard.references, ["g", "swipe"])]
  checkWalk "event itself" "passed" self opened
  checkWalk "empty additional guard" "passed" ((Guard.attaches, ["unbound", "open"]) :: self) []
  checkWalk "empty witness" "passed" (("valid", []) :: blocked) []
  checkWalk "only binary references count" "passed"
    ((Guard.references, ["unbound", "swipe", "spare"]) :: (Guard.attaches, ["unbound", "open"]) :: self) []
  checkWalk "only binary attachments count" "passed"
    ((Guard.attaches, ["unbound", "open", "spare"]) :: self) opened
  checkWalk "only the first witness role counts" "passed" (("valid", ["foreign", "badge"]) :: blocked) []
  let combined : List Fact := blocked ++ [(Guard.attaches, ["h", "open"]),
    (Guard.references, ["h", "endorsed"]), (Guard.references, ["h", "active"]),
    ("active", ["a"]), ("valid", ["badge"]), ("endorsed", ["other"]), ("swipe", ["other", "a"])]
  checkWalk "guards cannot pool events" "passed" combined []
  let enough : List Fact := ("endorsed", ["badge"]) :: combined
  checkWalk "every reference of every guard" "passed" enough opened
  checkWalk "reversed evidence" "passed" enough.reverse opened
  let second : Serve.Machine := ⟨"Lock", "locked", [⟨"unlock", "locked", "free", "authorize", 4⟩]⟩
  checkWalk "separate machines and fourth role" "passed"
    (self ++ [("member", ["#", "Lock"]), ("authorize", ["a", "b", "c", "#"])])
    (opened ++ [("current", ["#", "free"]), ("passed", ["#", "unlock"])])
    (machinesUnderTest ++ [second])
  checkWalk "no machines" "passed" moved [] []
  let hashMachine : Serve.Machine := ⟨"#", "off", [⟨"#", "off", "on", "start", 1⟩]⟩
  let hashInput : List Fact := [("member", ["actor", "#"]), ("start", ["actor", "#"]),
    (Guard.attaches, ["#", "#"]), (Guard.references, ["#", "#"])]
  checkWalk "hash guard still requires evidence" "passed" hashInput [] [hashMachine]
  checkWalk "hash keys survive indexing" "passed" (("#", ["#"]) :: hashInput)
    [("current", ["actor", "on"]), ("passed", ["actor", "#"])] [hashMachine]
