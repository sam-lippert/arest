import KernelTable
import LambdaHost.Core.GuardPlan
import LambdaHost.Core.Tables
import LambdaHost.Mu

/-! Run `lake env lean --run tests/KernelGuards.lean` after building KernelTable.
Compare the live kernel guard check against the replay specification.
The candidate event is supplied separately from the pre-write population. -/
namespace KernelGuards
open Core Core.Serve

private def schema : List (String × List String) := [
  (Guard.attaches, ["Guard", "Transition"]),
  (Guard.references, ["Guard", "Fact Type"]),
  ("BadgeOpensGate", ["Badge", "Gate"]),
  ("BadgeIsValid", ["Badge"]),
  ("GateIsPowered", ["Gate"]),
  ("BadgeIsEndorsedByPerson", ["Badge", "Person"])]

private def call (name : String) (arg : V) : IO V :=
  IO.ofExcept (Mu.evPure KernelTable.defs givenFuel (.s name) arg)

private def boot : IO V := do
  let declared := schema.toArray.map fun (k,tys) => V.q #[.s k, (atoms tys).toV]
  let descs := schema.toArray.map fun (k,tys) => V.q #[.s k, (atoms tys).toV, .q #[], .q #[], .q #[]]
  call "k:boot" (.q #[.q #[.s "CELL", .s "state:declared", .q declared],
    .q #[.s "CELL", .s "state:fts", .q descs]])

private def probe (base : V) (label : String) (p : List Fact) (expected : Bool) : IO Unit := do
  let event : Fact := ("BadgeOpensGate", ["badge", "gate"])
  for facts in [p, p.reverse] do
    let allowed := Guard.permits facts "open" event
    unless allowed == expected do throw (IO.userError s!"{label} unexpected Guard.permits result")
    -- The schema stays installed while guard declarations and evidence change.
    let file := (facts.map Prod.fst).eraseDups.toArray.map fun k =>
      V.q #[.s k, .q ((ofType facts k).toArray.map fun vs => (atoms vs).toV)]
    let d ← call "k:setcell" (.q #[.s "FILE", .q file, base])
    let arg := V.q #[.s "open", .q #[event.obj.toV, d]]
    let got ← call "k:mv_guards" arg
    unless Mu.veq got (Mu.tv allowed) do
      throw (IO.userError s!"{label} expected {allowed}, got {Mu.showV got}")

def run : IO Unit := do
  let check := probe (← boot)
  let attach : Fact := (Guard.attaches, ["identify", "open"])
  let valid : Fact := ("BadgeIsValid", ["badge"])
  let power : Fact := ("GateIsPowered", ["gate"])
  let identifies := [attach, (Guard.references, ["identify", "BadgeIsValid"])]
  let both := identifies ++ [(Guard.references, ["identify", "GateIsPowered"])]
  let two := identifies ++ [(Guard.attaches, ["powered", "open"]),
    (Guard.references, ["powered", "GateIsPowered"])]
  check "no guard" [] true
  check "guard on another transition" [(Guard.attaches, ["g", "close"])] true
  check "attached guard without references" [attach] false
  check "event itself" [attach, (Guard.references, ["identify", "BadgeOpensGate"])] true
  check "missing witness" identifies false
  check "first event player" (valid :: identifies) true
  check "second event player" (power :: valid :: both) true
  check "one missing reference" (valid :: both) false
  check "wrong witness role" [attach, (Guard.references, ["identify", "BadgeIsEndorsedByPerson"]),
    ("BadgeIsEndorsedByPerson", ["other", "badge"])] false
  check "different event cannot supply a player" (power :: ("BadgeIsValid", ["other"]) ::
    ("BadgeOpensGate", ["other", "gate"]) :: both) false
  check "two satisfied guards" (valid :: power :: two) true
  check "one unsatisfied guard" (valid :: two) false
  check "one empty guard" ((Guard.attaches, ["empty", "open"]) :: valid :: identifies) false
  IO.println "Kernel guard checks agree with Guard.permits in both input orders."

end KernelGuards

def main : IO Unit := KernelGuards.run
