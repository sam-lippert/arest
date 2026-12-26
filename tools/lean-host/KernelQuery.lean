import KernelTable
import LambdaHost.Core.KernelRecipes
import Lean.Data.Json

/-!
Open a raw declaration population under the shipped lambda evaluator and
query it without registrations. The only input to admission is a list of
facts. Incomplete derivation groups are reported by name, and queries
against them fail rather than returning an incomplete population.
-/
namespace KernelQuery
open Core
open KernelTable (defs)

private def ask (op : String) (arg : V) := Mu.evPure defs givenFuel (.s op) arg

private def invoke (plan : KernelRecipes.Plan) (p : List Fact) (verb ft : String)
    (args : List String) : Except String V := do
  if let some reason := plan.unavailable.lookup ft then
    throw s!"{ft} is unavailable ({reason})"
  let selected ← if plan.heads.contains ft then plan.select [ft] else pure plan
  let d ← selected.boot defs p
  let request := V.q #[.q ((ft :: args).toArray.map V.s),.q #[.s verb,d]]
  let answer ← ask "k:rho" request
  if Mu.veq answer (.s "#") then throw s!"unrecognized relation {ft}"
  return answer

private def rows (v : V) : Except String Lean.Json := do
  let .q rs := v | throw "expected a sequence of tuples"
  let result ← rs.mapM fun r => do
    let .q xs := r | throw "expected a tuple"
    let values ← xs.mapM fun
      | .s s => pure (Lean.Json.str s)
      | .n n => pure (Lean.toJson n)
      | .q _ => throw "unexpected nested value"
    return Lean.Json.arr values
  return .arr result

/-- Data-only interchange. Positions are JSON numbers. All player values
stay text, including those consisting exclusively of digits. -/
private partial def programJson : V → Lean.Json
  | .s s => .str s
  | .n n => Lean.toJson n
  | .q xs => .arr (xs.map programJson)

def query (p : List Fact) (args : List String) : Except String Lean.Json := do
  let plan ← KernelRecipes.forPopulation defs p
  match args with
  | ["program"] =>
    -- What the kernel cannot derive whole goes unsaid, so that a host asked for it refuses as it does an unknown name.
    return programJson (← plan.program (p.filter fun f => (plan.unavailable.lookup f.1).isNone))
  | ["inventory"] =>
    -- Count an installation only after the evaluator accepts the plan.
    let _ ← plan.boot defs p
    return Lean.Json.mkObj [("installed", Lean.toJson plan.heads),
      ("unavailable", Lean.toJson plan.unavailable)]
  | ["rows",ft] => rows (← invoke plan p "rows" ft [])
  | "member" :: ft :: vs =>
    let result ← invoke plan p "member" ft vs
    if Mu.veq result Mu.T then return .bool true
    if Mu.veq result Mu.F then return .bool false
    throw "invalid membership answer"
  | _ => throw "expected inventory, rows TYPE, or member TYPE [VALUE ...]"

end KernelQuery

def main (args : List String) : IO UInt32 := do
  let file :: request := args | do
    IO.eprintln "kernel-query FILE|- (inventory | program | rows TYPE | member TYPE [VALUE ...])"
    return 1
  let data ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
  match Lean.Json.parse data >>= Lean.fromJson? >>= (fun p => KernelQuery.query p request) with
  | .ok answer => IO.println answer.compress; return 0
  | .error e => IO.eprintln e; return 1
