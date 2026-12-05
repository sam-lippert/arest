/-
The kernel's unit tests on the Lean host: the kernel's files, read by Lean's own parser (Kernel.lean), each test the kernel
names applied to the cells alone, as the kernel's main applies them, over the platform's registrations, with a bottom
answered per test instead of ending the run, and its name, answer and time printed as every host's test run prints them.
AREST_CARRIERS names the base: where it holds store.db, the cells name it in state:base_db, as every host's do.
-/
import LambdaHost.Platform
import Kernel

def main (args : List String) : IO UInt32 := do
  let defs : Mu.Defs := Std.HashMap.ofList kernelDefs.toList
  let mut cells : Array V := kernelDefs.map fun (n, b) => .q #[.s "CELL", .s n, b]
  let base := (← IO.getEnv "AREST_CARRIERS").getD "../base"
  let db := System.FilePath.mk base / "store.db"
  if ← db.pathExists then
    let full := (← IO.FS.realPath db).toString
    let full := (if full.startsWith "\\\\?\\" then full.drop 4 else full).replace "\\" "/"
    cells := cells.push (.q #[.s "CELL", .s "state:base_db", .s full])
  else IO.eprintln s!"no base at {base}: nothing composed under the readings"
  let cellsV : V := .q cells
  let fuel := 1000000000
  let budget ← Platform.stepsBudget
  let askSteps (f : String) : IO (Except String V × Nat) := Platform.evalSteps defs budget fuel (.s f) cellsV
  let ask (f : String) : IO (Except String V) := do pure (← askSteps f).1
  let names ← match ← ask "test:k_names" with
    | .ok (.q ns) => pure (ns.toList.filterMap fun | .s n => some n | _ => none)
    | .ok v => throw (IO.userError s!"test:k_names answered {Mu.showV v}")
    | .error e => throw (IO.userError s!"test:k_names: {e}")
  let names := if args.isEmpty then names else args
  let mut ok := 0
  for n in names do
    let t ← IO.monoMsNow
    let (res, k) ← askSteps n
    let r := match res with
      | .ok v => Mu.showV v
      | .error e => "ERROR " ++ (e.take 200)
    if r == "T" then ok := ok + 1
    IO.println s!"{n} {r} {(← IO.monoMsNow) - t} ms {k} steps"
    (← IO.getStdout).flush
  IO.println s!"{names.length} tests, {names.length - ok} not T"
  return if ok == names.length then 0 else 1
