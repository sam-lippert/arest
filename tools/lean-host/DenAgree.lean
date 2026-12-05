/-
den-agree: the runner and den, compared on the kernel's unit tests. LambdaHost.Algebra's den is the runner's own mu,
Mu.ev, over Except String with registrations that answer without effects; kernel-tests applies the same Mu.ev over
ExceptT String IO with the platform's registrations. Each test the kernel names is applied both ways at the runner's
fuel, the pure one with no registration at all, and the answers held to each other: equal, or the pure one reached a
platform name (it answers "unresolved atom", ⊥ in den's closed world) where the runner went on through the platform.

  AREST_CARRIERS=<base dir> lake exe den-agree [test...]   one line a test (agree, platform, or DIFFER with both
                                                           answers), then the counts; exits 1 where any differs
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
  let cellsV : V := .q cells
  let fuel := 1000000000
  let budget ← Platform.stepsBudget
  let run (f : String) : IO (Except String V) := do pure (← Platform.evalSteps defs budget fuel (.s f) cellsV).1
  let pure' (f : String) : Except String V := Mu.evPure defs fuel (.s f) cellsV
  let names ← match ← run "test:k_names" with
    | .ok (.q ns) => pure (ns.toList.filterMap fun | .s n => some n | _ => none)
    | .ok v => throw (IO.userError s!"test:k_names answered {Mu.showV v}")
    | .error e => throw (IO.userError s!"test:k_names: {e}")
  let names := if args.isEmpty then names else args
  let mut agree := 0
  let mut platform := 0
  let mut differ := 0
  for n in names do
    let t ← IO.monoMsNow
    let r ← run n
    let p := pure' n
    let verdict := match r, p with
      | .ok a, .ok b => if Mu.veq a b then "agree" else "DIFFER"
      | .error _, .error _ => "agree"
      | _, .error e => if (e.splitOn "unresolved atom").length > 1 then "platform" else "DIFFER"
      | .error _, .ok _ => "DIFFER"
    match verdict with
    | "agree" => agree := agree + 1
    | "platform" => platform := platform + 1
    | _ => differ := differ + 1
    let show' (x : Except String V) : String := match x with
      | .ok v => String.ofList ((Mu.showV v).toList.take 80)
      | .error e => "ERROR " ++ String.ofList (e.toList.take 120)
    let detail := if verdict == "DIFFER" then s!" runner {show' r} den {show' p}" else ""
    IO.println s!"{n} {verdict}{detail} {(← IO.monoMsNow) - t} ms"
  IO.println s!"{names.length} tests, {agree} agree, {platform} reach the platform, {differ} differ"
  return if differ == 0 then 0 else 1
