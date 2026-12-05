/-
lambda-tests: lambda's unit tests on the Lean host, as every host's test run gives them. Lambda (the entry and each part its
PART statements name), its unit tests and the scenarios are read while the host runs by Lean's own parser, with the
grammar the host is compiled through; the base is named where AREST_CARRIERS holds store.db; the store is booted once
(main:boot over the cells), each named test applied to it, and its name, answer and time printed.

  AREST_CARRIERS=<base dir> lake exe lambda-tests <list-file | test...>
  AREST_DUMP=<file> lake exe lambda-tests   every cell read, one "<name>\t<body>" a line in load order, in the one
                                            spelling every host's test run writes; nothing is booted

AREST_LAMBDA, AREST_TESTS and AREST_SCENARIOS name the files, as on every host.
-/
import LambdaHost.Platform
open Lean

def ofExcept (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- A file read as written, with each part its PART statements name (relative to it; a part names no parts): its
cells in load order and what was read as it, the file's text then each part's. -/
partial def readFile (env : Environment) (path : System.FilePath) (entry : Bool) : IO (Array V × String) := do
  let text ← IO.FS.readFile path
  match Parser.runParserCategory env `lamFile text path.toString with
  | .error e => throw (IO.userError s!"lambda reader: {e}")
  | .ok stx =>
    let mut cells : Array V := #[]
    let mut whole := text
    match stx.getKind with
    | ``lamTuple =>
      for i in stx[1].getSepArgs do
        if i.getKind == ``lamItemDef then cells := cells.push (← ofExcept (Carrier.cell i[1] i[3]))
    | ``lamStmts =>
      for i in stx[0].getArgs do
        if i.getKind == ``lamStmtDef then cells := cells.push (← ofExcept (Carrier.cell i[1] i[3]))
        else if i.getKind == ``lamStmtPart then
          if !entry then throw (IO.userError s!"lambda reader: {path}: PART in a part: a part names no parts")
          let (pc, pt) ← readFile env ((path.parent.getD ".") / (i[1].isStrLit?.getD "")) false
          cells := cells ++ pc
          whole := whole ++ pt
    | k => throw (IO.userError s!"lambda reader: {path}: not a lambda file: {k}")
    return (cells, whole)

/-- A value in the one spelling every host's dump writes: S(...), A("..."), N(n). -/
partial def spell : V → String
  | .q xs => "S(" ++ ",".intercalate (xs.toList.map spell) ++ ")"
  | .n n => s!"N({n})"
  | .s t => "A(\"" ++ String.join (t.toList.map fun c =>
      match c with
      | '\\' => "\\\\" | '"' => "\\\"" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
      | c => c.toString) ++ "\")"

def trimmed (l : String) : String :=
  String.ofList ((l.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def env (k d : String) : IO String := do
  match ← IO.getEnv k with
  | some v => if v.isEmpty then pure d else pure v
  | none => pure d

def main (args : List String) : IO UInt32 := do
  let grammar ← Carrier.environment
  let lambda ← env "AREST_LAMBDA" "../../arest"
  let (lc, ltext) ← readFile grammar lambda true
  let (tc, _) ← readFile grammar (← env "AREST_TESTS" "../../arest.tests") false
  let (sc, _) ← readFile grammar (← env "AREST_SCENARIOS" "../../engine/shared/scenarios.canon") false
  let mut cells := lc ++ tc ++ sc
  Platform.moduleText.set ltext
  let root := (← IO.FS.realPath lambda).parent.getD "."
  let rootS := root.toString
  Platform.moduleRoot.set ((if rootS.startsWith "\\\\?\\" then rootS.drop 4 else rootS).replace "\\" "/")
  if let some p := ← IO.getEnv "AREST_DUMP" then
    let lines := cells.toList.filterMap fun c => match c with
      | .q #[_, .s n, b] => some (n ++ "\t" ++ spell b ++ "\n")
      | _ => none
    IO.FS.writeFile p (String.join lines)
    return 0
  let base := System.FilePath.mk (← env "AREST_CARRIERS" "../base") / "store.db"
  if ← base.pathExists then
    let full := (← IO.FS.realPath base).toString
    let full := (if full.startsWith "\\\\?\\" then full.drop 4 else full).replace "\\" "/"
    cells := cells.push (.q #[.s "CELL", .s "state:base_db", .s full])
  else IO.eprintln s!"no base at {base}: nothing composed under the readings"
  let mut defs : Mu.Defs := {}
  for c in cells do
    if let .q #[_, .s n, b] := c then
      if defs.contains n then throw (IO.userError s!"duplicate DEF: {n}")
      defs := defs.insert n b
  let cellsV : V := .q cells
  let fuel := 1000000000
  let budget ← Platform.stepsBudget
  -- a list's line is a test's name, then, where one is given, its own budget of steps
  let entries ← match args with
    | [f] => if ← System.FilePath.pathExists f then
        pure ((← IO.FS.lines f).toList.map trimmed |>.filter (· != "")) else pure [f]
    | l => pure l
  let entries := entries.map fun l => match l.splitOn " " |>.filter (· != "") with
    | [n, b] => (n, (b.toNat?.map some).getD budget)
    | _ => (l, budget)
  let t ← IO.monoMsNow
  let store ← match ← Platform.evalSteps defs budget fuel (.s "main:boot") cellsV with
    | (.ok s, k) => IO.println s!"boot {(← IO.monoMsNow) - t} ms {k} steps"; pure s
    | (.error e, _) => IO.println s!"boot ERROR {e.take 300}"; return 2
  (← IO.getStdout).flush
  let mut bad := 0
  for (n, b) in entries do
    let t ← IO.monoMsNow
    let (res, k) ← Platform.evalSteps defs b fuel (.s n) store
    let r := match res with
      | .ok (.q xs) => s!"SEQ {xs.size}"
      | .ok v => Mu.showV v
      | .error e => "ERROR " ++ (e.take 260)
    if r != "T" then bad := bad + 1
    let of := match b with | some b => s!" of {b}" | none => ""
    IO.println s!"{n} {r} {(← IO.monoMsNow) - t} ms {k} steps{of}"
    (← IO.getStdout).flush
  IO.println s!"{entries.length} tests, {bad} not T"
  return if bad == 0 then 0 else 1
