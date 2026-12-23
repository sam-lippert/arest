/-
lambda-parse: whether Lean's own parser reads lambda's files as written, with nothing evaluated. Each entry is parsed in
the grammar the host is compiled through (LambdaHost.Syntax), then each part its PART statements name, relative to
it; a part that names a part is refused. A spelling Lean's syntax does not take is named with its file, line and
column, so a change to lambda shows here before any host runs it.

  lake exe lambda-parse [entry...]     default: lambda, lambda/solidity and the kernel's files
-/
import LambdaHost.Carrier
open Lean

/-- A file's statements: its definitions, its texts, and the parts it names. -/
def parseFile (env : Environment) (path : System.FilePath) : IO (Nat × Nat × Array String) := do
  let text ← IO.FS.readFile path
  match Parser.runParserCategory env `lamFile text path.toString with
  | .error e => throw (IO.userError e)
  | .ok stx =>
    match stx.getKind with
    | ``lamTuple =>
      let items := stx[1].getSepArgs
      return (items.filter (·.getKind == ``lamItemDef) |>.size, items.filter (·.getKind == ``lamItemText) |>.size, #[])
    | ``lamStmts =>
      let items := stx[0].getArgs
      let parts := items.filter (·.getKind == ``lamStmtPart) |>.filterMap (·[1].isStrLit?)
      return (items.filter (·.getKind == ``lamStmtDef) |>.size, items.filter (·.getKind == ``lamStmtDoc) |>.size, parts)
    | k => throw (IO.userError s!"{path}: not a lambda file: {k}")

def main (args : List String) : IO UInt32 := do
  let entries := if args.isEmpty then
      ["../../arest", "../../lambda/solidity", "../../kernel", "../../kernel.tests", "../../kernel.forms",
       "../../kernel.layout", "../../kernel.placement", "../../kernel.measure", "../../kernel.design"]
    else args
  let env ← Carrier.environment
  let mut bad := 0
  let mut defs := 0
  for e in entries do
    let path := System.FilePath.mk e
    try
      let t ← IO.monoMsNow
      let (d, x, parts) ← parseFile env path
      IO.println s!"{e}: {d} definitions, {x} texts, {parts.size} parts ({(← IO.monoMsNow) - t} ms)"
      defs := defs + d
      for p in parts do
        let pp := (path.parent.getD ".") / p
        let (pd, px, pparts) ← parseFile env pp
        if pparts.size > 0 then throw (IO.userError s!"{pp}: PART in a part: a part names no parts")
        IO.println s!"  {p}: {pd} definitions, {px} texts"
        defs := defs + pd
    catch err =>
      IO.eprintln s!"lambda-parse: {err}"
      bad := bad + 1
  IO.println s!"{entries.length} entries, {defs} definitions read, {bad} refused"
  return if bad == 0 then 0 else 1
