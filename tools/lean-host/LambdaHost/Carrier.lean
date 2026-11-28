/-
carrier:cells on the Lean host: a lambda text handed over as data, read while the host runs by Lean's own parser with
the same grammar the host was compiled through (LambdaHost.Syntax), no second reader. The text is parsed in the
category lamFile, either form, and each DEF becomes a cell <CELL, name, body>; a text defines nothing.
-/
import Lean
import LambdaHost.Syntax
open Lean

namespace Carrier

/-- The environment holding the grammar, made once: Lean's own modules and LambdaHost.Syntax, imported. -/
initialize grammarEnv : IO.Ref (Option Environment) ← IO.mkRef none

-- Lean runs initializers only when allowed, so the import that makes the grammar is unsafe, behind an opaque declaration
unsafe def environmentImpl : IO Environment := do
  if let some env := ← grammarEnv.get then return env
  let app ← IO.appPath
  -- the host's own build: bin/<exe> beside lib/lean, where LambdaHost.Syntax was compiled
  let lib := (app.parent.bind (·.parent)).getD "." / "lib" / "lean"
  initSearchPath (← findSysroot) [lib]
  enableInitializersExecution
  let env ← importModules #[{ module := `LambdaHost.Syntax }] {} (loadExts := true)
  grammarEnv.set (some env)
  return env

@[implemented_by environmentImpl] opaque environment : IO Environment

/-- A parsed body to its value. -/
partial def toV (stx : Syntax) : Except String V := do
  match stx.getKind with
  | ``lamA => match stx[1].isStrLit? with | some s => pure (.s s) | none => throw "A of a non-text"
  | ``lamN => match stx[1].isNatLit? with | some n => pure (.n n) | none => throw "N of a non-number"
  | ``lamNeg => match stx[2].isNatLit? with | some n => pure (.n (-(n : Int))) | none => throw "N of a non-number"
  | ``lamK => pure (.q #[.s "CONST", ← toV stx[1]])
  | ``lamPhi => pure (.q #[])
  | ``lamS => pure (.q (← stx[1].getSepArgs.mapM toV))
  | k => throw s!"lambda reader: not the vocabulary: {k}"

def cell (name : Syntax) (body : Syntax) : Except String V := do
  match name.isStrLit? with
  | some n => pure (.q #[.s "CELL", .s n, ← toV body])
  | none => throw "lambda reader: a DEF whose name is not a text"

/-- A carrier's text to the <CELL, name, body> list DEF would have made of it, registering nothing. -/
def cells (text : String) : IO (Except String V) := do
  let env ← environment
  match Parser.runParserCategory env `lamFile text "carrier text" with
  | .error e => return .error s!"lambda reader: carrier text: {e}"
  | .ok stx =>
    return do
      match stx.getKind with
      | ``lamTuple =>
        let items := stx[1].getSepArgs.filter (·.getKind == ``lamItemDef)
        pure (.q (← items.mapM fun i => cell i[1] i[3]))
      | ``lamStmts =>
        if stx[0].getArgs.any (·.getKind == ``lamStmtPart) then throw "lambda reader: PART in a carrier text: a carrier names no parts"
        let items := stx[0].getArgs.filter (·.getKind == ``lamStmtDef)
        pure (.q (← items.mapM fun i => cell i[1] i[3]))
      | k => throw s!"lambda reader: carrier text: {k}"

end Carrier
