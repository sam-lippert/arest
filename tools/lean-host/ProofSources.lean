import Lean
import StatementReading

/-!
Keep the definitions behind a theorem inspectable. Export authored
declarations of the modules read (LambdaHost, or the modules named with
`--module`) and every symbol of theirs referenced directly
in a theorem, by their actual Lean category. Check the English
type of each and the bodies of transparent definitions independently.
Constructors, inductives and opaque constants have no invented equation.
-/
open Lean

private def checkedTerm (e : Expr) : Except String String := do
  let s ← StatementReading.renderTerm e
  let back ← StatementReading.parseTerm s
  unless Expr.equal e back do throw "changed term"
  return s

private def description (ci : ConstantInfo) : String × Option Expr :=
  match ci with
  | .defnInfo d => ("definition", some d.value)
  | .inductInfo _ => ("inductive type", none)
  | .ctorInfo _ => ("constructor", none)
  | .recInfo _ => ("recursor", none)
  | .opaqueInfo _ => ("opaque constant", none)
  | .axiomInfo _ => ("axiom", none)
  | .quotInfo _ => ("quotient primitive", none)
  | .thmInfo _ => ("theorem", none)

/-- A named proposition can be a record of many separate obligations.
Keep each projection's actual type, including the enclosing hypothesis
and all parameters. Dropping the hypothesis would assert an unproved law.
An ordinary data record is still a type, not a list of asserted facts. -/
private def obligations (env : Environment) (ci : ConstantInfo) : Except String (Array Json) := do
  let .inductInfo info := ci | return #[]
  unless info.type.getForallBody.isProp do return #[]
  let some structureInfo := getStructureInfo? env info.name | return #[]
  let mut fields := #[]
  for field in structureInfo.fieldNames do
    let some f := getFieldInfo? env info.name field | throw s!"missing field {field}"
    let some proj := env.find? f.projFn | throw s!"missing projection {f.projFn}"
    let reading ← StatementReading.render proj.type
    let back ← StatementReading.parse reading
    unless Expr.equal proj.type back do throw s!"changed projection {f.projFn}"
    fields := fields.push (Json.mkObj [("name", toJson (ProofNames.name f.projFn)),
      ("statement", toJson reading), ("references", toJson (proj.type.getUsedConstants.map ProofNames.name))])
  return fields

unsafe def main (args : List String) : IO UInt32 := do
  let (modules, args) := ProofNames.modulesNamed args
  let modules := if modules.isEmpty then [`LambdaHost] else modules
  let dest :: selected := args | throw (IO.userError "Expected the destination JSON file")
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map fun m => ({module := m} : Import)).toArray {} (loadExts := false)
  let mut mentioned : NameSet := {}
  for (n,ci) in env.constants.toList do
    let .thmInfo t := ci | continue
    unless ProofNames.declaredInRead env n do continue
    for key in t.type.getUsedConstants ++ t.value.getUsedConstants do
      mentioned := mentioned.insert key
  let mut files : Std.HashMap Name (Array String) := {}
  let mut rows := #[]
  let mut bodies := 0
  let mut bad := 0
  for (n,ci) in env.constants.toList do
    if ci matches .thmInfo _ then continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless ProofNames.declaredInRead env n do continue
    if !selected.isEmpty && !selected.contains (ProofNames.name n) then continue
    let range := (declRangeExt.find? env n).map (·.range)
    if range.isNone && !mentioned.contains n then continue
    let file := modToFilePath "." mod "lean"
    let lines ← match files[mod]? with
      | some ls => pure ls
      | none => do
        -- the source of a module read from another project is not below this directory
        let ls ← if (← file.pathExists) then IO.FS.lines file else pure #[]
        files := files.insert mod ls
        pure ls
    let (kind,body) := description ci
    -- Retain the literal only for direct string definitions. A relation
    -- can use that value as a key. Its spelling alone supplies no meaning.
    let literal := match body with
      | some (.lit (.strVal s)) => some s
      | _ => none
    let start := (range.map (·.pos.line)).getD 0
    let src := match range with
      | none => ""
      | some r => "\n".intercalate (lines.extract (start-1) r.endPos.line).toList
    let result := do
      let ty ← checkedTerm ci.type
      let value ← body.mapM checkedTerm
      let fields ← obligations env ci
      return Json.mkObj [("name", toJson (ProofNames.name n)), ("kind", toJson kind),
        ("obligations", .arr fields),
        ("type", toJson ty), ("value", toJson value), ("source", toJson src),
        ("file", toJson file.toString), ("line", toJson start), ("literal", toJson literal)]
    match result with
    | .error e =>
      IO.eprintln s!"UNSPOKEN\t{n}\t{e}"
      bad := bad + 1
    | .ok row =>
      rows := rows.push row
      if body.isSome then bodies := bodies + 1
      if rows.size % 500 == 0 then
        IO.eprintln s!"{rows.size} declarations, {bodies} definition bodies"
  IO.FS.writeFile dest (Json.arr rows).compress
  if !selected.isEmpty && rows.size != selected.eraseDups.length then
    IO.eprintln "Not all requested declarations could be exported"
    return 1
  IO.println s!"{rows.size} declarations, {bodies} definition bodies, {bad} failures"
  return if bad == 0 && rows.size > 0 then 0 else 1
