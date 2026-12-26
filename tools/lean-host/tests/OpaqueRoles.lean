import LambdaHost.Core.Bootstrap
import Lean.Data.Json

/-!
Run with `lake env lean --run tests/OpaqueRoles.lean .lake/build/kernel-input.json`.
Use the same census as kernel-boot. Keep the eight reviewed seed relations
unchanged. Only role identities and the references to them should differ.
-/
namespace OpaqueRoles
open Core Core.Bootstrap

-- The census currently has inverse readings only on the seed. Give an
-- ordinary functional binary one too, with the unique role in second place.
private def inverse : List Fact :=
  [(hasReading, ["ObjectTypeHasPlural", "plural-inverse"]),
   (textOf, ["plural-inverse", "Plural is the plural of Object Type"]),
   (uses, ["plural-inverse", "pObjectTypeHasPlural"])] ++
  placement "plural-inverse" ["ObjectTypeHasPlural.2", "ObjectTypeHasPlural.1"]

private abbrev Names := Std.HashMap String String

-- A span is the objectified pair (constraint, role). Its metadata changes
-- owner, while constraint, range and reading names are independent values.
private def renameFacts (p : List Fact) (ids : Names) : List Fact :=
  let role := fun r => ids.getD r r
  let spanIds : Names := (ofType p spans).foldl (fun names row => match row with
    | [c,r] => names.insert (c ++ "." ++ r) (c ++ "." ++ role r)
    | _ => names) {}
  p.map fun row => match row with
    | (k, [a,r]) => if [hasRole, playedBy, spans].contains k then (k, [a,role r])
      else if [sequenceNo, spanPos, hasRange].contains k then (k, [spanIds.getD a a,r])
      else row
    | (k, [r,i,d]) => if k == atPos then (k, [role r,i,d]) else row
    | (k, [a]) => if k == negated then (k, [spanIds.getD a a]) else row
    | _ => row

/-- A value comparison spans roles of its own, in no order that counts. -/
private def renamed (ids : Names) (vs ws : List ValueComparison) : Bool :=
  vs.length == ws.length && (vs.zip ws).all fun (v,w) =>
    { v with spans := v.spans.map fun (r,n,i) => (ids.getD r r,n,i) }.agrees w

private def renameSchema (s : Schema) (ids : Names) : Schema :=
  let role := fun r => ids.getD r r
  let fts := s.fts.map fun f =>
    { f with roles := f.roles.map fun (r,t) => (role r,t)
             alts := f.alts.map fun (d,rs) => (d,rs.map role) }
  ⟨fts, s.ucs.map fun u => { u with roles := u.roles.map role }⟩

private def rejectStale (p : List Fact) (current stale : Fact) : IO Unit := do
  unless p.contains current && !p.contains stale do
    throw (IO.userError s!"missing test reference {current}")
  if let .ok _ := replay (p.replace current stale) then
    throw (IO.userError s!"accepted stale reference {stale}")

def run (file : String) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let (_,rows) : List (String × List String) × List Fact ← IO.ofExcept (Lean.fromJson? json)
  let p := inverse ++ declarations rows
  let (m,s) ← IO.ofExcept (replay p)
  let roles := m.schema.fts.flatMap fun f =>
    if vocabulary.contains f.name then [] else f.roles.map Prod.fst
  let ids : Names := Std.HashMap.ofList (roles.reverse.mapIdx fun i r => (r, s!"{i}-opaque"))
  let q := (renameFacts p ids).reverse
  let (n,t) ← IO.ofExcept (replay q)
  unless n == { m with schema := renameSchema m.schema ids, comparisons := n.comparisons } &&
      renamed ids m.comparisons n.comparisons && n.keys == m.keys && s == t do
    throw (IO.userError "role renaming changed a reading, key or executable constraint")
  let a := m.mapping
  let b := n.mapping
  unless m.fts.all (fun (k,ns) => a.group k ns == b.group k ns && a.own k == b.own k) &&
      a.tables == b.tables && a.ddl == b.ddl && Obj.beq (.q a.plans) (.q b.plans) &&
      Obj.beq (Sql.roleReads a.top a.own a.group m.fts) (Sql.roleReads b.top b.own b.group n.fts) do
    throw (IO.userError "role renaming changed RMAP, DDL, read, put or drop plans")
  let old := "ObjectTypeHasPlural.1"
  let some fresh := ids[old]? | throw (IO.userError "missing plural role")
  let placed := fun r => (atPos, [r, "2", "plural-inverse"])
  let spanned := fun r => (spans, ["ObjectTypeHasPlural.uc.1", r])
  rejectStale q (placed fresh) (placed old)
  rejectStale q (spanned fresh) (spanned old)
  IO.println s!"Replayed {ids.size} renamed roles in reverse order, checked {a.plans.length} plans and rejected stale references."

end OpaqueRoles

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "OpaqueRoles FILE")
  OpaqueRoles.run file
