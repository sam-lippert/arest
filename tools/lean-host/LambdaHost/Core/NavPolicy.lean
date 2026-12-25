import LambdaHost.Core.Serve
import LambdaHost.Core.Pages
import Lean.Data.Json

/- A route selects a finite set of possible permission targets. The bound
parameter contains only those targets and their unambiguous readings.
Policy and guard facts remain in the database. -/
namespace Core.Serve.NavPolicy
open Verbalization (Words)

abbrev Types := List (String × List Words)
def auth := "UserIsAuthenticated"
def grants := "UserIsAuthorizedForPermissionOnFunction"
def publicGrant := "ObjectTypeHasPermission"

/-- Read mapped columns in conceptual role order. Every argument to a
predicate is a compiler expression or a parameter, never a request value.
A grouped fact additionally requires a populated cell. -/
private def witness (m : Bootstrap.Mapping) (fts : Types) (k aliasName : String)
    (predicate : List String → Option (List String)) : String := Id.run do
  let some ns := fts.lookup k | return "0"
  let some p := Sql.projectionIn m.top m.own m.group k ns | return "0"
  let col := fun c => aliasName ++ "." ++ c
  let some tests := predicate (p.columns.map col) | return "0"
  let tests := tests ++ p.group.toList.map fun (_, c) => col c ++ " IS NOT NULL"
  let clause := if tests.isEmpty then "" else " WHERE " ++ " AND ".intercalate tests
  return s!"EXISTS (SELECT 1 FROM main.{p.table} AS {aliasName}{clause})"

/-- The fact types that say who may. -/
def policies : List String := [auth, grants, publicGrant, "UserHasAccessRole",
  "AccessRoleIsAuthorizedForPermissionOnFunction", "OrganizationIsAuthorizedForPermissionOnFunction"]

/-- The activation check is global, but needs only a witness. A package
that imports the vocabulary need not have its own users. -/
def activation (m : Bootstrap.Mapping) (fts : Types) (ik : String) : String :=
  let declared := witness m fts ik "i" fun cs => do
    let ty ← cs[1]?
    return [ty ++ " = 'User'"]
  let holds := policies.map fun k => witness m fts k "p" fun _ => some []
  "SELECT 'T' WHERE " ++ " OR ".intercalate (declared :: holds)

def authenticated (m : Bootstrap.Mapping) (fts : Types) : String :=
  let ok := witness m fts auth "u" fun cs => do
    let [id] := cs | none
    return [id ++ " = ?1"]
  "SELECT 'T' WHERE ?1 <> '' AND " ++ ok

/-- A user-specific grant and a public grant both give permission.
Even a different user's grant reserves a field or trigger against the
fallback permission of its table. Probe by function and operation first.
At most two rows can be returned for each requested spelling. -/
def permissions (m : Bootstrap.Mapping) (fts : Types) : String :=
  let named := fun (mine : Bool) => witness m fts grants "g" fun cs => do
    let [id, op, fn] := cs | none
    return [fn ++ " = w.raw", op ++ " = w.op"] ++ (if mine then [id ++ " = ?1"] else [])
  let general := witness m fts publicGrant "p" fun cs => do
    let [fn, op] := cs | none
    return [fn ++ " = w.raw", op ++ " = w.op"]
  -- An unknown address can still be granted by name. Keep the distinction
  -- between a denied address and a permitted address with no resource.
  "WITH wanted(raw, target, op) AS (" ++
    "SELECT json_extract(value,'$[0]'), json_extract(value,'$[1]'), json_extract(value,'$[2]') " ++
    "FROM json_each(?2) UNION ALL SELECT ?3, ?3, 'read' WHERE ?2 = '{}' AND ?3 <> '') " ++
    "SELECT 'allow', w.op, w.target FROM wanted AS w WHERE " ++ named true ++ " OR " ++ general ++
    " UNION ALL SELECT 'specific', w.op, w.target FROM wanted AS w WHERE " ++ named false

/-- Actor-bound triggers still require a verified actor. The shared
guard decision is applied separately to eligible routes. -/
def blocked (m : Bootstrap.Mapping) (fts : Types) : String :=
  let actor := witness m fts Core.hasRole "h" fun cs => do
    let ft ← cs[0]?
    let role ← cs[1]?
    let bound := witness m fts Core.spans "s" fun cols => do
      let key ← cols[0]?
      let r ← cols[1]?
      let aw := witness m fts Core.classified "c" fun fields => do
        let k ← fields[0]?
        let kind ← fields[1]?
        return [k ++ " = " ++ key, kind ++ " = 'AW'"]
      return [r ++ " = " ++ role, aw]
    return [ft ++ " = json_extract(v.value,'$[1]')", bound]
  "SELECT json_extract(v.value,'$[0]') FROM json_each(?1) AS v WHERE " ++ actor

/-- The inverse of the grant-name resolver, including a literal when
it resolves to itself. Ambiguous readings cannot grant either candidate. -/
def spellings (names : List String) (aliases : List (String × String)) (target : String) : List String :=
  let candidates := target :: (aliases.filter (·.2 == target)).map Prod.fst
  candidates.eraseDups.filter fun r => (resolveEvent names aliases r).getD r == target

def wanted (names : List String) (aliases : List (String × String))
    (op : String) (targets : List String) : List (String × String × String) :=
  targets.eraseDups.flatMap fun k => (spellings names aliases k).map fun r => (r,k,op)

/-- For each collection, the raw grant spellings to probe together with
the canonical name to return. Resource paths and direct action requests
have different footprints, including at the empty path. -/
def targetRows (m : Bootstrap.Mapping) (fts : Types) (routes : List (String × String)) (names : List String)
    (aliases : List (String × String)) : List ((String × String) × List (String × String × String)) := Id.run do
  let tops := ((fts.flatMap Prod.snd).eraseDups.map fun n =>
    (" ".intercalate n, String.join (m.top n)))
  let related := (Sql.ownFts m.group fts).filterMap fun (k, ns) => do
    let n ← ns.head?
    return (String.join (m.top n), m.own k)
  let tableNames := fun n => n :: tops.filterMap fun (name, top) =>
    if top == n && name.replace " " "" == n then some name else none
  let entry := fun (kind table : String) (reads writes : List String) =>
    let ops := if kind == "resource" then ["create","update","delete"] else ["create"]
    ((kind, table), wanted names aliases "read" reads ++
      (if kind == "resource" then wanted names aliases "list" reads else []) ++
      ops.flatMap fun op => wanted names aliases op writes)
  let menus := (routes.map Prod.fst).eraseDups.map fun table =>
    let ts := (routes.filter (·.1 == table)).map Prod.snd
    entry "actions" table (tableNames table) (tableNames table ++ ts)
  let allNames := (routes.map Prod.fst).eraseDups.flatMap tableNames
  let menus := entry "actions" "" allNames (allNames ++ routes.map Prod.snd) :: menus
  -- a fact type read from another role is granted by its own name, or with the object type whose table holds it
  let turned := m.turned fts
  let granted := fun (c : Bootstrap.Turned) => c.own :: c.holder.toList.flatMap tableNames
  let own := (Sql.ownFts m.group fts).map fun (k, ns) => (m.own k, ns)
  let objects := m.tables.filterMap fun (t,cols,ks) =>
    if ks == [t] && cols.head? == some t then some t else none
  let views := m.tables.map fun (table, cs, ks) =>
    let fields := if cs.head? == some table && ks == [table] then cs.tail else []
    let links := (related.filter (·.1 == table)).map Prod.snd
    let roles := (own.lookup table).getD [] ++ fields.flatMap fun k => (fts.lookup k).getD []
    let refs := (roles.map fun n => String.join (m.top n)).eraseDups.filter objects.contains
    let across := (turned.filter (·.player == table)).flatMap granted
    entry "resource" table (fields ++ (table :: links ++ refs).eraseDups.flatMap tableNames ++ across)
      (fields ++ tableNames table)
  let across := turned.map fun c =>
    let refs := (((fts.lookup c.fact).getD []).map fun n => String.join (m.top n)).eraseDups.filter objects.contains
    entry "resource" c.name (granted c ++ refs.flatMap tableNames) []
  let root := entry "resource" "" ((m.tables.map Prod.fst).flatMap tableNames) []
  return root :: views ++ across ++ menus

/-- Spellings as the text a statement binds. -/
def wantedText (ws : List (String × String × String)) : String :=
  (Lean.toJson (ws.map fun (raw, k, op) => [raw, k, op])).compress

/-- Those texts by place. -/
def targets (rows : List ((String × String) × List (String × String × String))) : Obj :=
  Sql.keyed (rows.map fun x => .q [.q [.a x.1.1, .a x.1.2], .a (wantedText x.2)])

end Core.Serve.NavPolicy
