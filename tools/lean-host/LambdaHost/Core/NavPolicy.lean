import LambdaHost.Core.ListItem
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
def roleGrant := "AccessRoleIsAuthorizedForPermissionOnFunction"
def organizationGrant := "OrganizationIsAuthorizedForPermissionOnFunction"

/-- An app names here the fact type that answers whether a caller may follow a link. One of a user alone permits the
users it holds every operation on every resource. -/
def designated := "AppAnswersAuthorizationWithFactType"

/-- The fact types of a user alone, where an app can name one of them. -/
def gates (fts : Types) : List String :=
  if (fts.lookup designated).isNone then [] else
    fts.filterMap fun (k, ns) => if ns == [["User"]] then some k else none

/-- What an app's own gate is read from, the players of each fact type as text. -/
def gated (fts : List (String × List String)) : List String :=
  if (fts.lookup designated).isNone then [] else designated :: (fts.filter (·.2 == ["User"])).map Prod.fst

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
  roleGrant, organizationGrant]

/-- The activation check is global, but needs only a witness. A package
that imports the vocabulary need not have its own users, and one whose
readings say a user needs none. A caller whom the fact type an app names
holds is asked nothing more. -/
def activation (m : Bootstrap.Mapping) (fts : Types) (ik : String) (users : Bool) : String :=
  let declared := witness m fts ik "i" fun cs => do
    let ty ← cs[1]?
    return [ty ++ " = 'User'"]
  let holds := policies.map fun k => witness m fts k "p" fun _ => some []
  let named := (gates fts).map fun k => witness m fts designated "d" fun cs => do
    let ft ← cs[1]?
    let holds := witness m fts k "u" fun us => us.head?.map fun id => [id ++ " = ?1"]
    return [ft ++ " = '" ++ k ++ "'", holds]
  "SELECT 'T' WHERE (" ++ " OR ".intercalate (if users then ["1"] else declared :: holds) ++ ")" ++
    if named.isEmpty then "" else " AND NOT (?1 <> '' AND (" ++ " OR ".intercalate named ++ "))"

def authenticated (m : Bootstrap.Mapping) (fts : Types) : String :=
  let ok := witness m fts auth "u" fun cs => do
    let [id] := cs | none
    return [id ++ " = ?1"]
  "SELECT 'T' WHERE ?1 <> '' AND " ++ ok

/-- A user-specific grant and a public grant both give permission.
Even a different user's grant reserves a field or trigger against the
fallback permission of its table, and so does the grant of a role or an
organization that nobody is in yet. Probe by function and operation first.
At most two rows can be returned for each requested spelling. -/
def permissions (m : Bootstrap.Mapping) (fts : Types) : String :=
  let named := fun (mine : Bool) => witness m fts grants "g" fun cs => do
    let [id, op, fn] := cs | none
    return [fn ++ " = w.raw", op ++ " = w.op"] ++ (if mine then [id ++ " = ?1"] else [])
  let shared := fun (k : String) => witness m fts k "r" fun cs => do
    let [_, op, fn] := cs | none
    return [fn ++ " = w.raw", op ++ " = w.op"]
  let general := witness m fts publicGrant "p" fun cs => do
    let [fn, op] := cs | none
    return [fn ++ " = w.raw", op ++ " = w.op"]
  -- An unknown address can still be granted by name. Keep the distinction
  -- between a denied address and a permitted address with no resource.
  "WITH wanted(raw, target, op) AS (" ++
    "SELECT json_extract(value,'$[0]'), json_extract(value,'$[1]'), json_extract(value,'$[2]') " ++
    "FROM (SELECT value FROM json_each(?2) UNION ALL SELECT value FROM json_each(?4)) UNION ALL SELECT ?3, ?3, 'read' WHERE ?2 = '{}' AND ?3 <> '') " ++
    "SELECT 'allow', w.op, w.target FROM wanted AS w WHERE " ++ named true ++ " OR " ++ general ++
    " UNION ALL SELECT 'specific', w.op, w.target FROM wanted AS w WHERE " ++ named false ++
    " OR " ++ shared roleGrant ++ " OR " ++ shared organizationGrant

/-- The inverse of the grant-name resolver, including a literal when
it resolves to itself. Ambiguous readings cannot grant either candidate. -/
def spellings (names : List String) (aliases : List (String × String)) (target : String) : List String :=
  let candidates := target :: (aliases.filter (·.2 == target)).map Prod.fst
  candidates.eraseDups.filter fun r => (resolveEvent names aliases r).getD r == target

def wanted (names : List String) (aliases : List (String × String))
    (op : String) (targets : List String) : List (String × String × String) :=
  targets.eraseDups.flatMap fun k => (spellings names aliases k).map fun r => (r,k,op)

/-- What each key of xs comes with, in the order of xs. -/
def gathered {α β : Type} (key : α → String) (val : α → β) (xs : List α) : Std.HashMap String (List β) :=
  xs.foldr (fun x h => h.insert (key x) (val x :: h.getD (key x) [])) {}

theorem gathered_getD {α β : Type} (key : α → String) (val : α → β) (xs : List α) (k : String) :
    (gathered key val xs).getD k [] = (xs.filter (key · == k)).map val := by
  unfold gathered
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Std.HashMap.getD_insert]
    by_cases h : (key x == k) = true
    · have e : key x = k := by simpa using h
      rw [ite_eq_left h, List.filter_cons_of_pos (p := (key · == k)) h, List.map_cons, ← ih, e]
    · rw [ite_eq_right h, List.filter_cons_of_neg (p := (key · == k)) h, ih]

/-- What the spellings of a target are read from: the names, and the readings by what they name and by what they say. -/
structure Spelled where
  names : Std.HashSet String
  said : Std.HashMap String (List String)
  meant : Std.HashMap String (List String)

def Spelled.of (names : List String) (aliases : List (String × String)) : Spelled :=
  { names := .ofList names, said := gathered Prod.fst Prod.snd aliases, meant := gathered Prod.snd Prod.fst aliases }

/-- resolveEvent, asked of the index. -/
def Spelled.resolve (s : Spelled) (event : String) : Option String :=
  if s.names.contains event then some event else
    match (s.said.getD event []).eraseDups with
    | [k] => some k
    | _ => none

theorem Spelled.resolve_eq (names : List String) (aliases : List (String × String)) (event : String) :
    (Spelled.of names aliases).resolve event = resolveEvent names aliases event := by
  simp only [Spelled.resolve, Spelled.of, gathered_getD, Std.HashSet.contains_ofList, resolveEvent]
  by_cases h : names.contains event = true
  · simp only [h, ite_true]; rfl
  · simp only [h]
    generalize ((aliases.filter (·.1 == event)).map Prod.snd).eraseDups = ks
    match ks with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl

/-- wanted, asked of the index. -/
def Spelled.wanted (s : Spelled) (op : String) (targets : List String) : List (String × String × String) :=
  (eraseDupsH targets).flatMap fun k =>
    ((k :: s.meant.getD k []).eraseDups.filter fun r => (s.resolve r).getD r == k).map fun r => (r,k,op)

theorem Spelled.wanted_eq (names : List String) (aliases : List (String × String)) (op : String) (ts : List String) :
    (Spelled.of names aliases).wanted op ts = NavPolicy.wanted names aliases op ts := by
  simp only [Spelled.wanted, NavPolicy.wanted, spellings, Spelled.resolve_eq, eraseDupsH_eq]
  simp only [Spelled.of, gathered_getD]

/-- For each collection, the raw grant spellings to probe together with
the canonical name to return. Resource paths and direct action requests
have different footprints, including at the empty path. -/
def targetRows (m : Bootstrap.Mapping) (fts : Types) (routes : List (String × String)) (names : List String)
    (aliases : List (String × String)) : List ((String × String) × List (String × String × String)) := Id.run do
  let spelled := Spelled.of names aliases
  let tops := ((eraseDupsH (fts.flatMap Prod.snd)).map fun n =>
    (" ".intercalate n, String.join (m.top n)))
  let related := (Sql.ownFts m.group fts).filterMap fun (k, ns) => do
    let n ← ns.head?
    return (String.join (m.top n), m.own k)
  let nouns := gathered Prod.snd Prod.fst (tops.filter fun (name, top) => name.replace " " "" == top)
  let tableNames := fun n => n :: nouns.getD n []
  let entry := fun (kind table : String) (reads writes : List String) =>
    let ops := if kind == "resource" then ["create","update","delete"] else ["create"]
    ((kind, table), spelled.wanted "read" reads ++
      (if kind == "resource" then spelled.wanted "list" reads else []) ++
      ops.flatMap fun op => spelled.wanted op writes)
  let triggers := gathered Prod.fst Prod.snd routes
  let menus := (routes.map Prod.fst).eraseDups.map fun table =>
    entry "actions" table (tableNames table) (tableNames table ++ triggers.getD table [])
  let allNames := (routes.map Prod.fst).eraseDups.flatMap tableNames
  let menus := entry "actions" "" allNames (allNames ++ routes.map Prod.snd) :: menus
  -- a fact type read from another role is granted by its own name, or with the object type whose table holds it
  let turned := m.turned fts
  let granted := fun (c : Bootstrap.Turned) => c.own :: c.holder.toList.flatMap tableNames
  -- and a list that is part of another by its unary fact type or its subtype, or with that other
  let named := Std.HashMap.ofList (turned.map fun c => (c.name, c))
  let branches := (m.branches fts).foldl (fun h (at_, _, page) => h.insert at_ (page :: h.getD at_ []))
    ({} : Std.HashMap String (List String))
  let parts := fun (page : String) => (branches.getD page []).flatMap fun p =>
    p :: ((named[p]?).map granted).getD (tableNames p)
  let own := Std.HashMap.ofList ((Sql.ownFts m.group fts).map fun (k, ns) => (m.own k, ns)).reverse
  let players := Std.HashMap.ofList fts.reverse
  let objects := Std.HashSet.ofList (m.tables.filterMap fun (t,cols,ks) =>
    if ks == [t] && cols.head? == some t then some t else none)
  -- an entity's page links to its pages as a supertype or a subtype (Resource.alike)
  let kin := gathered Prod.fst Prod.snd (Resource.kin m)
  -- an entry of a list shows what its own page shows (ListItem)
  let shows := ListItem.shows m fts
  let links := gathered Prod.fst Prod.snd related
  let turns := gathered Bootstrap.Turned.player id turned
  let views := m.tables.map fun (table, cs, ks) =>
    let fields := if cs.head? == some table && ks == [table] then cs.tail else []
    let roles := own.getD table [] ++ fields.flatMap fun k => players.getD k []
    let refs := (roles.map fun n => String.join (m.top n)).eraseDups.filter objects.contains
    let across := (turns.getD table []).flatMap granted
    entry "resource" table (fields ++ (eraseDupsH (table :: links.getD table [] ++ refs ++ kin.getD table [])).flatMap tableNames ++
      across ++ parts table ++ shows.getD table [])
      (fields ++ tableNames table)
  let across := turned.map fun c =>
    let refs := ((players.getD c.fact []).map fun n => String.join (m.top n)).eraseDups.filter objects.contains
    -- a fact is entered in an entity's list by the grants of its fact type
    entry "resource" c.name (granted c ++ refs.flatMap tableNames ++ parts c.name ++ shows.getD c.name [])
      (if c.holder.isNone then [c.own, c.fact].eraseDups else [])
  -- what an App lists can be an object type that a supertype's table holds
  let under := (turned.filter fun c => c.columns.isEmpty && c.fact == Bootstrap.instances).map (·.own)
  let root := entry "resource" "" ((m.tables.map Prod.fst).flatMap tableNames ++ under) []
  return root :: views ++ across ++ menus

/-- Spellings as the text a statement binds. -/
def wantedText (ws : List (String × String × String)) : String :=
  (Lean.toJson (ws.map fun (raw, k, op) => [raw, k, op])).compress

/-- The spellings to probe for each place, but those that are alternate readings, and those that are, by the places that
have some. Both are probed (permissions), so a grant is found by either (projected_apart). -/
def apart (alternate : String → Bool) (rows : List ((String × String) × List (String × String × String))) :
    List ((String × String) × List (String × String × String)) ×
      List ((String × String) × List (String × String × String)) :=
  (rows.map fun x => (x.1, x.2.filter fun r => !alternate r.1),
    (rows.map fun x => (x.1, x.2.filter fun r => alternate r.1)).filter fun x => !x.2.isEmpty)

/-- Those texts by place. -/
def targets (rows : List ((String × String) × List (String × String × String))) : Obj :=
  Sql.keyed (rows.map fun x => .q [.q [.a x.1.1, .a x.1.2], .a (wantedText x.2)])

end Core.Serve.NavPolicy
