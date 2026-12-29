import LambdaHost.Core.NavMap
import LambdaHost.Core.NavGrant
import LambdaHost.Core.GuardImpact
import Std.Data.HashMap

/-! Dependencies of the *served* resource, including reads that return
no rows. A role index is one-based, as in app:roles. A path position is
the number of segments to skip, starting with the collection at zero.
The application binds the addresses. A transport only compares a bound
probe with the arguments of a committed statement. -/
namespace Core.WatchPlan
open Serve

abbrev Probe := String × List (Nat × Nat)

def anyRow (k : String) : Probe := (k, [])

/-- The grouping role is stable under replacement. A put replacing the
other role can withdraw its previous value without naming it in the
bound parameters. In that case revisit the relation conservatively. -/
def player (k : String) (group : Option Nat) (role : Nat) : Probe :=
  if group.any (fun j => j+1 != role) then anyRow k else (k, [(role,1)])

def fixed (k : String) (depth : Nat) : Probe :=
  (k, (List.range depth).map fun i => (i+1,i+1))

def accepts (path : List String) (f : Fact) (probe : Probe) : Prop :=
  f.1 = probe.1 ∧ ∀ p ∈ probe.2, f.2[p.1-1]? = path[p.2]?

/-- The very policy relations that can activate access control, revoke
authentication, add a public grant, reserve a specific permission, or
permit a caller by the fact type an app names. -/
def policy (A : App) : List Probe :=
  ([A.ik, NavPolicy.auth, NavPolicy.grants, NavPolicy.publicGrant, "UserHasAccessRole",
    "AccessRoleIsAuthorizedForPermissionOnFunction",
    "OrganizationIsAuthorizedForPermissionOnFunction"] ++ NavPolicy.gated A.fts).map anyRow

private def pushAt {α : Type} (h : Std.HashMap String (Array α)) (k : String) (v : α) :
    Std.HashMap String (Array α) :=
  h.insert k ((h.getD k #[]).push v)

/-- What the routes' dependencies read, formed once for every route: the fact types grouped into each object type's
table with the role that keys them, the own fact types whose first role each table plays, each table's role plays, the
fact types each own table holds, each fact type's grouping, the tables of the machines' object types, and the policy
relations that every route reads. -/
structure Shared where
  rows : Std.HashMap String (Array (String × Nat))
  links : Std.HashMap String (Array String)
  plays : Std.HashMap String (Array (String × Nat))
  owners : Std.HashMap String (Array String)
  groups : Std.HashMap String (Option Nat)
  machines : List String
  turned : Std.HashMap String String
  values : List String
  policy : List Probe

def shared (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) : Shared :=
  let owns := Sql.ownFts m.group fts
  { rows := fts.foldl (fun h (k, ns) => match m.group k ns with
      | some j => match ns[j]? with
        | some n => pushAt h (String.join (m.top n)) (k, j + 1)
        | none => h
      | none => h) {}
    links := owns.foldl (fun h (k, ns) => match ns.head? with
      | some n => pushAt h (String.join (m.top n)) k
      | none => h) {}
    plays := A.pl.roles.foldl (fun h (t, k, i) => pushAt h t (k, i)) {}
    owners := owns.foldl (fun h (k, _) => pushAt h (m.own k) k) {}
    groups := fts.foldl (fun h (k, ns) => if h.contains k then h else h.insert k (m.group k ns)) {}
    machines := A.ms.filterMap fun sm => A.pl.tops.lookup sm.ty
    turned := .ofList ((m.turned fts).map fun c => (c.name, c.fact))
    values := m.values.map String.join
    policy := policy A }

/-- What tells of an instance beside its own row (Mapping.wide): the memberships of the instance, or of any. -/
private def known (A : App) (probe : Probe) : List Probe := if A.ik.isEmpty then [] else [probe]

/-- Include the item's own row, all first-role links, and every reverse
role that can prevent deletion. A machine can acquire another guard
reference without recompilation. Its partial event contains only the
addressed subject, so every possible witness is a first-role probe. -/
private def item (A : App) (sh : Shared) (table : String) (grouped : List (String × Nat)) : List Probe :=
  let probe := fun (k : String) (i : Nat) => player k (sh.groups.getD k none) i
  let own := grouped.map fun (k,i) => probe k i
  let links := (sh.links.getD table #[]).toList.map fun k => probe k 1
  let blockers := (sh.plays.getD table #[]).toList.map fun (k, i) => probe k i
  let decisions := if sh.machines.contains table then
      [Guard.attaches, Guard.references, Core.hasRole, Core.spans, Core.classified].map anyRow ++
      A.shown.map (fun k => probe k 1)
    else []
  eraseDupsH (probe A.cur 1 :: known A (probe A.ik 1) ++ own ++ links ++ blockers ++ decisions)

def dependencies (A : App) (sh : Shared) (route : Resource.Route) : List Probe :=
  let base := sh.policy
  let rows := (sh.rows.getD route.table #[]).toList
  if route.kind == "item" then
    base ++ item A sh route.table rows
  else if route.itemCollection then
    let played := if sh.values.contains route.table then (sh.plays.getD route.table #[]).toList else []
    eraseDupsH (base ++ known A (anyRow A.ik) ++ (rows ++ played).map fun (k,_) => anyRow k)
  else
    let owners := (sh.owners.getD route.table #[]).toList
    -- a fact read from another role can go by a write that names it by its key alone
    if let some k := sh.turned[route.table]? then base ++ [anyRow k] else
    if owners.isEmpty then [] else base ++ owners.map fun k => fixed k route.fixed.length

def encode (p : Probe) : Obj :=
  .q [.a p.1, .q (p.2.map fun (i,j) => .q [.n i, .n j])]

def routeRow (A : App) (sh : Shared) (r : Resource.Route) : Obj :=
  .q [Resource.routeKey r.table r.fixed.length, .q ((dependencies A sh r).map encode)]

def index (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) : Obj :=
  (keyedP (.q [.n 1, .q ((Resource.routes (m.pages fts)).map (routeRow A (shared m fts A)))])).getD (.q [])

def select (ix : Obj) : Form :=
  let key := Form.pair (.sel 1) (.comp (.prim "length") (.prim "tl"))
  .comp (.prim "theta:at_key") (.pair key (.const ix))

/-- Over a nonempty path and a binding, substitute the selected path
segment for the offset and preserve the conceptual role number. -/
def bind : Form :=
  let slot := fun n => Form.comp (.sel n) (.sel 2)
  let value := Form.comp (.sel 1) (.comp (.prim "theta:drop") (.pair (.sel 1) (slot 2)))
  let argument := Form.pair (slot 1) value
  .pair (slot 1) (.comp (.alpha argument) (.comp (.prim "distl") (.pair (.sel 1) (slot 2))))

/-- app:watchPlan takes the same path operand as a resource. Empty output
requires a fresh projection for every change. -/
def plan (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App) : Form :=
  let chosen := select (index m fts A)
  let probes := Form.comp (.cond (.prim "null") (.const (.q [])) (.comp (.sel 2) (.sel 1))) chosen
  .cond (.prim "null") (.const (.q ((policy A).map encode)))
    (.comp (.alpha bind) (.comp (.prim "distl") (.pair (.prim "id") probes)))

/-- app:watchWrites uses the same statement identities that the census
indexes for app:put_steps and app:drop_steps. No statement is parsed. What a change keeps of the facts entered since is
said by a name of its own, which no projection reads. -/
def writes (m : Bootstrap.Mapping) (_fts : NavPolicy.Types) : Form := .const (.q (m.plans ++ [Sql.sinceRow]))

theorem stable_key (k : String) (group : Option Nat) (i : Nat) (table id : String) (xs : List String)
    (h : xs[i-1]? = some id) : accepts [table,id] (k,xs) (player k group i) := by
  unfold player
  split <;> simp [accepts, anyRow, h]

theorem fixed_roles (k table : String) (path xs : List String) :
    accepts (table :: path) (k,xs) (fixed k path.length) ↔
      ∀ i < path.length, xs[i]? = path[i]? := by
  simp [accepts, fixed]

theorem selected (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (A : App)
    (size : (Resource.routes (m.pages fts)).length < 2^62) (table : String) (xs : List Obj) :
    evF (select (index m fts A)) (.q (.a table :: xs)) =
      some (.q (((Resource.routes (m.pages fts)).filter fun r =>
        r.table == table && r.fixed.length == xs.length).map (routeRow A (shared m fts A)))) := by
  obtain ⟨ix, hi, look⟩ := Keyed.keyed_find
    ((Resource.routes (m.pages fts)).map (routeRow A (shared m fts A))) (by
      intro x hx
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨_,_,rfl⟩) (by simpa using size)
  rw [index, hi]
  change atKeyP (.q [Resource.routeKey table xs.length, ix]) = _
  rw [(look _).1, List.filter_map]
  have test (r : Resource.Route) :
      Obj.beq (Keyed.headO (routeRow A (shared m fts A) r)) (Resource.routeKey table xs.length) =
        (r.table == table && r.fixed.length == xs.length) := by
    change (r.table == table && (r.fixed.length == xs.length && true)) = _
    rw [Bool.and_true]
  simp only [Function.comp_def, test]

structure Correct : Prop where
  roles : ∀ k g i t id (xs : List String), xs[i-1]? = some id →
    accepts [t,id] (k,xs) (player k g i)
  replacement : ∀ k j i, j + 1 ≠ i → player k (some j) i = anyRow k
  tuple : ∀ k table path xs, accepts (table :: path) (k,xs) (fixed k path.length) ↔
    ∀ i < path.length, xs[i]? = path[i]?
  route : ∀ (m : Bootstrap.Mapping) fts A, (Resource.routes (m.pages fts)).length < 2^62 → ∀ table xs,
    evF (select (index m fts A)) (.q (.a table :: xs)) =
      some (.q (((Resource.routes (m.pages fts)).filter fun r =>
        r.table == table && r.fixed.length == xs.length).map (routeRow A (shared m fts A))))
  statements : ∀ m fts x, evF (writes m fts) x = some (.q (m.plans ++ [Sql.sinceRow]))

theorem correct : Correct where
  roles := stable_key
  replacement := by intro k j i ne; simp [player, ne]
  tuple := fixed_roles
  route := selected
  statements _ _ _ := rfl

end Core.WatchPlan
