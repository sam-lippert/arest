import LambdaHost.Core.Rebuild
import LambdaHost.Core.Serve
import LambdaHost.Core.ReplayInputs
import LambdaHost.Core.Pages

/- SQLite access paths for addressed navigation and incremental repair.
These nonunique indexes change neither the keys chosen by rmap nor the
population reconstructed from the tables. -/
namespace Core.Serve
open Verbalization (Words)

/-- Sort sibling identifiers by stem and trailing decimal value. Comparing
significant digit counts before the digits avoids a machine integer limit.
The original identifier breaks ties and remains the navigation key. -/
def itemOrder (col : String) : List String :=
  let stem := s!"rtrim({col},'0123456789')"
  let digits := s!"ltrim(substr({col},length({stem})+1),'0')"
  [stem, s!"length({digits})", digits, col]

/-- One role-order index serves every prefix of a fact path. An object
path ends at its key. For a fact whose key is a leading prefix, fixing
that key already leaves at most one row for all subsequent roles. -/
private def needsPathIndex (n : String) (cs ks : List String) : Bool :=
  !(cs.head? == some n && ks == [n]) && !cs.isEmpty &&
    (ks.isEmpty || !ks.isPrefixOf cs)

/-- Zero-based role positions in the primary reading, in lookup order.
An empty list asks only whether the relation is populated. -/
private def navProbes : List (String × List Nat) :=
  [("UserIsAuthorizedForPermissionOnFunction", [2, 1, 0]),
   (Bootstrap.kept, [1]), (Bootstrap.descends, [1]),
   ("ObjectTypeInstanceMayTakeTransition", [0]),
   ("ObjectTypeInstanceIsCurrentlyInStatus", [0]),
   ("ObjectTypeInstanceHasPassedTransition", [0]),
   ("GuardGuardsTransition", [1]), ("GuardReferencesFactType", [1]),
   (hasRole, [0, 1]), (spans, [1, 0]), (classified, [0, 1]),
   ("UserIsAuthenticated", []),
   ("ObjectTypeHasPermission", [0, 1]),
   ("UserHasAccessRole", []),
   ("AccessRoleIsAuthorizedForPermissionOnFunction", []),
   ("OrganizationIsAuthorizedForPermissionOnFunction", [])]

/-- Physical identifiers are already quoted by the projection. -/
private def navIndexSql (name table : String) (cols : List String) (present : Option String) : String :=
  let predicate := present.map (fun c => " WHERE " ++ c ++ " IS NOT NULL")
  "CREATE INDEX IF NOT EXISTS " ++ Sql.quote ("arest.nav." ++ name) ++
    " ON " ++ table ++ " (" ++ Sql.commas cols ++ ")" ++ predicate.getD ""

/-- A separate fact table answers existence from any row. In an object
table the fact can be absent on most rows, so use the same presence
predicate as the projected query to index only its witnesses. -/
private def probeIndex (m : Bootstrap.Mapping) (fts : List (String × List Words))
    (k : String) (roles : List Nat) (suffix : String := "") : Option String := do
  let ns ← fts.lookup k
  let p ← Sql.projectionIn m.top m.own m.group k ns
  let cols ← roles.mapM fun i => p.columns[i]?
  if p.group.isNone then
    guard (!cols.isEmpty)
    let (n, cs, ks) ← m.tables.find? fun t => Sql.quote t.1 == p.table
    guard (!cols.isPrefixOf (ks.map Sql.quote))
    guard (!(needsPathIndex n cs ks && cols.isPrefixOf (cs.map Sql.quote)))
  if p.group.isSome && cols.head? == some p.table then
    -- The key already identifies at most one row. Presence probes for a
    -- public grant still need to skip absent optional values.
    guard (k == "ObjectTypeHasPermission")
  let keys := if cols.isEmpty then [p.table] else cols
  return navIndexSql ("probe." ++ k ++ suffix) p.table keys (p.group.map Prod.snd)

/-- A bare identifier can introduce a primitive entity or an independent
value. A subtype is filed through its identifying population. An
objectification requires its participants, even when its name happens
to match a table or the primary reading of another predicate. -/
private def referenceNouns (m : Bootstrap.Model) (ik : String) : List Words :=
  if ik.isEmpty then [] else
  let named := fun (k : String) => (ofType m.controls k).filterMap List.head?
  let excluded := named Bootstrap.sub ++ named "ObjectTypeObjectifiesFactType"
  let independent := named Bootstrap.independent
  (ofType m.controls Bootstrap.objectKind).filterMap fun
    | [n, kind] => if !excluded.contains n && (kind == "entity" || independent.contains n) then
        some (n.splitOn " ") else none
    | _ => none

/-- Recover the writer's bindings from the same primary readings and
storage choices as the map. Role lookup follows the physical table of
the player. Filing still follows every declared supertype, including
those stored separately. What the app says of itself, where it is not
given, is the obligations of the model, each named by its roles. -/
def replayApp (m : Bootstrap.Model) (s : CSchema) (ms : List Machine) (says : Option Says := none) : App :=
  let fts := m.fts
  let mapping := m.mapping
  let places := inputPlaces m s
  let primary := m.speech.filterMap fun f => do
    let r ← f.readings.head?
    return (Verbalization.render f r, f.name)
  let key := fun (r : Verbalization.BReading) => (primary.lookup r.unbind).getD ""
  let ik := key instReading
  let refs := referenceNouns m ik
  let nouns := (fts.flatMap Prod.snd ++ refs).eraseDups
  let table := fun n => String.join (mapping.top n)
  let pl : Plays := {
    tops := nouns.flatMap fun n =>
      ([String.join n, " ".intercalate n].eraseDups.map fun alias => (alias, table n))
    roles := fts.flatMap fun (k,ns) => ns.mapIdx fun i n => (table n, k, i+1) }
  let names := mapping.plans.filterMap fun
    | .q (.a k :: _) => some k
    | _ => none
  let player := fun k j => " ".intercalate (((fts.lookup k).getD []).getD j [])
  let says := says.getD { D := m.duties, dns := tnames m.duties player [] "deontic " }
  let cur := key ⟨Join.instanceNoun, [(["is", "currently", "in"], [], ["Status"])], []⟩
  let passed := key ⟨Join.instanceNoun, [(["has", "passed"], [], ["Transition"])], []⟩
  let A : App := {
    S := s, P := places, names, ms, ik, pl, cur, passed
    ns := vnames s player, tabs := mapping.tables, pages := mapping.pages fts
    fl := inputFiling m places ik
    up := Membership.linksOf m.links
    references := refs.map (" ".intercalate ·)
    independent := m.independentTypes.map (" ".intercalate ·)
    mandatoryQueries := [s, says.D].flatMap (mandatoryLookups mapping fts · ik)
    witnessQueries := [s, says.D].flatMap (witnessLookups mapping fts ·)
    says
    dflts := dfltsOf s places [ik, cur, passed]
    fts := fts.map fun (k, ns) => (k, ns.map (" ".intercalate ·)) }
  A.withRoles (inputFiling m ((ik, 2) :: names.map (·, 0)) ik)

/-- The index projection also accepts older snapshots. Index selection
uses roles and filings and does not require bare reference eligibility. -/
def indexApp (m : Bootstrap.Model) (s : CSchema) (ms : List Machine) : App :=
  (replayApp m s ms).withReach

/-- Reverse lookups used by filing support, entity withdrawal and
delete blockers. Only entered roles that file an identifier or name
an item table can require this access path. Scalar fields alone do
not justify indexes. Positions are in primary reading order. -/
def reverseRoles (A : App) : List (String × Nat) :=
  let filed := A.fl.flatMap fun (k, rs) => rs.map fun (i, _) => (k, i)
  let items := A.tabs.filterMap fun (t, cs, ks) =>
    if cs.head? == some t && ks == [t] then some t else none
  let blockers := A.pl.roles.filterMap fun (t, k, i) =>
    if items.contains t && (A.P.lookup k).isSome then some (k, i) else none
  (filed ++ blockers).eraseDups

/-- Supplemental paths for fresh and reconstructed stores. The roles
issued to app:roles are one-based in primary reading order. Resolve
each through the same projection as Sql.roleReads. The memberships are
read through the rows kept of them, so those carry the indexes. -/
def navIndexes (mapping : Bootstrap.Mapping) (fts : List (String × List Words))
    (events : List String := []) (roles : List (String × Nat) := []) : List String :=
  let mapping := { mapping with tables := mapping.tables ++ (Bootstrap.keptPlayers mapping.group fts).toList.map fun ns =>
    let cs := (List.range ns.length).map (Sql.ownCol ns)
    (mapping.own Bootstrap.kept, cs, cs) }
  -- the pages of a fact type read from another role begin with a lookup of that role
  let across := Std.HashSet.ofList ((mapping.turned fts).map (·.name))
  let fts := Bootstrap.storedTypes mapping.group fts
  let paths := mapping.tables.filterMap fun (n, cs, ks) =>
    if cs.head? == some n && ks == [n] then
      some (navIndexSql ("items." ++ n) (Sql.quote n) (itemOrder (Sql.quote n)) none)
    else if needsPathIndex n cs ks then
      some (navIndexSql ("path." ++ n) (Sql.quote n) (cs.map Sql.quote) none)
    else none
  let probes := navProbes.filterMap fun (k, roles) => probeIndex mapping fts k roles
  -- A guard can be attached after publication. A first-role lookup
  -- normally uses the item key or fact path, except for a reversed
  -- absorption. The reverse event read can bind any trigger position.
  let extra := fts.flatMap fun (k, ns) =>
    let reverse := mapping.group k ns == some 1
    let positions := if events.contains k then List.range ns.length
      else (List.range ns.length).filter fun i => (reverse && i == 0) || roles.contains (k, i+1) ||
        across.contains s!"{mapping.own k}.{i + 1}"
    positions.filterMap fun i => do
      guard (!navProbes.any fun (n, js) => n == k && js.head? == some i)
      probeIndex mapping fts k [i] (".role." ++ toString (i + 1))
  (paths ++ probes ++ extra).mergeSort (fun a b => decide (a ≤ b))

end Core.Serve
