import LambdaHost.Core.Resource
import LambdaHost.Core.NavPolicy
import LambdaHost.Core.SchemaView

/- Executable hypermedia in a compiled application. The read server recovered
from declarations has no write definitions and keeps its forecast only. -/
namespace Core.Serve.Commands

private def text (s : String) := Form.const (.a s)
private def num (n : Nat) := Form.const (.n n)
private def empty := Form.const (.q [])
private def atF (n : Nat) (f : Form) := Form.comp (.sel n) f
private def val (n : Nat) (f : Form) := atF 2 (atF n f)
private def unary (op : String) (x : Form) := Form.comp (.prim op) x
private def bin (op : String) (x y : Form) := unary op (.pair x y)
private def eqF := bin "eq"
private def has := bin "member"
private def cat := bin "cat"
private def prop (s : String) (x : Form) := Form.pair (text s) x
private def isEmpty := unary "null"
private def neg := unary "not"
private def both := bin "and"
private def either (x y : Form) := neg (both (neg x) (neg y))
private def keep (pred rows : Form) := Form.comp (.filter pred) rows
private def project (f rows : Form) := Form.comp (.alpha f) rows

def may := "ObjectTypeInstanceMayTakeTransition"

private def query (sql : String) (params : List Form) : Form :=
  unary "sqlite:query" (listF [dbF, text sql, listF params])

private def indexedBy (ix : Form) (key fallback : Form) : Form :=
  .comp (.cond (isEmpty (.prim "id")) fallback (atF 2 (.sel 1))) (bin "theta:at_key" key ix)

private def indexed (ix : Obj) (key fallback : Form) : Form := indexedBy (.const ix) key fallback

/-- The policy call carries the surface and addressed table as well as the
database and caller. Only grants for that view's possible links, fields,
and commands can enter the returned lists. -/
private def accessAt (kind : String) (table : Form) : Form :=
  unary "app:access" (listF [dbF, .sel 2, .pair (text kind) table])

/-- An address to submit to: the Transition, the fact type whose fact fires it, the position of the instance's role in
that, the Status it leads to, the collection the instance is in, each other role with its noun, the object type whose
machine it is, the Status it leaves, and whether one of the other roles is the caller's own to fill (Actor.rolesOf). -/
structure Route where
  tr : String
  k : String
  pos : Nat
  dst : String
  table : String
  fields : List (String × String)
  ty : String
  src : String
  signed : Bool

def Route.obj (r : Route) : Obj := .q [.a r.tr, .a r.k, .n r.pos, .a r.dst, .a r.table,
  .q (r.fields.map fun f => .q [.a f.1, .a f.2]), .a r.ty, .a r.src, tv r.signed]

/-- Only writable triggers with an unambiguous subject and an addressable
object get a route, one for each Status their Transition leaves, in the
machine's order. Field keys are primary role positions, never labels. An
event whose own subject is the caller has none. -/
def routes (A : App) : List Route :=
  A.ms.flatMap fun m => m.steps.filterMap fun step => do
    let table ← A.pl.tops.lookup m.ty
    let (cs, ks) ← A.tabs.lookup table
    guard ((navPaths table cs ks).any (·.2 == "item"))
    let roles ← A.fts.lookup step.k
    guard (A.P.contains (step.k, roles.length) && !roles.any A.sealed.contains && !A.signed.contains (step.k, step.pos - 1))
    let fields := roles.zipIdx.filterMap fun (n, i) =>
      if i + 1 == step.pos then none else some (toString (i+1), n)
    return { step with table, fields, ty := m.ty, signed := A.signed.any (·.1 == step.k) }

/-- The grants of a view's caller. The spellings to probe stand by the view; those that are alternate readings may be
given by a form of their own. -/
def accessOver (m : Bootstrap.Mapping) (fts : NavPolicy.Types)
    (places : List ((String × String) × List (String × String × String))) (ik : String) (users : Bool)
    (others : Form := .const (NavPolicy.targets [])) : Form :=
  let named := !(NavPolicy.gates fts).isEmpty
  let active := if (users && !named) = true then text "T" else
    neg (isEmpty (query (NavPolicy.activation m fts ik users) (if named then [.sel 2] else [])))
  let authenticated := neg (isEmpty (query (NavPolicy.authenticated m fts) [.sel 2]))
  let wanted := indexed (NavPolicy.targets places) (.sel 3) (text "{}")
  let rows := query (NavPolicy.permissions m fts) [.sel 2, wanted, atF 2 (.sel 3), indexedBy others (.sel 3) (text "[]")]
  let targets := fun flag op => project (.sel 3)
    (keep (both (eqF (.sel 1) (text flag)) (eqF (.sel 2) (text op))) (.prim "id"))
  let permits := [targets "allow" "read", targets "allow" "create",
    targets "specific" "read", targets "specific" "create"] ++
    ["update","delete","list"].flatMap fun op => [targets "allow" op, targets "specific" op]
  let blank := fun flag => listF (text flag :: List.replicate permits.length empty)
  .cond active (.cond authenticated (.comp (listF (text "F" :: permits)) rows) (blank "F"))
    (blank "T")

/-- The spellings to probe for each view. -/
def probes (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (app : Option App) (available : List String)
    (aliases : List (String × String)) : List ((String × String) × List (String × String × String)) :=
  NavPolicy.targetRows m fts (app.toList.flatMap fun a => (routes a).map fun r => (r.table, r.k)) available aliases

def access (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (app : Option App)
    (available : List String) (ik : String) (users : Bool) (aliases : List (String × String)) : Form :=
  accessOver m fts (probes m fts app available aliases) ik users

/-- Keep both the spaced noun and its relational name as grant targets. The
pages of a fact type read from another role take the grants of the fact type
and, where an object type's table holds it, those of the object type. -/
def names (tops : List (String × String)) (n : Form) (turned : List Bootstrap.Turned := []) : Form :=
  let spaced := tops.filterMap fun (noun, top) =>
    if noun.replace " " "" == top then some (top, noun) else none
  let nouns := Std.HashMap.ofList spaced
  let across := turned.flatMap fun c => (c.own :: c.holder.toList.flatMap fun h => h :: nouns[h]?.toList).map
      (c.name, ·)
  let aliases := (spaced ++ across).map fun (x, y) => Obj.q [.a x, .a y]
  let index := (keyedP (.q [.n 1, .q aliases])).getD (.q [])
  bin "apndl" n (project (.sel 2) (bin "theta:at_key" n (.const index)))

private def intersects (xs ys : Form) : Form :=
  neg (isEmpty (keep (has (.sel 1) (.sel 2)) (bin "distr" xs ys)))

-- Existing read grants include enumeration until a separate list policy
-- is stated. A list grant never authorizes reading an individual item.
private def listable (target scope : Form) : Form :=
  either (intersects target (atF 10 scope)) (both (neg (intersects target (atF 11 scope)))
    (intersects target (atF 2 scope)))

/-- The paths that end at a list: a collection's name with the number of values that follow it. -/
def levels (tabs : Bootstrap.Tables) : List (String × Nat) := (Resource.routes tabs).filterMap fun r =>
  if r.kind == "prefix" || r.kind == "collection" then some (r.table, r.fixed.length) else none

/-- Whether a scope opens a page. A fact held as a column of an object type's table keeps the column's rule wherever it
is read from. -/
private def opensF (turned : List Bootstrap.Turned) (page scope : Form) : Form :=
  if turned.isEmpty then .const T else
    let k := indexed (Sql.keyed ((turned.filter (·.holder.isSome)).map fun c => .q [.a c.name, .a c.own])) page
        (text "")
    either (neg (has k (atF 4 scope))) (has k (atF 2 scope))

private def levelsO (tabs : Bootstrap.Tables) : Obj :=
  Sql.keyed ((levels tabs).map fun l => .q [Resource.routeKey l.1 l.2, T])

/-- Over ⟨access, call⟩: what the call reads, as the access shows it. -/
def shownF (stored tabs : Bootstrap.Tables) (turned : List Bootstrap.Turned) (tops : List (String × String))
    (read : Form) (writable : Bool) : Form :=
  -- Over ⟨access, resource⟩. The root and related tables both link by
  -- collection name. Collection members inherit the collection's grant.
  -- A caller who may read only some collections starts with all of those:
  -- the one that leads to another may be one they cannot read.
  let root := eqF (val 2 (.sel 2)) (text "root")
  let links := Form.cond root (Resource.collections (stored.map Prod.fst)) (val 4 (.sel 2))
  let linked := atF 1 (atF 2 (.sel 2))
  let allowed := both (listable (names tops linked turned) (.sel 1)) (opensF turned linked (.sel 1))
  let visible := project (.sel 2) (keep allowed (bin "distl" (.sel 1) links))
  let fields := val 6 (.sel 2)
  let fieldOk := either (neg (has (atF 1 (.sel 2)) (atF 4 (.sel 1))))
    (has (atF 1 (.sel 2)) (atF 2 (.sel 1)))
  let chosen := project (.sel 2) (keep fieldOk (bin "distl" (.sel 1) fields))
  let item := eqF (val 2 (.sel 2)) (text "item")
  let current := val 3 (.sel 2)
  let more := indexed (levelsO tabs) (.pair (atF 1 current) (unary "length" current)) (.const F)
  let inspect := intersects (names tops (atF 1 current) turned) (atF 2 (.sel 1))
  -- Listing a terminal identifier does not imply permission to open it.
  let children := Form.cond (either more inspect) links (project (.pair (.sel 1) empty) links)
  let result := listF [atF 1 (.sel 2), atF 2 (.sel 2), atF 3 (.sel 2),
    prop "links" (.cond (either root item) visible children), atF 5 (.sel 2),
    prop "facts" (.cond item chosen fields), if writable then atF 7 (.sel 2) else prop "actions" empty]
  .comp (.cond (eqF (atF 1 (.sel 1)) (text "T")) (.sel 2) result) (.pair (.sel 1) (.comp read (.sel 2)))

/-- Apply read grants to direct addresses and to links. A column with its
own grants requires an explicit grant, even on an otherwise readable item. -/
def restrict (stored tabs : Bootstrap.Tables) (turned : List Bootstrap.Turned) (tops : List (String × String))
    (read : Form) (writable : Bool) : Form :=
  let safe := shownF stored tabs turned tops read writable
  let path := Form.comp (argF 1) (.sel 2)
  let forbidden := listF [prop "status" (text "403"), prop "kind" (text "error"), prop "path" path,
    prop "links" empty, prop "columns" empty, prop "facts" empty, prop "actions" empty]
  let target := names tops (atF 1 path) turned
  let enumerates := indexed (levelsO tabs) (.pair (atF 1 path) (unary "length" (unary "tl" path))) (.const F)
  let addressable := both (opensF turned (atF 1 path) (.sel 1)) (.cond enumerates (listable target (.sel 1))
    (intersects target (atF 2 (.sel 1))))
  .comp (.pair (.sel 1) (.cond (isEmpty path) safe
    (.cond (either (eqF (atF 1 (.sel 1)) (text "T"))
      addressable) safe forbidden)))
    (.pair (accessAt "resource" (.cond (isEmpty (argF 1)) (text "") (atF 1 (argF 1)))) (.prim "id"))

/-- The visible roles of the primary predicate supply reference addresses, other than the page's own.
An address does not assert that a separate object row exists. Opening it
always goes through the ordinary authorized read. -/
def roleLinks (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types)
    (tops : List (String × String)) : Form :=
  let objects := mapping.tables.filterMap fun (t,cols,ks) =>
    if ks == [t] && cols.head? == some t then some t else none
  let roles := fts.filterMap fun (k,ns) => do
    let targets := ns.map fun n =>
      let t := String.join (mapping.top n)
      if objects.contains t then t else ""
    guard (targets.any (· != ""))
    return Obj.q [.a k,.q (targets.map .a)]
  let ix := (keyedP (.q [.n 1,.q roles])).getD (.q [])
  let bind := bin "theta:zip" (indexed ix (.sel 1) empty) (atF 1 (.sel 2))
  let possible := unary "concat" (project bind (val 6 (.sel 3)))
  let target := atF 1 (.sel 2)
  -- Over ⟨⟨scope, the page's path⟩, address⟩.
  let scope := atF 1 (.sel 1)
  let read := either (atF 1 scope) (intersects (names tops target) (atF 2 scope))
  let valid := both (neg (has (text "") (.sel 2))) (neg (eqF (.sel 2) (atF 2 (.sel 1))))
  let allowed := keep (both valid read) (bin "distl" (.pair (.sel 2) (val 3 (.sel 3))) possible)
  let caption := bin "implode" (text " · ") (.sel 2)
  project (.pair caption (.sel 2)) allowed

def ruleNotes (rules : List (String × String)) : Form :=
  let rows := rules.eraseDups.map fun (k,s) => Obj.q [.a k,.a s]
  let ix := (keyedP (.q [.n 1,.q rows])).getD (.q [])
  let facts := val 6 (.sel 3)
  let ordered := bin "theta:zip" (unary "theta:iota" (unary "length" facts)) facts
  let found := bin "theta:at_key" (atF 1 (.sel 2)) (.const ix)
  let notes := bin "distl" (.sel 1) (project (.sel 2) found)
  -- A visible conclusion alone cannot disclose hidden antecedents.
  .cond (atF 1 (.sel 2)) (unary "concat" (project notes ordered)) empty

def topsOf (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) :=
  (eraseDupsH (fts.flatMap Prod.snd)).map fun n => (" ".intercalate n, String.join (mapping.top n))

/-- Carry the caller and their grants through both the read and its offered
forms. Filter before verbalizing so hidden values cannot reappear. -/
def authorized (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types)
    (tops : List (String × String)) (speak : Form) (writable enumerateCollections : Bool)
    (known : Obj := Resource.plans mapping fts) : Form :=
  let read := Resource.read mapping fts writable enumerateCollections known
  let view := restrict mapping.tables (mapping.pages fts) (mapping.turned fts) tops read writable
  let spokenView := Form.comp speak (.sel 2)
  .comp (listF [dbF, atF 1 (.sel 2), .comp spokenView (.sel 2), .sel 3]) (listF [dbF, view, .sel 2])

/-- A fresh command uses the resource kind, path, visible facts, caller and grants.
Neither child links nor readings enter the menu. Collection access still
requires the ordinary list grant, even when its identifiers are not read. -/
def offers (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (known : Obj := Resource.plans mapping fts) : Form :=
  .comp (.prim "app:menu") (authorized mapping fts (topsOf mapping fts)
    (Resource.speak false) (writable := true) (enumerateCollections := false) known)

/-- Over ⟨scope, ⟨caption, address⟩⟩: whether the page may be led to. -/
private def leads (tops : List (String × String)) (turned : List Bootstrap.Turned) : Form :=
  let page := atF 1 (atF 2 (.sel 2))
  either (eqF (atF 1 (.sel 1)) (text "T")) (both (listable (names tops page turned) (.sel 1)) (opensF turned page (.sel 1)))

/-- The lists that a list is divided into, each unary fact type by its reading and each subtype by its name, the list
that it is a part of, and the lists that an entity is in: its object type's and those of the unary fact types that hold
of it, as far as the caller may see them. They are the collection controls of the paper's Theorem 2. -/
def listLinks (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (tops : List (String × String))
    (captions : List (String × String)) : Form :=
  let turned := mapping.turned fts
  let words := Std.HashMap.ofList captions
  let index := fun (rows : List (String × String × String)) => (keyedP (.q [.n 1, .q (rows.map fun (at_, name, page) =>
    .q [.a at_, .a (words.getD name name), .q [.a page]])])).getD (.q [])
  let branches := mapping.branches fts
  let own := tops.filterMap fun (noun, table) =>
    if noun.replace " " "" == table then some (table, noun, table) else none
  let spaced := Std.HashMap.ofList (tops.map fun (noun, _) => (noun.replace " " "", noun))
  let within := branches.map fun (at_, _, page) => (page, spaced.getD at_ at_, at_)
  let holding := (branches.filter fun b => (fts.lookup b.2.1).any (·.length == 1)).map fun (_, k, page) => (k, k, page)
  let found := fun (rows : List (String × String × String)) (key : Form) =>
    project (.prim "tl") (bin "theta:at_key" key (.const (index rows)))
  let path := val 3 (.sel 3)
  let kind := val 2 (.sel 3)
  let links : Form := .cond (eqF kind (text "collection")) (found (within ++ branches) (atF 1 path)) (.cond (eqF kind (text "item"))
    (cat (found own (atF 1 path)) (unary "concat" (project (found holding (.sel 1)) (val 6 (.sel 3))))) empty)
  project (.sel 2) (keep (leads tops turned) (bin "distl" (.sel 2) links))

/-- The addresses that a page refers to: the entities its facts name and the lists it is in or is divided into. -/
def referred (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (tops : List (String × String))
    (captions : List (String × String)) : Form :=
  cat (roleLinks mapping fts tops) (listLinks mapping fts tops captions)

/-- Carry the current status even at a terminal item. -/
def resourceWith (sayName : String) (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (ms : List Machine) (spoken writable : Bool) (cur : String)
    (rules : List (String × String) := []) (captions : List (String × String) := []) (hidden : List String := [])
    (known : Obj := Resource.plans mapping fts) : Form :=
  let tops := topsOf mapping fts
  let governed := (ms.filterMap fun m => tops.lookup m.ty).eraseDups
  let base := authorized mapping fts tops (Resource.speakWith sayName spoken) writable (enumerateCollections := true) known
  let item := eqF (val 2 (.sel 2)) (text "item")
  let path := val 3 (.sel 2)
  let machine := has (atF 1 path) (.const (.q (governed.map .a)))
  let statuses := project (.sel 3) (.comp (subjectRowsF [cur])
    (.pair (.sel 1) (atF 2 path)))
  let state := Form.comp (.cond (.prim "null") (text "") (.sel 1)) statuses
  let current := if governed.isEmpty || (fts.lookup cur).isNone then text "" else
    Form.cond item (.cond machine state (text "")) (text "")
  let tail := [prop "state" (.comp current (.pair (.sel 1) (.sel 3)))] ++
    (if writable then [prop "commands" (.prim "app:menu")] else []) ++
    [prop "references" (referred mapping fts tops captions), prop "explanations" (ruleNotes rules),
      prop "items" (ListItem.itemsF mapping fts hidden captions cur governed known)]
  .comp (.cond (eqF (val 2 (.sel 3)) (text "error")) (.sel 3) (cat (.sel 3) (listF tail))) base

/-- resourceWith, its parts formed side by side. -/
def resourceWithFast (sayName : String) (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (ms : List Machine) (spoken writable : Bool) (cur : String)
    (rules : List (String × String) := []) (captions : List (String × String) := []) (hidden : List String := [])
    (known : Obj := Resource.plans mapping fts) : Form :=
  let tops := topsOf mapping fts
  let governed := (ms.filterMap fun m => tops.lookup m.ty).eraseDups
  let read := Task.spawn fun _ =>
    authorized mapping fts tops (Resource.speakWith sayName spoken) writable (enumerateCollections := true) known
  let refers := Task.spawn fun _ => referred mapping fts tops captions
  let listed := Task.spawn fun _ => ListItem.itemsF mapping fts hidden captions cur governed known
  let item := eqF (val 2 (.sel 2)) (text "item")
  let path := val 3 (.sel 2)
  let machine := has (atF 1 path) (.const (.q (governed.map .a)))
  let statuses := project (.sel 3) (.comp (subjectRowsF [cur])
    (.pair (.sel 1) (atF 2 path)))
  let state := Form.comp (.cond (.prim "null") (text "") (.sel 1)) statuses
  let current := if governed.isEmpty || (fts.lookup cur).isNone then text "" else
    Form.cond item (.cond machine state (text "")) (text "")
  let tail := [prop "state" (.comp current (.pair (.sel 1) (.sel 3)))] ++
    (if writable then [prop "commands" (.prim "app:menu")] else []) ++
    [prop "references" refers.get, prop "explanations" (ruleNotes rules), prop "items" listed.get]
  .comp (.cond (eqF (val 2 (.sel 3)) (text "error")) (.sel 3) (cat (.sel 3) (listF tail))) read.get

@[csimp] theorem resourceWith_eq_resourceWithFast : @resourceWith = @resourceWithFast := by
  funext sayName mapping fts ms spoken writable cur rules captions hidden known
  rfl

/-! ### Where an App starts

An App starts with the object types it lists, which its readings conclude: of those it displays, the ones that no other
of them leads to (`App lists Object Type`, the ranks of the paper's Corollary 3). Where the store has no such fact, the
root lists what the map says no other collection leads to (Resource.read). -/

/-- What an App starts with. -/
def lists := "AppListsObjectType"

/-- Where an App lists an object type among the others, as far as its readings say. -/
def listsAt := "AppListsObjectTypeInPosition"

/-- The columns of the App and of the object type in the facts of what an App starts with, and the select expression of
those facts. -/
def listsRead (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) : Option (String × String × Sql.Projection) := do
  let ns ← fts.lookup lists
  guard (ns == [["App"], ["Object", "Type"]])
  let p ← Sql.projectionIn mapping.top mapping.own mapping.group lists ns
  let [app, type] := p.columns | none
  return (app, type, p)

/-- Over ⟨database, caller, [path, App]⟩: the lists that the App starts with, of no App named those of each, as far as
the caller may see them: a link to each by the name of its object type. They stand in the Position the App lists them in,
and those that have none after them by name. -/
def listed (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) : Form :=
  match listsRead mapping fts with
  | none => empty
  | some (app, type, p) =>
    let paged := Std.HashSet.ofList ((mapping.pages fts).map Prod.fst)
    let types := ((fts.flatMap Prod.snd) ++ mapping.links.map Prod.fst).eraseDups.filter fun n => paged.contains (String.join n)
    let index := (keyedP (.q [.n 1, .q (types.map fun n => .q [.a (" ".intercalate n), .q [.a (String.join n)]])])).getD
      (.q [])
    let place := match fts.lookup listsAt, mapping.tables.find? (·.1 == mapping.own listsAt) with
      | some [["App"], ["Object", "Type"], ["Position"]], some (t, [a, b, c], _) =>
        s!"COALESCE((SELECT MIN(CAST(x.{Sql.quote c} AS INTEGER)) FROM {Sql.quote t} AS x WHERE x.{Sql.quote b} = l.{type} " ++
          s!"AND (?1 = '' OR x.{Sql.quote a} = ?1)), 9223372036854775807), "
      | _, _ => ""
    let sql := s!"SELECT l.{type} FROM (SELECT DISTINCT {type} FROM ({p.selectCols p.columns}) WHERE ?1 = '' OR {app} = ?1) AS l " ++
      s!"ORDER BY {place}l.{type}"
    let given := Form.cond (isEmpty (unary "tl" (.sel 3))) (text "") (.cond (isEmpty (argF 2)) (text "") (argF 2))
    let rows := query sql [given]
    let links := unary "concat" (project (bin "theta:at_key" (.sel 1) (.const index)) rows)
    let scope := accessAt "resource" (text "")
    let shown := project (.sel 2) (keep (leads (topsOf mapping fts) (mapping.turned fts)) (.prim "distl"))
    .comp (.cond (isEmpty (.sel 2)) empty (.comp shown (.pair (.comp scope (.sel 1)) (.sel 2)))) (.pair (.prim "id") links)

/-- A resource whose root lists what the App starts with, where the store says of any. -/
def rooted (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (read : Form) : Form :=
  if (listsRead mapping fts).isNone then read else
  let root := cat (bin "theta:take" (.sel 2) (num 3))
    (bin "apndl" (prop "links" (.sel 1)) (bin "theta:drop" (.sel 2) (num 4)))
  .cond (isEmpty (argF 1)) (.comp (.cond (isEmpty (.sel 1)) (.sel 2) root) (.pair (.prim "app:lists") read)) read

/-! ### The diagram

The ranks of Corollary 3 lay out the schema too: ranks are rows and types are cells, and the page of it is drawn as
any other is. It has the App's own entity types, as far as the caller may see their lists, each with the functions that
lead from it to others, so it stands below each of those or is on a cycle with it (SchemaView.laid_ranks). -/

/-- Each entity type with its rank and the readings of its functions to the others. -/
def ranked (fts : NavPolicy.Types) (ucs : List (String × List Nat)) (types : List Verbalization.Words)
    (captions : List (String × String)) : List (Verbalization.Words × Nat × List String) :=
  let words := Std.HashMap.ofList captions
  let leads := SchemaView.functions fts ucs types
  (SchemaView.laid fts ucs types).map fun (t, r, _) => (t, r, (leads.filter (·.1 == t)).map fun f => words.getD f.2.2 f.2.2)

/-- The address of the diagram. A collection begins with a capital, so it is the address of none. -/
def diagramAt : Obj := .q [.a "diagram"]

/-- The lists in which an entity type stands: its own, or where it has none those of the facts in which it plays. -/
def standsIn (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (t : Verbalization.Words) : List String :=
  let paged := Std.HashSet.ofList (mapping.tables.map Prod.fst)
  let list := String.join (mapping.top t)
  if paged.contains list then [list] else
    (eraseDupsH ((fts.filter (·.2.contains t)).map fun (k, ns) =>
      ((mapping.group k ns).map (mapping.player ns)).getD (mapping.own k))).filter paged.contains

/-- Over ⟨database, caller, [path, App]⟩: the diagram at its address, ⟨its rank, its name, its functions⟩ of each type
that stands in a list the caller may see, with a link to the list that is its own, and the root, where it leads
to any list, with a link to it. -/
def diagrammed (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) (types : List (Verbalization.Words × Nat × List String))
    (writable : Bool) (read : Form) : Form :=
  let entries := types.map fun (t, r, said) =>
    let lists := standsIn mapping fts t
    let own := lists.filter (· == String.join (mapping.top t))
    Obj.q [.a (" ".intercalate t), .q (own.map .a), .a (toString r), .q (said.map .a), .q (lists.map .a)]
  if entries.isEmpty then read else
  let lists := eraseDupsH (types.flatMap fun (t, _) => standsIn mapping fts t)
  let seen := project (atF 1 (.sel 2)) (keep (leads (topsOf mapping fts) (mapping.turned fts)) (bin "distl"
    (accessAt "resource" (text "")) (.const (.q (lists.map fun l => .q [.a l, .q [.a l]])))))
  let shown := project (.sel 2) (keep (intersects (atF 5 (.sel 2)) (.sel 1)) (bin "distl" seen (.const (.q entries))))
  let page := listF ([prop "status" (text "200"), prop "kind" (text "diagram"), prop "path" (.const diagramAt),
    prop "links" (project (listF [.sel 1, .sel 2]) (keep (neg (isEmpty (.sel 2))) (.prim "id"))),
    prop "columns" (.const (.q [.a "Rank", .a "Object Type", .a "Functions"])),
    prop "facts" (project (listF [.sel 3, .sel 1, .sel 4]) (.prim "id")), prop "actions" empty, prop "readings" empty,
    prop "state" (text "")] ++ (if writable then [prop "commands" empty] else []) ++
    [prop "references" empty, prop "explanations" empty, prop "items" empty])
  let before := if writable then 10 else 9
  let linked := cat (bin "theta:take" (.prim "id") (num before)) (bin "apndl"
    (prop "references" (bin "apndr" (val (before + 1) (.prim "id")) (.const (.q [.a "Diagram", diagramAt]))))
    (bin "theta:drop" (.prim "id") (num (before + 1))))
  .cond (isEmpty (argF 1)) (.comp (.cond (isEmpty (val 4 (.prim "id"))) (.prim "id") linked) read) (.cond (eqF (argF 1) (.const diagramAt)) (.comp page shown) read)

def resource (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (ms : List Machine) (spoken writable : Bool) (cur : String)
    (rules : List (String × String) := []) (captions : List (String × String) := []) (hidden : List String := [])
    (known : Obj := Resource.plans mapping fts) (design : List Fact := []) : Form :=
  rooted mapping fts (EntityFields.fielded mapping fts captions design
    (resourceWith "verb:say" mapping fts ms spoken writable cur rules captions hidden known))

/-- Direct actions[id] has no table hint. An item supplies its collection,
so even the candidate guard probes are limited to that collection. The
routes stand beside their events and their Transitions, each once. -/
def menus (A : App) : Obj :=
  let rs := routes A
  let views := ("" :: rs.map (·.table)).eraseDups.map fun table =>
    let selected := rs.filter fun r => table.isEmpty || r.table == table
    Obj.q [.a table, .q [.q (selected.map (·.obj)), atoms (ddS (selected.map (·.k))), atoms (ddS (selected.map (·.tr)))]]
  (keyedP (.q [.n 1, .q views])).getD (.q [])

/-- Over ⟨actions, events⟩: for each event the first of the actions it fires. A trigger takes an instance by the first
of the Transitions whose guards it meets, so the event is offered as that one. -/
def firstsF : Form :=
  let ix := Form.comp (.prim "theta:keyed")
    (.pair (num 1) (project (.pair (atF 2 (.sel 2)) (.prim "id")) (.sel 1)))
  let one := Form.cond (.prim "null") empty (listF [atF 2 (.sel 1)])
  unary "concat" (project (.comp one (.prim "theta:at_key")) (bin "distr" (.sel 2) ix))

/-- Generate the menu and the submit address together from the pre-write
population. A forecast alone neither binds a role nor settles a guard. An
event that says who fires it is offered to a caller with a name to fill in. -/
def actions (A : App) : Form :=
  let held := [may, A.cur, A.ik, A.passed].filter A.names.contains
  -- ⟨⟨tagged facts, id, access, caller, db, guard declarations⟩, route⟩
  let id := atF 2 (.sel 1)
  let scope := atF 3 (.sel 1)
  let r (i : Nat) := atF i (.sel 2)
  let holds (k : String) (v : Form) :=
    has (listF [text k, id, v]) (atF 1 (.sel 1))
  let subject := holds A.ik (r 7)
  let enabled := both (holds may (r 1)) (holds A.cur (r 8))
  let nameless := both (r 9) (eqF (atF 4 (.sel 1)) (text ""))
  let target := names A.pl.tops (r 5)
  let trigger := listF [r 2]
  let create := either (intersects trigger (atF 3 scope))
    (both (neg (intersects trigger (atF 5 scope))) (intersects target (atF 3 scope)))
  let allowed := either (eqF (atF 1 scope) (text "T")) (both (intersects target (atF 2 scope)) create)
  let applicable := both (both subject enabled) (both (neg (holds A.passed (r 1))) (both (neg nameless) allowed))
  let permitted := Form.comp (Guard.offeredF A.names)
    (listF [atF 5 (.sel 1), atF 6 (.sel 1), r 1, .pair (r 2) id])
  let ready := Form.cond applicable permitted (.const F)
  let action := listF [prop "transition" (r 1), prop "fact type" (r 2), prop "role" (r 3),
    prop "to" (r 4), prop "submit" (listF [text "submit", r 5, id, r 1]), prop "fields" (r 6)]
  let requested := Form.cond (isEmpty (unary "tl" (.sel 3))) (text "") (argF 2)
  let menu := indexed (menus A) requested (.const (.q [.q [], .q [], .q []]))
  -- Over ⟨call, ⟨routes, events, Transitions⟩⟩.
  let call := Form.sel 1
  let facts := Form.comp (subjectRowsF held) (.pair dbF (argF 1))
  let decls := Form.comp (Guard.declarationsF A.names) (.pair (.comp dbF call) (atF 3 (.sel 2)))
  let context := listF [.comp facts call, .comp (argF 1) call,
    .comp (accessAt "actions" requested) call, .comp (.sel 2) call, .comp dbF call, decls]
  let offered := project action (keep ready (bin "distl" context (atF 1 (.sel 2))))
  .comp (.cond (isEmpty (atF 1 (.sel 2))) empty (.comp orderActionsF (.comp firstsF (.pair offered (atF 2 (.sel 2))))))
    (.pair (.prim "id") menu)

/-! ### Who does it

Definition 8 (i) has every other required role of an event supplied by the request or by a uniquely determined binding.
The caller determines one of them: the role that a constraint has the writer fill (Actor.rolesOf), or else the first
that a User plays, or an instance that a User has one of. It is offered with that value, and a submission that gives
none for it writes that one. -/

/-- The fact types that give a User one instance of an object type, or of one above it, each with the position of the
User and that of the instance, from 1. -/
def peers (A : App) (t : String) : List (String × Nat × Nat) :=
  let kinds := t :: (A.up.lookup t).getD []
  A.fts.filterMap fun (k, ns) => match ns with
    | [a, b] => if !A.names.contains k then none
      else if a == "User" && kinds.contains b && A.S.ucs.contains (k, [0]) then some (k, 1, 2)
      else if b == "User" && kinds.contains a && A.S.ucs.contains (k, [1]) then some (k, 2, 1) else none
    | _ => none

/-- peers, the players asked before the names and the constraints are looked through. -/
def peersFast (A : App) (t : String) : List (String × Nat × Nat) :=
  let kinds := t :: (A.up.lookup t).getD []
  A.fts.filterMap fun (k, ns) => match ns with
    | [a, b] => if a == "User" || b == "User" then
        if !A.names.contains k then none
        else if a == "User" && kinds.contains b && A.S.ucs.contains (k, [0]) then some (k, 1, 2)
        else if b == "User" && kinds.contains a && A.S.ucs.contains (k, [1]) then some (k, 2, 1) else none
      else none
    | _ => none

@[csimp] theorem peers_eq_peersFast : @peers = @peersFast := by
  funext A t
  simp only [peers, peersFast]
  congr 1
  funext (k, ns)
  dsimp only
  split
  · rename_i a b
    cases ha : a == "User" <;> cases hb : b == "User" <;> simp
  · rfl

/-- The field of an event that its caller determines, and the object type the caller stands for in it. -/
def Route.actor (A : App) (r : Route) : Option (String × String) :=
  let own := r.fields.find? fun f => A.signed.any fun (k, i) => k == r.k && toString (i + 1) == f.1
  (own.map fun f => (f.1, "User")).orElse fun _ =>
    r.fields.find? fun f => f.2 == "User" || !(peers A f.2).isEmpty

/-- Over ⟨T, caller⟩: the one instance the caller is of each of these object types, ⟨object type, instance⟩. -/
def standsF (A : App) (ts : List String) : Form :=
  let one := fun t => if t == "User" then listF [.pair (text t) (.sel 2)] else
    Form.comp (.cond (eqF (unary "length" (.prim "id")) (num 1)) (listF [.pair (text t) (.sel 1)]) empty)
      (unary "dedup" (unary "concat" (listF ((peers A t).map fun (k, u, i) => project (.sel i) (whereF A.names k u)))))
  .cond (eqF (.sel 2) (text "")) empty (unary "concat" (listF (ts.map one)))

/-- The events whose caller determines a field: each with that field, the object type, the Transitions it is offered as
and the fields before it. -/
def acts (A : App) : List (String × String × String × List String × List String) :=
  let rs := routes A
  (ddS (rs.map (·.k))).filterMap fun k => do
    let r ← rs.find? (·.k == k)
    let (i, t) ← r.actor A
    return (k, i, t, ddS ((rs.filter (·.k == k)).map (·.tr)), (r.fields.takeWhile (·.1 != i)).map Prod.fst)

private def actsBy (rows : List Obj) : Obj := (keyedP (.q [.n 1, .q rows])).getD (.q [])

/-- Over ⟨object type, ⟨object type, instance⟩ …⟩: the instances of that object type, one or none. -/
private def ofKind : Form := project (atF 2 (.sel 2)) (keep (eqF (.sel 1) (atF 1 (.sel 2))) (.prim "distl"))

/-- The events that say when: each as the Transition and the table it is offered under, its fields, and those of them whose
players are moments (FieldDesign.moments). -/
def whens (A : App) (moments : List String) : List Obj :=
  (routes A).filterMap fun r =>
    let at_ := r.fields.filter fun f => moments.contains f.2
    if at_.isEmpty then none else some (.q [.a r.tr, .a r.table, atoms (r.fields.map Prod.fst), atoms (at_.map Prod.fst)])

/-- A menu with "now" in each field that says when, as its third member: a submission that leaves it out means the moment
it is made. -/
private def nowIn (A : App) (moments : List String) (menu : Form) : Form :=
  if (whens A moments).isEmpty then menu else
  let field := Form.cond (has (.sel 2) (.const (atoms moments))) (bin "apndr" (.prim "id") (text "now")) (.prim "id")
  let said := listF ((List.range 5).map (fun i => Form.sel (i + 1)) ++ [prop "fields" (project field (val 6 (.prim "id")))])
  .comp (.alpha (.cond (bin "gt" (unary "length" (.prim "id")) (num 5)) said (.prim "id"))) menu

/-- The menu with what is known of an event before it is submitted, as a third member of the field: the caller's value in
the field that the caller determines, and "now" in one that says when. -/
def actionsFor (A : App) (moments : List String := []) : Form :=
  nowIn A moments <|
  let told := acts A
  if told.isEmpty then actions A else
  let ix := actsBy (told.map fun (k, i, t, _) => .q [.a k, .a i, .a t])
  -- ⟨⟨action, what the caller is⟩, the event's row⟩, then ⟨action, ⟨field, instance⟩⟩
  let field := Form.cond (eqF (atF 1 (.sel 1)) (atF 1 (.sel 2))) (bin "apndr" (.sel 1) (atF 2 (.sel 2))) (.sel 1)
  let filled := listF ((List.range 5).map (fun i => Form.comp (.sel (i + 1)) (.sel 1)) ++
    [prop "fields" (project field (bin "distr" (val 6 (.sel 1)) (.sel 2)))])
  let row := atF 1 (.sel 2)
  let given := Form.comp (.cond (isEmpty (.sel 3)) (.sel 1) (.comp filled (.pair (.sel 1) (.pair (.sel 2) (atF 1 (.sel 3))))))
    (listF [atF 1 (.sel 1), atF 2 row, .comp ofKind (.pair (atF 3 row) (atF 2 (.sel 1)))])
  let one := Form.comp (.cond (isEmpty (.sel 2)) (atF 1 (.sel 1)) given)
    (.pair (.prim "id") (bin "theta:at_key" (val 2 (.sel 1)) (.const ix)))
  .comp (project one (.prim "distr")) (.pair (actions A) (standsF A (ddS (told.map (·.2.2.1))) |>.comp (.pair dbF (.sel 2))))

/-- A submission with the caller's value for the field that the caller determines, where it gives none. -/
def ownF (A : App) : Form :=
  let told := acts A
  let given := Form.cond (bin "gt" (unary "length" (.sel 3)) (num 3)) (argF 4) empty
  let plain := listF [dbF, .sel 2, listF [argF 1, argF 2, argF 3, given]]
  if told.isEmpty then plain else
  let ix := actsBy (told.flatMap fun (_, i, t, trs, before) => trs.map fun tr => .q [.a tr, .a i, .a t, atoms before])
  -- ⟨the submission, the event's row, the caller's instance⟩
  let row := atF 1 (.sel 2)
  let fields := Form.comp (argF 4) (.sel 1)
  let among := fun keys => project (.sel 1) (keep (has (atF 1 (.sel 1)) (.sel 2)) (bin "distr" fields keys))
  let rest := fun keys => project (.sel 1) (keep (neg (has (atF 1 (.sel 1)) (.sel 2))) (bin "distr" fields keys))
  let mine := project (.sel 2) (among (listF [atF 2 row]))
  let filled := listF [atF 1 (.sel 1), atF 2 (.sel 1), listF [.comp (argF 1) (.sel 1), .comp (argF 2) (.sel 1),
    .comp (argF 3) (.sel 1), cat (among (atF 4 row)) (bin "apndl" (.pair (atF 2 row) (atF 1 (.sel 3)))
      (rest (bin "apndl" (atF 2 row) (atF 4 row))))]]
  let lacks := either (isEmpty mine) (has (text "") mine)
  let known := Form.comp (.cond (isEmpty (.sel 3)) (.sel 1) (.cond lacks filled (.sel 1)))
    (listF [.sel 1, .sel 2, .comp ofKind (.pair (atF 3 row)
      (standsF A (ddS (told.map (·.2.2.1))) |>.comp (.pair (atF 1 (.sel 1)) (atF 2 (.sel 1)))))])
  .comp (.cond (isEmpty (.sel 2)) (.sel 1) known)
    (.comp (.pair (.prim "id") (bin "theta:at_key" (argF 3) (.const ix))) plain)

/-- A submission with the present moment for each field that says when, where it gives none, or "now". The clock is asked
once, so an event names one moment. A field that the event does not have stays, and is refused. -/
def nowF (A : App) (moments : List String) : Form :=
  let rows := whens A moments
  if rows.isEmpty then .prim "id" else
  -- ⟨the submission, the event's row⟩, then ⟨field, ⟨those given, those that say when, the present moment⟩⟩
  let given := Form.comp (argF 4) (.sel 1)
  let mine := project (.sel 2) (keep (eqF (.sel 1) (atF 1 (.sel 2))) (bin "distl" (.sel 1) (atF 1 (.sel 2))))
  let lacks := either (isEmpty mine) (either (has (text "") (project (.sel 2) mine)) (has (text "now") (project (.sel 2) mine)))
  let one := Form.cond (both (has (.sel 1) (atF 2 (.sel 2))) lacks) (listF [.pair (.sel 1) (atF 3 (.sel 2))]) mine
  let told := unary "concat" (project one (bin "distr" (atF 3 (.sel 2)) (listF [given, atF 4 (.sel 2), unary "clock" empty])))
  let more := project (.sel 1) (keep (neg (has (atF 1 (.sel 1)) (.sel 2))) (bin "distr" given (atF 3 (.sel 2))))
  let filled := listF [atF 1 (.sel 1), atF 2 (.sel 1), listF [.comp (argF 1) (.sel 1), .comp (argF 2) (.sel 1),
    .comp (argF 3) (.sel 1), cat told more]]
  let row := project (.sel 2) (keep (both (eqF (atF 1 (.sel 1)) (atF 1 (.sel 2))) (eqF (atF 2 (.sel 1)) (atF 2 (.sel 2))))
    (bin "distl" (.pair (argF 3) (argF 1)) (.const (.q rows))))
  .comp (.cond (isEmpty (.sel 2)) (.sel 1) (.comp filled (.pair (.sel 1) (atF 1 (.sel 2))))) (.pair (.prim "id") row)

/-- submit [table, id, transition, [[position, value], …]]. Re-read the
current representation, match exactly one advertised address, bind the
subject in its actual role and pass just that fact through the app's judged
assertion (including its post-commit effects). Re-read only after the single
write has answered. Never accept a fact type or destination from the client. -/
def transitionSubmitWith (assertName : String) : Form :=
  let path := Form.pair (argF 1) (argF 2)
  let read := Form.comp (.prim "verb:resource") (listF [dbF, .sel 2, listF [path]])
  let address := listF [text "submit", argF 1, argF 2, argF 3]
  let matchOne := eqF (.sel 1) (val 5 (.sel 2))
  let menu := project (.sel 2) (keep matchOne (bin "distl" address (val 7 read)))
  -- ⟨request, matches⟩
  let request := Form.sel 1
  let action := atF 1 (.sel 2)
  let fields := Form.comp (argF 4) request
  let values := project (.sel 2) fields
  let keys := project (.sel 1) fields
  let expected := project (.sel 1) (val 6 action)
  let ok := both (eqF keys expected) (neg (has (text "") values))
  let before := bin "-" (val 3 action) (num 1)
  let args := cat (bin "theta:take" values before)
    (bin "apndl" (.comp (argF 2) request) (bin "theta:drop" values before))
  let fact := bin "apndl" (val 2 action) args
  let write := Form.comp (.prim assertName) (listF [atF 1 request, atF 2 request, listF [listF [fact]]])
  let missing := listF [text "refused", listF [listF [text "Supply every required role in the displayed order."]]]
  let verdict := Form.cond (eqF (unary "length" (.sel 2)) (num 1)) (.cond ok write missing)
    (listF [text "stale", empty])
  -- ⟨request, verdict⟩
  let outcome := atF 1 (.sel 2)
  let status := Form.cond (eqF outcome (text "committed")) (text "200")
    (.cond (eqF outcome (text "refused")) (text "422") (text "409"))
  let reasons := project (listF [.sel 1]) (atF 2 (.sel 2))
  let answer := cat (bin "apndl" (prop "status" status) (unary "tl" (.comp read request)))
    (listF [prop "outcome" outcome, prop "details" (.cond (eqF outcome (text "refused")) reasons empty)])
  .comp answer (.comp (.pair request verdict) (.pair (.prim "id") menu))

def transitionSubmit : Form := transitionSubmitWith "verb:assert"

end Core.Serve.Commands
