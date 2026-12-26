import LambdaHost.Core.Resource
import LambdaHost.Core.NavPolicy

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

private def indexed (ix : Obj) (key fallback : Form) : Form :=
  .comp (.cond (isEmpty (.prim "id")) fallback (atF 2 (.sel 1))) (bin "theta:at_key" key (.const ix))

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

def accessOver (m : Bootstrap.Mapping) (fts : NavPolicy.Types)
    (places : List ((String × String) × List (String × String × String))) (ik : String) (users : Bool) : Form :=
  let named := !(NavPolicy.gates fts).isEmpty
  let active := if (users && !named) = true then text "T" else
    neg (isEmpty (query (NavPolicy.activation m fts ik users) (if named then [.sel 2] else [])))
  let authenticated := neg (isEmpty (query (NavPolicy.authenticated m fts) [.sel 2]))
  let wanted := indexed (NavPolicy.targets places) (.sel 3) (text "{}")
  let rows := query (NavPolicy.permissions m fts) [.sel 2, wanted, atF 2 (.sel 3)]
  let targets := fun flag op => project (.sel 3)
    (keep (both (eqF (.sel 1) (text flag)) (eqF (.sel 2) (text op))) (.prim "id"))
  let permits := [targets "allow" "read", targets "allow" "create",
    targets "specific" "read", targets "specific" "create"] ++
    ["update","delete","list"].flatMap fun op => [targets "allow" op, targets "specific" op]
  let blank := fun flag => listF (text flag :: List.replicate permits.length empty)
  .cond active (.cond authenticated (.comp (listF (text "F" :: permits)) rows) (blank "F"))
    (blank "T")

def access (m : Bootstrap.Mapping) (fts : NavPolicy.Types) (app : Option App)
    (available : List String) (ik : String) (users : Bool) (aliases : List (String × String)) : Form :=
  let routes := app.toList.flatMap fun a => (routes a).map fun r => (r.table, r.k)
  accessOver m fts (NavPolicy.targetRows m fts routes available aliases) ik users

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

/-- The visible roles of the primary predicate supply reference addresses.
An address does not assert that a separate object row exists. Opening it
always goes through the ordinary authorized read. -/
def roleLinks (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types)
    (tops : List (String × String)) : Form :=
  let objects := mapping.tables.filterMap fun (t,cols,ks) =>
    if ks == [t] && cols.head? == some t then some t else none
  let roles := fts.filterMap fun (k,ns) => do
    let targets := ns.mapIdx fun i n =>
      let t := String.join (mapping.top n)
      if objects.contains t && mapping.group k ns != some i then t else ""
    guard (targets.any (· != ""))
    return Obj.q [.a k,.q (targets.map .a)]
  let ix := (keyedP (.q [.n 1,.q roles])).getD (.q [])
  let bind := bin "theta:zip" (indexed ix (.sel 1) empty) (atF 1 (.sel 2))
  let possible := unary "concat" (project bind (val 6 (.sel 3)))
  let target := atF 1 (.sel 2)
  let read := either (atF 1 (.sel 1)) (intersects (names tops target) (atF 2 (.sel 1)))
  let valid := neg (has (text "") (.sel 2))
  let allowed := keep (both valid read) (bin "distl" (.sel 2) possible)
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
  (fts.flatMap Prod.snd).eraseDups.map fun n => (" ".intercalate n, String.join (mapping.top n))

/-- Carry the same caller's grants through both the read and its offered
forms. Filter before verbalizing so hidden values cannot reappear. -/
def authorized (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types)
    (tops : List (String × String)) (speak : Form) (writable enumerateCollections : Bool) : Form :=
  let read := Resource.read mapping fts writable enumerateCollections
  let view := restrict mapping.tables (mapping.pages fts) (mapping.turned fts) tops read writable
  let spokenView := Form.comp speak (.sel 2)
  .comp (listF [dbF, atF 1 (.sel 2), .comp spokenView (.sel 2)]) (.pair dbF view)

/-- A fresh command uses the resource kind, path, visible facts and grants.
Neither child links nor readings enter the menu. Collection access still
requires the ordinary list grant, even when its identifiers are not read. -/
def offers (mapping : Bootstrap.Mapping) (fts : NavPolicy.Types) : Form :=
  .comp (.prim "app:menu") (authorized mapping fts (topsOf mapping fts)
    (Resource.speak false) (writable := true) (enumerateCollections := false))

/-- Carry the current status even at a terminal item. -/
def resourceWith (sayName : String) (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (ms : List Machine) (spoken writable : Bool) (cur : String)
    (rules : List (String × String) := []) : Form :=
  let tops := topsOf mapping fts
  let governed := (ms.filterMap fun m => tops.lookup m.ty).eraseDups
  let base := authorized mapping fts tops (Resource.speakWith sayName spoken) writable (enumerateCollections := true)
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
    [prop "references" (roleLinks mapping fts tops), prop "explanations" (ruleNotes rules)]
  .comp (.cond (eqF (val 2 (.sel 3)) (text "error")) (.sel 3) (cat (.sel 3) (listF tail))) base

def resource (mapping : Bootstrap.Mapping) (fts : List (String × List Verbalization.Words))
    (ms : List Machine) (spoken writable : Bool) (cur : String)
    (rules : List (String × String) := []) : Form :=
  resourceWith "verb:say" mapping fts ms spoken writable cur rules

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
