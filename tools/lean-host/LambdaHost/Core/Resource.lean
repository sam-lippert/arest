import LambdaHost.Core.Serve
import LambdaHost.Core.NavIndexes
import LambdaHost.Core.Pages

/- Read-only resources of a relational map. The caller supplies a list of
path segments. Only values enter the statement, and only as bound parameters.
The same form serves agents, browser navigation and native frames. -/
namespace Core.Serve
open Verbalization (Words)

namespace Resource

private def literal (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"

/-- The link from an item to the other page of the same entity, where a type and
a supertype have a table each and both hold a row of it. -/
def alike (m : Bootstrap.Mapping) : List (String × String) :=
  let paged := Bootstrap.items m.tables
  let tables := m.kinds.map fun (a, b) => (String.join (m.top a), String.join (m.top b))
  let pairs := tables.filter fun (s, t) => s != t && paged.contains s && paged.contains t
  let both := (pairs ++ pairs.map Prod.swap).eraseDups
  both.map fun (s, t) =>
    (s, s!"SELECT '', '3', {literal t}, ?1 WHERE EXISTS (SELECT 1 FROM {Sql.quote t} WHERE {Sql.quote t} = ?1)")

/-- What the routes' SQL shares, computed once for the whole map: each fact
type's conceptual name by the name of its pages, the link from an item to each,
by the table of the type its pages begin with, and to its other pages, and the
fact types read from another role. -/
structure Shared where
  own : Std.HashMap String String
  links : List (String × String)
  turned : Std.HashMap String Bootstrap.Turned

def shared (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Shared :=
  let fs := Sql.ownFts m.group fts
  let ts := m.turned fts
  { own := .ofList (fs.map (fun (k, _) => (m.own k, k)) ++ ts.map fun c => (c.name, c.fact))
    turned := .ofList (ts.map fun c => (c.name, c))
    links := alike m ++ ((ts.filter (!·.columns.isEmpty)).map fun c =>
      (c.player, s!"SELECT '', '3', {literal c.name}, ?1 WHERE EXISTS ({c.witness})")) ++
     fs.filterMap fun (k, ns) => do
      let n ← ns.head?
      let p ← Sql.projectionIn m.top m.own m.group k ns
      let first ← p.columns.head?
      return (String.join (m.top n), s!"SELECT '', '3', {literal (m.own k)}, ?1 WHERE EXISTS (" ++
        p.selectCols ["1"] (some first) ++ ")") }

/-- An item contains the facts grouped into its row. A separate tagged row
witnesses the key even when an independent object has no optional fields.
The grouped role need not be the first role of the reading. -/
private def itemSql (m : Bootstrap.Mapping) (fts : List (String × List Words)) (sh : Shared)
    (name : String) (fields : List String) : String :=
  let t := Sql.quote name
  let cells := fields.filterMap fun k => do
    let ns ← fts.lookup k
    let p ← Sql.projectionIn m.top m.own m.group k ns
    guard p.group.isSome
    let values := if ns.length == 1 then ["'1'"] ++ p.columns ++ ["''"] else "'2'" :: p.columns
    return p.selectCols (literal k :: values) (some p.table)
  -- Follow a fact type from the role this type (or a subtype) plays,
  -- where the current population witnesses the link.
  let links := sh.links.filterMap fun (top, sql) => if top == name then some sql else none
  let key := s!"SELECT '', '0', {t}, '' FROM {t} WHERE {t} = ?1"
  let terms := cells ++ links
  Sql.unionAll (key :: terms)

/-- Each intermediate resource fixes a prefix of the roles. Its links
are the distinct values at the next role under exactly that prefix. Under all
of them stands the fact, its values in the order of the reading. -/
private def linksSql (t : String) (cs fixed whole : List String) : String :=
  let conds := fixed.mapIdx fun i c => Sql.quote c ++ " = " ++ Sql.param i
  let clause := if fixed.isEmpty then "" else " WHERE " ++ " AND ".intercalate conds
  match cs[fixed.length]? with
  | some next =>
    let col := Sql.quote next
    s!"SELECT DISTINCT {col} FROM {t}{clause} ORDER BY {col}"
  | none => "SELECT " ++ Sql.commas (whole.map Sql.quote) ++ " FROM " ++ t ++ clause

/-- A path pattern before rendering its placeholders or attaching SQL. -/
structure Route where
  table : String
  columns : List String
  fixed : List String
  kind : String
  itemCollection : Bool

def routes (tabs : Bootstrap.Tables) : List Route :=
  tabs.flatMap fun (n, cs, ks) =>
    let paths := navPaths n cs ks
    let items := paths.any (·.2 == "item")
    paths.map fun (fixed, kind) => ⟨n, cs, fixed, kind, items && fixed.isEmpty⟩

def routeKey (name : String) (arity : Nat) : Obj := .q [.a name, .n arity]

/-- The plan of a page: the name and the number of values its address has, its kind, its roles, the statement it asks
and the fact type it is of, or for a list the name that its entries' addresses begin with. -/
structure Page where
  name : String
  arity : Nat
  kind : String
  columns : List String
  sql : String
  own : String

def Page.obj (p : Page) : Obj :=
  .q [routeKey p.name p.arity, .a p.kind, .q (p.columns.map .a), .a p.sql, .a p.own]

/-- Retain the conceptual name of a fact type whose table had to be
renamed to avoid an object type. A list that is part of another holds
entries of that one, in its order. -/
def pageOf (m : Bootstrap.Mapping) (fts : List (String × List Words)) (sh : Shared) : Route → Page :=
  fun ⟨n, cs, fixed, kind, items⟩ =>
    let turned := sh.turned[n]?
    let whole := if kind == "fact" then (turned.map (·.inOrder)).getD cs else cs
    let part := turned.filter (·.columns.isEmpty)
    let list := fun (t : String) (among : String) =>
      let col := Sql.quote t
      s!"SELECT {col} FROM {col}{among} ORDER BY {Sql.commas (itemOrder col)}"
    let sql := if kind == "item" then itemSql m fts sh n cs.tail
      else if items then list n ""
      else match part with
        | some c => list c.player (" WHERE " ++ c.source)
        | none => linksSql ((turned.map (·.source)).getD (Sql.quote n)) cs fixed whole
    let own := if kind == "collection" then (part.map (·.player)).getD n else sh.own.getD n n
    ⟨n, fixed.length, kind, whole, sql, own⟩

def rowFor (m : Bootstrap.Mapping) (fts : List (String × List Words)) (sh : Shared) (r : Route) : Obj :=
  (pageOf m fts sh r).obj

/-- The shared lists are an argument, so they are computed once for all
routes and not once for each. -/
def pages (m : Bootstrap.Mapping) (fts : List (String × List Words)) : List Page :=
  (routes (m.pages fts)).map (pageOf m fts (shared m fts))

def plans (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Obj :=
  let rows := (routes (m.pages fts)).map (rowFor m fts (shared m fts))
  (keyedP (.q [.n 1, .q rows])).getD (.q [])

/-- Resolve a nonempty path by collection and number of supplied values. -/
def matchF (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Form :=
  let key := Form.pair (.sel 1) (.comp (.prim "length") (.prim "tl"))
  .comp (.prim "theta:at_key") (.pair (.comp key (argF 1)) (.const (plans m fts)))

private def empty : Form := .const (.q [])
private def word (s : String) : Form := .const (.a s)
private def same (x : Form) (s : String) : Form := .comp (.prim "eq") (.pair x (word s))

private def response (status : String) (kind path links columns facts actions : Form) : Form :=
  let field := fun n v => Form.pair (word n) v
  listF [field "status" (word status), field "kind" kind, field "path" path,
    field "links" links, field "columns" columns, field "facts" facts, field "actions" actions]

private def missing (path : Form) : Form :=
  response "404" (word "error") path empty empty empty empty

/-- On ⟨path, plan, rows, original call⟩, a collection may be empty.
Each other address must have a witness in the current population. -/
def view (withScope : Bool) : Form :=
  let kind := Form.comp (.sel 2) (.sel 2)
  let cols := Form.comp (.sel 3) (.sel 2)
  let child := Form.pair (.comp (.sel 1) (.sel 2)) (.comp (.prim "concat") (.prim "id"))
  let links := fun (below : Form) => Form.comp (.alpha child) (.comp (.prim "distl") (.pair below (.sel 3)))
  let item := Form.pair (.sel 1) (listF [.cond (same (.sel 2) "1")
    (listF [.sel 3]) (.pair (.sel 3) (.sel 4))])
  let related := same (.sel 2) "3"
  let key := same (.sel 2) "0"
  let absent := Form.comp (.prim "null") (.comp (.filter key) (.sel 3))
  let field := Form.cond key (.const F) (.comp (.prim "not") related)
  let fields := Form.comp (.alpha item) (.comp (.filter field) (.sel 3))
  let rels := Form.comp (.alpha (.pair (.sel 3) (.pair (.sel 3) (.sel 4))))
    (.comp (.filter related) (.sel 3))
  let subject := if withScope then listF [.comp (.sel 2) (.sel 1), .comp (.sel 1) (.sel 1)]
    else Form.comp (.prim "tl") (.sel 1)
  let actions := Form.comp (.prim "verb:actions")
    (listF [.comp (.sel 1) (.sel 4), .comp (.sel 2) (.sel 4), subject])
  let fact := listF [.pair (.comp (.sel 5) (.sel 2)) (.sel 3)]
  let children := fun below => response "200" kind (.sel 1) (links below) cols empty empty
  .cond (same kind "collection") (children (listF [.comp (.sel 5) (.sel 2)]))
    (.cond (.comp (.prim "null") (.sel 3)) (missing (.sel 1))
      (.cond (same kind "prefix") (children (.sel 1))
        (.cond (same kind "item") (.cond absent (missing (.sel 1))
            (response "200" kind (.sel 1) rels cols fields actions))
          (response "200" kind (.sel 1) empty cols fact empty))))

/-- A leaf supplies one tuple per predicate. The compiler can bind the
reading templates privately when only the authorized view may use them. -/
def speakWith (sayName : String) (available : Bool) : Form :=
  let say := Form.comp (.prim sayName) (listF [empty, empty, .pair (.sel 1) (.comp (.sel 1) (.sel 2))])
  let readings := if available then Form.comp (.alpha say) (.comp (.sel 2) (.sel 6)) else empty
  .comp (.prim "cat") (.pair (.prim "id") (listF [.pair (word "readings") readings]))

def speak (available : Bool) : Form := speakWith "verb:say" available

def collections (tables : List String) : Form := .const (.q (tables.map fun n => .q [.a n, .q [.a n]]))

/-- The root lists the collections the others are reached from. One matched plan
selects the next links or the leaf, with no parsing of SQL from a request.
Only a collection exists independently of the rows its query enumerates.
The compiler can therefore omit those rows for command revalidation. -/
def read (m : Bootstrap.Mapping) (fts : List (String × List Words)) (withScope : Bool)
    (enumerateCollections : Bool := true) : Form :=
  let root := response "200" (word "root") empty (collections (m.first fts)) empty empty empty
  let path := argF 1
  let found := matchF m fts
  -- On ⟨path, matched plans, original call⟩.
  let plan := Form.comp (.sel 1) (.sel 2)
  let query := Form.comp (.prim "sqlite:query")
    (listF [.comp dbF (.sel 3), .comp (.sel 4) plan, .comp (.prim "tl") (.sel 1)])
  let rows := if enumerateCollections then query else
    Form.cond (same (.comp (.sel 2) plan) "collection") empty query
  .cond (.comp (.prim "null") path) root
    (.comp (.cond (.comp (.prim "null") (.sel 2)) (missing (.sel 1))
      (.comp (view withScope) (listF [.sel 1, plan, rows, .sel 3]))) (listF [path, found, .prim "id"]))

end Resource
end Core.Serve
