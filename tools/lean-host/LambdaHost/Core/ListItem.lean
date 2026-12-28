import LambdaHost.Core.Resource

/- What an entry of a list shows of the instance it leads to, beside its name: the properties of iFactr's list items.
An iItem has a Text and a Subtext, and a MessageItem adds a DateText and a MessageText. No app says how its lists look.
A fact type fills one of them where its value is named for it, so an object type looks the same in every list. -/
namespace Core.Serve.ListItem
open Verbalization (Words)

private def text (s : String) := Form.const (.a s)
private def empty := Form.const (.q [])
private def atF (n : Nat) (f : Form) := Form.comp (.sel n) f
private def unary (op : String) (x : Form) := Form.comp (.prim op) x
private def bin (op : String) (x y : Form) := unary op (.pair x y)
private def neg := unary "not"
private def both := bin "and"
private def either (x y : Form) := neg (both (neg x) (neg y))
private def keep (pred rows : Form) := Form.comp (.filter pred) rows
private def project (f rows : Form) := Form.comp (.alpha f) rows

/-- The properties, each with what a value is called that fills it, the best first. -/
def named : List (String × List String) :=
  [("Text", ["Title", "Subject", "Name", "Label", "Text"]), ("Subtext", ["Subtext", "Subtitle"]),
    ("DateText", ["Timestamp", "Date"]), ("MessageText", ["Body", "Description", "Summary"])]

/-- A Subtext that no value is named for says whom the instance is from and to. -/
def ways : List (String × List String) :=
  [("From", ["HasFrom", "IsFrom", "WasFrom"]), ("To", ["HasTo", "IsTo", "WasTo"])]

/-- A column that fills a property: its fact type, its table, and how well it fits, the least the best. -/
structure Cell where
  property : String
  fact : String
  table : String
  column : String
  rank : Nat

/-- What a fact type's name says between the names of its two players. -/
def between (k : String) (a b : Words) : Option String :=
  let (x, y) := (String.join a, String.join b)
  if x.length + y.length ≤ k.length && k.startsWith x && k.endsWith y then
    some (String.ofList ((k.toList.drop x.length).take (k.length - x.length - y.length)))
  else none

/-- How well a value named b under the predicate p fills each property. A value called just that is before one whose
name ends with it (Name, contact- Name), and one of the type itself is before a supertype's. -/
def fits (p : String) (b : Words) (entity : Bool) (depth : Nat) : List (String × Nat) :=
  let plain := p == "Has" && b.length == 1
  (named.filterMap fun (property, words) => do
    let i ← words.idxOf? (b.getLast?.getD "")
    guard (!entity && (p.startsWith "Has" || property == "DateText"))
    return (property, (if plain then 0 else 10000) + 100 * i + depth)) ++
  ways.filterMap fun (property, ps) =>
    if ps.contains p then some (property, (if entity then 10000 else 0) + depth) else none

/-- The tables that hold the facts of a type's instances, its own first and each supertype's after it. -/
def above (m : Bootstrap.Mapping) : List (String × String) :=
  let paged := Bootstrap.items m.tables
  let kinds := m.kinds
  (((kinds.map Prod.fst).eraseDups.flatMap fun a =>
    ((ancestors kinds a).drop 1).map fun b => (String.join (m.top a), String.join (m.top b))).filter fun (s, t) =>
      s != t && paged.contains s && paged.contains t).eraseDups

/-- The columns that fill the properties of the entries of each object type, for each property three at most, the best
first. An entry does not say which date it shows, so a date that is named for more fills it only where it is the one. -/
def cells (m : Bootstrap.Mapping) (fts : List (String × List Words)) (hidden : List String) : List (String × List Cell) :=
  let paged := Bootstrap.items m.tables
  let up := above m
  let types := Std.HashMap.ofList fts
  let columns := Std.HashMap.ofList (m.tables.map fun (t, cs, _) => (t, cs))
  (m.tables.map Prod.fst).filter paged.contains |>.filterMap fun t =>
    let found := ((t :: (up.filter (·.1 == t)).map Prod.snd).zipIdx).flatMap fun (s, depth) =>
      ((columns.getD s []).drop 1).flatMap fun k => match types[k]? with
        | some [a, b] =>
          if m.group k [a, b] != some 0 || hidden.contains (" ".intercalate b) then [] else
            ((between k a b).map fun p => (fits p b (paged.contains (String.join (m.top b))) depth).map fun (property, rank) =>
              ({ property, fact := k, table := s, column := Sql.quote k, rank } : Cell)).getD []
        | _ => []
    let best := (named ++ ways).flatMap fun (property, _) =>
      let ofIt := (found.filter (·.property == property)).mergeSort fun x y =>
        decide (x.rank < y.rank) || (x.rank == y.rank && decide (x.fact ≤ y.fact))
      let just := ofIt.filter (·.rank < 10000)
      if property != "DateText" || ofIt.length == 1 then ofIt.take 3 else just.take 3
    if best.isEmpty then none else some (t, best)

/-- The lists whose entries are instances with a table: the page, how many values its address has, and that table. -/
def lists (m : Bootstrap.Mapping) (fts : List (String × List Words)) : List (String × Nat × String) :=
  let paged := Bootstrap.items m.tables
  let own := (Sql.ownFts m.group fts).flatMap fun (k, ns) => (List.range ns.length).map fun i => (m.own k, i, m.player ns i)
  let types := Std.HashMap.ofList fts
  let turned := (m.turned fts).flatMap fun c => if c.columns.isEmpty then [(c.name, 0, c.player)] else
    c.roles.zipIdx.map fun (role, i) => (c.name, i, m.player (types.getD c.fact []) role)
  let objects : List (String × Nat × String) := m.tables.map fun x => (x.1, 0, x.1)
  (objects ++ own ++ turned).filter fun x => paged.contains x.2.2

/-- The names under which a grant can name a table's object type. -/
def spoken (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Std.HashMap String (List String) :=
  (fts.flatMap Prod.snd).eraseDups.foldl (fun h n =>
    let t := String.join (m.top n)
    if String.join n == t then h.insert t [t, " ".intercalate n] else h) {}

/-- What the entries of each page show, as the grants name it. -/
def shows (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Std.HashMap String (List String) :=
  let names := spoken m fts
  let filled := Std.HashMap.ofList ((cells m fts []).map fun (t, cs) =>
    (t, (cs.flatMap fun c => c.fact :: names.getD c.table [c.table]).eraseDups))
  (lists m fts).foldl (fun h x => match filled[x.2.2]? with
    | some ks => h.insert x.1 (h.getD x.1 [] ++ ks)
    | none => h) {}

/-- One line of a value, cut where a list item has no more room. -/
private def line (x : String) : String :=
  let one := s!"trim(replace(replace({x}, char(13), ''), char(10), ' '))"
  s!"CASE WHEN length({one}) > 160 THEN substr({one}, 1, 159) || '…' ELSE {one} END"

/-- The statement that fills the entries i(k) of a list of one object type. The caller may read the fact types that
may(t) names. -/
def fillSql (cs : List Cell) : String :=
  let tables := (cs.map (·.table)).eraseDups
  let place := fun s => s!"e{(tables.idxOf? s).getD 0}"
  let first := fun property => match cs.filter (·.property == property) with
    | [] => "''"
    | found => "COALESCE(" ++ Sql.commas (found.map fun c =>
        s!"CASE WHEN instr(may.t, '|{c.fact.replace "'" "''"}|') > 0 THEN NULLIF({line (place c.table ++ "." ++ c.column)}, '') END") ++ ", '')"
  let subtext := if (cs.any (·.property == "Subtext")) then first "Subtext"
    else s!"trim({first "From"} || ' → ' || {first "To"}, ' →')"
  let joined := String.join (tables.map fun s => s!" LEFT JOIN {Sql.quote s} AS {place s} ON {place s}.{Sql.quote s} = i.k")
  s!"SELECT i.k, {first "Text"}, {subtext}, {first "DateText"}, {first "MessageText"} FROM i CROSS JOIN may{joined} WHERE i.k <> ''"

/-- Over ⟨database, scope, resource⟩: the entries of a list that show more than their names, each ⟨name, ⟨property,
value⟩ …⟩, in the order of the list. A caller sees of an entry what they may read on its page. -/
def itemsF (m : Bootstrap.Mapping) (fts : List (String × List Words)) (hidden : List String := []) : Form :=
  let filled := cells m fts hidden
  let has := Std.HashSet.ofList (filled.map Prod.fst)
  let names := spoken m fts
  let kinds := Sql.keyed (filled.map fun (t, cs) => .q [.a t, .a (fillSql cs), .q (cs.map fun c =>
    .q [.a c.fact, .q ((names.getD c.table [c.table]).map .a)])])
  let pages := Sql.keyed (((lists m fts).filter fun x => has.contains x.2.2).map fun (page, n, t) =>
    .q [Resource.routeKey page n, .a t])
  let path := atF 2 (atF 3 (.sel 3))
  let key := Form.comp (.pair (.sel 1) (unary "length" (.prim "tl"))) path
  -- Over ⟨⟨database, scope, resource⟩, the page's object type⟩, then ⟨…, its row, the page's plan⟩.
  let kind := bin "theta:at_key" (atF 2 (atF 1 (.sel 2))) (.const kinds)
  let plan := bin "theta:at_key" (.comp key (.sel 1)) (.const (Resource.plans m fts))
  let scope := atF 2 (.sel 1)
  let row := atF 1 (.sel 2)
  let common := fun (xs ys : Form) => neg (unary "null" (keep (bin "member" (.sel 1) (.sel 2)) (bin "distr" xs ys)))
  let readable := either (bin "eq" (atF 1 (.sel 1)) (text "T")) (both (common (atF 2 (.sel 2)) (atF 2 (.sel 1)))
    (either (neg (bin "member" (atF 1 (.sel 2)) (atF 4 (.sel 1)))) (bin "member" (atF 1 (.sel 2)) (atF 2 (.sel 1)))))
  let may := project (atF 1 (.sel 2)) (keep readable (bin "distl" scope (atF 3 row)))
  -- Over ⟨⟨database, scope, resource⟩, its row, the page's plan, the fact types the caller may read⟩.
  let statement := bin "implode" (text "") (listF [text "WITH i(k) AS (", atF 4 (atF 1 (.sel 3)),
    text "), may(t) AS (SELECT '|", bin "implode" (text "|") (.sel 4), text "|') ", atF 2 row])
  let rows := unary "sqlite:query" (listF [atF 1 (.sel 1), statement, unary "tl" (.comp path (.sel 1))])
  let shown := fun (i : Nat) (property : String) => Form.cond (bin "eq" (.sel i) (text "")) empty
    (listF [.pair (text property) (.sel i)])
  let entry := Form.pair (.sel 1) (unary "concat" (listF [shown 2 "Text", shown 3 "Subtext", shown 4 "DateText", shown 5 "MessageText"]))
  let entries := keep (neg (unary "null" (.sel 2))) (project entry rows)
  let known := Form.comp (.cond (unary "null" (.sel 4)) empty entries)
    (.comp (listF [.sel 1, .sel 2, .sel 3, may]) (listF [.sel 1, kind, plan]))
  .comp (.cond (unary "null" (.sel 2)) empty known) (.pair (.prim "id")
    (.cond (unary "null" path) empty (bin "theta:at_key" key (.const pages))))

end Core.Serve.ListItem
