import LambdaHost.Core.EntityFields

/- What an entry of a list shows of the instance it leads to, beside its name: the properties of iFactr's list items.
An iItem has a Text and a Subtext, and a MessageItem adds a DateText and a MessageText. No app says how its lists look.
A fact type fills one of them where its value is named for it, so an object type looks the same in every list. The page
of an entity shows the same of the entity itself, its text in full, and calls its fields and its lists by their types
(EntityFields). -/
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
    ("DateText", ["Timestamp", "Date"]), ("MessageText", ["Body", "Description", "Summary"]), ("Position", ["Position"]), ("Style", ["Style"]),
    ("Subject", ["Subject"])]

/-- A Subtext that no value is named for says whom the instance is from and to. -/
def ways : List (String × List String) :=
  [("From", ["HasFrom", "IsFrom", "WasFrom"]), ("To", ["HasTo", "IsTo", "WasTo"])]

/-- An instance that no text names is called by what it is for, before its own identifier: a cancellation by its customer,
a request by the address it came from. What that is called is said where the caller may read it. An identifier that a person
can take in stands before it, `1001 · Ada Park`, and a list shows a longer one under it. In a list that belongs to what it is
for, its own identifier says enough. The entity's page still says that as a field. -/
def whose : List String := ["IsFor", "WasFor"]
private def beside : Nat := 30000

/-- The longest identifier that stands before such a name. A longer one is a machine's. -/
private def brief : Nat := 20

/-- A column that fills a property: its fact type, its table, and how well it fits, the least the best. Where an instance
may have more values than one, they are in the fact type's own table, beside the instance in its column `of`. A value that
names an entity is said by the Text of that, `called`: its table, the column and the fact type. -/
structure Cell where
  property : String
  fact : String
  table : String
  column : String
  rank : Nat
  of : Option String := none
  called : Option (String × String × String) := none

/-- The fact types that a cell reads, each with the table of its facts. -/
def Cell.reads (c : Cell) : List (String × String) :=
  (c.fact, c.table) :: (c.called.map fun (t, _, k) => (k, t)).toList

/-- Whether the entries of a type are said in another way in a list that belongs to an entity (fillSql). -/
def ownWay (cs : List Cell) : Bool := cs.any fun c => c.property == "MessageText" || c.property == "Text" && beside ≤ c.rank

/-- What a fact type's name says between the names of its two players. -/
def between (k : String) (a b : Words) : Option String :=
  let (x, y) := (String.join a, String.join b)
  if x.length + y.length ≤ k.length && k.startsWith x && k.endsWith y then
    some (String.ofList ((k.toList.drop x.length).take (k.length - x.length - y.length)))
  else none

/-- How well a value named b under the predicate p fills each property. A value called just that is before one whose
name ends with it (Name, contact- Name), and one of the type itself is before a supertype's. A Title or a Subject said
under another predicate than `has` is the last to fill the Text (a Reply goes out under Subject). -/
def fits (p : String) (b : Words) (entity : Bool) (depth : Nat) : List (String × Nat) :=
  let plain := p == "Has" && b.length == 1
  (named.filterMap fun (property, words) => do
    let i ← words.idxOf? (b.getLast?.getD "")
    let other := (property == "Text" || property == "Subject") && b.length == 1 && i < 2
    guard (!entity && (p.startsWith "Has" || property == "DateText" || other))
    return (property, (if plain then 0 else if p.startsWith "Has" || !other then 10000 else 20000) + 100 * i + depth)) ++
  (ways.filterMap fun (property, ps) =>
    if ps.contains p then some (property, (if entity then 10000 else 0) + depth) else none) ++
  if whose.contains p then [("Text", beside + (if entity then 0 else 1000) + depth)] else []

/-- The tables that hold the facts of a type's instances, its own first and each supertype's after it. -/
def above (m : Bootstrap.Mapping) : List (String × String) :=
  let paged := Bootstrap.items m.tables
  let kinds := m.kinds
  (((kinds.map Prod.fst).eraseDups.flatMap fun a =>
    ((ancestors kinds a).drop 1).map fun b => (String.join (m.top a), String.join (m.top b))).filter fun (s, t) =>
      s != t && paged.contains s && paged.contains t).eraseDups

/-- The columns that fill the properties of the entries of each object type, for each property three at most, the best
first. An entry does not say which date it shows, so a date that is named for more fills it only where it is the one. A
supertype's table holds facts of its other subtypes too, which say nothing of the entries. -/
def cells (m : Bootstrap.Mapping) (fts : List (String × List Words)) (hidden : List String) : List (String × List Cell) :=
  let paged := Bootstrap.items m.tables
  let up := above m
  let kinds := m.kinds
  let of_ := Std.HashSet.ofList ((kinds.map Prod.fst).eraseDups.flatMap fun a =>
    (ancestors kinds a).map fun b => (String.join (m.top a), String.join b))
  let types := Std.HashMap.ofList fts
  let columns := Std.HashMap.ofList (m.tables.map fun (t, cs, _) => (t, cs))
  let many := (Sql.ownFts m.group fts).filterMap fun
    | (k, [a, b]) => match (between k a b).map fun p => (fits p b (paged.contains (String.join (m.top b))) 0).filter fun x =>
          (ways.lookup x.1).isSome, columns.getD (m.own k) [] with
      | some fit@(_ :: _), [x, y] => if hidden.contains (" ".intercalate b) then none else some (String.join (m.top a), k, x, y, fit)
      | _, _ => none
    | _ => none
  let filled := (m.tables.map Prod.fst).filter paged.contains |>.filterMap fun t =>
    let found := ((t :: (up.filter (·.1 == t)).map Prod.snd).zipIdx).flatMap fun (s, depth) =>
      ((many.filter (·.1 == s)).flatMap fun (_, k, x, y, fit) => fit.map fun (property, rank) =>
        ({ property, fact := k, table := m.own k, column := Sql.quote y, rank := rank + depth, of := some (Sql.quote x) } : Cell)) ++
      ((columns.getD s []).drop 1).flatMap fun k => match types[k]? with
        | some [a, b] =>
          if m.group k [a, b] != some 0 || hidden.contains (" ".intercalate b) || (s != t && !of_.contains (t, String.join a)) then [] else
            ((between k a b).map fun p => (fits p b (paged.contains (String.join (m.top b))) depth).map fun (property, rank) =>
              ({ property, fact := k, table := s, column := Sql.quote k, rank } : Cell)).getD []
        | _ => []
    let best := (named ++ ways).flatMap fun (property, _) =>
      let ofIt := (found.filter (·.property == property)).mergeSort fun x y =>
        decide (x.rank < y.rank) || (x.rank == y.rank && decide (x.fact ≤ y.fact))
      let just := ofIt.filter (·.rank < 10000)
      if property != "DateText" || ofIt.length == 1 then ofIt.take 3 else just.take 3
    if best.isEmpty then none else some (t, best)
  let texts := Std.HashMap.ofList (filled.filterMap fun (t, cs) =>
    (cs.find? fun c => c.property == "Text" && c.table == t && c.of.isNone && c.rank < beside).map (t, ·))
  filled.map fun (t, cs) => (t, cs.map fun c =>
    if c.property != "Text" || c.rank < beside then c else
      { c with called := do
          let ns ← types[c.fact]?
          let p ← ns[1]?
          let own ← texts[String.join (m.top p)]?
          return (own.table, own.column, own.fact) })

/-- The status an entry stands in, for the tables whose instances, or those of a subtype or a supertype of theirs, a state
machine governs. A caller who may read the entry may read it, as they do on its page. -/
def standing (m : Bootstrap.Mapping) (fts : List (String × List Words)) (cur : String) (governed : List String) :
    List (String × Cell) :=
  match m.tables.find? (·.1 == m.own cur), fts.lookup cur with
  | some (table, [x, y], _), some [_, _] =>
    let up := above m
    ((m.tables.map Prod.fst).filter fun t => governed.contains t || up.any fun (s, a) =>
      (s == t && governed.contains a) || (a == t && governed.contains s)).map fun t =>
        (t, { property := "Status", fact := "Status", table, column := Sql.quote y, rank := 0, of := some (Sql.quote x) })
  | _, _ => []

/-- The lists whose entries are instances with a table: the page, how many values its address has, and that table. -/
def lists (m : Bootstrap.Mapping) (fts : List (String × List Words)) (across : List Bootstrap.Turned := m.turned fts) :
    List (String × Nat × String) :=
  let paged := Bootstrap.items m.tables
  let own := (Sql.ownFts m.group fts).flatMap fun (k, ns) => (List.range ns.length).map fun i => (m.own k, i, m.player ns i)
  let types := Std.HashMap.ofList fts
  let turned := across.flatMap fun c => if c.columns.isEmpty then [(c.name, 0, c.player)] else
    c.roles.zipIdx.map fun (role, i) => (c.name, i, m.player (types.getD c.fact []) role)
  let objects : List (String × Nat × String) := m.tables.map fun x => (x.1, 0, x.1)
  (objects ++ own ++ turned).filter fun x => paged.contains x.2.2

/-- The names under which a grant can name a table's object type. -/
def spoken (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Std.HashMap String (List String) :=
  (eraseDupsH (fts.flatMap Prod.snd)).foldl (fun h n =>
    let t := String.join (m.top n)
    if String.join n == t then h.insert t [t, " ".intercalate n] else h) {}

/-- How many values a fact of each page has. -/
def widths (m : Bootstrap.Mapping) (fts : List (String × List Words)) (across : List Bootstrap.Turned := m.turned fts) :
    Std.HashMap String Nat :=
  Std.HashMap.ofList (((Sql.ownFts m.group fts).map fun (k, ns) => (m.own k, ns.length)) ++
    (across.filter (!·.columns.isEmpty)).map fun c => (c.name, c.columns.length))

/-- A fact type of three roles that says something of two entities: each of the two with its column, and the column of what
it says. -/
structure Telling where
  fact : String
  one : String × String
  other : String × String
  said : String

/-- What the store can tell of two of the values in the address where a new fact of the two is entered, each telling with
the places of the two: a rule is judged beside the reason that it holds the reply for. -/
def tellings (m : Bootstrap.Mapping) (fts : List (String × List Words)) (hidden : List String := [])
    (across : List Bootstrap.Turned := m.turned fts) (listed : List (String × Nat × String) := lists m fts across) :
    List (String × Nat × List (Telling × Nat × Nat)) :=
  let items := Bootstrap.items m.tables
  let columns := Std.HashMap.ofList (m.tables.map fun (t, cs, _) => (t, cs))
  let threes : List Telling := (Sql.ownFts m.group fts).filterMap fun (k, ns) => do
    guard (ns.length == 3 && !(ns.any fun n => hidden.contains (" ".intercalate n)))
    let ps := (List.range 3).map fun i => m.player ns i
    let v ← (List.range 3).find? fun i => !items.contains (ps.getD i "")
    let [a, b] := (List.range 3).filter (· != v) | none
    guard (items.contains (ps.getD a "") && items.contains (ps.getD b "") && ps.getD a "" != ps.getD b "")
    let cs ← columns[m.own k]?
    return ⟨k, (ps.getD a "", cs.getD a ""), (ps.getD b "", cs.getD b ""), cs.getD v ""⟩
  let own := Std.HashMap.ofList (((Sql.ownFts m.group fts).map fun (k, _) => (m.own k, k)) ++ across.map fun c => (c.name, c.fact))
  let wide := widths m fts across
  let played := listed.foldl (fun h (page, i, t) => h.insert page ((t, i) :: h.getD page [])) ({} : Std.HashMap String (List (String × Nat)))
  played.toList.filterMap fun (page, ps) =>
    let n := wide.getD page 0 - 1
    if n < 2 then none else
      let at_ := fun t => (ps.reverse.find? fun p => p.1 == t && p.2 < n).map Prod.snd
      let found := threes.filterMap fun t => do
        guard (some t.fact != own[page]?)
        return (t, ← at_ t.one.1, ← at_ t.other.1)
      if found.isEmpty then none else some (page, n, found)

/-- What the entries of each page show, and what it tells of the values of its address, as the grants name it. -/
def shows (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Std.HashMap String (List String) :=
  let names := spoken m fts
  let across := m.turned fts
  let listed := lists m fts across
  let told := (tellings m fts [] across listed).foldl (fun h (page, _, ts) => h.insert page (h.getD page [] ++ ts.map (·.1.fact))) {}
  let filled := Std.HashMap.ofList ((cells m fts []).map fun (t, cs) =>
    (t, ((cs.flatMap Cell.reads).flatMap fun (k, s) => k :: names.getD s [s]).eraseDups))
  listed.foldl (fun h x => match filled[x.2.2]? with
    | some ks => h.insert x.1 (h.getD x.1 [] ++ ks)
    | none => h) told

/-- One line of a value, cut where a list item has no more room. -/
private def line (x : String) : String :=
  let one := s!"trim(replace(replace({x}, char(13), ''), char(10), ' '))"
  s!"CASE WHEN length({one}) > 160 THEN substr({one}, 1, 159) || '…' ELSE {one} END"

/-- The statement that fills the entries i(k) of a list of one object type, or the one instance i(k) of a page, whose
values are whole. The messages of a list that belongs to an entity are open: they keep their lines, so that a chat is read
in place, and an entry of it isn't called by that entity. Where the entries begin facts of more roles, the rest of those facts, one a line, stands in the place of the
MessageText, and one of a few words beside the name, `Lamp · 2`: rest is ⟨the fact type, ⟨entry k, rest t⟩ …⟩. The caller may read the fact types that may(t) names. An ordered set gives each of its members a
Position (Halpin 2001, section 9.7), so the entries that have one stand in that order. -/
def fillSql (cs : List Cell) (whole : Bool := false) (open_ : Bool := false) (rest : Option (String × String) := none) : String :=
  let tables := ((cs.filter (·.of.isNone)).map (·.table)).eraseDups
  let place := fun s => s!"e{(tables.idxOf? s).getD 0}"
  let may := fun (k : String) => s!"instr(may.t, '|{k.replace "'" "''"}|') > 0"
  let among := fun (found : List Cell) => match found with
    | [] => "''"
    | found => "COALESCE(" ++ Sql.commas (found.map fun c =>
        let property := c.property
        let held := match c.of with
          | some x => s!"(SELECT group_concat({c.column}, ', ') FROM {Sql.quote c.table} WHERE {x} = i.k)"
          | none => place c.table ++ "." ++ c.column
        let value := match c.called with
          | some (t, column, k) => s!"COALESCE((SELECT NULLIF(x.{column}, '') FROM {Sql.quote t} AS x WHERE x.{Sql.quote t} = {held} AND {may k}), {held})"
          | none => held
        let value := if open_ && beside ≤ c.rank then s!"CASE WHEN {held} = ?1 THEN NULL ELSE {value} END" else value
        let shown := if whole then value else if open_ && property == "MessageText" then
          s!"CASE WHEN length({value}) > 4000 THEN substr({value}, 1, 3999) || '…' ELSE {value} END" else line value
        s!"CASE WHEN {may c.fact} THEN NULLIF({shown}, '') END") ++ ", '')"
  let first := fun property => among (cs.filter (·.property == property))
  let ways := s!"trim({first "From"} || ' → ' || {first "To"}, ' →')"
  let subtext := if (cs.any (·.property == "Subtext")) then first "Subtext"
    else if cs.any (·.property == "Subject") then
      s!"trim(CASE WHEN {first "Subject"} = {first "Text"} THEN '' ELSE {first "Subject"} END || ' · ' || {ways}, ' ·')"
    else ways
  -- One that is called by what it is for has its own identifier before that, or under it where it is long.
  let (own, lent) := (cs.filter (·.property == "Text")).partition (·.rank < beside)
  let subtext := if lent.isEmpty then subtext else
    s!"COALESCE(NULLIF({subtext}, ''), CASE WHEN {among own} = '' AND {among lent} <> '' AND length(i.k) > {brief} THEN i.k ELSE '' END)"
  let joined := String.join (tables.map fun s => s!" LEFT JOIN {Sql.quote s} AS {place s} ON {place s}.{Sql.quote s} = i.k")
  let name := if lent.isEmpty then first "Text" else
    s!"CASE WHEN {among own} = '' AND {among lent} <> '' AND length(i.k) <= {brief} THEN i.k || ' · ' || {among lent} ELSE {first "Text"} END"
  if whole then s!"SELECT i.k, {name}, {first "From"}, {first "To"}, {first "DateText"}, {first "MessageText"} FROM i CROSS JOIN may{joined}"
  else match rest with
    | some (fact, facts) =>
      let few := s!"CASE WHEN {may fact} AND length(r.t) <= 60 THEN replace(r.t, char(10), ', ') ELSE '' END"
      s!"SELECT i.k AS k, CASE WHEN {few} = '' THEN {first "Text"} ELSE COALESCE(NULLIF({first "Text"}, ''), i.k) END, " ++
        s!"trim({subtext} || ' · ' || {few}, ' ·'), '' AS d, CASE WHEN NOT {may fact} OR length(r.t) <= 60 THEN '' " ++
        s!"WHEN length(r.t) > 600 THEN substr(r.t, 1, 599) || '…' ELSE r.t END, '' AS p, '' FROM i CROSS JOIN may{joined} " ++
        s!"JOIN (SELECT k, group_concat(t, char(10)) AS t FROM ({facts}) GROUP BY k) AS r ON r.k = i.k WHERE i.k <> ''"
    | none => s!"SELECT i.k AS k, {name}, {subtext}, {first "DateText"} AS d, {first "MessageText"}, {first "Position"} AS p, {first "Status"} " ++
        s!"FROM i CROSS JOIN may{joined} WHERE i.k <> ''"

/-- A list whose entries begin facts of more roles: what it is called among the fillings, the fact type, what fills the
entries, and the statement that shows of each entry its name and what else its facts say. -/
structure Rest where
  name : String
  fact : String
  cells : List Cell
  sql : String

/-- A page of facts with two roles or more to follow shows of each entry the rest of its facts, one a line. -/
def rests (m : Bootstrap.Mapping) (fts : List (String × List Words)) (hidden : List String)
    (filled : List (String × List Cell)) (across : List Bootstrap.Turned := m.turned fts)
    (listed : List (String × Nat × String) := lists m fts across) : List ((String × Nat) × Rest) :=
  let table := Std.HashMap.ofList (listed.map fun (page, n, t) => ((page, n), t))
  let types := Std.HashMap.ofList fts
  let columns := Std.HashMap.ofList (m.tables.map fun (t, cs, _) => (t, cs))
  let own := (Sql.ownFts m.group fts).map fun (k, _) => (m.own k, k, (columns.getD (m.own k) []), Sql.quote (m.own k))
  let turned := (across.filter (!·.columns.isEmpty)).map fun c => (c.name, c.fact, c.columns, c.source)
  (own ++ turned).flatMap fun (name, k, cs, source) =>
    if (types.getD k []).any fun n => hidden.contains (" ".intercalate n) then [] else
    ((List.range cs.length).filter fun n => 0 < n && n + 1 < cs.length).map fun n =>
      -- A value of the rest is said by what it is called, where the caller may read that.
      let called := fun (i : Nat) => ((table[(name, i)]?.bind fun t => (filled.lookup t).map (t, ·)).bind fun (t, cs) =>
        (cs.find? fun c => c.property == "Text" && c.table == t && c.of.isNone && c.rank < beside).map (t, ·))
      let said := (List.range cs.length).drop (n + 1) |>.map fun i => match called i with
        | some (t, c) => s!"COALESCE((SELECT NULLIF(x.{c.column}, '') FROM {Sql.quote t} AS x, may WHERE x.{Sql.quote t} = " ++
            s!"y.{Sql.quote (cs.getD i "")} AND instr(may.t, '|{c.fact.replace "'" "''"}|') > 0), y.{Sql.quote (cs.getD i "")})"
        | none => "y." ++ Sql.quote (cs.getD i "")
      let rest := " || ' · ' || ".intercalate said
      let held := " AND ".intercalate ((cs.take n).mapIdx fun i c => Sql.quote c ++ " = " ++ Sql.param i)
      let one := s!"SELECT DISTINCT y.{Sql.quote (cs.getD n "")} AS k, {rest} AS t FROM {source} AS y WHERE {held} LIMIT 1000"
      let own := ((table[(name, n)]?.bind fun t => filled.lookup t).getD []).filter (·.property == "Text")
      let beside := (List.range cs.length).drop (n + 1) |>.filterMap fun i => (called i).map (·.2)
      ((name, n), ⟨s!"{name}/{n}", k, own ++ beside, fillSql own false false (some (k, one))⟩)

/-- What a page is called: an object type by its name, and a list of facts by their reading. -/
def titles (m : Bootstrap.Mapping) (fts : List (String × List Words)) (readings : List (String × String))
    (across : List Bootstrap.Turned := m.turned fts) : List (String × String) :=
  let says := Std.HashMap.ofList (readings.map fun (k, s) => (k, EntityFields.plain s))
  let nouns := ((eraseDupsH (fts.flatMap Prod.snd)).map fun n => (String.join n, " ".intercalate n)) ++
    m.links.map fun (a, _) => (String.join a, " ".intercalate a)
  let named := Std.HashMap.ofList nouns
  ((eraseDupsH (m.tables.map (·.1) ++ across.map (·.name))).filterMap fun t => (named[t]?).map (t, ·)) ++
    ((Sql.ownFts m.group fts).filterMap fun (k, _) => (says[k]?).map (m.own k, ·)) ++
    (across.filterMap fun c => if named.contains c.name then none else (says[c.fact]?).map (c.name, ·))

/-- The statement that gives the Transitions whose names stand between bars in ?1 their Text and their Style, where the
readings say one: `Transition 'approve' has Label 'Approve'`. The offer of an action is the caller's already, so its name
and its look are no more to read. A label may name what the page shows of its entity, as `Approve and send to {To}` does: ?2 is
whom it is to, and ?3 whom it is from. Where the readings label some Transitions, one without a label is the app's own to
take, and folds away. -/
def labelsSql (m : Bootstrap.Mapping) (fts : List (String × List Words)) : Option String := do
  let t := "Transition"
  let cs := (((cells m fts []).lookup t).getD []).filter fun c => c.table == t && c.of.isNone
  let first := fun property => (cs.find? (·.property == property)).map fun c => s!"COALESCE({c.column}, '')"
  let text ← first "Text"
  return s!"SELECT {Sql.quote t}, trim(replace(replace({text}, '\{To}', ?2), '\{From}', ?3)), {(first "Style").getD "''"}, " ++
    s!"CASE WHEN {text} = '' AND EXISTS (SELECT 1 FROM {Sql.quote t} WHERE {text} <> '') THEN 'T' ELSE '' END " ++
    s!"FROM {Sql.quote t} WHERE instr(?1, '|' || {Sql.quote t} || '|') > 0"

/-- Over ⟨database, scope, resource⟩, what the page shows beside names, each ⟨name, ⟨property, value⟩ …⟩:
- of itself, under no name: its Type, what it is called, and for an entity what an entry of a list shows of it, whole.
  A list of facts whose last role an entity plays says where its entries Lead;
- of each fact and each list of an entity, what it is called, as its Text, what of the entity a fact Fills, and what the
  other entity of a fact is Called where it has a text;
- of each action that the caller may take there, its Text and its Style, where the readings say them, and whether it is
  Folded away (labelsSql);
- of the values that the address of a list has Given, what each is called, and what is Told of two of them together;
- of each entry of a list that shows more than its name, what it shows, the entries of a list in the order of their
  Position, then those of an entity in the order of their dates, what has none yet at the end, and those of an object
  type the last date first. An entry that no text names is called by whom it is from and to, and one without a date says
  its Status.
A caller sees of an entry what they may read on its page. -/
def itemsF (m : Bootstrap.Mapping) (fts : List (String × List Words)) (hidden : List String := [])
    (readings : List (String × String) := []) (cur : String := "") (governed : List String := [])
    (known : Obj := Resource.plans m fts) : Form :=
  let across := m.turned fts
  let entries := lists m fts across
  let stands := Std.HashMap.ofList (standing m fts cur governed)
  let filled := (cells m fts hidden).map fun (t, cs) => (t, cs ++ (stands[t]?).toList)
  let has := Std.HashSet.ofList (filled.map Prod.fst)
  let names := spoken m fts
  let more := rests m fts hidden filled across entries
  let general := Std.HashMap.ofList more
  let kinds := Sql.keyed ((filled.flatMap fun (t, cs) =>
      let facts := cs.flatMap fun c => c.reads.map fun (k, s) =>
        let of_ := if c.property == "Status" then t else s
        .q [.a k, .q ((names.getD of_ [of_]).map .a)]
      [.q [.a t, .a (fillSql cs), .q facts], .q [.a (t ++ "/"), .a (fillSql cs true), .q facts]] ++
        if ownWay cs then [.q [.a (t ++ "//"), .a (fillSql cs false true), .q facts]] else []) ++
    more.map fun (_, r) => .q [.a r.name, .a r.sql, .q (.q [.a r.fact, .q [.a (m.own r.fact)]] ::
      r.cells.map fun c => .q [.a c.fact, .q ((names.getD c.table [c.table]).map .a)])])
  let told := Std.HashSet.ofList ((filled.filter fun x => ownWay x.2).map Prod.fst)
  let pages := Sql.keyed ((entries.filter fun x => has.contains x.2.2 && (general[(x.1, x.2.1)]?).isNone).map (fun (page, n, t) =>
      .q [Resource.routeKey page n, .a (if 0 < n && told.contains t then t ++ "//" else t)]) ++
    (more.map fun ((page, n), r) => .q [Resource.routeKey page n, .a r.name]) ++
    (filled.map fun (t, _) => .q [Resource.routeKey t 1, .a (t ++ "/")]))
  let widths := widths m fts across
  let leads := Sql.keyed ((entries.filter fun x => 0 < x.2.1 && widths[x.1]? == some (x.2.1 + 1)).map fun (page, n, t) =>
    .q [Resource.routeKey page n, .a t, .q ((names.getD t [t]).map .a)])
  let titled := titles m fts readings across
  let called := Sql.keyed (titled.map fun (page, s) => .q [.a page, .a s])
  let says := Std.HashMap.ofList readings
  let types := Std.HashMap.ofList fts
  let labels := EntityFields.fieldsOf m fts readings across
  let headed := Std.HashMap.ofList (titled ++ EntityFields.listLabels labels)
  let headings := Sql.keyed (headed.toList.map fun (page, s) => .q [.a page, .a s])
  let texts := Std.HashSet.ofList ((filled.filter fun x => x.2.any fun c => c.property == "Text" || c.property == "From").map Prod.fst)
  let others := Sql.keyed (fts.filterMap fun (k, ns) => do
    guard (ns.length == 2)
    let home := m.home k ns
    let t := m.player ns (1 - home)
    guard (texts.contains t)
    return .q [.a k, .a (t ++ "/"), .n (1 - home)])
  let paged := byKey (·.1) entries
  let players := fun (page : String) (n : Nat) => (((paged.getD page []).filter fun x => x.2.1 < n).mergeSort fun x y => x.2.1 ≤ y.2.1).map (·.2)
  let givens := Sql.keyed ((eraseDupsH (entries.map (·.1))).flatMap fun page =>
    (List.range (widths.getD page 0)).filterMap fun n =>
      let ps := (players page n).filter fun x => texts.contains x.2
      if n < 2 || ps.isEmpty then none else
        some (.q [Resource.routeKey page n, .q (ps.map fun (i, t) => .q [.a (t ++ "/"), .n i])]))
  let labeled := EntityFields.rowLabels labels
  let fields := Sql.keyed (fts.filterMap fun (k, ns) => do
    let label ← labeled[k]?
    let own := filled.lookup (m.player ns (m.home k ns))
    let fills := (own.getD []).filter fun c => c.fact == k && c.rank < beside
    return .q [.a k, .q ([.q [.a "Text", .a label]] ++
      (fills.take 1).map fun c => .q [.a "Fills", .a c.property])])
  let sayings := Sql.keyed ((tellings m fts hidden across entries).map fun (page, n, found) =>
    let one := fun (t : Telling) (i j : Nat) =>
      let h := EntityFields.beside ((says[t.fact]?).getD t.fact) ((types[t.fact]?).getD []) 0
      s!"SELECT '{h.replace "'" "''"}', {Sql.quote t.said} FROM {Sql.quote (m.own t.fact)}, may WHERE instr(may.t, '|{t.fact.replace "'" "''"}|') > 0 " ++
        s!"AND {Sql.quote t.one.2} = {Sql.param i} AND {Sql.quote t.other.2} = {Sql.param j} AND {Sql.param (n - 1)} IS NOT NULL"
    .q [Resource.routeKey page n, .a (" UNION ALL ".intercalate (found.map fun (t, i, j) => one t i j) ++ " LIMIT 12"),
      .q (found.map fun (t, _) => .q [.a t.fact, .q [.a (m.own t.fact)]])])
  let path := atF 2 (atF 3 (.sel 3))
  let kind := atF 2 (atF 2 (.sel 3))
  let within := unary "null" (unary "tl" path)
  let key := Form.comp (.pair (.sel 1) (unary "length" (.prim "tl"))) path
  -- Over ⟨⟨database, scope, resource⟩, the page's filling⟩, then ⟨…, its row, the page's plan⟩.
  let filling := bin "theta:at_key" (atF 2 (atF 1 (.sel 2))) (.const kinds)
  let plan := bin "theta:at_key" (.comp key (.sel 1)) (.const known)
  let scope := atF 2 (.sel 1)
  let row := atF 1 (.sel 2)
  let common := fun (xs ys : Form) => neg (unary "null" (keep (bin "member" (.sel 1) (.sel 2)) (bin "distr" xs ys)))
  let mayRead := fun (one names scope : Form) => either (bin "eq" (atF 1 scope) (text "T")) (both (common names (atF 2 scope))
    (either (neg (bin "member" one (atF 4 scope))) (bin "member" one (atF 2 scope))))
  let may := project (atF 1 (.sel 2)) (keep (mayRead (atF 1 (.sel 2)) (atF 2 (.sel 2)) (.sel 1)) (bin "distl" scope (atF 3 row)))
  let item := bin "eq" kind (text "item")
  -- Over ⟨⟨database, scope, resource⟩, its row, the page's plan, the fact types the caller may read⟩.
  let listed := bin "implode" (text "") (listF [text "WITH i(k) AS (", atF 4 (atF 1 (.sel 3)),
    text "), may(t) AS (SELECT '|", bin "implode" (text "|") (.sel 4), text "|') ", atF 2 row,
    .cond (.comp within (.sel 1)) (text " ORDER BY CAST(p AS INTEGER), d DESC, 1") (text " ORDER BY CAST(p AS INTEGER), d = '', d, 1")])
  let single := bin "implode" (text "") (listF [text "WITH i(k) AS (SELECT ?1), may(t) AS (SELECT '|",
    bin "implode" (text "|") (.sel 4), text "|') ", atF 2 row])
  let rows := unary "sqlite:query" (listF [atF 1 (.sel 1), .cond (.comp item (.sel 1)) single listed, unary "tl" (.comp path (.sel 1))])
  let shown := fun (i : Nat) (property : String) => Form.cond (bin "eq" (.sel i) (text "")) empty
    (listF [.pair (text property) (.sel i)])
  let entry := Form.pair (.sel 1) (unary "concat" (listF [.cond (bin "eq" (.sel 2) (text "")) (shown 3 "Text")
    (bin "cat" (shown 2 "Text") (shown 3 "Subtext")),
    .cond (bin "eq" (.sel 4) (text "")) (shown 7 "Status") (shown 4 "DateText"), shown 5 "MessageText"]))
  let whole := unary "concat" (listF [shown 2 "Text", shown 3 "From", shown 4 "To", shown 5 "DateText", shown 6 "MessageText"])
  let entriesF := keep (neg (unary "null" (.sel 2))) (project entry rows)
  let known := Form.comp (.cond (unary "null" (.sel 4)) empty (.cond (.comp item (.sel 1)) (unary "concat" (project whole rows)) entriesF))
    (.comp (listF [.sel 1, .sel 2, .sel 3, may]) (listF [.sel 1, filling, plan]))
  let filledF := Form.comp (.cond (unary "null" (.sel 2)) empty known) (.pair (.prim "id")
    (.cond (unary "null" path) empty (bin "theta:at_key" key (.const pages))))
  let found := fun (ix : Obj) (page : Form) => project (.pair (text "Text") (.sel 2)) (bin "theta:at_key" page (.const ix))
  let type := project (.pair (text "Type") (.sel 2)) (bin "theta:at_key" (atF 1 path) (.const called))
  let lead := project (.pair (text "Leads") (.sel 2)) (.comp (.cond (unary "null" (.sel 2)) empty
    (.cond (mayRead (atF 2 (atF 1 (.sel 2))) (atF 3 (atF 1 (.sel 2))) (.sel 1)) (.sel 2) empty)) (.pair (.sel 2) (bin "theta:at_key" key (.const leads))))
  let self := fun (more : Form) => listF [.pair (text "") (bin "cat" type more)]
  let named := fun (ix : Obj) => keep (neg (unary "null" (.sel 2)))
    (project (.pair (.sel 1) (found ix (atF 1 (.sel 2)))) (atF 2 (atF 4 (.sel 3))))
  -- Over ⟨⟨database, scope, resource⟩, the filling of an entity's own page, the entity⟩: what the entity is called.
  let title := Form.comp (.cond (unary "null" (.prim "id")) (text "") (.comp (.cond (bin "eq" (.sel 2) (text ""))
      (.cond (both (bin "eq" (.sel 3) (text "")) (bin "eq" (.sel 4) (text ""))) (text "")
        (bin "implode" (text " → ") (keep (neg (bin "eq" (.prim "id") (text ""))) (listF [.sel 3, .sel 4])))) (.sel 2)) (.sel 1)))
    (unary "sqlite:query" (listF [atF 1 (.sel 1), bin "implode" (text "") (listF [text "WITH i(k) AS (SELECT ?1), may(t) AS (SELECT '|",
      bin "implode" (text "|") (project (atF 1 (.sel 2)) (keep (mayRead (atF 1 (.sel 2)) (atF 2 (.sel 2)) (.sel 1))
        (bin "distl" (atF 2 (.sel 1)) (atF 3 (.sel 2))))), text "|') ", atF 2 (.sel 2)]), listF [.sel 3]]))
  let filling := fun (name : Form) => atF 1 (bin "theta:at_key" name (.const kinds))
  -- Over ⟨⟨database, scope, resource⟩, ⟨fact type, rows⟩⟩: what the page shows of the fact.
  let calls := bin "theta:at_key" (atF 1 (.sel 2)) (.const others)
  let other := Form.comp (.cond (unary "null" (.sel 2)) empty (.comp (.cond (bin "eq" (.prim "id") (text "")) empty
      (listF [.pair (text "Called") (.prim "id")])) (.comp title (listF [.sel 1, filling (atF 2 (atF 1 (.sel 2))),
        atF 1 (bin "theta:drop" (atF 1 (.sel 3)) (atF 3 (atF 1 (.sel 2))))]))))
    (listF [.sel 1, calls, atF 2 (.sel 2)])
  let field := Form.comp (.cond (unary "null" (.sel 1)) empty (listF [.pair (atF 1 (atF 1 (.sel 1)))
      (bin "cat" (atF 2 (atF 1 (.sel 1))) (.sel 2))])) (.pair (bin "theta:at_key" (atF 1 (.sel 2)) (.const fields)) other)
  let facts := unary "concat" (project field (bin "distl" (.prim "id") (atF 2 (atF 6 (.sel 3)))))
  -- Over ⟨⟨database, scope, resource⟩, what the page shows of its entity⟩.
  let told := fun (property : String) => Form.comp (.cond (unary "null" (.prim "id")) (text "") (atF 2 (.sel 1)))
    (keep (bin "eq" (.sel 1) (text property)) (.sel 2))
  let offered := atF 2 (atF 7 (atF 3 (.sel 1)))
  let actions := match labelsSql m fts with
    | none => empty
    | some sql => .cond (unary "null" offered) empty (keep (neg (unary "null" (.sel 2))) (project
        (.pair (.sel 1) (unary "concat" (listF [shown 2 "Text", shown 3 "Style", shown 4 "Folded"])))
        (unary "sqlite:query" (listF [atF 1 (.sel 1), text sql, listF [bin "implode" (text "")
          (listF [text "|", bin "implode" (text "|") (project (atF 2 (.sel 1)) offered), text "|"]), told "To", told "From"]]))))
  -- Over ⟨⟨database, scope, resource⟩, ⟨filling's name, place⟩⟩: a value of the address and what it is called.
  let given := Form.comp (.cond (bin "eq" (.sel 2) (text "")) empty (listF [.prim "id"]))
    (.pair (.sel 1) (.comp title (listF [.sel 2, filling (.sel 3), .sel 1])))
  let givenF := unary "concat" (project (.comp given (listF [atF 1 (bin "theta:drop" (unary "tl" (.comp path (.sel 1))) (atF 2 (.sel 2))), .sel 1, atF 1 (.sel 2)]))
    (bin "distl" (.prim "id") (.cond (unary "null" (bin "theta:at_key" key (.const givens))) empty
      (atF 2 (atF 1 (bin "theta:at_key" key (.const givens)))))))
  let givenP := Form.comp (.cond (unary "null" (.prim "id")) empty (listF [.pair (text "Given") (.prim "id")])) givenF
  -- Over ⟨⟨database, scope, resource⟩, what the address's page can tell⟩.
  let saying := unary "sqlite:query" (listF [atF 1 (.sel 1), bin "implode" (text "") (listF [text "WITH may(t) AS (SELECT '|",
    bin "implode" (text "|") (project (atF 1 (.sel 2)) (keep (mayRead (atF 1 (.sel 2)) (atF 2 (.sel 2)) (.sel 1))
      (bin "distl" (atF 2 (.sel 1)) (atF 3 (atF 1 (.sel 2)))))), text "|') ", atF 2 (atF 1 (.sel 2))]), unary "tl" (.comp path (.sel 1))])
  let toldP := Form.comp (.cond (unary "null" (.sel 2)) empty (.comp (.cond (unary "null" (.prim "id")) empty
    (listF [.pair (text "Told") (.prim "id")])) saying)) (.pair (.prim "id") (bin "theta:at_key" key (.const sayings)))
  .cond (unary "null" path) (named called)
    (.cond item (.comp (unary "concat" (listF [listF [.pair (text "") (bin "cat" (.comp type (.sel 1)) (.sel 2))],
        .comp (named headings) (.sel 1), .comp facts (.sel 1), actions])) (.pair (.prim "id") filledF))
      (unary "concat" (listF [self (unary "concat" (listF [lead, givenP, toldP])), filledF])))

end Core.Serve.ListItem
