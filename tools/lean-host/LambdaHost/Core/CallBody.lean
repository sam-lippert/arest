import LambdaHost.Core.CallPlan

/- A performed Function's request. Each read is the store's own projection, with its roles in primary
order. The instance is bound once, at ?1. The only SQL supplied by the model is its compiled projections.
A body is a JSON tree, even for a form, whose names and values we then write from the leaves.

A field with no value is a gap, and a request with a gap is not sent. What rules alone decide leaves none: where they
conclude no such fact there is nothing to send, and the field is left out. A template over such values alone is decided
as they are. One that also takes a value that is entered is a gap where it lacks any. -/
namespace Core.Calls
open Core.Fed (lit tail1)

private abbrev Pieces := List (Bool × String)

/-- The request language permits escapes, and refuses an unmatched brace or a trailing escape. -/
private def lex (s : String) : Option Pieces := do
  let mut ps := #[]
  let mut text := ""
  let mut esc := false
  let mut slot := false
  for c in s.toList do
    if esc then
      text := text.push (if c == 'n' then '\n' else c)
      esc := false
    else if c == '\\' then esc := true
    else if c == '{' then
      guard (!slot)
      if !text.isEmpty then ps := ps.push (false, text)
      text := ""
      slot := true
    else if c == '}' then
      guard (slot && !text.isEmpty)
      ps := ps.push (true, text)
      text := ""
      slot := false
    else text := text.push c
  guard (!esc && !slot)
  if !text.isEmpty then ps := ps.push (false, text)
  return ps.toList

private def slotName (t : String) : String :=
  if t.startsWith "?" || t.startsWith "/" then tail1 t else (t.splitOn "|").headD t

private structure Source where
  key : String
  table : String
  arity : Nat
  cte : String

private def sources (m : Model) (s : Spec) (slots : List String) : List Source :=
  let ks := (s.via.toList.map Prod.fst ++ (s.sends ++ s.queryRoles ++ s.headerRoles).map Prod.fst ++
    s.lists.map Prod.fst ++ s.orders.map Prod.snd ++
    slots.filterMap fun t => if t.startsWith "#" then m.name (tail1 t) else none).eraseDups
  (ks.mapIdx fun i k => (k, s!"_e3_f{i}")).filterMap fun (k, t) => do
    let (sql, n) ← m.read k
    guard (n > 0)
    let cols := ", ".intercalate ((List.range n).map fun j => s!"c{j}")
    return ⟨k, t, n, s!"{t}({cols}) AS ({sql})"⟩

/-- A scalar send may take the first or second role of a binary, or the role that the subject plays itself (own). More
than one distinct answer is a hole, as is no answer. In higher arity the first role names the subject. -/
private def scalar (src : List Source) (key : String) (i : Nat) (entity : String) (own : Bool := false) : String :=
  match src.find? (·.key == key) with
  | some f =>
    if i ≥ f.arity then "NULL" else
    let j := if own then i else if f.arity == 2 then 1 - i else 0
    s!"(SELECT CASE WHEN count(DISTINCT c{i}) = 1 THEN CAST(min(c{i}) AS TEXT) END " ++
      s!"FROM {f.table} WHERE c{j} = {entity})"
  | none => "NULL"

/-- Quote every actual role value, including embedded apostrophes, in the declared reading. -/
private def sentences (m : Model) (src : List Source) (entity name : String) (array : Bool) :
    Option String := do
  let key ← m.name (tail1 name)
  let (head, mids, last) ← m.wording key
  let f ← src.find? (·.key == key)
  guard (mids.length + 1 == f.arity)
  let parts := (head :: mids).mapIdx fun i w => s!"{lit (w ++ " ")} || quote(CAST(c{i} AS TEXT))"
  let ending := if last.isEmpty then "." else " " ++ last ++ "."
  let line := " || ' ' || ".intercalate parts ++ " || " ++ lit ending
  let agg := if array then s!"json_group_array({line})" else s!"coalesce(group_concat({line}, char(10)), '')"
  return s!"(SELECT {agg} FROM {f.table} WHERE c0 = {entity})"

/-- An instant is printed as UTC only if it says UTC. Check the date, hour, minute and seconds
before slicing, so SQLite's normalization of out-of-range dates cannot change the displayed day. -/
private def utc (v : String) : String :=
  let ts := s!"(CASE WHEN {v} LIKE '%Z' THEN substr({v}, 1, length({v}) - 1) " ++
    s!"WHEN {v} LIKE '%+00:00' THEN substr({v}, 1, length({v}) - 6) " ++
    s!"WHEN {v} LIKE '%+0000' THEN substr({v}, 1, length({v}) - 5) END)"
  let two := "[0-9][0-9]"
  let first := s!"{two}{two}-{two}-{two}T{two}:{two}"
  s!"(SELECT CASE WHEN (t GLOB '{first}' OR t GLOB '{first}:{two}' OR " ++
    s!"(t GLOB '{first}:{two}.[0-9]*' AND substr(t, 21) NOT GLOB '*[^0-9]*')) " ++
    "AND date(substr(t, 1, 10), '+0 days') = substr(t, 1, 10) AND substr(t, 12, 2) < '24' " ++
    "AND substr(t, 15, 2) < '60' AND (length(t) = 16 OR substr(t, 18, 2) < '60') THEN t END " ++
    s!"FROM (SELECT {ts} AS t))"

private def filtered (v : String) : String → Option String
  | "" => some v
  | "quoted" => some s!"('> ' || replace(replace({v}, char(13, 10), char(10)), char(10), char(10) || '> '))"
  | "date" => some s!"substr({utc v}, 1, 10)"
  | "time" => some s!"substr({utc v}, 12, 5)"
  | _ => none

private abbrev Bindings := List (String × String)
private abbrev Holes := List (String × String)

/-- sqlite:query represents a missing SQL value with '#'. A path spelled that way must
still be distinguishable from a successful request. -/
private def refusal (name : String) : String := lit (if name == "#" then "JSON Path '#'" else name)

private def missing (holes : Holes) : String :=
  if holes.isEmpty then "NULL" else
  let tests := holes.map fun (c, path) => s!"WHEN {c} THEN {refusal path}"
  "(CASE " ++ " ".intercalate tests ++ " END)"

private structure BodyEnv where
  model : Model
  src : List Source
  entity : String
  vals : Bindings
  /-- the values that rules alone decide -/
  closed : List String

private def lookup (e : BodyEnv) (name : String) : Option String :=
  if name.startsWith "#" then sentences e.model e.src e.entity name false
  else some ((e.vals.lookup name).getD "NULL")

private def arraySlot : Pieces → Option String
  | [(true, t)] => if t.startsWith "#" && !t.contains '|' then some t else none
  | _ => none

/-- A template's literals and insertions are concatenated by the same filler as a Source uses.
Conditions guard both the insertion and its requirement. A closed, absent section adds empty text.
The last of the answer is when the field is left out. -/
private def fill (e : BodyEnv) (ps : Pieces) : Option (String × Holes × List String) := do
  if let some t := arraySlot ps then return (← sentences e.model e.src e.entity t true, [], [])
  let decided := ps.all fun (slot, t) =>
    !slot || t.startsWith "?" || t.startsWith "/" || (e.vals.lookup (slotName t)).any e.closed.contains
  let mut stack : List (String × String) := []
  let mut out : Array (Bool × String) := #[]
  let mut vals : Bindings := []
  let mut holes : Holes := []
  let mut gone : List String := []
  for (slot, t) in ps do
    let n := slotName t
    if slot && t.startsWith "?" then
      guard (!n.isEmpty && !n.contains '|')
      let v ← lookup e n
      let test := if n.startsWith "#" then s!"{v} <> ''" else s!"{v} IS NOT NULL"
      stack := (n, test) :: stack
    else if slot && t.startsWith "/" then
      let (top, _) :: rest := stack | none
      guard (top == n)
      stack := rest
    else if !slot && stack.isEmpty then
      out := out.push (false, t)
    else
      let held := " AND ".intercalate (stack.map Prod.snd)
      let mut sql := lit t
      if slot then
        guard (!n.isEmpty)
        let f ← match t.splitOn "|" with
          | [_] => some ""
          | [_, f] => if f.isEmpty then none else some f
          | _ => none
        let v ← lookup e n
        sql ← filtered v f
        let active := if stack.isEmpty then "" else held ++ " AND "
        if decided then
          gone := s!"({active}{v} IS NULL)" :: gone
          if f != "" then holes := (s!"{active}{v} IS NOT NULL AND {sql} IS NULL", n) :: holes
        else if !n.startsWith "#" || (f != "" && f != "quoted") then
          holes := (s!"{active}{sql} IS NULL", n) :: holes
      if !stack.isEmpty then sql := s!"(CASE WHEN {held} THEN {sql} ELSE '' END)"
      let key := toString out.size
      vals := (key, sql) :: vals
      out := out.push (true, key)
  guard stack.isEmpty
  let expr ← Fed.tplExpr (fun k => (vals.lookup k).getD "NULL") none out.toList
  return (expr, holes.reverse, gone.reverse)

/-- The steps to a field, its encoded value, and when it is left out, if it can be. -/
private abbrev Field := List String × String × Option String
private abbrev Templates := List (String × Pieces)

private def steps (p : String) : List String :=
  if p == "$" then [] else
  let parts := p.splitOn "."
  if parts.head? == some "$" then parts.tail else parts

/-- A list consumes its path and the '*' step. A field outside a list belongs to the subject. -/
private def within (scope : Option String) (p : String) : Option (List String) :=
  let path := steps p
  match scope with
  | none => if path.contains "*" then none else some path
  | some root =>
    let start := steps root ++ ["*"]
    if start.isPrefixOf path then some (path.drop start.length) else none

/-- Form the tree from the paths. The children are either named fields or a dense list of
indices. A conflicting path cannot silently replace another field. Each leaf is encoded JSON. -/
private def tree : Nat → List Field → Option String
  | 0, _ => none
  | n + 1, xs => do
    if let [([], v, _)] := xs then return v
    let names := (xs.map fun f => f.1.headD "").eraseDups
    guard (!names.contains "" && !names.contains "*")
    let array := names.any (·.toNat?.isSome)
    let keys := if array then (List.range names.length).map toString else names
    let vs ← keys.mapM fun k => do
      let children := xs.filterMap fun (path, f) =>
        if path.head? == some k then some (path.tail, f) else none
      guard (!children.isEmpty)
      let v ← tree n children
      return (if array then "" else lit k ++ ", ") ++ s!"json({v})"
    return (if array then "json_array(" else "json_object(") ++ ", ".intercalate vs ++ ")"

/-- An object goes with its fields where every one of them is left out. -/
private def document (xs : List Field) : Option String := do
  let whole ← tree (xs.foldl (fun d f => max d f.1.length) 0 + 1) xs
  let places := (xs.filter (·.2.2.isSome)).flatMap fun f => (List.range f.1.length).map fun i => f.1.take (i + 1)
  return places.eraseDups.foldl (fun doc at_ =>
    match (xs.filter fun f => at_.isPrefixOf f.1).mapM (·.2.2) with
    | none => doc
    | some gone =>
      let path := "$" ++ String.join (at_.map fun k => s!".\"{k}\"")
      s!"(SELECT CASE WHEN {" AND ".intercalate gone} THEN json_remove(d, {lit path}) ELSE d END " ++
        s!"FROM (SELECT {doc} AS d))") whole

private structure Scope where
  table : String
  cte : String
  vals : Bindings
  closed : List String

/-- Name each role value once. A template may refer to a sibling either by its full path or
by its path within the element. The selected values are never reinterpreted as templates. -/
private def scopeFor (m : Model) (src : List Source) (s : Spec) (scope : Option String) (i : Nat) (rows : String) :
    Scope :=
  let table := s!"_e3_b{i}"
  let sends := s.sends.filter fun x => (within scope x.2.2).isSome
  let cols := sends.mapIdx fun j (k, r, _) =>
    s!", {scalar src k r "u.id" (scope.isNone && s.own.contains (k, r))} AS v{j}"
  let vals := sends.mapIdx fun j (_, _, p) => (p, s!"{table}.v{j}")
  let localVals := if scope.isNone then [] else vals.map fun (p, v) =>
    (".".intercalate ((within scope p).getD []), v)
  let closed := (sends.zip (vals.map Prod.snd)).filterMap fun ((k, _), v) => if m.closed k then some v else none
  ⟨table, s!"{table} AS MATERIALIZED (SELECT u.*{String.join cols} FROM ({rows}) AS u)", vals ++ localVals, closed⟩

/-- What of a call's body stays empty whatever is known, as the Function, the path and the fact type: a list's facts are
found by their first role, and so are those said in a text (sentences), and here nothing that the call, or the element of
the list that the text stands in, is about can play that role. The calls are plans' own. -/
def unfilled (m : Model) (rows : Rows) (A : Serve.App) (calls : List Spec) : List (String × String × String) :=
  let players := fun (k : String) => (A.fts.lookup k).getD []
  let above := fun (t : String) => t :: (A.up.lookup t).getD []
  let first := fun (about : List String) (k : String) => (players k).head?.all fun p =>
    about.any fun t => (above t).contains p || (above p).contains t
  calls.flatMap fun s =>
    let about := aboutOf A (subjects rows s.base.fn) s
    if about.isEmpty then [] else
    let lists := s.lists.filterMap fun (k, p) => if first about k then none else some (s.base.fn, p, k)
    let texts := s.fills.flatMap fun (p, text) =>
      let about := match s.lists.find? fun l => (within (some l.2) p).isSome with
        | some (k, _) => ((players k)[1]?).toList
        | none => about
      ((lex text).getD []).filterMap fun (slot, t) =>
        let n := slotName t
        if !slot || !n.startsWith "#" then none else
        ((m.name (tail1 n)).filter fun k => !first about k).map fun k => (s.base.fn, p, k)
    (lists ++ texts).eraseDups

/-- Whether a text is a number as JSON writes one without an exponent. -/
private def numeral (s : String) : Bool :=
  let digits := fun (t : String) => !t.isEmpty && t.all Char.isDigit
  let whole := fun (t : String) => digits t && (t == "0" || !t.startsWith "0")
  match (if s.startsWith "-" then tail1 s else s).splitOn "." with
  | [n] => whole n
  | [n, f] => whole n && digits f
  | _ => false

#guard ["0", "8192", "-3", "0.70", "-0.5"].all numeral
#guard !["", "-", "08", "1.", ".5", "1e3", "1.2.3", "+1", " 1", "one"].any numeral

private def fields (m : Model) (src : List Source) (s : Spec) (ts : Templates)
    (scope : Option String) (b : Scope) (globals : Bindings := []) (decided : List String := []) :
    Except String (List Field × Holes) := do
  let e : BodyEnv := ⟨m, src, b.table ++ ".id", b.vals ++ globals, b.closed ++ decided⟩
  -- an element of an array has its place by its number, so none is left out
  let numbered := fun (parts : List String) => parts.any (·.toNat?.isSome)
  let mut fs := #[]
  let mut hs := #[]
  for (_, _, p) in s.sends do
    if let some parts := within scope p then
      let v := (b.vals.lookup p).getD "NULL"
      let consumed := ts.any fun (path, ps) =>
        path == p || ps.any fun (slot, t) =>
          slot && (slotName t == p || ((within scope path).isSome && b.vals.lookup (slotName t) == some v))
      if !consumed then
        let spared := b.closed.contains v && !numbered parts
        fs := fs.push (parts, s!"json_quote({v})", if spared then some s!"{v} IS NULL" else none)
        if !spared then hs := hs.push (s!"{v} IS NULL", p)
  for (path, ps) in ts do
    if let some parts := within scope path then
      let array := (arraySlot ps).isSome
      let some (v, holes, gone) := fill e ps | do
        if !array then
          for (slot, t) in ps do
            let name := slotName t
            if slot && !t.startsWith "/" && name.startsWith "#" && (lookup e name).isNone then throw name
        throw path
      let spared := !gone.isEmpty && !numbered parts
      fs := fs.push (parts, if array then v else s!"json_quote({v})",
        if spared then some s!"({" OR ".intercalate gone})" else none)
      hs := hs ++ holes.toArray ++ (if spared then #[] else (gone.map (·, path)).toArray)
  -- a number is written as its numeral, true and false as the words, and every other value as a string
  for (path, v, written) in s.numbers.map (fun (p, n) => (p, n, numeral n)) ++
      s.truths.map (fun (p, t) => (p, t, t == "true" || t == "false")) do
    if let some parts := within scope path then
      if !written then throw path
      fs := fs.push (parts, lit v, none)
  return (fs.toList, hs.toList)

/-- In the absence of an ordering declaration preserve population order. Otherwise sort by
the element's declared value, a number as one and any other as text. Each element has to fill every required field. -/
private def listField (m : Model) (src : List Source) (s : Spec) (ts : Templates) (root : Scope)
    (key path : String) (i : Nat) : Except String (List String × Field × String) := do
  let some f := src.find? (·.key == key) | throw path
  if f.arity < 2 then throw path
  let byKey := s.orders.lookup path
  let ord := byKey.map (fun k => scalar src k 1 "x.c1") |>.getD "1"
  let rows := s!"SELECT x.c1 AS id, {ord} AS ord FROM {f.table} AS x, {root.table} WHERE x.c0 = {root.table}.id"
  let b := scopeFor m src s (some path) i rows
  let (fs, holes) ← fields m src s ts (some path) b root.vals root.closed
  let some doc := if fs.isEmpty then some s!"json_quote({b.table}.id)" else document fs | throw path
  let bad := missing ((s!"{b.table}.ord IS NULL", path) :: holes)
  let t := s!"_e3_list{i}"
  let cte := s!"{t} AS MATERIALIZED (SELECT {doc} AS doc, {bad} AS bad, {b.table}.ord FROM {b.table}, {root.table})"
  let least := if byKey.any m.counted then "CAST(ord AS NUMERIC), " else ""
  let items := if byKey.isSome then s!"(SELECT doc FROM {t} ORDER BY {least}ord COLLATE BINARY)" else t
  -- as a single value is left out where the rules that alone decide it conclude none, but for an element of an array
  let gone := if m.closed key && !(steps path).any (·.toNat?.isSome) then
    some s!"NOT EXISTS (SELECT 1 FROM {t})" else none
  return ([b.cte, cte], (steps path, s!"(SELECT json_group_array(json(doc)) FROM {items})", gone),
    s!"(SELECT bad FROM {t} WHERE bad IS NOT NULL LIMIT 1)")

/-- The bytes that an HTML form leaves unescaped are ASCII letters and digits and '*-._'.
A space is '+'. Each remaining UTF-8 byte has its own two hexadecimal digits. -/
private def encoded (v : String) : String :=
  "(WITH RECURSIVE raw(bytes) AS (SELECT CAST(" ++ v ++ " AS BLOB)), " ++
  "idx(i) AS (SELECT 1 FROM raw WHERE length(bytes) > 0 UNION ALL " ++
  "SELECT i + 1 FROM idx, raw WHERE i < length(bytes)) " ++
  "SELECT coalesce(group_concat(CASE WHEN h = '20' THEN '+' WHEN h BETWEEN '41' AND '5A' " ++
  "OR h BETWEEN '61' AND '7A' OR h BETWEEN '30' AND '39' OR h IN ('2A','2D','2E','5F') " ++
  "THEN CAST(b AS TEXT) ELSE '%' || h END, ''), '') FROM " ++
  "(SELECT substr(bytes,i,1) AS b, hex(substr(bytes,i,1)) AS h FROM raw, idx ORDER BY i))"

private def asForm (doc : String) : String :=
  "(WITH RECURSIVE nodes AS MATERIALIZED (SELECT * FROM json_tree(" ++ doc ++ ")), " ++
  "names(id,name) AS (SELECT id, '' FROM nodes WHERE parent IS NULL UNION ALL " ++
  "SELECT t.id, CASE WHEN n.name = '' THEN CAST(t.key AS TEXT) ELSE n.name || '[' || t.key || ']' END " ++
  "FROM nodes t JOIN names n ON t.parent = n.id) " ++
  "SELECT coalesce(group_concat(pair, '&'), '') FROM (SELECT " ++ encoded "n.name" ++ " || '=' || " ++
  encoded "t.atom" ++ " AS pair FROM nodes t JOIN names n ON t.id = n.id WHERE t.atom IS NOT NULL ORDER BY t.id))"

/-- The names with their values, fixed or of the subject, and the holes among them. -/
private def valued (src : List Source) (subject : String) (own : List (String × Nat)) (fixed : Bindings)
    (roles : List (String × Nat × String)) : Bindings × Holes :=
  let sent := roles.map fun (k, i, n) => (n, scalar src k i subject (own.contains (k, i)))
  ((fixed.map fun (n, v) => (n, lit v)) ++ sent, sent.map fun (n, v) => (s!"{v} IS NULL", n))

private def pairs (vs : Bindings) : String :=
  s!"json_array({", ".intercalate (vs.map fun (n, v) => s!"json_array({lit n}, {v})")})"

/-- The address, each pair of braces filled with the query parameter that it names, and the parameters that it names,
which the query does not repeat. The value is one segment of the path: no character of it ends the segment or begins a
query. -/
private def addressed (address : String) (params : Bindings) : Except String (String × List String) := do
  let ps := Core.Fed.pieces address
  let name := fun (t : String) => (t.splitOn "|").headD t
  let parts ← ps.mapM fun (slot, t) => if !slot then return lit t else
    match params.lookup (name t) with
    | some v => return s!"replace({encoded v}, '+', '%20')"
    | none => throw (name t)
  return ("(" ++ " || ".intercalate parts ++ ")", ps.filterMap fun (slot, t) => if slot then some (name t) else none)

private def compileRequest (m : Model) (s : Spec) : Except String String := do
  if let p :: _ := s.missing then throw p
  let ts ← s.fills.mapM fun (p, text) => do
    let some ps := lex text | throw p
    return (p, ps)
  for p in s.sends.map (·.2.2) ++ s.fills.map Prod.fst ++ (s.numbers ++ s.truths).map Prod.fst do
    if (steps p).contains "*" && !s.lists.any (fun l => (within (some l.2) p).isSome) then throw p
  let slots := ts.flatMap fun (_, ps) => ps.filterMap fun (slot, t) => if slot then some (slotName t) else none
  let src := sources m s slots
  let mut sub := "?1"
  let mut hs : Holes := []
  if let some (k, i) := s.via then
    if i > 1 || !src.any (fun f => f.key == k && f.arity == 2) then throw k
    sub := scalar src k (1 - i) "?1"
    hs := [("_e3_b0.id IS NULL", k)]
  let root := scopeFor m src s none 0 s!"SELECT {sub} AS id"
  let subject := root.table ++ ".id"
  let mut ctes := src.map (·.cte) ++ [root.cte]
  let (fs, holes) ← fields m src s ts none root
  let mut fieldsOut := fs
  let mut misses := [missing (hs ++ holes)]
  for (k, p) in s.lists, i in [:s.lists.length] do
    let (more, field, bad) ← listField m src s ts root k p (i + 1)
    ctes := ctes ++ more
    fieldsOut := fieldsOut ++ [field]
    misses := misses ++ [bad]
  let (params, paramHoles) := valued src subject s.own s.base.params s.queryRoles
  let (address, named) ← addressed s.base.address params
  let (headers, headerHoles) := valued src subject s.own s.base.headers s.headerRoles
  misses := misses ++ [missing (paramHoles ++ headerHoles)]
  let mut body := (s.base.body.map lit).getD "NULL"
  if !fieldsOut.isEmpty then
    let some doc := document fieldsOut | throw (".".intercalate (fieldsOut.headD ([], "", none)).1)
    let form := s.base.headers.any fun (h, v) =>
      h.toLower == "content-type" && v.toLower.startsWith "application/x-www-form-urlencoded"
    body := if form then asForm doc else s!"('' || {doc})"
  let req := s!"json_object('method', {lit s.base.method}, 'address', {address}, " ++
    s!"'params', {pairs (params.filter (!named.contains ·.1))}, 'headers', {pairs headers}, 'body', {body})"
  return s!"WITH {", ".intercalate ctes} SELECT {req}, coalesce({", ".intercalate misses}), {subject} FROM {root.table}"

/-- One row for the instance ?1. The registered fetcher's request, the unfilled path (NULL
where the request is complete), and the resolved subject for the answer's facts. -/
def request (m : Model) (s : Spec) : String :=
  match compileRequest m s with
  | .ok sql => sql
  | .error p => s!"SELECT NULL, {refusal p}, ?1"

end Core.Calls
