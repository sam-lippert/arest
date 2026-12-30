import LambdaHost.Core.Serve
import LambdaHost.Core.Compare
import LambdaHost.Core.Retry
/-
A SOURCE IS READ BY THE STATEMENTS ITS READINGS COMPILE TO (federation.md). A Source uses a Connector, a Function
backed by a Federation, and the census compiles what the readings say of it into statements SQLite answers: the
request (its method; its address, the Federation's URL and the callback URI; its query parameters, the Federation's
headers and the Query Text it sends), the facts each row of a page yields, and whether more follow and from which
cursor. A path is JSONPath as the readings spell it, a filter after a bar; a template's braces name a binding in a
request and a key of the row in a yield, where {@name} names a binding. verb:sync decides the rest: a request missing
a binding is refused naming it; a Source read only while a fact type holds is not read while none of it does; a
Fetcher the readings do not register is a driver's, and the request is answered for it to perform; a connection whose
Send Mode is not live answers the request it would send; and a live one is read through the registered Fetcher, the
connection's Secret Reference handed to it sealed, the Response recorded, and each page's facts written in one judged
step, page after page while the answer says more and the cursor moves. A request that fails is made again as Core.Retry
decides: a read changes nothing at its Source, so it is always safe to repeat.
-/
namespace Core.Fed
open Core

/-- A text less its first character. -/
def tail1 (t : String) : String := String.ofList (t.toList.drop 1)

/-- A text as an SQL literal. -/
def lit (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"

/-- A path as SQLite reads one: $. before a path with no $, and an index from the end, [-1], as [#-1]. -/
def jpath (p : String) : String :=
  (if p.startsWith "$" then p else "$." ++ p).replace "[-" "[#-"

/-- The value at path p of the JSON document d, as text: true and false as those words, null or nothing as NULL, and so
a list or an object, which is no one value. -/
def atP (d p : String) : String :=
  s!"(CASE json_type({d}, {lit p}) WHEN 'true' THEN 'true' WHEN 'false' THEN 'false' WHEN 'null' THEN NULL " ++
  s!"WHEN 'array' THEN NULL WHEN 'object' THEN NULL " ++
  s!"ELSE CAST(json_extract({d}, {lit p}) AS TEXT) END)"

/-- What stands between the first < of v and the > after it, or v where the two are not both there, trimmed. -/
def msgid (v : String) : String :=
  let o := s!"instr({v}, '<')"
  let r := s!"substr({v}, {o} + 1)"
  s!"(CASE WHEN {o} > 0 AND instr({r}, '>') > 0 THEN trim(substr({r}, 1, instr({r}, '>') - 1)) ELSE trim({v}) END)"

/-- What follows a URL's scheme and host, from its slash; / where it has no path; a text with no scheme as it is. -/
def urlPath (v : String) : String :=
  let h := s!"substr({v}, instr({v}, '://') + 3)"
  s!"(CASE WHEN instr({v}, '://') > 0 THEN (CASE WHEN instr({h}, '/') > 0 THEN substr({h}, instr({h}, '/')) " ++
  s!"ELSE '/' END) ELSE {v} END)"

/-- A time as the store writes one, in UTC to the second: of a whole number of seconds since 1970, and of a date and time
that is in UTC already, parted by a T or a space, with a fraction of a second or none. Anything else is a hole, as a time
at another offset and a day the calendar does not have. -/
def isoTime (v : String) : String :=
  let form := "'%Y-%m-%dT%H:%M:%SZ'"
  let time := s!"substr({v}, 1, 19)"
  let kept := s!"(replace({time}, ' ', 'T') || 'Z')"
  let rest := s!"substr({v}, 20)"
  let zone := s!"(CASE WHEN {rest} GLOB '.[0-9]*' THEN ltrim(substr({rest}, 2), '0123456789') ELSE {rest} END)"
  s!"(CASE WHEN {v} GLOB '[0-9]*' AND NOT {v} GLOB '*[^0-9]*' THEN strftime({form}, CAST({v} AS INTEGER), 'unixepoch') " ++
  s!"WHEN {zone} IN ('Z', '+00', '+0000', '+00:00') AND strftime({form}, {time}) = {kept} THEN {kept} END)"

/-- The filter f over the value v read at path p of d, or none where f is no filter a read knows: lower and upper;
iso, a time as the store writes one (isoTime); present, T where the path
reaches a value and F where it reaches null or nothing; null, T where it reaches null; msgid and addr, what a mail
service writes between angle brackets, addr in lower case; path, a URL's path; date and time, an ISO time's day and
its hours and minutes. -/
def filt (d p v : String) : String → Option String
  | "lower" => some s!"lower({v})"
  | "upper" => some s!"upper({v})"
  | "iso" => some (isoTime v)
  | "present" => some s!"(CASE WHEN coalesce(json_type({d}, {lit p}), 'null') = 'null' THEN 'F' ELSE 'T' END)"
  | "null" => some s!"(CASE WHEN json_type({d}, {lit p}) = 'null' THEN 'T' ELSE 'F' END)"
  | "msgid" => some (msgid v)
  | "addr" => some s!"lower({msgid v})"
  | "path" => some (urlPath v)
  | "date" => some s!"substr({v}, 1, 10)"
  | "time" => some s!"substr({v}, 12, 5)"
  | _ => none

/-- The value a path spells over the document d, its filter applied, or none where the filter is none a read knows. -/
def valueAt (d spec : String) : Option String :=
  match spec.splitOn "|" with
  | [p] => some (atP d (jpath p))
  | p :: f :: _ => filt d (jpath p) (atP d (jpath p)) f
  | [] => none

/-- A template's pieces in order, each a literal text or what a pair of braces holds, the second marked true. -/
def pieces (s : String) : List (Bool × String) := Id.run do
  let mut out : Array (Bool × String) := #[]
  let mut cur := ""
  let mut inB := false
  for c in s.toList do
    if !inB && c == '{' then
      if cur != "" then out := out.push (false, cur)
      cur := ""
      inB := true
    else if inB && c == '}' then
      out := out.push (true, cur)
      cur := ""
      inB := false
    else cur := cur.push c
  if cur != "" then out := out.push (false, if inB then "{" ++ cur else cur)
  return out.toList

/-- The binding names a template reads: {@name} in a yield's; in a request's, every name its braces hold. -/
def bindsOf (row : Bool) (ps : List (Bool × String)) : List String :=
  ps.filterMap fun (isName, t) =>
    if !isName || t.startsWith "/" then none
    else if t.startsWith "@" then some (tail1 t)
    else if row then none
    else if t.startsWith "?" then some (tail1 t)
    else some ((t.splitOn "|").headD t)

/-- A template as an SQL expression, the texts joined: a literal as itself; {@name}, and in a request every name, the
binding (bind); in a yield, over the row's document d, {name} or {name|filter} the row's value there and
{?name}..{/name} what it holds where the row has a value at name, else a hole. none where a brace holds what no read
fills, as a fact type's facts a send writes ({#..}). -/
def tplExpr (bind : String → String) (row : Option String) (ps : List (Bool × String)) : Option String := do
  let join (es : Array String) : String := if es.isEmpty then "''" else "(" ++ " || ".intercalate es.toList ++ ")"
  let mut stack : List (String × Array String) := [("", #[])]
  for (isName, t) in ps do
    let push (e : String) : Option (List (String × Array String)) := match stack with
      | (n, es) :: rest => some ((n, es.push e) :: rest)
      | [] => none
    if !isName then stack ← push (lit t)
    else if t.startsWith "?" then stack := ((tail1 t), #[]) :: stack
    else if t.startsWith "/" then
      match stack with
      | (n, es) :: (m, es2) :: rest =>
        let held := match row with
          | some d => s!"coalesce(json_type({d}, {lit (jpath n)}), 'null') <> 'null'"
          | none => s!"{bind n} IS NOT NULL"
        stack := (m, es2.push s!"(CASE WHEN {held} THEN {join es} END)") :: rest
      | _ => none
    else if t.startsWith "#" then none
    else if t.startsWith "@" then stack ← push (bind (tail1 t))
    else match row with
      | some d => stack ← push (← valueAt d t)
      | none => stack ← push (bind ((t.splitOn "|").headD t))
  match stack with
  | [(_, es)] => some (join es)
  | _ => none

/-- A value a reading writes: a template where it has braces, else the path it spells over the document d. -/
def specAt (bind : String → String) (d spec : String) : Option String :=
  if spec.contains '{' then tplExpr bind (some d) (pieces spec) else valueAt d spec

/-- What the readings say of a Source and the Function it is read through: its Fetcher and whether the readings
register it; the connection, the Function's Domain and its Federation, whose Send Mode and Secret Reference the store
holds; the request's method, address, query parameters, headers and body; the path of a page's rows and the
conditions a row is read under; the paths saying whether more follow and the cursor, and the parameter it fills;
each fact type a row yields with each role's path in role order, "" where the readings give none; the fact types the
Source is read only while one holds; and the credential's header and encoding where the Federation authenticates with
a header. -/
structure Spec where
  src : String
  fn : String
  fetcher : String
  registered : Bool
  conn : String
  method : String
  address : String
  params : List (String × String) := []
  headers : List (String × String) := []
  body : Option String := none
  rows : String := "$"
  conds : List (String × String) := []
  more : Option String := none
  pagesBy : Option String := none
  pagesFrom : Option String := none
  yields : List (String × List String) := []
  needs : List String := []
  /-- the page is one an AREST app serves, a thing and its facts by fact type, and its rows are peerRows -/
  peer : Bool := false
  /-- what is read is the answer to who asked, and the store keeps none of it (Source is for an answer alone) -/
  alone : Bool := false
  cred : List String := []

/-- A Source's read as its statements: the binding names they read, ?2 onward in this order; the request, over the
cursor's value as ?1, answering the request and the bindings it misses, NULL where it misses none; each fact type a
row yields, beside the statement answering its facts over the page as ?1; the paging statement over the page,
answering whether more follow and the cursor's next value; and the fact types a row yields that are not read, a role
having no path or a path whose filter no read knows. -/
structure Read where
  spec : Spec
  slots : List String
  request : String
  yields : List (String × String)
  paging : String
  unread : List String
  /-- A view may reconcile the documents on a page with their earlier values. In addition to the
  yielded facts it receives the page and the bindings, so even an empty document can be identified. -/
  ingest : Option Form := none

/-- A one-row table naming the parameters ?1 to ?k, so that a statement given k values names each: SQLite binds no
value to a parameter its statement does not name. -/
def params (k : Nat) : String :=
  "(SELECT " ++ ", ".intercalate ((List.range k).map fun i => s!"?{i + 1}") ++ ")"

/-- The page a statement reads, ?1, as a JSON document: one that does not parse is read as null. -/
def doc : String := "(CASE WHEN json_valid(?1) THEN ?1 ELSE 'null' END)"

/-- The rows of a page of text, ?1, as a JSON array: the whole of it as text, and then each line that is a field,
`**Key:** value`, as its key and value, and each that lists a link, `- [title](url): description`, as those three. -/
def textRows : String :=
  let lines := "json_each('[' || replace(replace(replace(replace(json_quote(?1), '\\\\', char(1)), '\\r', ''), " ++
    "'\\n', '\",\"'), char(1), '\\\\') || ']')"
  "(SELECT json_group_array(json(o)) FROM (SELECT json_object('text', ?1) AS o UNION ALL SELECT CASE " ++
    "WHEN substr(v, 1, 2) = '**' AND substr(v, 1 + instr(substr(v, 3), '**'), 1) = ':' THEN " ++
    "json_object('key', substr(v, 3, instr(substr(v, 3), '**') - 2), " ++
    "'value', nullif(trim(substr(v, 4 + instr(substr(v, 3), '**'))), '')) " ++
    "WHEN substr(v, 1, 3) = '- [' AND instr(v, '](') > 4 AND instr(u, ')') > 1 THEN " ++
    "json_object('title', substr(v, 4, instr(v, '](') - 4), 'url', substr(u, 1, instr(u, ')') - 1), " ++
    "'description', nullif(ltrim(substr(u, instr(u, ')') + 1), ': '), '')) END " ++
    s!"FROM (SELECT value AS v, substr(value, instr(value, '](') + 2) AS u FROM {lines})) WHERE o IS NOT NULL)"

/-- The rows of an AREST app's page of one thing: the thing by its id, and for each of its facts a row of the id and, under
the name of the fact type, the fact's value, T where it has none. The other pages an app serves are lists of links, and
have no rows. -/
def peerRows : String :=
  let id := "json_extract(page.d, '$.path[1]')"
  s!"SELECT json_object('id', {id}) AS value FROM page WHERE json_extract(page.d, '$.kind') = 'item' UNION ALL " ++
    "SELECT json_object('id', json_extract(f.value, '$[0]'), json_extract(t.value, '$[0]'), " ++
    "CASE json_array_length(f.value) WHEN 1 THEN 'T' ELSE json_extract(f.value, '$[1]') END) " ++
    "FROM page, json_each(page.d, '$.facts') AS t, json_each(t.value, '$[1]') AS f " ++
    s!"WHERE json_extract(page.d, '$.kind') = 'item' AND json_extract(f.value, '$[0]') = {id}"

/-- A Source's statements. A query parameter's value is a template filled from the bindings, the one the cursor pages
by taking the cursor's value where there is one, and one the readings do not declare added for it; the address keeps
a brace no binding fills, and the service refuses it by its own words. A row is each member of the array at the rows'
path, or the object there; it is read where every condition holds, and a role it gives no value leaves a hole, so the
row yields no fact of that type. An answer that is not JSON is text, and its rows are at the root (textRows). More follow
where the path saying so reads T, true or 1, or, where none is declared, where the cursor has a value; and none follow
where no parameter carries the cursor. The Source binds its own name, as source, so what is read can say where: no
caller gives it, and one that does changes nothing. -/
def compile (s : Spec) : Read := Id.run do
  let rowBinds := s.yields.flatMap fun y => y.2.flatMap fun p => bindsOf true (pieces p)
  let reqBinds := (s.address :: s.params.map (·.2)).flatMap fun t => bindsOf false (pieces t)
  let binds := (reqBinds ++ rowBinds ++ s.conds.flatMap fun c => bindsOf true (pieces c.1)).eraseDups
  let slots := binds.filter (· != "source")
  let ix (n : String) : String := if n == "source" then lit s.src else match slots.idxOf? n with
    | some i => s!"nullif(?{i + 2}, '#')"
    | none => "NULL"
  let cursor := "nullif(?1, '#')"
  let addr := (tplExpr (fun n => s!"coalesce({ix n}, {lit ("{" ++ n ++ "}")})") none (pieces s.address)).getD
    (lit s.address)
  let valOf (v : String) : String :=
    if v.contains '{' then (tplExpr ix none (pieces v)).getD "NULL" else lit v
  let declared := s.params.map fun (n, v) =>
    let val := if s.pagesBy == some n then s!"coalesce({cursor}, {valOf v})" else valOf v
    s!"SELECT json_array({lit n}, {val}) AS p"
  let extra := match s.pagesBy with
    | some pb => if s.params.any (·.1 == pb) then [] else
        [s!"SELECT json_array({lit pb}, {cursor}) AS p WHERE {cursor} IS NOT NULL"]
    | none => []
  let ps := declared ++ extra
  let paramsJ := if ps.isEmpty then "'[]'" else
    s!"(SELECT json_group_array(json(p)) FROM ({Sql.unionAll ps}))"
  let need := (s.params.flatMap fun (n, v) => if s.pagesBy == some n then [] else bindsOf false (pieces v)).eraseDups
  let missing := if need.isEmpty then "NULL" else
    let each := need.map fun n => s!"(CASE WHEN {ix n} IS NULL THEN {lit (n ++ " ")} ELSE '' END)"
    s!"nullif(trim({" || ".intercalate each}), '')"
  let headersJ := s!"json_array({", ".intercalate (s.headers.map fun (h, v) => s!"json_array({lit h}, {lit v})")})"
  let body := match s.body with | some b => lit b | none => "NULL"
  let request := s!"SELECT json_object('method', {lit s.method}, 'address', {addr}, 'params', json({paramsJ}), " ++
    s!"'headers', json({headersJ}), 'body', {body}), {missing} FROM {params (slots.length + 1)}"
  let rp := lit (jpath s.rows)
  let page := if s.rows == "$" then s!"(CASE WHEN json_valid(?1) THEN ?1 ELSE {textRows} END)" else doc
  let rowsQ := if s.peer then peerRows else s!"SELECT CASE WHEN type IN ('object', 'array') THEN value ELSE json_quote(value) END AS value " ++
    s!"FROM page, json_each(page.d, {rp}) WHERE json_type(page.d, {rp}) = 'array' " ++
    s!"UNION ALL SELECT json_extract(page.d, {rp}) FROM page WHERE json_type(page.d, {rp}) = 'object'"
  let conds := s.conds.map fun (p, v) => match specAt ix "r.value" p with
    | some e => s!"{e} = {lit v}"
    | none => "0"
  let whereC := if conds.isEmpty then "1" else " AND ".intercalate conds
  let mut yields : Array (String × String) := #[]
  let mut unread : Array String := #[]
  for (ft, paths) in s.yields do
    let cols := paths.map fun p => if p.isEmpty then none else specAt ix "r.value" p
    if paths.isEmpty || cols.any (·.isNone) then unread := unread.push ft
    else
      let cs := cols.filterMap id
      let sel := ", ".intercalate (cs.mapIdx fun i c => s!"{c} AS c{i + 1}")
      let held := " AND ".intercalate (cs.mapIdx fun i _ => s!"c{i + 1} IS NOT NULL")
      yields := yields.push (ft,
        s!"WITH page(d) AS MATERIALIZED (SELECT {page}) " ++
        s!"SELECT DISTINCT y.* FROM (SELECT {sel} FROM ({rowsQ}) AS r WHERE {whereC}) AS y, " ++
        s!"{params (slots.length + 1)} AS pz WHERE {held}")
  let next := match s.pagesFrom with
    | some p => (valueAt doc p).getD "NULL"
    | none => "NULL"
  let more := if s.pagesBy.isNone then "'F'" else match s.more with
    | some p => match valueAt doc p with
      | some e => s!"(CASE WHEN {e} IN ('T', 'true', '1') THEN 'T' ELSE 'F' END)"
      | none => "'F'"
    | none => "(CASE WHEN n IS NOT NULL THEN 'T' ELSE 'F' END)"
  let paging := s!"SELECT {more}, n FROM (SELECT {next} AS n), {params 1}"
  return { spec := s, slots, request, yields := yields.toList, paging, unread := unread.toList }

open Core.Compare (eqF andF)

/-! A read steps over a state ⟨database, the bindings the statements read, the cursor's value, the page, whether a
page is in hand, each step's entry, whether the read goes on, the address the page came from⟩. -/

/-- A form's negation. -/
def notF (f : Form) : Form := .comp (.prim "not") f

/-- ⟨name, value⟩ pairs to the value bound to the name n, # where none is. -/
def boundF (n : String) : Form :=
  .comp (.cond (.prim "null") (.const (.a "#")) (.comp (.sel 2) (.sel 1))) (.filter (eqF (.sel 1) (.const (.a n))))

/-- ⟨state, ...⟩ to the state a read stops in, the entry e logged and the page dropped. -/
def stopF (e : Form) : Form :=
  listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1), .const (.a ""), .const F,
    .comp (.prim "concat") (listF [.comp (.sel 6) (.sel 1), listF [e]]), .const F, .const (.a "")]

/-- ⟨database, ...⟩ to the value held for the connection in role one.
The shared role reader returns tagged facts in primary order, so the
value is field three. An absent value or undeclared relation yields #. -/
def heldF (declared : List String) (k i : String) : Form :=
  if declared.contains k then
    let probe := Obj.q [.q [.a k, .n 1], .a i]
    .comp (.cond (.prim "null") (.const (.a "#")) (.comp (.sel 3) (.sel 1)))
      (.comp (.prim "app:roles") (.pair (.sel 1) (.const (.q [probe]))))
  else .const (.a "#")

/-- ⟨database, ...⟩ to T where the Source is needed: it is read while no fact type holds, or one of those holds. -/
def neededF (needs : List String) : Form :=
  if needs.isEmpty then .const T
  else notF (.comp (.prim "null") (.comp (.prim "concat") (.comp (.alpha (.sel 2))
    (.comp (.prim "app:load") (.pair (.sel 1) (.const (.q (needs.map .a))))))))

/-- ⟨state, ⟨status, text, address⟩⟩ to what writing the Response answers: response-<function>-<time> answers the
Function, is from the address, has the status and occurred at the clock's time, each of those fact types the app
declares. -/
def responseF (fn : String) (declared : List String) : Form :=
  -- ⟨⟨id, time⟩, state, answer⟩
  let x := listF [.comp (.sel 1) (.comp (.prim "sqlite:query") (listF [.comp (.sel 1) (.sel 1),
      .const (.a "SELECT 'response-' || ?1 || '-' || ?2, ?2"),
      listF [.const (.a fn), .comp (.prim "clock") (.const (.q []))]])), .sel 1, .sel 2]
  let kinds := [("ResponseAnswersFunction", .const (.a fn)), ("ResponseIsFromURL", .comp (.sel 3) (.sel 3)),
    ("ResponseHasHTTPStatusCode", .comp (.sel 1) (.sel 3)), ("ResponseOccurredAtTimestamp", .comp (.sel 2) (.sel 1))]
  let facts := (kinds.filter (declared.contains ·.1)).map fun (k, v) =>
    listF [.const (.a k), .comp (.sel 1) (.sel 1), v]
  if facts.isEmpty then .const (.q []) else
  .comp (.comp (.prim "app:assert") (listF [.comp (.sel 1) (.sel 2), .const (.a "sync"), listF [listF facts]])) x

/-- Over Retry's state ⟨context, answer, kind, ..⟩: the Response of an attempt that may have arrived. One that did not
has none. -/
def recordF (fn : String) (declared : List String) (db : Form) : Form :=
  .cond (Retry.arrivedF 3) (.comp (responseF fn declared) (.pair (listF [.comp db (.sel 1)]) (.sel 2))) (.const (.q []))

/-- A context to the state its last attempt leaves. fetch is handed the request, the credential and, before a further
attempt, the pause. Each answer but the last is recorded on the way. -/
def triedF (fetcher fn : String) (declared : List String) (db request cred safe : Form)
    (more : List (Form × Nat) := []) : Form :=
  let ask (wait : List Form) : Form := .comp (.prim fetcher) (listF ([request, cred] ++ wait))
  Retry.triesF (Retry.kindF db) (recordF fn declared db) (ask []) (fun p => ask [.const (.n p)])
    ((Retry.pauses.map fun p => (Retry.againF safe, p)) ++ more)

/-- A live read over ⟨state, ⟨request, missing⟩, Send Mode⟩: the registered Fetcher asked with the request and the
credential ⟨header, encoding, the connection's Secret Reference as the store holds it, sealed⟩, which only the Fetcher
opens, and asked again as Core.Retry decides; its answer ⟨status, text, address⟩ recorded as a Response, unless the
Source is for an answer alone; a status outside 2xx stops the read with
the text's first characters, and a page in hand is the next step's. A request over HTTP carries the reference in the
header that the Federation authenticates with, or not at all. Another Fetcher is handed it with no header too, as one
that reads a mailbox, whose file the reference names. -/
def fetchF (r : Read) (declared : List String) : Form :=
  let s := r.spec
  let secret := Form.comp (heldF declared "DomainConnectsToFederationCarriesSecretReference" s.conn) (.sel 1)
  let carried := if s.cred.isEmpty && s.fetcher != "fetch" then ["#", "#"] else s.cred
  let cred := if carried.isEmpty then .const (.q []) else listF ((carried.map fun c => .const (.a c)) ++ [secret])
  -- ⟨state, ⟨status, text, address⟩⟩
  let db := .comp (.sel 1) (.sel 1)
  let recorded := if s.alone then [] else declared
  let got := .comp (listF [.comp (.sel 1) (.sel 1), .sel 2]) (.comp (.sel 1) (.pair (.prim "id") (recordF s.fn recorded db)))
  let tried := triedF s.fetcher s.fn recorded db (.comp (.sel 1) (.sel 2)) cred (.const T)
  let status := .comp (.sel 1) (.sel 2)
  let text := .comp (.sel 2) (.sel 2)
  let url := .comp (.sel 3) (.sel 2)
  let ok := andF (.comp (.prim "gt") (.pair status (.const (.a "199"))))
    (.comp (.prim "gt") (.pair (.const (.a "300")) status))
  let cut := .comp (.sel 1) (.comp (.sel 1) (.comp (.prim "sqlite:query") (listF [.comp (.sel 1) (.sel 1),
    .const (.a "SELECT substr(?1, 1, 300)"), listF [text]])))
  let paged := listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .comp (.sel 3) (.sel 1), text, .const T,
    .comp (.sel 6) (.sel 1), .const T, url]
  let send := .comp (.cond ok paged (stopF (listF [.const (.a "failed"), status, url, cut]))) (.comp got tried)
  if s.cred.isEmpty then send else
    .cond (.comp (.prim "member") (.pair secret (.const (.q [.a "#", .a ""]))))
      (stopF (listF [.const (.a "refused"), .const (.a "missing Secret Reference")])) send

/-- A step with no page in hand: the request, ⟨its JSON, the bindings it misses⟩, refused where it misses one; a
Source not needed answers committed and needed F; a Fetcher the readings do not register answers the request for its
driver to perform and pass back as the page; a connection whose Send Mode is not live answers the request it would
send, beside the mode, # where it declares none; and a live one is read. -/
def askF (r : Read) (declared : List String) : Form :=
  let s := r.spec
  -- ⟨state, ⟨request, missing⟩, Send Mode⟩
  let q := listF [.prim "id", .comp (.sel 1) (.comp (.prim "sqlite:query") (listF [.sel 1, .const (.a r.request),
      .comp (.prim "apndl") (.pair (.sel 3) (.sel 2))])),
    heldF declared "DomainConnectsToFederationHasSendMode" s.conn]
  let req := .comp (.sel 1) (.sel 2)
  let missing := .comp (.sel 2) (.sel 2)
  let go := if !s.registered then
      stopF (listF [.const (.a "awaits a driver"), .const (.a s.fetcher), req, .comp (.sel 3) (.sel 1)])
    else .cond (eqF (.sel 3) (.const (.a "live"))) (fetchF r declared)
      (stopF (listF [.const (.a "not performed"), .sel 3, .const (.a s.method), req]))
  .comp (.cond (notF (eqF missing (.const (.a "#"))))
      (stopF (listF [.const (.a "refused"), .const (.a "a binding the request needs is missing"), missing]))
      (.cond (.comp (neededF s.needs) (.sel 1)) go
        (stopF (listF [.const (.a "committed"), listF [.const (.a "needed"), .const F]])))) q

/-- A step with a page in hand: each fact type's facts its rows yield written in one judged step (app:ingest), and
the paging statement's ⟨more, next⟩; the step logs ⟨page, the address, committed, how many facts it added and what the
write says after its four parts, or the refusal, more, next⟩, and the read goes on from next where the write committed, more follow, and the cursor has a
value and moved. -/
def writtenF (r : Read) : Form :=
  let facts := .comp (.prim "concat") (listF (r.yields.map fun (ft, sql) =>
    .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a ft)) (.prim "id"))))
      (.comp (.prim "sqlite:query")
        (listF [.sel 1, .const (.a sql), .comp (.prim "apndl") (.pair (.sel 4) (.sel 2))]))))
  -- ⟨state, the write's answer, ⟨more, next⟩⟩
  let args := if r.ingest.isSome then listF [facts, .sel 4, .sel 2] else listF [facts]
  let w := listF [.prim "id", .comp (r.ingest.getD (.prim "app:ingest")) (listF [.sel 1, .const (.a "sync"), args]),
    .comp (.sel 1) (.comp (.prim "sqlite:query") (listF [.sel 1, .const (.a r.paging), listF [.sel 4]]))]
  let committed := eqF (.comp (.sel 1) (.sel 2)) (.const (.a "committed"))
  let more := .comp (.sel 1) (.sel 3)
  let next := .comp (.sel 2) (.sel 3)
  let cursor := .comp (.sel 3) (.sel 1)
  let goOn := andF committed (andF (eqF more (.const T))
    (andF (notF (eqF next (.const (.a "#")))) (notF (eqF next cursor))))
  -- What follows a write's four parts, its warnings and its calls, reaches the caller, so a dry call
  -- triggered by a page is seen before its marker retires it.
  let count := .comp (.prim "length") (.comp (.sel 2) (.sel 2))
  let tl := Form.prim "tl"
  let summary := .comp (.prim "concat") (listF [listF [.const (.a "committed"), count],
    .comp tl (.comp tl (.comp tl (.comp tl (.sel 2))))])
  let entry := listF [.const (.a "page"), .comp (.sel 8) (.sel 1), .cond committed summary (.sel 2), more, next]
  .comp (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .cond goOn next cursor, .const (.a ""), .const F,
    .comp (.prim "concat") (listF [.comp (.sel 6) (.sel 1), listF [entry]]), goOn, .const (.a "")]) w

/-- A step with a page in hand of a Source that is for an answer alone: each fact type with the rows it has on the page,
written nowhere. The step logs ⟨page, the address, ⟨answered, those⟩, more, next⟩ and goes on as a written one does. -/
def answeredF (r : Read) : Form :=
  let given := listF (r.yields.map fun (ft, sql) => listF [.const (.a ft), .comp (.prim "sqlite:query")
    (listF [.sel 1, .const (.a sql), .comp (.prim "apndl") (.pair (.sel 4) (.sel 2))])])
  -- ⟨state, the fact types with their rows, ⟨more, next⟩⟩
  let w := listF [.prim "id", given,
    .comp (.sel 1) (.comp (.prim "sqlite:query") (listF [.sel 1, .const (.a r.paging), listF [.sel 4]]))]
  let more := .comp (.sel 1) (.sel 3)
  let next := .comp (.sel 2) (.sel 3)
  let cursor := .comp (.sel 3) (.sel 1)
  let goOn := andF (eqF more (.const T)) (andF (notF (eqF next (.const (.a "#")))) (notF (eqF next cursor)))
  let entry := listF [.const (.a "page"), .comp (.sel 8) (.sel 1), listF [.const (.a "answered"), .sel 2], more, next]
  .comp (listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), .cond goOn next cursor, .const (.a ""), .const F,
    .comp (.prim "concat") (listF [.comp (.sel 6) (.sel 1), listF [entry]]), goOn, .const (.a "")]) w

/-- A step with a page in hand. -/
def pageF (r : Read) : Form := if r.spec.alone then answeredF r else writtenF r

/-! ### What a page replaces

The mark of a fact type that another system gives says how its facts are kept (metamodel/federation.md). One marked * or
** has them from there alone: a page replaces what it reads again, by the keys of the fact type, and keeps the rest,
which other facts may cite. One marked + or ++ is entered too, and what is entered stands over what is read, so the
fact held under a key stays and the page's is left out. One with no mark is entered as any fact is. -/

/-- A key of a fact type that pages give facts of: the positions of its roles from 0, the name the facts entered of the
fact type are held under, and whether one held gives way to the page's. -/
structure Refresh where
  ft : String
  key : List Nat
  heldAs : String
  gives : Bool
deriving Repr, DecidableEq

/-- The keys of those of these fact types whose mark says that one of two facts under a key stays. -/
def refreshes (A : Serve.App) (modes : List (String × String)) (types : List String) : List Refresh :=
  types.flatMap fun k =>
    let gives := A.reads.any (·.1 == k)
    let heldAs := ((A.enters.find? (·.ft == k)).map (·.mark)).getD k
    if !(gives || (modes.lookup k).any (["semi-derived", "semi-derived-and-stored"].contains ·)) then [] else
    if !A.names.contains heldAs then [] else
      let n := (A.places.lookup k).getD 0
      (A.S.ucs.filter fun u => u.1 == k && !u.2.isEmpty && u.2.length < n).map fun u =>
        { ft := k, key := u.2, heldAs, gives }

/-- ⟨database, caller, ⟨facts⟩⟩, the facts a page gives, to the change they make: with them goes what gives way to
them, and those that something entered stands over are left out. The store is asked for what it holds under the keys of
these facts, and for nothing else. drops, over the same, are held facts that go whatever the page gives. -/
def refreshF (ks : List Refresh) (drops : Form := .const (.q [])) : Form :=
  -- each fact beside the rows a table holds for its fact type
  let beside := fun (table : List Obj) (each facts : Form) => Form.comp (.prim "concat") (.comp (.alpha
    (.comp (.alpha each) (.comp (.prim "distl") (.pair (.prim "id")
      (.comp (.prim "theta:at_key") (.pair (.sel 1) (.const (keyedIx table)))))))) facts)
  -- on ⟨database, facts⟩, for the fact types with this key: ⟨what gives way, the facts left out⟩
  let under := fun (key : List Nat) =>
    let own := ks.filter (·.key == key)
    let table := own.map fun r => Obj.q [.a r.ft, .a r.heldAs]
    let named := fun (gives : Bool) => beside
      ((own.filter (·.gives == gives)).map fun r => .q [.a r.heldAs, .a r.ft])
      (.comp (.prim "apndl") (.pair (.comp (.sel 2) (.sel 2)) (.comp (.prim "tl") (.sel 1))))
    let first := key.headD 0
    let probes := Form.comp (.prim "dedup") (beside table (.pair
      (.pair (.comp (.sel 2) (.sel 2)) (.const (.n (first + 1)))) (.comp (.sel (first + 2)) (.sel 1))) (.sel 2))
    -- ⟨the page's facts of these fact types, those held that give way, those held that stay⟩
    let found := Form.comp (listF [.sel 1, named true (.sel 2), named false (.sel 2)])
      (listF [beside table (.sel 1) (.sel 2), .comp (.prim "app:roles") (.pair (.sel 1) probes)])
    let at_ := listF (.sel 1 :: key.map fun i => .sel (i + 2))
    let sharing := fun (xs ys : Form) => Form.comp (.alpha (.sel 1)) (.comp
      (.filter (.comp (.prim "member") (.pair (.comp at_ (.sel 1)) (.sel 2))))
      (.comp (.prim "distr") (.pair xs (.comp (.alpha at_) ys))))
    Form.comp (listF [if key.length == 1 then .sel 2 else sharing (.sel 2) (.sel 1),
      sharing (.sel 1) (.comp diffF (.pair (.sel 3) (.sel 1)))]) found
  let facts := Form.comp (.sel 1) (.comp (.sel 3) (.sel 1))
  let every := fun (i : Nat) => Form.comp (.prim "concat") (.comp (.alpha (.sel i)) (.sel 2))
  let page := listF [.sel 1, .comp (.sel 1) (.sel 3)]
  if ks.isEmpty then .comp (.prim "app:change") (listF [.sel 1, .comp (.sel 1) (.sel 3), drops]) else
    .comp (.prim "app:change") (.comp (listF [.comp (.sel 1) (.sel 1), .comp diffF (.pair facts (every 2)),
      .comp diffF (.pair (.comp (.prim "dedup") (.comp (.prim "concat") (listF [every 1, .comp drops (.sel 1)]))) facts)])
      (.comp (listF [.sel 1, .comp (listF ((ks.map (·.key)).eraseDups.map under)) (.sel 2)]) (listF [.prim "id", page])))

/-- One step of a read: none once it stops; a page in hand written or answered, else the next request made. -/
def stepF (r : Read) (declared : List String) : Form :=
  .cond (eqF (.sel 7) (.const T)) (.cond (eqF (.sel 5) (.const T)) (pageF r) (askF r declared)) (.prim "id")

/-- ⟨database, caller, arguments⟩ to the Source the first argument names: itself where it is one of the names, else
the first of the list it is, [source, bindings]. -/
def srcF (names : List String) : Form :=
  let a1 := .comp (.sel 1) (.sel 3)
  .cond (.comp (.prim "member") (.pair a1 (.const (.q (names.map .a))))) a1 (.comp (.sel 1) a1)

/-- ⟨database, caller, arguments⟩ to a read's first state. The arguments are [source], [[source, bindings]] or
[source, bindings, cursor, page]: the bindings a JSON object's ⟨name, value⟩ pairs; the cursor ⟨parameter, value⟩,
none where it is empty; and a page a driver fetched, an empty one too. -/
def initF (r : Read) (names : List String) : Form :=
  let args := .sel 3
  let a1 := .comp (.sel 1) args
  let atLeast (k : Nat) : Form := .comp (.prim "gt") (.pair (.comp (.prim "length") args) (.const (.n (k - 1))))
  let bare := .comp (.prim "member") (.pair a1 (.const (.q (names.map .a))))
  let bindings := .cond bare (.cond (atLeast 2) (.comp (.sel 2) args) (.const (.q []))) (.comp (.sel 2) a1)
  let cursor := .cond (atLeast 3) (.cond (.comp (.prim "null") (.comp (.sel 3) args)) (.const (.a "#"))
    (.comp (.sel 2) (.comp (.sel 3) args))) (.const (.a "#"))
  listF [.sel 1, listF (r.slots.map fun n => .comp (boundF n) bindings), cursor,
    .cond (atLeast 4) (.comp (.sel 4) args) (.const (.a "")), atLeast 4, .const (.q []), .const T, .const (.a "")]

/-- A read's last state to its answer: each step's entry and, where more follow than one call reads, the cursor a
call goes on from, ⟨parameter, value⟩, else the empty sequence. -/
def answerF (r : Read) : Form :=
  listF [.sel 6, match r.spec.pagesBy with
    | some pb => .cond (eqF (.sel 7) (.const T)) (listF [.const (.a pb), .sel 3]) (.const (.q []))
    | none => .const (.q [])]

/-- The pages one call reads at most, two steps each; a read with more answers the cursor to go on from. -/
def pagesPerCall : Nat := 16

/-- sync: the Source the first argument names, read from its first state step by step; one no Source is named so
refused. Where the arguments are several [source, bindings], each is read in its turn, and the answer is each one's. -/
def syncF (rs : List Read) (declared : List String) : Form :=
  let names := rs.map (·.spec.src)
  let one := rs.foldr (fun r rest => .cond (eqF (srcF names) (.const (.a r.spec.src)))
      (.comp (answerF r) (.comp (.iter (2 * pagesPerCall) (stepF r declared)) (initF r names))) rest)
    (listF [.const (.a "refused"), .const (.a "no Source is named so")])
  let several := andF (.comp (.prim "gt") (.pair (.comp (.prim "length") (.sel 3)) (.const (.n 1))))
    (notF (.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 3)) (.const (.q (names.map .a))))))
  let each := listF [.comp (.sel 1) (.sel 1), .comp (.sel 2) (.sel 1), listF [.sel 2]]
  .cond several (.comp (.alpha (.comp one each)) (.comp (.prim "distl") (.pair (listF [.sel 1, .sel 2]) (.sel 3)))) one

end Core.Fed
