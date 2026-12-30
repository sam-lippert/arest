import LambdaHost.Core.Fed
import LambdaHost.Core.CallEffects
import LambdaHost.Core.Peer
/-!
An object type as a federated view (federation.md). Its first role names a document and each federated
fact type names a field of that document. Reading the view uses the same page, cursor, connection and
judged write as a Source. Only a committed local change can send an update, once per document.
-/
namespace Core.Rest
open Core
open Core.Fed (lit jpath)
open Core.Compare (eqF)

structure Field where
  ft : String
  unary : Bool
  path : String
  inverse : Option String

structure Spec where
  read : Fed.Spec
  key : String
  payload : Bool
  fields : List Field

/-- The name of a field in the document, without the filter or the JSONPath root. -/
def fieldName (p : String) : String := ((p.splitOn "|").headD p).dropPrefix "$." |>.toString

def whereKey (key : String) : String := "where[" ++ fieldName key ++ "][equals]"

/-- The declarations a view shares with a Function of its name: it can carry query parameters and yield
facts whose roles are read at explicit paths, including facts whose first role another object type plays. -/
def extraYields (ys : List (List String)) (fts : List (String × List Verbalization.Words))
    (m : Calls.Model) (ot : String) : List (String × List String) :=
  let paths := ys.filterMap fun row => do
    let [fn, ft, role, path] := row | none
    guard (fn == ot)
    let (k, i) ← Calls.boundRole m ft role
    some (k, i, path)
  (paths.map (·.1)).eraseDups.filterMap fun k => do
    let (_, players) ← fts.find? (·.1 == k)
    some (k, players.mapIdx fun i _ =>
      ((paths.find? fun p => p.1 == k && p.2.1 == i).map (·.2.2)).getD "")

/-- The dialect determines the document envelope. Payload lists pages of docs, path answers a single
document at the key, and arest is a page an AREST app serves, whose collection and identifier follow from the object
type. A view of the others requires a collection and an identifier. -/
def compile (rows : String → List (List String)) (fts : List (String × List Verbalization.Words))
    (m : Calls.Model) (conn : String → String → String) : List Spec :=
  let val (k a : String) := (rows k).findSome? fun
    | [x, y] => if a == x then some y else none
    | _ => none
  let pairs (k a : String) := (rows k).filterMap fun
    | [x, y, z] => if a == x then some (y, z) else none
    | _ => none
  let fields := (rows "FactTypeIsFederatedAtJSONPath").filterMap fun r => do
    let [ft, p] := r | none
    let k ← m.name ft
    let (_, first :: more) ← fts.find? (·.1 == k) | none
    guard (more.length ≤ 1 && !(fieldName p).isEmpty)
    let inverse := val "FactTypeIsWrittenThroughFilter" ft <|> val "FactTypeIsWrittenThroughFilter" k
    let field : Field := { ft := k, unary := more.isEmpty, path := p, inverse }
    some (" ".intercalate first, field)
  (rows "ObjectTypeIsBackedByFederation").eraseDups.filterMap fun r => do
    let [ot, fed] := r | none
    let dialect ← val "FederationSpeaksRESTDialect" fed
    let peer := dialect == Peer.dialect
    guard (dialect == "payload" || dialect == "path" || peer)
    let payload := dialect == "payload"
    let base ← val "FederationHasURL" fed
    let uri ← val "ObjectTypeHasURI" ot <|> (if peer then some ("".intercalate (ot.splitOn " ")) else none)
    let key ← if peer then some "id" else val "ObjectTypeIsIdentifiedAtJSONPath" ot
    guard (!base.isEmpty && !uri.isEmpty && !(fieldName key).isEmpty && (Fed.valueAt "d" key).isSome)
    let address := (base.dropSuffix "/").toString ++ "/" ++ (uri.dropPrefix "/").toString
    let fields := (fields.filter (·.1 == ot)).map (·.2)
    let extra := extraYields (rows "FunctionYieldsFactTypeWithRoleFromJSONPath") fts m ot
    let yields := fields.map (fun f => (f.ft, [key, f.path])) ++ extra.filter fun y => !fields.any (·.ft == y.1)
    guard (!yields.isEmpty)
    let read : Fed.Spec := {
      src := ot, fn := ot, fetcher := "fetch", method := "GET", address, yields,
      registered := val "FunctionHasDefinitionOrigin" "fetch" == some "registered",
      conn := conn ot fed,
      headers := let hs := pairs "FederationHasHeaderWithHeaderValue" fed
        if peer && !hs.any (·.1.toLower == "accept") then ("Accept", "application/json") :: hs else hs,
      peer,
      cred := match val "FederationAuthenticatesWithHeader" fed with
        | some h => [h, (val "FederationHasCredentialEncoding" fed).getD ""]
        | none => [],
      params := pairs "FunctionHasQueryParameterWithParameterValue" ot,
      rows := if payload then "$.docs" else "$",
      more := if payload then some "$.hasNextPage" else none,
      pagesBy := if payload then some "page" else none,
      pagesFrom := if payload then some "$.nextPage" else none }
    some { read, key, payload, fields }

/-- ⟨db, caller, ⟨facts, page, bindings⟩⟩ to a judged change of this page's documents. Find the keys
on the page independently of its fields: a false unary or a cleared field can leave a document with
no facts. Only readable fields of these keys are superseded. Other documents, including those on
other pages, and the separate facts yielded by a Function keep their ordinary semantics.

When nothing is superseded the regular page write suffices. Otherwise additions and removals are
judged together over the model. Either path can cause calls but never echoes an update to the view.
The marks of the fact types hold as on any page (Fed.refreshF, over ks): what was entered of a fact
type marked + or ++ is in no document that is only read, so such a fact stands, and is no field here. -/
def ingestF (_declared fields : List String) (keys : String) (ks : List Fed.Refresh := []) : Form :=
  let facts := .comp (.sel 1) (.sel 3)
  let args := .comp (.prim "apndl") (.pair (.comp (.sel 2) (.sel 3)) (.comp (.sel 3) (.sel 3)))
  let ids := .comp Ask.keyedF (.comp (.prim "sqlite:query") (listF [.sel 1, .const (.a keys), args]))
  let onPage := .comp (.prim "theta:has_key") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))
  let current := .comp (.alpha (.sel 1)) (.comp (.filter onPage)
    (.comp (.prim "distr") (.pair (.comp (Serve.factsF fields) (.sel 1)) ids)))
  let drops := .comp diffF (.pair current facts)
  let insert := .comp (.prim "app:ingest") (listF [.sel 1, .const (.a "sync"), listF [.sel 2]])
  let change := .comp (Calls.afterF (Fed.refreshF ks (.comp (.sel 2) (.sel 3))) (.prim "app:calls"))
    (listF [.sel 1, .const (.a "sync"), listF [.sel 2, .sel 3]])
  .comp (.cond (.comp (.prim "null") (.sel 3)) insert change) (listF [.sel 1, facts, drops])

/-- Add the document key to a Source's bindings. A Payload read without a key lists the collection.
A path read needs a single path segment. Never let a key supply another path, query or fragment. -/
def readOf (s : Spec) (declared : List String := []) (refresh : List String → List Fed.Refresh := fun _ => [])
    (entered : String → Bool := fun _ => false) : Fed.Read :=
  let r := Fed.compile s.read
  let key := fieldName s.key
  let slots := (r.slots ++ [key]).eraseDups
  let k := s!"?{slots.idxOf key + 2}"
  let absent := s!"{k} IN ('#', '')"
  let (req, missing) := if s.payload then
      (s!"CASE WHEN {absent} THEN req ELSE json_insert(req, '$.params[#]', " ++
        s!"json_array({lit (whereKey key)}, {k})) END", "missing")
    else
      ("json_set(req, '$.address', rtrim(json_extract(req, '$.address'), '/') || '/' || " ++ k ++ ")",
        s!"CASE WHEN {absent} OR {k} IN ('.', '..') OR {k} GLOB '*[^a-zA-Z0-9_.@~-]*' " ++
        s!"THEN {lit key} ELSE missing END")
  let request := s!"WITH ask(req, missing) AS ({r.request}) SELECT {req}, {missing} FROM ask"
  let bind := Fed.params (slots.length + 1)
  let yields := r.yields.map fun (ft, sql) =>
    let unary := s.fields.any fun f => f.ft == ft && f.unary
    let cols := if unary then "DISTINCT q.c1" else "q.*"
    let test := if unary then " WHERE q.c2 IN ('true', 'T')" else ""
    (ft, s!"SELECT {cols} FROM ({sql}) q, {bind} b{test}")
  let fields := (s.fields.map (·.ft)).filter fun ft => yields.any (·.1 == ft)
  let ks := if s.payload then [] else refresh fields
  let fields := fields.filter fun ft => s.payload || !entered ft
  let ingest := do
    guard (!fields.isEmpty && !declared.isEmpty)
    let ids := Fed.compile { s.read with yields := [(s.read.src, [s.key])] }
    let (_, sql) ← ids.yields.head?
    some (ingestF declared fields s!"SELECT q.* FROM ({sql}) q, {bind} b" ks)
  { r with slots, request, yields, ingest }

def reads (rs : List Spec) (declared : List String := []) (refresh : List String → List Fed.Refresh := fun _ => [])
    (entered : String → Bool := fun _ => false) : List Fed.Read := rs.map (readOf · declared refresh entered)

/-! A committed change. The field before the bar is the field updated. No read filter implies the
identity, but the inverse of a declared filter is particular to the fact type. A document's key is
never updated. Neither a path view nor a connection without a mode issues any update. -/

def writable (s : Spec) : List Field :=
  if !s.payload || !s.read.registered || s.read.conn.isEmpty then [] else
  s.fields.filter fun f =>
    fieldName f.path != fieldName s.key && (!f.path.contains '|' || f.inverse.isSome)

/-- Each field supplies two SQLite parameters: put, drop, skip or many, and the value to put. The SQL
steps over the fields in order, adding only those touched to one JSON document. SQL NULL skips a field,
JSON null clears a binary field. A put takes precedence over a drop of the same field in a replacement.
Read the completed document back through the same filters as sync before allowing the request out. -/
def requestSql (s : Spec) (fs : List Field) : String := Id.run do
  let mut values := #[]
  let mut checks := #[]
  for (f, i) in fs.zipIdx do
    let action := s!"?{2 * i + 2}"
    let v := s!"?{2 * i + 3}"
    let p := lit (jpath (fieldName f.path))
    let inv := match f.inverse with
      | none => some v
      | some filter => Fed.filt s!"json_object('v', {v})" "$.v" v filter
    let put := if f.unary then "'true'" else s!"json_quote({inv.getD "NULL"})"
    let drop := if f.unary then "'false'" else "'null'"
    let val := s!"CASE {action} WHEN 'put' THEN {put} WHEN 'drop' THEN {drop} END"
    values := values.push s!"({i + 1}, {p}, {val})"
    let got := (Fed.valueAt "body" f.path).getD "NULL"
    let bad := if f.unary then s!"coalesce({got}, '') NOT IN ('true', 'T')" else s!"{got} IS NOT {v}"
    let badDrop := if f.unary then
        s!"(json_type(body, {p}) IS NOT 'false' OR coalesce({got}, '') IN ('true', 'T'))"
      else s!"(json_type(body, {p}) IS NOT 'null' OR {got} IS NOT NULL)"
    checks := checks.push (s!"WHEN {action} = 'many' THEN {lit (f.ft ++ " has several values")} " ++
      s!"WHEN ({action} = 'put' AND {bad}) OR ({action} = 'drop' AND {badDrop}) " ++
      s!"THEN {lit (f.ft ++ " does not round trip")}")
  let hs := s.read.headers
  let headers := if hs.any (·.1.toLower == "content-type") then hs else hs ++ [("Content-Type", "application/json")]
  let hdr := ", ".intercalate (headers.map fun (h, v) => s!"json_array({lit h}, {lit v})")
  return s!"WITH RECURSIVE fields(n,p,v) AS (VALUES {", ".intercalate values.toList}), " ++
    "patch(n,body) AS (SELECT 0, '{}' UNION ALL SELECT f.n, CASE WHEN f.v IS NULL THEN body " ++
    "ELSE json_set(body, f.p, json(f.v)) END FROM patch JOIN fields f ON f.n = patch.n + 1) " ++
    s!"SELECT json_object('method','PATCH','address',{lit s.read.address}, " ++
    s!"'params',json_array(json_array({lit (whereKey s.key)},?1)), 'headers',json_array({hdr}), 'body','' || body), " ++
    s!"CASE WHEN ?1 IN ('','#') THEN 'missing document key' {" ".intercalate checks.toList} END " ++
    -- A unary has an action but no value expression. Bind its value slot even when it comes last.
    s!"FROM patch, {Fed.params (2 * fs.length + 1)} WHERE n = {fs.length}"

/-- A Payload update answers the one document the key names. A 2xx response can still name errors
or update no document. Only the outcome is returned to the caller, never the document. -/
def answerSql (s : Spec) : String :=
  let p := "$.docs[0]." ++ (s.key.dropPrefix "$.").toString
  let key := (Fed.valueAt "doc" p).getD "NULL"
  "SELECT CASE WHEN CAST(?3 AS INTEGER) BETWEEN 200 AND 299 AND json_array_length(doc, '$.docs') = 1 " ++
    "AND (json_type(doc, '$.errors') IS NULL OR (json_type(doc, '$.errors') = 'array' " ++
    s!"AND json_array_length(doc, '$.errors') = 0)) AND {key} = ?2 THEN 'performed' ELSE 'failed' END " ++
    s!"FROM (SELECT {Fed.doc} AS doc)"

/-- ⟨db, added, dropped⟩ to each changed document with the changes of its fields, indexed by key. -/
def changesF (fs : List Field) : Form :=
  let mine := .filter (.comp (.prim "member") (.pair (.sel 1) (.const (.q (fs.map fun f => .a f.ft)))))
  let touched := .comp mine (.comp (.prim "concat") (.pair (.sel 2) (.sel 3)))
  .comp Ask.groupsF (.pair (.const (.n 1)) (.comp (.alpha (.pair (.sel 2) (.sel 1))) touched))

/-- ⟨⟨db, mode⟩, ⟨id, changes⟩⟩ to the committed value of a touched field. Dropping one of two
values leaves a value, and adding one to an existing value makes the field ambiguous. -/
def argsF (f : Field) : Form :=
  let mine := .comp (.filter (eqF (.sel 2) (.const (.a f.ft)))) (.comp (.sel 2) (.sel 2))
  let rows := .comp (.prim "app:read") (.pair (.comp (.sel 1) (.sel 1)) (.const (.a f.ft)))
  let matching := .comp (.alpha (.sel 1)) (.comp (.filter (eqF (.comp (.sel 1) (.sel 1)) (.sel 2)))
    (.comp (.prim "distr") (.pair rows (.comp (.sel 1) (.sel 2)))))
  let tag (t : String) : Form := .const (.q [.a t, .a ""])
  let v := if f.unary then .const (.a "") else .comp (.sel 2) (.sel 1)
  let one := .cond (.prim "null") (tag "drop")
    (.cond (.comp (.prim "null") (.prim "tl")) (.pair (.const (.a "put")) v) (tag "many"))
  .cond (.comp (.prim "null") mine) (tag "skip") (.comp one matching)

/-- ⟨db, id, mode, ⟨request, refusal⟩⟩ to the result of a live update. Only fetch opens the sealed
credential. An update sets its fields to values, so making it twice does what making it once does, and it is made again
as Core.Retry decides. The Response is asserted through the same internal write as a read's response. -/
def sendF (s : Spec) (declared : List String) : Form :=
  let secret := Fed.heldF declared "DomainConnectsToFederationCarriesSecretReference" s.read.conn
  let cred := if s.read.cred.isEmpty then .const (.q []) else
    listF ((s.read.cred.map fun c => .const (.a c)) ++ [secret])
  let tried := Fed.triedF "fetch" s.read.fn declared (.sel 1) (.comp (.sel 1) (.sel 4)) cred (.const T)
  -- ⟨state, ⟨status, text, address⟩⟩
  let got := .comp (listF [.sel 1, .sel 2]) (.comp (.sel 1) (.pair (.prim "id") (Fed.recordF s.read.fn declared (.sel 1))))
  let status := .comp (.sel 1) (.sel 2)
  let key := .comp (.sel 2) (.sel 1)
  let outcome := .comp (.sel 1) (.comp (.sel 1) (.comp (.prim "sqlite:query")
    (listF [.comp (.sel 1) (.sel 1), .const (.a (answerSql s)), listF [.comp (.sel 2) (.sel 2), key, status]])))
  let result := .comp (listF [outcome, .const (.a s.read.src), key, status]) (.comp got tried)
  if s.read.cred.isEmpty then result else
    .cond (.comp (.prim "member") (.pair secret (.const (.q [.a "#", .a ""]))))
      (listF [.const (.a "refused"), .const (.a s.read.src), .sel 2, .const (.a "missing credential")]) result

/-- ⟨⟨db, mode⟩, ⟨id, changes⟩⟩ to the one update owed for this document. -/
def updateF (s : Spec) (fs : List Field) (declared : List String) : Form :=
  let params := .comp (.prim "apndl") (.pair (.comp (.sel 1) (.sel 2)) (.comp (.prim "concat") (listF (fs.map argsF))))
  let db := .comp (.sel 1) (.sel 1)
  let query := .comp (.sel 1) (.comp (.prim "sqlite:query")
    (listF [db, .const (.a (requestSql s fs)), params]))
  let state := listF [db, .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 1), query]
  let refusal := .comp (.sel 2) (.sel 4)
  .comp (.cond (eqF refusal (.const (.a "#")))
    (.cond (eqF (.sel 3) (.const (.a "live"))) (sendF s declared)
      (listF [.const (.a "dry"), .const (.a s.read.src), .sel 2, .comp (.sel 1) (.sel 4)]))
    (listF [.const (.a "refused"), .const (.a s.read.src), .sel 2, refusal])) state

/-- ⟨db, added, dropped⟩ to the entries the committed local change owes, empty where it owes none. -/
def effectsF (rs : List Spec) (declared : List String) : Form :=
  let empty := .const (.q [])
  let views := rs.filterMap fun s => do
    let fs := writable s
    guard (!fs.isEmpty)
    let mode := Fed.heldF declared "DomainConnectsToFederationHasSendMode" s.read.conn
    let enabled := .comp (.prim "member") (.pair (.comp (.sel 2) (.sel 1)) (.const (.q [.a "live", .a "dry"])))
    let perform := .comp (.alpha (updateF s fs declared)) (.prim "distl")
    some (.comp (.cond (.comp (.prim "null") (.sel 2)) empty
      (.comp (.cond enabled perform empty) (.pair (.pair (.sel 1) mode) (.sel 2))))
      (.pair (.sel 1) (changesF fs)))
  .comp (.prim "concat") (listF views)

end Core.Rest
