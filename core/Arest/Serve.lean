import Arest.Rank
import Arest.Json
/-! The one set of operations that every client has: reading a resource, changing it, taking a step, saying facts, asking,
and adding readings. REST, MCP and the screens differ only in how they write the answer. -/
namespace Arest

/-- What an address names. -/
inductive Spot where
  | home
  | schema
  | all (t : Nat)
  | one (e : Entity)
  | many (e : Entity) (f r : Nat)
  | move (e : Entity) (name : String)
  deriving Inhabited

def typeAt (l : Live) (w : String) : Option Nat :=
  let x := w.toLower
  (List.range l.a.s.types.size).find? fun t =>
    let n := l.a.s.tname t
    paged l t && (plural n == x || "-".intercalate ((words n).map String.toLower) == x || (camel n).toLower == x)

def spotOf (l : Live) (path : List String) : Option Spot :=
  match path with
  | [] => some .home
  | ["schema"] => some .schema
  | [t] => (typeAt l t).map .all
  | [t, id] => (typeAt l t).map fun t => .one { type := t, id }
  | [t, id, x] => (typeAt l t).map fun t =>
      match (rolesFor l t).find? fun (f, _) => l.a.s.facts[f]!.key == x with
      | some (f, r) => .many { type := t, id } f r
      | none => .move { type := t, id } x
  | _ => none

/-- The name of a field: its label as one word. -/
def fieldName (label : String) : String :=
  let c := camel label
  match c.toList with | h :: r => String.ofList (h.toLower :: r) | [] => c

def simple' (s : String) : String := String.ofList ((s.toList.filter Char.isAlphanum).map Char.toLower)

/-- The field a client's word means: by its name, its fact type or its noun alone where that is one field's. -/
def fieldOf (l : Live) (fs : Array Field) (word : String) : Option Field :=
  let w := simple' word
  (fs.find? fun f => simple' f.label == w || simple' (l.a.s.facts[f.fact]!.key) == w).orElse fun _ =>
    match (fs.filter fun f => simple' (l.a.s.tname f.type) == w && f.other.isSome).toList with
    | [f] => some f
    | _ => none

def factFrom (l : Live) (f r : Nat) (id : String) (vals : List String) : Fact := Id.run do
  let n := l.a.s.facts[f]!.players.size
  let mut args := []
  let mut vs := vals
  for i in [0:n] do
    if i == r then args := args ++ [id]
    else args := args ++ [vs.headD ""]; vs := vs.drop 1
  return { f, args }

def truthy (s : String) : Bool := !["", "no", "false", "0", "off"].contains s.toLower

/-- What fields a client gives come to: facts to say and facts to take back. -/
def changesOf (l : Live) (x : Shown) (given' : Array (String × String)) : Except String (Array Fact × Array Fact) := do
  let mut adds := #[]
  let mut dels := #[]
  for (k, v) in given' do
    match fieldOf l x.fields k with
    | some f =>
      if f.derived then throw s!"{f.label} follows from other facts and is not entered."
      match f.other with
      | none =>
        let fact : Fact := { f := f.fact, args := [x.entity.id] }
        if truthy v && f.value.isNone then adds := adds.push fact
        if !truthy v && f.value.isSome then dels := dels.push fact
      | some _ =>
        if f.value == some v || (v == "" && f.value.isNone) then continue
        if let some old := f.value then dels := dels.push (factFrom l f.fact f.role x.entity.id [old])
        if v != "" then adds := adds.push (factFrom l f.fact f.role x.entity.id [v])
    | none =>
      -- facts it shares with many: one for each value
      match x.many.find? fun m => simple' m.label == simple' k || simple' (l.a.s.facts[m.fact]!.key) == simple' k ||
          (m.others.length == 1 && simple' (l.a.s.tname l.a.s.facts[m.fact]!.players[m.others.head!]!) == simple' k) with
      | some m => if v != "" then adds := adds.push (factFrom l m.fact m.role x.entity.id (if m.others.length == 1 then [v] else v.splitOn "|"))
      | none => throw s!"{l.a.s.tname x.entity.type} has no {k}."
  return (adds, dels)

/-- An identifier for a new instance: the next number, where the ones there are count. -/
def nextId (l : Live) (t : Nat) : IO String := do
  match l.a.m.tableOf[t]! with
  | none => return "1"
  | some k =>
    let tb := l.a.m.tables[k]!
    let col := sqlName tb.cols[tb.key[0]!]!.name
    let rows ← dbQuery l.db s!"SELECT max({col}) FROM {storeName tb.name} WHERE typeof({col})='integer'" #[]
    let n := ((rows[0]?.bind fun r => r[0]?).bind String.toNat?).getD 0
    return toString (n + 1)

/-- What an operation answers. -/
structure Reply where
  /-- what the client may look at next -/
  spot : Spot := .home
  outcome : Outcome := {}
  /-- it was a command -/
  did : Bool := false
  missing : Bool := false
  denied : Bool := false
  deriving Inhabited

def refused (spot : Spot) (why : String) : Reply := { spot, did := true, outcome := { broken := #[{ text := why }] } }

/-- Whether an outcome is a refusal for want of a right. -/
def isDenial (o : Outcome) : Bool := o.broken.any fun b => (b.text.splitOn " is not authorized ").length > 1

def replyTo (spot : Spot) (o : Outcome) : Reply := { spot, outcome := o, did := true, denied := isDenial o }

/-- Creates an instance out of the fields given. -/
def create (l : Live) (caller : Option String) (t : Nat) (fields : Array (String × String)) : IO Reply := do
  let o := l.a.s.types[l.a.s.root t]!
  let isId := fun (k : String) => simple' k == "id" || simple' k == simple' o.name || (o.ref.size == 1 && simple' k == simple' o.ref[0]!)
  let id := ((fields.find? fun (k, _) => isId k).map (·.2)).getD ""
  -- an identifier of several parts may be given by its parts
  let parts := l.a.m.comps[t]!
  let byParts := parts.map fun p => ((fields.find? fun (k, _) => simple' k == simple' p).map (·.2)).getD ""
  let fromParts := parts.size > 1 && id == "" && byParts.all (· != "")
  let id ← if fromParts then pure (joinId byParts) else if id == "" then nextId l t else pure id
  let e : Entity := { type := t, id }
  let x ← show' l none e
  if x.exists' then return refused (.one e) s!"{l.a.s.tname t} '{id}' is there already."
  let rest := fields.filter fun (k, _) => !isId k && !(fromParts && parts.any fun p => simple' p == simple' k)
  match changesOf l x rest with
  | .error why => return refused (.all t) why
  | .ok (adds, _) =>
    let isa : Fact := { f := l.a.s.isA[t]!, args := [id] }
    let adds := if adds.isEmpty || (l.a.s.facts[l.a.s.isA[t]!]!.mark.entered && l.a.m.places[l.a.s.isA[t]!]!.isSome) then #[isa] ++ adds else adds
    let out ← stepAs l caller adds #[]
    return replyTo (if out.ok then .one e else .all t) out

def update (l : Live) (caller : Option String) (e : Entity) (fields : Array (String × String)) : IO Reply := do
  let x ← show' l none e
  if !x.exists' then return { spot := .one e, missing := true }
  match changesOf l x fields with
  | .error why => return refused (.one e) why
  | .ok (adds, dels) => return replyTo (.one e) (← stepAs l caller adds dels)

/-- Every fact that an instance plays a role in. -/
def allFactsOf (l : Live) (e : Entity) : IO (Array Fact) := do
  let mut out := #[]
  for (f, r) in rolesFor l e.type do
    if (l.a.m.places[f]!).isNone || !l.a.s.facts[f]!.mark.entered then continue
    let a := { l.a with m := { l.a.m with rules := l.a.m.rules.set! f [] } }
    for vs in ← others { l with a } f r e.id 1000000 do out := out.push (factFrom l f r e.id vs)
  return out

def remove (l : Live) (caller : Option String) (e : Entity) : IO Reply := do
  let x ← show' l none e
  if !x.exists' then return { spot := .one e, missing := true }
  if !(← permitsType l caller "delete" e.type) then
    return { replyTo (.one e) { broken := #[{ text := s!"User '{caller.getD ""}' is not authorized to delete {l.a.s.tname e.type} '{e.id}'." }] } with denied := true }
  let isa : Fact := { f := l.a.s.isA[e.type]!, args := [e.id] }
  let facts ← allFactsOf l e
  let dels := if l.a.m.places[isa.f]!.isSome then facts.push isa else facts
  let o ← step l #[] dels
  return replyTo (if o.ok then .all e.type else .one e) o

/-- One operation on an address: the method says which, as in REST. -/
def operate (l : Live) (caller : Option String) (method : String) (path : List String) (fields : Array (String × String)) : IO Reply := do
  let some spot := spotOf l path | return { missing := true }
  match method, spot with
  | "GET", .all t => return { spot, denied := !(← permitsType l caller "read" t) }
  | "GET", .one e | "GET", .many e _ _ =>
    if !(← permitsType l caller "read" e.type) then return { spot, denied := true }
    return { spot, missing := !(← holds l l.db { f := l.a.s.isA[e.type]!, args := [e.id] }) }
  | "GET", .move e _ => return { spot := .one e }
  | "GET", _ => return { spot }
  | "POST", .all t => create l caller t fields
  | "PATCH", .one e | "PUT", .one e => update l caller e fields
  | "DELETE", .one e => remove l caller e
  | "POST", .many e f r | "DELETE", .many e f r =>
    let ps := l.a.s.facts[f]!.players
    let mut vals := []
    for i in [0:ps.size] do
      if i == r then continue
      let v := (fields.find? fun (k, _) => k == toString i || simple' k == simple' (l.a.s.tname ps[i]!) || simple' k == "value").map (·.2)
      match v with
      | some v => if v == "" then return refused (.one e) s!"{l.a.s.facts[f]!.text l.a.s} asks for {l.a.s.tname ps[i]!}." else vals := vals ++ [v]
      | none => return refused (.one e) s!"{l.a.s.facts[f]!.text l.a.s} asks for {l.a.s.tname ps[i]!}."
    let x := factFrom l f r e.id vals
    return replyTo (.one e) (← if method == "POST" then stepAs l caller #[x] #[] else stepAs l caller #[] #[x])
  | "POST", .move e name =>
    let mut told := []
    if let some a := (← actions l e).find? (·.move.name == name) then
      let ps := l.a.s.facts[a.move.trigger]!.players
      for (i, _) in a.asks do
        if let some (_, v) := fields.find? fun (k, v) => v != "" && (k == toString i || simple' k == simple' (l.a.s.tname ps[i]!)) then told := told ++ [(i, v)]
    match ← eventOf l e name told with
    | .error why => return refused (.one e) why
    | .ok x => return replyTo (.one e) (← stepAs l caller #[x] #[])
  | _, _ => return refused spot s!"{method} is not offered here."

/-! ### Collections -/

/-- A page of the instances of a type, those whose identifier or a value of the row has the text asked for. -/
def instancesOf (l : Live) (t : Nat) (offset : Nat := 0) (limit : Nat := 50) (has : String := "") : IO (Array String) := do
  let w := width l.a t
  let st := ask l.a { vars := #[t], clauses := [.fact l.a.s.isA[t]! [.var 0]] } [] [0]
  let order := ", ".intercalate ((List.range w).map fun i => toString (i+1))
  if has == "" then
    return (← answer l.db { st with sql := s!"{st.sql} ORDER BY {order} LIMIT {limit} OFFSET {offset}" } #[]).map (·.headD "")
  match l.a.m.tableOf[t]! with
  | some k =>
    let tb := l.a.m.tables[k]!
    let cols := ", ".intercalate (tb.key.toList.map fun c => sqlName tb.cols[c]!.name)
    let anyCol := " OR ".intercalate ((tb.cols.toList.filter (!·.flag)).map fun c => s!"instr(lower({sqlName c.name}), ?)>0")
    let n := (tb.cols.toList.filter (!·.flag)).length
    let rows ← dbQuery l.db s!"SELECT {cols} FROM {storeName tb.name} WHERE {anyCol} ORDER BY {order} LIMIT {limit} OFFSET {offset}" (Array.replicate n has.toLower)
    return rows.map joinId
  | none => return ((← answer l.db { st with sql := s!"{st.sql} ORDER BY {order}" } #[]).map (·.headD "")).filter fun x => (x.toLower.splitOn has.toLower).length > 1

/-! ### As JSON -/

def str (s : String) : Json := if canonicalNumber s then .num s else .str s
where canonicalNumber (s : String) : Bool :=
  let d := s.toList
  s.length ≤ 15 && (d == ['0'] || (match d with | c :: _ => c != '0' | [] => false) && d.all Char.isDigit)

/-- The characters of an address that stand for themselves. -/
def escape (s : String) : String := Id.run do
  let mut out := ""
  for b in s.toUTF8 do
    let c := Char.ofNat b.toNat
    if c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '~' || c == ':' then out := out.push c
    else out := (out.push '%').push (Json.hex (b.toNat / 16)) |>.push (Json.hex (b.toNat % 16))
  return out

def href (base : String) (path : List String) : String := base ++ "/" ++ "/".intercalate (path.map escape)

def brokenJson (bs : Array Broken) : Json := .arr (bs.map fun b => .obj (#[("sentence", .str b.text)] ++ if b.who == "" then #[] else #[("who", .str b.who)]))

def linkJson (base : String) (x : Link) (fields : Array Json := #[]) : Json :=
  .obj (#[("href", .str (href base x.path)), ("title", .str x.title)] ++ (if x.method == "GET" then #[] else #[("method", .str x.method)])
    ++ if fields.isEmpty then #[] else #[("fields", .arr fields)])

/-- An instance with its links, each control exactly where the caller may take it. -/
def shownJson (l : Live) (caller : Option String) (base : String) (x : Shown) : IO Json := do
  let s := l.a.s
  let mut out : Array (String × Json) := #[("type", .str (s.tname x.entity.type)), ("id", str x.entity.id)]
  if let some st := x.status then out := out.push ("status", .str st)
  for f in x.fields do
    match f.other, f.value with
    | none, v => out := out.push (fieldName f.label, .bool v.isSome)
    | some _, some v => out := out.push (fieldName f.label, str v)
    | some _, none => pure ()
  let mut links : Array (String × Json) := #[("self", .obj #[("href", .str (href base (pathOfEntity l x.entity)))])]
  for k in ← linksOf l caller x do
    let asks := match x.actions.find? fun a => a.move.name == k.rel && k.method == "POST" with
      | some a => (a.asks.map fun (r, v) => Json.obj (#[("name", .str (s.tname s.facts[a.move.trigger]!.players[r]!))] ++ match v with | some v => #[("value", str v)] | none => #[])).toArray
      | none => #[]
    let rel := if k.rel == "peer" || k.rel == "child" then fieldName k.title else k.rel
    links := links.push (rel, linkJson base k asks)
  return .obj (out.push ("_links", .obj links))

def shapeJson (l : Live) : Json :=
  let s := l.a.s
  let mine' := fun (t : Nat) => !s.types[t]!.isMeta
  .obj #[
    ("types", .arr (((List.range s.types.size).filter mine').toArray.map fun t => .obj #[("name", .str (s.tname t)), ("kind", .str (if s.types[t]!.isValue then "value" else "entity"))])),
    ("factTypes", .arr (((List.range s.facts.size).filter fun f => l.a.m.used[f]! && s.facts[f]!.kind == .said && !hidden l.a f).toArray.map fun f =>
      .obj #[("reading", .str (s.facts[f]!.text s)), ("name", .str s.facts[f]!.key), ("derived", .bool (s.facts[f]!.mark.derived))])),
    ("constraints", .arr ((s.constraints.filter fun c => mine c).map fun c => .str c.text)),
    ("rules", .arr ((s.rules.filter fun r => !r.isMeta && r.text != "").map fun r => .str r.text)),
    ("tables", .arr (l.a.m.tables.map fun t => .str t.notation))]

/-- What an address shows, as JSON. -/
def spotJson (l : Live) (caller : Option String) (base : String) (spot : Spot) (query : Array (String × String)) : IO Json := do
  let s := l.a.s
  let q := fun (k : String) => ((query.find? (·.1 == k)).map (·.2)).getD ""
  let offset := (q "offset").toNat?.getD 0
  match spot with
  | .home =>
    let mut links := #[("self", Json.obj #[("href", .str (href base []))]), ("schema", .obj #[("href", .str (href base ["schema"]))])]
    for row in ranks l do for t in row do
      if ← permitsType l caller "read" t then
        links := links.push (plural (s.tname t), .obj #[("href", .str (href base [plural (s.tname t)])), ("title", .str (s.tname t))])
    return .obj #[("_links", .obj links)]
  | .schema => return shapeJson l
  | .all t =>
    let ids ← instancesOf l t offset 50 (q "has")
    let path := [plural (s.tname t)]
    let mut items := #[]
    for id in ids do items := items.push (← shownJson l caller base (← show' l caller { type := t, id }))
    let mut links := #[("self", Json.obj #[("href", .str (href base path))])]
    if ids.size == 50 then links := links.push ("next", .obj #[("href", .str (href base path ++ s!"?offset={offset + 50}"))])
    if ← permitsType l caller "create" t then
      let x ← show' l caller { type := t, id := "" }
      links := links.push ("create", linkJson base { rel := "create", title := s!"New {s.tname t}", method := "POST", path }
        (x.fields.filterMap fun f => if f.derived then none else some (.obj #[("name", .str (fieldName f.label)), ("required", .bool f.required)])))
    return .obj #[("type", .str (s.tname t)), ("items", .arr items), ("_links", .obj links)]
  | .one e | .move e _ => shownJson l caller base (← show' l caller e)
  | .many e f r =>
    let ps := s.facts[f]!.players
    let os := (List.range ps.size).filter (· != r)
    let rows ← others l f r e.id 50 offset
    let mut items := #[]
    for vs in rows do
      let mut o : Array (String × Json) := #[]
      for (i, v) in os.zip vs do
        let t := ps[i]!
        o := o.push (fieldName (s.tname t), str v)
        if paged l t then o := o.push ("_links", .obj #[("item", .obj #[("href", .str (href base (pathOfEntity l { type := t, id := v })))])])
      items := items.push (.obj o)
    return .obj #[("reading", .str (s.facts[f]!.text s)), ("items", .arr items),
      ("_links", .obj #[("self", .obj #[("href", .str (href base (pathOfEntity l e ++ [s.facts[f]!.key])))]), ("up", .obj #[("href", .str (href base (pathOfEntity l e)))])])]

/-- An answer as JSON: a refusal with the sentences it broke, else what the client may look at next. -/
def replyJson (l : Live) (caller : Option String) (base : String) (x : Reply) (query : Array (String × String)) : IO (Nat × Json) := do
  if x.missing then return (404, .obj #[("refused", .arr #[.obj #[("sentence", .str "There is nothing here.")]])])
  if !x.did then
    if x.denied then return (403, .obj #[("refused", .arr #[.obj #[("sentence", .str s!"User '{caller.getD ""}' is not authorized to read this.")]])])
    return (200, ← spotJson l caller base x.spot query)
  if !x.outcome.ok then return (if x.denied then 403 else 422, .obj #[("refused", brokenJson x.outcome.broken)])
  let j ← match x.spot with
    | .all _ => pure (Json.obj #[("done", .bool true)])
    | p => spotJson l caller base p #[]
  return (200, if x.outcome.warned.isEmpty then j else match j with | .obj xs => .obj (xs.push ("warnings", brokenJson x.outcome.warned)) | j => j)

end Arest
