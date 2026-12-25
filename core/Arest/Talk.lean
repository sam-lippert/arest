import Arest.Resource
import Arest.Say
/-! The conceptual dialogue: a line says a fact, takes one back, or asks, and gets its answer. -/
namespace Arest

inductive Command where
  | say (adds dels : Array Fact)
  | question (q : Path) (outs : List Nat)
  deriving Inhabited

def ctxOf (l : Live) (toks : Array Tok) : Ctx := { s := l.a.s, v := l.v, xs := l.v.items toks }

def factsOf (l : Live) (text : String) : Except String (Array Fact) := do
  let ss := Scan.sentences "" (if text.strip.ends "." then text else text ++ ".")
  let mut out := #[]
  for sn in ss do out := out ++ (← factsSaid (ctxOf l sn.toks)).seq
  return out

/-- “what Person lives in City 'Brisbane'” -/
def questionOf (l : Live) (text : String) : Except String (Path × List Nat) := do
  let some sn := (Scan.sentences "" (text ++ "."))[0]? | throw "nothing is asked"
  let c := ctxOf l sn.toks
  let (r, e) ← (conj c 0).run {}
  if r.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract r.next c.xs.size)}”"
  let whats := c.xs.toList.filterMap fun | .s y => if y.art == "what" then some y else none | _ => none
  let outs := whats.filterMap fun y => (e.names.find? fun (t, sub, _, _) => t == y.ty && sub == y.sub).map fun (_, _, _, v) => v
  return ({ vars := e.vars, clauses := r.cs }, outs)

/-- The values that answer a question, a row for each. -/
def ask1 (l : Live) (q : Path) (outs : List Nat) : Act (Array (List String)) :=
  let st := ask l.a q [] outs
  let n := st.widths.foldl (· + ·) 0
  let order := if n == 0 then "" else " ORDER BY " ++ ", ".between ((List.range n).map fun i => toString (i+1))
  answer l.db { st with sql := st.sql ++ order } #[]

def listed (xs : List String) : String := ", ".between xs

def sayOutcome (o : Outcome) : String :=
  let one := fun (b : Broken) => b.text ++ (if b.who == "" then "" else s!" ({b.who})")
  let w := if o.warned.isEmpty then "" else "\nwarning: " ++ "\nwarning: ".between (o.warned.toList.map one)
  (if o.ok then "accepted" else "rejected: " ++ "\nrejected: ".between (o.broken.toList.map one)) ++ w

def answerQuestion (l : Live) (text : String) : Act String := do
  match questionOf l text with
  | .error e => return "rejected: " ++ e
  | .ok (q, outs) =>
    let rows ← ask1 l q outs
    if outs.isEmpty then return if rows.isEmpty then "no" else "yes"
    if rows.isEmpty then return "No " ++ listed (outs.map fun v => l.a.s.tname q.vars[v]!)
    return listed (rows.toList.map fun r => " ".between r)

/-- The tables with their keys, and the views. -/
def shown (l : Live) : List String :=
  (l.a.m.tables.toList.map Table.notation) ++ ((views l.a).filter (!hidden l.a ·)).map fun f =>
    s!"view {l.a.s.facts[f]!.key}({", ".between (factCols l.a f).toList})"

/-- The instance that a noun with a value names. -/
def entityOf (l : Live) (text : String) : Except String (Entity × List (Nat × String)) := do
  let some sn := (Scan.sentences "" (text ++ "."))[0]? | throw "no instance is named"
  let slots := (l.v.items sn.toks).toList.filterMap fun | .s y => y.lit.map fun v => (y.ty, v) | _ => none
  match slots with
  | (t, id) :: rest => return ({ type := t, id }, rest)
  | [] => throw "no instance is named"

/-- The next steps of an instance, each with the event that takes it. -/
def nextOf (l : Live) (caller : Option String) (text : String) : Act String := do
  match entityOf l text with
  | .error e => return "rejected: " ++ e
  | .ok (e, _) =>
    let xs := (← show' l caller e).actions
    if xs.isEmpty then return "none"
    return "\n".between (xs.toList.map fun a => s!"{a.move.name}: {l.a.s.facts[a.move.trigger]!.text l.a.s}. To {a.move.target}.")

/-- Takes a step of an instance for a caller. -/
def submit (l : Live) (caller : Option String) (e : Entity) (name : String) (told : List (Nat × String)) : Act (Live × Outcome) := do
  match ← eventOf l e name told with
  | .error why => return (l, { broken := #[{ text := why }] })
  | .ok x => stepAs l caller #[x] #[]

/-- “do ship Order 'ord-1' Customer 'acme'” takes a step, with what it asks for. -/
def doStep (l : Live) (caller : Option String) (text : String) : Act (Live × String) := do
  let ws := text.strip
  let name := (ws.parts " ").headD ""
  match entityOf l (ws.rest name.length) with
  | .error e => return (l, "rejected: " ++ e)
  | .ok (e, told) =>
    let some a := (← actions l e).find? (·.move.name == name) | do
      let (l, o) ← submit l caller e name []
      return (l, sayOutcome o)
    let ps := l.a.s.facts[a.move.trigger]!.players
    let told := told.filterMap fun (t, v) => (a.asks.find? fun (r, _) => related l.a.s ps[r]! t).map fun (r, _) => (r, v)
    let (l, o) ← submit l caller e name told
    return (l, sayOutcome o)

/-- The controls that an instance offers a caller. -/
def linksText (l : Live) (caller : Option String) (text : String) : Act String := do
  match entityOf l text with
  | .error e => return "rejected: " ++ e
  | .ok (e, _) =>
    let xs ← linksOf l caller (← show' l caller e)
    if xs.isEmpty then return "none"
    return "\n".between (xs.toList.map fun x => s!"{x.rel}: {x.method} /{"/".between x.path}")

/-- Says every constraint and rule and reads it again. -/
def backAndForth (l : Live) : List String :=
  let n := (l.a.s.constraints.toList.countP fun c => !c.isMeta) + l.a.s.rules.toList.countP fun r => !r.isMeta && r.text != ""
  let bad := readBack { s := l.a.s, v := l.v }
  s!"{n - bad.length} of {n} sentences read back as they were" :: bad.map fun (a, b, _) => s!"{a} was said: {b}"

/-- The constraints and rules, said from what they were read as. -/
def saidBack (l : Live) : List String :=
  (l.a.s.constraints.toList.filter fun c => !c.isMeta && !(match c.shape with | .subtype _ => true | _ => false)).flatMap (sayConstraint l.a.s)
    ++ (l.a.s.rules.toList.filter fun r => !r.isMeta && r.text != "").map (sayRule l.a.s)

structure Talk where
  adds : Array Fact := #[]
  dels : Array Fact := #[]
  /-- between begin and end -/
  open' : Bool := false
  bad : Option String := none
  /-- who speaks; no one in particular may do anything -/
  caller : Option String := none

/-- Answers one line. Between `begin` and `end` the answer waits. -/
partial def talk (w : World) (t : Talk) (line : String) (place : String := "") : Act (World × Talk × Option String) := do
  let (w, some l) ← w.find place | return (w, t, some s!"rejected: There is no cell '{place.less 1}'.")
  let line := line.strip
  let say := fun (x : String) => (w, t, some x)
  -- a step leaves the store with what it learned
  let done := fun (x : Live × String) => (w.insert l.db.cell x.1, t, some x.2)
  if line == "" then return (w, t, none)
  if line.starts "in " then
    -- a place is always one inside the store that is spoken to
    let (c, rest) := match (line.rest 3).parts ":" with | c :: r => (c.strip, ":".between r) | [] => ("", "")
    return ← talk w t rest (place ++ c ++ "/")
  if line.starts "cell " then return say (sayOutcome (← makeCell l (line.rest 5).strip))
  if line == "cells" then
    let cs ← cellsOf l.db
    return say (if cs.isEmpty then "none" else listed cs.toList)
  if line.starts "read:" then
    let (w, o) ← w.readMore place (line.rest 5)
    return (w, t, some (sayOutcome o))
  if line == "tables" then return say ("\n".between (shown l))
  if line.starts "next " then return say (← nextOf l t.caller (line.rest 5))
  if line.starts "do " then return done (← doStep l t.caller (line.rest 3))
  if line == "read back" then return say ("\n".between (backAndForth l))
  if line == "say" then return say ("\n".between (saidBack l))
  if line.starts "links " then return say (← linksText l t.caller (line.rest 6))
  if line.starts "as " then
    match entityOf l (line.rest 3) with
    | .ok (e, _) => return (w, { t with caller := some e.id }, none)
    | .error _ => return (w, { t with caller := none }, none)
  if line == "begin" then return (w, { open' := true, caller := t.caller }, none)
  if line == "end" then
    if let some e := t.bad then return (w, { caller := t.caller }, some ("rejected: " ++ e))
    let (l, o) ← stepAs l t.caller t.adds t.dels
    return (w.insert l.db.cell l, { caller := t.caller }, some (sayOutcome o))
  if line.ends "?" then return say (← answerQuestion l (line.less 1))
  let (del, body) := if line.starts "del:" then (true, line.rest 4)
    else if line.starts "add:" then (false, line.rest 4) else (false, line)
  match factsOf l body with
  | .error e =>
    if t.open' then return (w, { t with bad := some e }, none)
    return say ("rejected: " ++ e)
  | .ok fs =>
    let t' := if del then { t with dels := t.dels ++ fs } else { t with adds := t.adds ++ fs }
    if t.open' then return (w, t', none)
    let (l, o) ← if del then stepAs l t.caller #[] fs else stepAs l t.caller fs #[]
    return done (l, sayOutcome o)

end Arest
