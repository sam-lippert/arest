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
  let ss := Scan.sentences "" (if text.trimAscii.toString.endsWith "." then text else text ++ ".")
  let mut out := #[]
  for sn in ss do out := out ++ (← factsSaid (ctxOf l sn.toks)).toArray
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
def ask1 (l : Live) (q : Path) (outs : List Nat) : IO (Array (List String)) :=
  let st := ask l.a q [] outs
  let n := st.widths.foldl (· + ·) 0
  let order := if n == 0 then "" else " ORDER BY " ++ ", ".intercalate ((List.range n).map fun i => toString (i+1))
  answer l.db { st with sql := st.sql ++ order } #[]

def listed (xs : List String) : String := ", ".intercalate xs

def sayOutcome (o : Outcome) : String :=
  let one := fun (b : Broken) => b.text ++ (if b.who == "" then "" else s!" ({b.who})")
  let w := if o.warned.isEmpty then "" else "\nwarning: " ++ "\nwarning: ".intercalate (o.warned.toList.map one)
  (if o.ok then "accepted" else "rejected: " ++ "\nrejected: ".intercalate (o.broken.toList.map one)) ++ w

def answerQuestion (l : Live) (text : String) : IO String := do
  match questionOf l text with
  | .error e => return "rejected: " ++ e
  | .ok (q, outs) =>
    let rows ← ask1 l q outs
    if outs.isEmpty then return if rows.isEmpty then "no" else "yes"
    if rows.isEmpty then return "No " ++ listed (outs.map fun v => l.a.s.tname q.vars[v]!)
    return listed (rows.toList.map fun r => " ".intercalate r)

/-- The tables with their keys, and the views. -/
def shown (l : Live) : List String :=
  (l.a.m.tables.toList.map Table.notation) ++ ((views l.a).filter (!hidden l.a ·)).map fun f =>
    s!"view {l.a.s.facts[f]!.key}({", ".intercalate (factCols l.a f).toList})"

/-- The instance that a noun with a value names. -/
def entityOf (l : Live) (text : String) : Except String (Entity × List (Nat × String)) := do
  let some sn := (Scan.sentences "" (text ++ "."))[0]? | throw "no instance is named"
  let slots := (l.v.items sn.toks).toList.filterMap fun | .s y => y.lit.map fun v => (y.ty, v) | _ => none
  match slots with
  | (t, id) :: rest => return ({ type := t, id }, rest)
  | [] => throw "no instance is named"

/-- The next steps of an instance, each with the event that takes it. -/
def nextOf (l : Live) (caller : Option String) (text : String) : IO String := do
  match entityOf l text with
  | .error e => return "rejected: " ++ e
  | .ok (e, _) =>
    let xs := (← show' l caller e).actions
    if xs.isEmpty then return "none"
    return "\n".intercalate (xs.toList.map fun a => s!"{a.move.name}: {l.a.s.facts[a.move.trigger]!.text l.a.s}. To {a.move.target}.")

/-- Takes a step of an instance for a caller. -/
def submit (l : Live) (caller : Option String) (e : Entity) (name : String) (told : List (Nat × String)) : IO Outcome := do
  match ← eventOf l e name told with
  | .error why => return { broken := #[{ text := why }] }
  | .ok x => stepAs l caller #[x] #[]

/-- “do ship Order 'ord-1' Customer 'acme'” takes a step, with what it asks for. -/
def doStep (l : Live) (caller : Option String) (text : String) : IO String := do
  let ws := text.trimAscii.toString
  let name := (ws.takeWhile (· != ' ')).toString
  match entityOf l (ws.drop name.length).toString with
  | .error e => return "rejected: " ++ e
  | .ok (e, told) =>
    let some a := (← actions l e).find? (·.move.name == name) | return sayOutcome (← submit l caller e name [])
    let ps := l.a.s.facts[a.move.trigger]!.players
    let told := told.filterMap fun (t, v) => (a.asks.find? fun (r, _) => related l.a.s ps[r]! t).map fun (r, _) => (r, v)
    return sayOutcome (← submit l caller e name told)

/-- The controls that an instance offers a caller. -/
def linksText (l : Live) (caller : Option String) (text : String) : IO String := do
  match entityOf l text with
  | .error e => return "rejected: " ++ e
  | .ok (e, _) =>
    let xs ← linksOf l caller (← show' l caller e)
    if xs.isEmpty then return "none"
    return "\n".intercalate (xs.toList.map fun x => s!"{x.rel}: {x.method} /{"/".intercalate x.path}")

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
partial def talk (w : World) (t : Talk) (line : String) (place : String := "") : IO (Talk × Option String) := do
  let some l ← w.find? place | return (t, some s!"rejected: There is no cell '{place.dropEnd 1}'.")
  let line := line.trimAscii.toString
  if line.startsWith "in " then
    -- a place is always one inside the store that is spoken to
    let (c, rest) := match (line.drop 3).toString.splitOn ":" with | c :: r => (c.trimAscii.toString, ":".intercalate r) | [] => ("", "")
    return ← talk w t rest (place ++ c ++ "/")
  if line.startsWith "cell " then return (t, some (sayOutcome (← makeCell l (line.drop 5).trimAscii.toString)))
  if line == "cells" then
    let cs ← cellsOf l.db
    return (t, some (if cs.isEmpty then "none" else listed cs.toList))
  if line.startsWith "read:" then return (t, some (sayOutcome (← w.readMore place (line.drop 5).toString)))
  if line == "" then return (t, none)
  if line == "tables" then return (t, some ("\n".intercalate (shown l)))
  if line.startsWith "next " then return (t, some (← nextOf l t.caller (line.drop 5).toString))
  if line.startsWith "do " then return (t, some (← doStep l t.caller (line.drop 3).toString))
  if line == "read back" then return (t, some ("\n".intercalate (backAndForth l)))
  if line == "say" then return (t, some ("\n".intercalate (saidBack l)))
  if line.startsWith "links " then return (t, some (← linksText l t.caller (line.drop 6).toString))
  if line.startsWith "as " then
    match entityOf l (line.drop 3).toString with
    | .ok (e, _) => return ({ t with caller := some e.id }, none)
    | .error _ => return ({ t with caller := none }, none)
  if line == "begin" then return ({ open' := true, caller := t.caller }, none)
  if line == "end" then
    if let some e := t.bad then return ({ caller := t.caller }, some ("rejected: " ++ e))
    return ({ caller := t.caller }, some (sayOutcome (← stepAs l t.caller t.adds t.dels)))
  if line.endsWith "?" then return (t, some (← answerQuestion l (line.dropEnd 1).toString))
  let (del, body) := if line.startsWith "del:" then (true, (line.drop 4).toString)
    else if line.startsWith "add:" then (false, (line.drop 4).toString) else (false, line)
  match factsOf l body with
  | .error e =>
    if t.open' then return ({ t with bad := some e }, none)
    return (t, some ("rejected: " ++ e))
  | .ok fs =>
    let t' := if del then { t with dels := t.dels ++ fs } else { t with adds := t.adds ++ fs }
    if t.open' then return (t', none)
    let o ← if del then stepAs l t.caller #[] fs else stepAs l t.caller fs #[]
    return (t, some (sayOutcome o))

end Arest
