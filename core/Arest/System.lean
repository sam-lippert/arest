import Arest.Talk
import Arest.Laws
/-! The one transition: a request and the state give an answer and the next state (Backus 14.3.1). A host applies
`system` to what it was asked, and shows or sends what comes back. -/
namespace Arest

structure State where
  world : World := {}
  talk : Talk := {}
  deriving Inhabited

structure Reply where
  text : String := ""
  code : Nat := 0
  /-- what the host asks for next: `lines` that are each a request, or nothing -/
  next : String := ""
  deriving Inhabited

/-- The sentences that are not read, each with the reason. -/
def unreadOf (s : Schema) : Array String := s.unread.map fun (s, why) => s!"not read: {s.file}:{s.line}: {s.text}\n    {why}"

/-- Compiles a package and says what came of it. -/
def compile (pkg path : String) : Act Reply := do
  let t0 ← Host.clock
  let texts ← packageTexts pkg
  if ← isThere path then
    -- an app that is there keeps its facts under its new readings
    let (w, o) ← (← openApp path).reread "" (readAll texts)
    let unread := match w[""]? with | some l => unreadOf l.a.s | none => #[]
    return { text := Text.join "\n" (unread ++ #[sayOutcome o, s!"{path}: {((← Host.clock) - t0) / 1000} ms"]), code := if o.ok then 0 else 1 }
  let c ← compileTo texts path
  let t1 ← Host.clock
  let unread := unreadOf c.st.s
  if !c.outcome.ok then return { text := Text.join "\n" (unread.push (sayOutcome c.outcome)), code := 1 }
  let warned := c.outcome.warned.map fun b => s!"warning: {b.text} ({b.who})"
  let a := c.live.a
  let all := s!"{path}: {a.m.tables.size} tables, {((views a).filter (!hidden a ·)).length} views, {c.st.s.said.size} facts, {c.st.s.unread.size} sentences not read, {(t1 - t0) / 1000} ms"
  return { text := Text.join "\n" (unread ++ warned ++ #[all]) }

/-- What has happened in a dialogue that is tried. -/
structure Trial where
  world : Option World := none
  talk : Talk := {}
  got : List String := []
  bad : Nat := 0
  n : Nat := 0
  out : Array String := #[]
  deriving Inhabited

/-- One line of a dialogue: `app:` names readings, a line that opens with `=` is the answer that is due, and any other is
said to the app. -/
def tryLine (path dir : String) (r : Trial) (line : String) : Act Trial := do
  let bad := fun (r : Trial) (x : String) => { r with bad := r.bad + 1, out := r.out.push s!"{path}: {x}" }
  if line == "" || line.starts "#" then return r
  if line.starts "app:" then
    let c ← compileTo (← packageTexts (dir ++ "/" ++ (line.rest 4).strip)) (path ++ ".db")
    let r := c.st.s.unread.foldl (fun r (s, why) => bad r s!"not read: {s.text} {why}") r
    -- what is tried is the app as its store has it
    let w ← if c.outcome.ok then openApp (path ++ ".db") else pure {}
    return { r with world := some w, got := (sayOutcome c.outcome).parts "\n", talk := {} }
  if line.starts "=" then
    let due := (line.rest 1).strip
    let r := { r with n := r.n + 1 }
    match r.got with
    | g :: got => return if g == due then { r with got } else bad { r with got } s!"due: {due}\n    got: {g}"
    | [] => return bad r s!"due: {due}\n    got nothing"
  let some w := r.world | return r
  let r := r.got.foldl (fun r g => if g == "accepted" then r else bad r s!"not expected: {g}") r
  let (w, t, a) ← talk w r.talk line
  return { r with world := some w, talk := t, got := match a with | some a => a.parts "\n" | none => [] }

/-- Runs a dialogue against new apps. -/
def test (path : String) : Act Reply := do
  let some text ← Host.fileText path | Host.fail s!"there is no {path}"
  let dir := match (path.swap "\\" "/").parts "/" with | [_] => "." | ps => "/".between ps.dropLast
  let mut r : Trial := {}
  for line in text.parts "\n" do r ← tryLine path dir r line.strip
  Host.close (path ++ ".db") true
  return { text := Text.join "\n" (r.out.push s!"{path}: {r.n - min r.n r.bad} of {r.n} answers as due"), code := if r.bad == 0 then 0 else 1 }

def usage : String := "arest compile <package> <app.db>
arest run <app.db>          say facts and ask, a line at a time
arest tables <app.db>       the tables, their keys and the views
arest test <dialogue> ...
arest laws                  whether the host's own functions are what their definitions say"

/-- The transition. -/
def system (x : List String) (d : State) : Act (Reply × State) := do
  match x with
  | ["compile", pkg, path] => return (← compile pkg path, d)
  | ["run", path] => return ({ next := "lines" }, { d with world := ← openApp path })
  | ["line", line] =>
    let (w, t, a) ← talk d.world d.talk line
    return ({ text := a.getD "" }, { world := w, talk := t })
  | ["tables", path] =>
    let some l := (← openApp path)[""]? | Host.fail "there is no app"
    return ({ text := "\n".between (shown l) }, d)
  | ["back", pkg] =>
    let st := finished (readAll (← packageTexts pkg))
    let bad := readBack st
    let each := bad.map fun (a, b, c) => s!"{a}\n    said: {b}\n    {c}"
    return ({ text := "\n".between (each ++ [s!"{st.s.constraints.toList.countP (!·.isMeta)} constraints, {st.s.rules.toList.countP (!·.isMeta)} rules, {bad.length} not read back"]) }, d)
  | "test" :: paths =>
    let mut out := []
    let mut code := 0
    for p in paths do
      let r ← test p
      out := out ++ [r.text]; code := code + r.code
    return ({ text := "\n".between out, code }, d)
  | ["laws"] => let (text, code) := Laws.check; return ({ text, code }, d)
  | _ => return ({ text := usage, code := 2 }, d)

/-- The state before anything is asked. -/
def start : State := {}


end Arest
