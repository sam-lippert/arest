import Arest
open Arest

def out (s : String) : IO Unit := do (← IO.getStdout).putStrLn s

def ms (a b : UInt64) : String := s!"{(b - a).toNat / 1000} ms"

/-- Compiles a package and says what came of it. -/
def compile (pkg path : String) : IO UInt32 := do
  let t0 ← clock
  let texts ← packageTexts pkg
  if ← System.FilePath.pathExists path then
    -- an app that is there keeps its facts under its new readings
    let o ← (← openApp path).reread "" texts
    out (sayOutcome o ++ s!"\n{path}: {ms t0 (← clock)}")
    return if o.ok then 0 else 1
  let c ← compileTo texts path
  let t1 ← clock
  for (s, why) in c.st.s.unread do out s!"not read: {s.file}:{s.line}: {s.text}\n    {why}"
  if !c.outcome.ok then
    out (sayOutcome c.outcome)
    return 1
  for b in c.outcome.warned do out s!"warning: {b.text} ({b.who})"
  out s!"{path}: {c.live.a.m.tables.size} tables, {((views c.live.a).filter (!hidden c.live.a ·)).length} views, {c.st.s.said.size} facts, {c.st.s.unread.size} sentences not read, {ms t0 t1}"
  return 0

partial def lines (h : IO.FS.Stream) (f : String → IO Unit) : IO Unit := do
  let l ← h.getLine
  if l == "" then return
  f l
  lines h f

/-- Runs a dialogue against new apps: `app:` names the readings, a line that opens with `=` is the answer that is due. -/
def test (path : String) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let dir := ((System.FilePath.mk path).parent.map (·.toString)).getD "."
  let db := path ++ ".db"
  let mut live : Option World := none
  let mut t : Talk := {}
  let mut got : List String := []
  let mut bad := 0
  let mut n := 0
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line == "" || line.startsWith "#" then continue
    if line.startsWith "app:" then
      let c ← compileTo (← packageTexts (dir ++ "/" ++ (line.drop 4).trimAscii.toString)) db
      for (s, why) in c.st.s.unread do out s!"{path}: not read: {s.text} {why}"; bad := bad + 1
      live := some (← World.of c.live)
      got := (sayOutcome c.outcome).splitOn "\n"
      t := {}
    else if line.startsWith "=" then
      let due := (line.drop 1).trimAscii.toString
      n := n + 1
      match got with
      | g :: r =>
        got := r
        if g != due then bad := bad + 1; out s!"{path}: due: {due}\n    got: {g}"
      | [] => bad := bad + 1; out s!"{path}: due: {due}\n    got nothing"
    else if let some l := live then
      for g in got do if g != "accepted" then bad := bad + 1; out s!"{path}: not expected: {g}"
      let (t', a) ← talk l t line
      t := t'
      got := match a with | some a => a.splitOn "\n" | none => []
  out s!"{path}: {n - min n bad} of {n} answers as due"
  return if bad == 0 then 0 else 1

def usage : String := "arest compile <package> <app.db>
arest run <app.db>          say facts and ask, a line at a time
arest tables <app.db>       the tables, their keys and the views
arest test <dialogue> ..."

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["compile", pkg, path] => compile pkg path
    | ["run", path] =>
      let l ← openApp path
      let t ← IO.mkRef ({} : Talk)
      lines (← IO.getStdin) fun line => do
        let (t', a) ← talk l (← t.get) line
        t.set t'
        if let some a := a then out a
      return 0
    | ["back", pkg] =>
      let st := schemaOf (← packageTexts pkg)
      let bad := readBack st
      for (a, b, c) in bad do out s!"{a}\n    said: {b}\n    {c}"
      out s!"{st.s.constraints.toList.countP (!·.isMeta)} constraints, {st.s.rules.toList.countP (!·.isMeta)} rules, {bad.length} not read back"
      return 0
    | ["tables", path] =>
      let l ← (← openApp path).top
      for x in shown l do out x
      return 0
    | "test" :: paths =>
      let mut bad := 0
      for p in paths do bad := bad + (← test p)
      return bad
    | _ => out usage; return 2
  catch e => IO.eprintln s!"{e}"; return 1
