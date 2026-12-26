import Ast
/-! The program as Lean runs it, and a measure of it: `ast measure <readings>` compiles an app and says what each stage of that took, which
constraints took longest, and how large what it gives is. -/
open Ast Ast.Sq

/-- What a stage gives, and how many milliseconds it took. -/
def timed (f : Unit → α) : IO (α × Nat) := do
  let t ← IO.monoMsNow
  let x ← IO.lazyPure f
  return (x, (← IO.monoMsNow) - t)
def stage (name : String) (f : Unit → α) (more : α → String) : IO α := do
  let (x, t) ← timed f
  IO.println s!"{t} ms  {name}{more x}"
  (← IO.getStdout).flush
  return x

def measured (path : String) : IO Unit := do
  let some text ← readingsAt path | IO.println s!"{path}: there is no such file"
  let x ← stage "read" (fun _ => taken libraryText text) fun x =>
    s!": {(sentences text).length} sentences, {x.unread.length} not read, {(x.schema.rows "Constraint" []).length} constraints, {x.facts.length} facts"
  let w ← stage "laid out" (fun _ => layout x.d x.schema) fun w => s!": {w.d.size} definitions"
  let checks ← stage "what checks a change" (fun _ => checksOf w) fun s => s!": {s.size} names"
  let feeds ← stage "what follows from a change" (fun _ => feedsOf w checks.names) fun s => s!": {s.size} names"
  let _ ← stage "what a row says" (fun _ => tablesOf w fun n => feeds.has n || checks.has n) fun s => s!": {s.size} relations"
  let d ← stage "the state" (fun _ => stateOf w) fun _ => ""
  let bad ← stage "faults" (fun _ => faults d) fun ss => s!": {ss.length}"
  let o ← stage "the facts" (fun _ => start d x.facts.reverse) fun o => s!": {if o.accepted then "accepted" else "refused"}, {o.lines.length} lines"
  for l in bad ++ take 20 o.lines do IO.println s!"  {l}"
  let now := world (d.store "FILE" (.ofStore o.file))
  for a in everything now do
    let (_, t) ← timed fun _ => offenders now a
    if 50 < t then IO.println s!"{t} ms  {a.part 1 |>.shown}"
  for (n, c) in zip d.names d.values do IO.println s!"{(source (if n.is "FILE" then .ofStore o.file else c)).utf8ByteSize} bytes  {n.shown}"

def main (args : List String) : IO Unit := match args with
  | ["measure", path] => measured path
  | _ => do IO.println (← Ast.system args)
