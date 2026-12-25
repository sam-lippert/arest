import Arest.Step
import Arest.Pack
/-! An app is one file: its tables, and its readings in the cell `DEFS`. Nothing else is written, for all that it does is
read from its readings. -/
namespace Arest
open System

/-- The metamodel, which is in the program and not in the app. -/
def metamodelText : String := include_str "../metamodel.md"

def metamodel : Array Sentence := Scan.sentences "metamodel" metamodelText

def schemaOf (texts : Array (String × String)) : St := compileReadings metamodel (sentencesOf texts)

/-- The views the app shows: what follows and is not kept. A kind that is defined is a condition, not a view. -/
def views (a : App) : List Nat := (List.range a.s.facts.size).filter fun f =>
  let ft := a.s.facts[f]!
  a.m.used[f]! && !(a.m.rules[f]!).isEmpty && !ft.mark.stored
    && (a.whole[f]! || match ft.kind with | .said => true | _ => false)

/-- The views that only the program asks. -/
def hidden (a : App) (f : Nat) : Bool := ((a.s.facts[f]!.key.splitOn "ViaTraversals").length > 1) || a.s.facts[f]!.kind != .said

def ddl (a : App) : Array String :=
  let order := (views a).mergeSort fun f g => a.stratum[f]! ≤ a.stratum[g]!
  (a.m.tables.map Table.ddl).flatten ++ (order.map (viewSql a)).toArray

def liveOn (st : St) (path : String) : IO Live := do
  let a := buildApp st.s
  let db ← dbOpen path
  dbExec db "PRAGMA synchronous=NORMAL"
  let old ← dbOpen path
  let mut factsIn : Array (List Nat) := Array.replicate a.m.tables.size []
  for f in [0:a.s.facts.size] do
    if let some p := a.m.places[f]! then
      match a.s.facts[f]!.kind with
      | .isA _ => pure ()
      | _ => factsIn := factsIn.modify p.table (· ++ [f])
  return { a, v := st.v, uses := buildUses a, db, old, probes := ← IO.mkRef {}, factsIn }

/-- The app of a store. -/
def openApp (path : String) : IO Live := do
  if !(← FilePath.pathExists path) then throw (IO.userError s!"there is no app at {path}")
  let db ← dbOpen path
  let rows ← dbQuery db "SELECT name, contents FROM DEFS ORDER BY place" #[]
  liveOn (schemaOf (rows.map fun r => (r[0]!, r[1]!))) path

structure Compiled where
  live : Live
  outcome : Outcome
  st : St

/-- Compiles readings into a new store: its tables, its views, and the facts the readings say. -/
def compileTo (texts : Array (String × String)) (path : String) : IO Compiled := do
  let st := schemaOf texts
  for p in [path, path ++ "-wal", path ++ "-shm"] do
    if ← FilePath.pathExists p then IO.FS.removeFile p
  let live ← do
    let db ← dbOpen path
    dbExec db "PRAGMA page_size=1024"
    dbExec db "PRAGMA journal_mode=WAL"
    dbExec db "BEGIN"
    dbExec db "CREATE TABLE DEFS (place INTEGER PRIMARY KEY, name, contents)"
    for (n, t) in texts do
      let _ ← dbQuery db "INSERT INTO DEFS (name, contents) VALUES (?,?)" #[n, t]
    let a := buildApp st.s
    if (inadmissible a).isEmpty then for sql in ddl a do
      try dbExec db sql catch e => throw (IO.userError s!"{e}\n{sql}")
    dbExec db "COMMIT"
    liveOn st path
  let never := inadmissible live.a
  if !never.isEmpty then
    return { live, st, outcome := { broken := (never.map fun (t, f, w) => { text := t, who := live.a.s.facts[f]!.text live.a.s ++ " " ++ w }).toArray } }
  let outcome ← step live st.s.said #[]
  return { live, outcome, st }

end Arest
