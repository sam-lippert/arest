import Arest.Step
import Arest.Pack

/-! An app is one file: its tables, and its readings in the cell `DEFS`. Nothing else is written, for all that it does is
read from its readings. -/
namespace Arest
open System Std

/-- The metamodel, which is in the program and not in the app. -/
def metamodel : Array Sentence := Scan.sentences "metamodel" (include_str "../library/metamodel.md")

/-- Readings that an app has when it speaks of what they are about. -/
def chapters : List (String × String) := [
  ("User", include_str "../library/users.md"),
  ("Organization", include_str "../library/organizations.md")]

def schemaOf (texts : Array (String × String)) : St :=
  let app := sentencesOf texts
  let speaks := fun (w : String) => app.any fun sn => sn.toks.any (· == .w w)
  let shared := (chapters.filter fun (w, _) => speaks w && speaks "User").foldl (fun acc (w, t) => acc ++ Scan.sentences w t) #[]
  compileReadings metamodel (shared ++ app)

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

/-- A store under a schema. -/
def liveOf (st : St) (a : App) (db old : Db) : IO Live := do
  let mut factsIn : Array (List Nat) := Array.replicate a.m.tables.size []
  for f in [0:a.s.facts.size] do
    if let some p := a.m.places[f]! then
      match a.s.facts[f]!.kind with
      | .isA _ => pure ()
      | _ => factsIn := factsIn.modify p.table (· ++ [f])
  return { a, v := st.v, uses := buildUses a, db, old, probes := ← IO.mkRef {}, factsIn }

/-- The readings a store holds, in the order they were said. -/
def readingsOf (db : Db) : IO (Array (String × String)) := do
  return (← dbQuery db "SELECT name, contents FROM \"\x01DEFS\" ORDER BY place" #[]).map fun r => (r[0]!, r[1]!)

def keepReadings (db : Db) (texts : Array (String × String)) : IO Unit := do
  dbExec db "DELETE FROM \"\x01DEFS\""
  for (n, t) in texts do
    let _ ← dbQuery db "INSERT INTO \"\x01DEFS\" (name, contents) VALUES (?,?)" #[n, t]

/-! ### Readings

New readings are a command as any other: the schema they come to is admitted, the tables that differ are made again out
of the facts they held, every constraint that is new is asked of all there is, and the step is kept whole or not. -/

/-- Asks constraints of the whole store. -/
def askAll (l : Live) (cs : List Constraint) : S Unit := do
  let s := l.a.s
  for c in cs do
    match c.shape with
    | .values t =>
      for f in [0:s.facts.size] do
        let some p := l.a.m.places[f]! | continue
        for q in s.facts[f]!.players, i in [0:s.facts[f]!.players.size] do
          if s.isSub q t && (s.facts[f]!.kind == .said) && p.roles[i]!.size == 1 then
            let tb := l.a.m.tables[p.table]!
            let col := sqlName tb.cols[p.roles[i]![0]!]!.name
            for r in ← dbQuery l.db s!"SELECT DISTINCT {col} FROM {storeName tb.name} WHERE {col} IS NOT NULL" #[] do
              checkValues l { f := s.isA[q]!, args := [r[0]!] }
    | _ =>
      if structural l.a c then continue
      for d in c.denials do
        let outs := ((outerAll d.clauses).eraseDups.filter fun v => !(made d.clauses).contains v).take 4
        for row in ← answer l.db (ask l.a d [] outs (some 3)) #[] do
          let b : Broken := { text := c.text, who := sayWho s (outs.map (d.vars[·]!)) row }
          if c.deontic then warns b else breaks b

/-- What the rules of a kept derived fact type state now. -/
def stated (l : Live) (f : Nat) : IO (Array Fact) := do
  let a := { l.a with s := { l.a.s with facts := l.a.s.facts.modify f fun x => { x with mark := { x.mark with stored := false } } }
                      m := { l.a.m with places := l.a.m.places.set! f none } }
  let ps := l.a.s.facts[f]!.players
  let vs := List.range ps.size
  return (← answer l.db (ask a { vars := ps, clauses := [.fact f (vs.map .var)] } [] vs) #[]).map fun args => { f, args }

/-- Every fact of a type that is kept, as it is kept. -/
def keptFacts (l : Live) (f : Nat) : IO (Array Fact) := do
  let some p := l.a.m.places[f]! | return #[]
  let tb := l.a.m.tables[p.table]!
  let cols := p.roles.toList.map fun cs => cs.toList.map fun c => sqlName tb.cols[c]!.name
  let need := match p.flag with | some c => [s!"{sqlName tb.cols[c]!.name}=1"] | none => []
  let need := need ++ (p.roles.toList.flatMap fun cs => (cs.toList.filter fun c => !tb.cols[c]!.notNull).map fun c => sqlName tb.cols[c]!.name ++ " IS NOT NULL")
  let sql := s!"SELECT {", ".intercalate cols.flatten} FROM {storeName tb.name}" ++ (if need.isEmpty then "" else " WHERE " ++ " AND ".intercalate need)
  let rows ← answer l.db { sql, widths := (cols.map List.length).toArray } #[]
  return rows.map fun args => { f, args }

/-- Says facts to a store whose state before is not asked for, and draws what follows from all there is. -/
def load (l : Live) (adds dels : Array Fact) (ask' : List Constraint) : S Unit := do
  let s := l.a.s
  for x in adds do checkValues l x
  applyFacts l adds dels
  if !(← get).out.broken.isEmpty then return
  for x in adds do trigger l x
  let stored := ((List.range s.facts.size).filter fun f => s.facts[f]!.mark.stored && l.a.kept f && !(l.a.m.rules[f]!).isEmpty)
    |>.mergeSort fun f g => l.a.stratum[f]! ≤ l.a.stratum[g]!
  let moving := (s.machines.toList.flatMap fun m => m.transitions.toList.map (·.trigger)).eraseDups.filter fun f => s.facts[f]!.mark.derived
  let mut going := true
  let mut n := 0
  let mut seen : HashSet Fact := {}
  while going && n < 20 do
    going := false
    n := n + 1
    for f in stored do
      let should ← stated l f
      let has ← if s.facts[f]!.mark.entered then pure #[] else keptFacts l f
      let h : HashSet Fact := should.foldl (·.insert ·) {}
      let g : HashSet Fact := has.foldl (·.insert ·) {}
      let gone := has.filter (!h.contains ·)
      let new := should.filter (!g.contains ·)
      if !gone.isEmpty || (!new.isEmpty && !s.facts[f]!.mark.entered) then going := true
      applyFacts l new gone
    for f in moving do
      let vs := List.range s.facts[f]!.players.size
      for args in ← answer l.db (ask l.a { vars := s.facts[f]!.players, clauses := [.fact f (vs.map .var)] } [] vs) #[] do
        let x : Fact := { f, args }
        if !seen.contains x then
          seen := seen.insert x; going := true
          trigger l x
  askAll l ask'

def dropFile (path : String) : IO Unit := do
  for p in [path, path ++ "-wal", path ++ "-shm"] do
    if ← FilePath.pathExists p then IO.FS.removeFile p

structure Compiled where
  live : Live
  outcome : Outcome
  st : St

def refusal (a : App) : Array Broken :=
  ((inadmissible a).map fun (t, f, w) => { text := t, who := a.s.facts[f]!.text a.s ++ " " ++ w }).toArray

/-- Runs a step of a store, which is kept whole or not at all. -/
def whole (db : Db) (run : S Unit) : IO Outcome := do
  dbExec db "BEGIN IMMEDIATE"
  try
    let (_, o) ← run.run {}
    dbExec db (if o.out.ok then "COMMIT" else "ROLLBACK")
    return { o.out with changes := #[] }
  catch e =>
    try dbExec db "ROLLBACK" catch _ => pure ()
    throw e

/-- The tables and the views of a new store, and the facts its readings say. -/
def lay (l : Live) (said : Array Fact) : S Unit := do
  dbExec l.db "CREATE TABLE \"\x01DEFS\" (place INTEGER PRIMARY KEY, name, contents)"
  for sql in ddl l.a do
    try dbExec l.db sql catch e => throw (IO.userError s!"{e}\n{sql}")
  load l said #[] (l.a.s.constraints.toList.filter mine)

/-- Compiles readings into a new store: its tables, its views, and the facts the readings say. -/
def compileTo (texts : Array (String × String)) (path : String) : IO Compiled := do
  let st := schemaOf texts
  dropFile path
  let db ← dbOpen path
  dbExec db "PRAGMA page_size=1024"
  dbExec db "PRAGMA journal_mode=WAL"
  dbExec db "PRAGMA synchronous=NORMAL"
  let a := buildApp st.s
  let live ← liveOf st a db (← dbOpen path)
  let bad := refusal a
  if !bad.isEmpty then return { live, st, outcome := { broken := bad } }
  let outcome ← whole db do
    lay live st.s.said
    keepReadings db texts
  return { live, outcome, st }

/-- Brings the tables and the facts of a store from one schema to another. -/
def migrate (l l' : Live) (olds st : St) : S Unit := do
  let a := l'.a
  -- a table whose definition is the same stays; one that only gains optional columns gains them
  let old := l.a.m.tables
  let same := fun (t : Table) => old.any fun u => u.name == t.name && u.ddl == t.ddl
  let grown := fun (t : Table) => (old.find? fun u => u.name == t.name).bind fun u =>
    let n := u.cols.size
    if t.cols.size > n && t.cols.extract 0 n == u.cols && t.key == u.key && t.alts == u.alts && (t.cols.extract n t.cols.size).all (!·.notNull)
      && t.index.toList.take u.index.size == u.index.toList then some u else none
  let keyOf : HashMap String Nat := a.s.facts.zipIdx.foldl (fun h (f, i) => h.insert f.key i) {}
  let remade := old.zipIdx.filter fun (u, _) => !(a.m.tables.any fun t => t.name == u.name && (u.ddl == t.ddl || (grown t).isSome))
  let mut kept : Array Fact := #[]
  -- what the readings said and no longer say goes
  let saysNow : HashSet (String × List String) := st.s.said.foldl (fun h x => h.insert (st.s.facts[x.f]!.key, x.args)) {}
  let saidOld : HashSet (String × List String) := olds.s.said.foldl (fun h x => h.insert (olds.s.facts[x.f]!.key, x.args)) {}
  let gone := olds.s.said.filter fun x => !saysNow.contains (olds.s.facts[x.f]!.key, x.args)
  for f in [0:l.a.s.facts.size] do
    if let some p := l.a.m.places[f]! then
      if remade.any (·.2 == p.table) then
        let fs ← keptFacts l f
        match keyOf[l.a.s.facts[f]!.key]? with
        | some g => if !(a.s.facts[g]!.mark.stored && !a.s.facts[g]!.mark.entered) then kept := kept ++ fs.map fun x => { x with f := g }
        | none =>
          let still := fs.filter fun x => !saidOld.contains (l.a.s.facts[f]!.key, x.args)
          if !still.isEmpty && l.a.s.facts[f]!.kind == .said then breaks { text := s!"{sayFact l.a.s still[0]!} is still said." }
  if !(← get).out.broken.isEmpty then return
  for f in views l.a do dbExec l.db s!"DROP VIEW {storeName l.a.s.facts[f]!.key}"
  for (u, _) in remade do dbExec l.db s!"DROP TABLE {storeName u.name}"
  for t in a.m.tables do
    if same t then continue
    match grown t with
    | some u =>
      for c in t.cols.extract u.cols.size t.cols.size do dbExec l.db s!"ALTER TABLE {storeName t.name} ADD COLUMN {sqlName c.name}"
      for sql in t.ddl.toList.drop u.ddl.size do dbExec l.db sql
    | none => for sql in t.ddl do dbExec l.db sql
  for sql in ddl a do if sql.startsWith "CREATE VIEW" then dbExec l.db sql
  let new := st.s.said.filter fun x => !saidOld.contains (st.s.facts[x.f]!.key, x.args)
  let gone := gone.filterMap fun x => (keyOf[olds.s.facts[x.f]!.key]?).map fun g => { x with f := g }
  let texts' : HashSet String := l.a.s.constraints.foldl (fun h c => h.insert c.text) {}
  let mineNew := (a.s.constraints.toList.filter mine).filter fun c => !new.isEmpty || !gone.isEmpty || !texts'.contains c.text
  applyFacts l' kept #[]
  if (← get).out.broken.isEmpty then load l' new gone mineNew

/-! ### Cells

A store may have cells that are whole stores themselves, each with cells of its own. A cell that has no readings of its
own has those of the store it is in. All of them are in one file, so a step on a store and its cells is one step. -/

/-- An app and its cells, each found by its place from the app: “” is the app, “north/” a cell of it. -/
structure World where
  lives : IO.Ref (HashMap String Live)

def World.of (l : Live) : IO World := return { lives := ← IO.mkRef (({} : HashMap String Live).insert "" l) }

/-- The names of the cells that a store has. -/
def cellsOf (db : Db) : IO (Array String) := do
  if (← dbQuery db "SELECT 1 FROM sqlite_master WHERE name='\x01CELLS'" #[]).isEmpty then return #[]
  return (← dbQuery db "SELECT name FROM \"\x01CELLS\" ORDER BY name" #[]).map (·[0]!)

/-- A store under the schema of the one it is in. -/
def inherit' (l : Live) (cell : String) : Live := { l with db := { l.db with cell }, old := { l.old with cell } }

/-- The store at a place, where there is one. -/
partial def World.find? (w : World) (place : String) : IO (Option Live) := do
  if let some l := (← w.lives.get)[place]? then return some l
  let names := (place.splitOn "/").filter (· != "")
  let some last := names.getLast? | return none
  let up := String.join (names.dropLast.map (· ++ "/"))
  let some l ← w.find? up | return none
  if !(← cellsOf l.db).contains last then return none
  let c := inherit' l (up ++ last ++ "/")
  let texts ← readingsOf c.db
  let c ← if texts.isEmpty then pure c else
    let st := schemaOf texts
    liveOf st (buildApp st.s) c.db c.old
  w.lives.modify (·.insert (up ++ last ++ "/") c)
  return some c

def World.top (w : World) : IO Live := do
  match (← w.lives.get)[""]? with
  | some l => return l
  | none => throw (IO.userError "there is no app")

/-- Makes a cell in a store: a store of its own, which has the readings of the one it is in until it is given others. -/
def makeCell (l : Live) (name : String) : IO Outcome := do
  if name == "" || name.any (fun c => c == '/' || c.toNat < 32) then return { broken := #[{ text := s!"'{name}' is not a name for a cell." }] }
  if (← cellsOf l.db).contains name then return { broken := #[{ text := s!"There is a cell '{name}' already." }] }
  whole l.db do
    dbExec l.db "CREATE TABLE IF NOT EXISTS \"\x01CELLS\" (name PRIMARY KEY) WITHOUT ROWID"
    let _ ← dbQuery l.db "INSERT INTO \"\x01CELLS\" VALUES (?)" #[name]
    lay (inherit' l (l.db.cell ++ name ++ "/")) l.a.s.said

/-- The app of a store. -/
def openApp (path : String) : IO World := do
  if !(← FilePath.pathExists path) then throw (IO.userError s!"there is no app at {path}")
  let db ← dbOpen path
  dbExec db "PRAGMA synchronous=NORMAL"
  let st := schemaOf (← readingsOf db)
  World.of (← liveOf st (buildApp st.s) db (← dbOpen path))

/-- Gives a store other readings, and with it every cell that has no readings of its own. -/
partial def World.reread (w : World) (place : String) (texts : Array (String × String)) : IO Outcome := do
  let some l ← w.find? place | return { broken := #[{ text := s!"There is no cell '{place}'." }] }
  let olds : St := { emptySt with s := l.a.s, v := l.v }
  let st := schemaOf texts
  let before := olds.s.unread.map fun (s, _) => s.text
  let bad := st.s.unread.filter fun (s, _) => !before.contains s.text
  if !bad.isEmpty then return { broken := bad.map fun (s, why) => { text := s.text, who := why } }
  let a := buildApp st.s
  let bad := refusal a
  if !bad.isEmpty then return { broken := bad }
  let l' ← liveOf st a l.db l.old
  let rec go (l l' : Live) : S (List (String × Live)) := do
    migrate l l' olds st
    let mut out := [(l.db.cell, l')]
    for c in ← cellsOf l.db do
      let k := inherit' l (l.db.cell ++ c ++ "/")
      if (← readingsOf k.db).isEmpty then out := out ++ (← go k (inherit' l' k.db.cell))
    return out
  let news ← IO.mkRef []
  let o ← whole l.db do
    news.set (← go l l')
    keepReadings l.db texts
  if o.ok then for (c, x) in ← news.get do w.lives.modify (·.insert c x)
  return o

/-- Adds readings to a running store. A cell that had none of its own then has those of the store it is in, and these. -/
def World.readMore (w : World) (place : String) (text : String) : IO Outcome := do
  let mut at' := (place.splitOn "/").filter (· != "")
  let some l ← w.find? place | return { broken := #[{ text := s!"There is no cell '{place}'." }] }
  let mut texts ← readingsOf l.db
  while texts.isEmpty && !at'.isEmpty do
    at' := at'.dropLast
    texts ← readingsOf { l.db with cell := String.join (at'.map (· ++ "/")) }
  w.reread place (texts.push (s!"said later {texts.size}", text))

end Arest
