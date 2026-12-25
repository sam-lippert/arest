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
            for r in ← dbQuery l.db s!"SELECT DISTINCT {col} FROM {sqlName tb.name} WHERE {col} IS NOT NULL" #[] do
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
  let sql := s!"SELECT {", ".intercalate cols.flatten} FROM {sqlName tb.name}" ++ (if need.isEmpty then "" else " WHERE " ++ " AND ".intercalate need)
  let rows ← answer l.db { sql, widths := (cols.map List.length).toArray } #[]
  return rows.map fun args => { f, args }

/-- Says facts to a store whose state before is not asked for, and draws what follows from all there is. -/
def load (l : Live) (adds : Array Fact) (ask' : List Constraint) : S Unit := do
  let s := l.a.s
  for x in adds do checkValues l x
  applyFacts l adds #[]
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

/-- Compiles readings into a new store: its tables, its views, and the facts the readings say. -/
def compileTo (texts : Array (String × String)) (path : String) : IO Compiled := do
  let st := schemaOf texts
  dropFile path
  let db ← dbOpen path
  dbExec db "PRAGMA page_size=1024"
  dbExec db "PRAGMA journal_mode=WAL"
  dbExec db "BEGIN"
  dbExec db "CREATE TABLE DEFS (place INTEGER PRIMARY KEY, name, contents)"
  for (n, t) in texts do
    let _ ← dbQuery db "INSERT INTO DEFS (name, contents) VALUES (?,?)" #[n, t]
  let a := buildApp st.s
  let bad := refusal a
  if bad.isEmpty then
    for sql in ddl a do
      try dbExec db sql catch e => throw (IO.userError s!"{e}\n{sql}")
  dbExec db "COMMIT"
  let live ← liveOn st path
  if !bad.isEmpty then return { live, st, outcome := { broken := bad } }
  dbExec live.db "BEGIN IMMEDIATE"
  let (_, o) ← (load live st.s.said (st.s.constraints.toList.filter mine)).run {}
  dbExec live.db (if o.out.ok then "COMMIT" else "ROLLBACK")
  return { live, outcome := { o.out with changes := #[] }, st }

/-- The schema of an app with other readings, and what it takes to get there. -/
def reread (l : Live) (texts : Array (String × String)) : IO (Outcome × Live) := do
  let st := schemaOf texts
  let refuse := fun (bs : Array Broken) => (({ broken := bs } : Outcome), l)
  let olds := schemaOf (← dbQuery l.db "SELECT name, contents FROM DEFS ORDER BY place" #[] <&> fun rows => rows.map fun r => (r[0]!, r[1]!))
  let before := olds.s.unread.map fun (s, _) => s.text
  let bad := st.s.unread.filter fun (s, _) => !before.contains s.text
  if !bad.isEmpty then return refuse (bad.map fun (s, why) => { text := s.text, who := why })
  let a := buildApp st.s
  let bad := refusal a
  if !bad.isEmpty then return refuse bad
  let mut factsIn : Array (List Nat) := Array.replicate a.m.tables.size []
  for f in [0:a.s.facts.size] do
    if let some p := a.m.places[f]! then
      match a.s.facts[f]!.kind with
      | .isA _ => pure ()
      | _ => factsIn := factsIn.modify p.table (· ++ [f])
  let l' : Live := { l with a, v := st.v, uses := buildUses a, probes := ← IO.mkRef {}, factsIn }
  -- a table whose definition is the same stays; one that only gains optional columns gains them
  let old := l.a.m.tables
  let same := fun (t : Table) => old.any fun u => u.name == t.name && u.ddl == t.ddl
  let grown := fun (t : Table) => (old.find? fun u => u.name == t.name).bind fun u =>
    let n := u.cols.size
    if t.cols.size > n && t.cols.extract 0 n == u.cols && t.key == u.key && t.alts == u.alts && (t.cols.extract n t.cols.size).all (!·.notNull)
      && t.index.toList.take u.index.size == u.index.toList then some u else none
  let keyOf : HashMap String Nat := a.s.facts.zipIdx.foldl (fun h (f, i) => h.insert f.key i) {}
  let remade := old.zipIdx.filter fun (u, _) => !(a.m.tables.any fun t => t.name == u.name && (u.ddl == t.ddl || (grown t).isSome))
  let run : S Unit := do
    let mut kept : Array Fact := #[]
    for f in [0:l.a.s.facts.size] do
      if let some p := l.a.m.places[f]! then
        if remade.any (·.2 == p.table) then
          let fs ← keptFacts l f
          match keyOf[l.a.s.facts[f]!.key]? with
          | some g => if !(a.s.facts[g]!.mark.stored && !a.s.facts[g]!.mark.entered) then kept := kept ++ fs.map fun x => { x with f := g }
          | none => if !fs.isEmpty then breaks { text := s!"{sayFact l.a.s fs[0]!} is still said." }
    if !(← get).out.broken.isEmpty then return
    for r in ← dbQuery l.db "SELECT name FROM sqlite_master WHERE type='view'" #[] do dbExec l.db s!"DROP VIEW {sqlName r[0]!}"
    for (u, _) in remade do dbExec l.db s!"DROP TABLE {sqlName u.name}"
    for t in a.m.tables do
      if same t then continue
      match grown t with
      | some u =>
        for c in t.cols.extract u.cols.size t.cols.size do dbExec l.db s!"ALTER TABLE {sqlName t.name} ADD COLUMN {sqlName c.name}"
        for sql in t.ddl.toList.drop u.ddl.size do dbExec l.db sql
      | none => for sql in t.ddl do dbExec l.db sql
    for sql in ddl a do if sql.startsWith "CREATE VIEW" then dbExec l.db sql
    dbExec l.db "DELETE FROM DEFS"
    for (n, t) in texts do let _ ← dbQuery l.db "INSERT INTO DEFS (name, contents) VALUES (?,?)" #[n, t]
    -- what the readings say now and did not
    let sayOld : HashSet (String × List String) := olds.s.said.foldl (fun h x => h.insert (olds.s.facts[x.f]!.key, x.args)) {}
    let new := st.s.said.filter fun x => !sayOld.contains (st.s.facts[x.f]!.key, x.args)
    let texts' : HashSet String := l.a.s.constraints.foldl (fun h c => h.insert c.text) {}
    let mineNew := (a.s.constraints.toList.filter mine).filter fun c => !new.isEmpty || !texts'.contains c.text
    applyFacts l' kept #[]
    if (← get).out.broken.isEmpty then load l' new mineNew
  dbExec l.db "BEGIN IMMEDIATE"
  try
    let (_, o) ← run.run {}
    if o.out.ok then dbExec l.db "COMMIT"; return ({ o.out with changes := #[] }, l')
    dbExec l.db "ROLLBACK"
    return ({ o.out with changes := #[] }, l)
  catch e =>
    try dbExec l.db "ROLLBACK" catch _ => pure ()
    throw e

/-- Adds readings to a running app. -/
def readMore (l : Live) (text : String) : IO (Outcome × Live) := do
  let rows ← dbQuery l.db "SELECT name, contents FROM DEFS ORDER BY place" #[]
  let texts := rows.map fun r => (r[0]!, r[1]!)
  reread l (texts.push (s!"said later {texts.size}", text))

end Arest
