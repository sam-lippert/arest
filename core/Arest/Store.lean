import Arest.Step
import Arest.Pack
import Arest.Defs

/-! An app is one file: its tables, and in the cell `DEFS` the definitions that its readings compile to. -/
namespace Arest

/-- The metamodel, which is in the program and not in the app. -/
def metamodel : Array Sentence := Scan.sentences "metamodel" (include_str "../library/metamodel.md")

/-- Readings that an app has when it speaks of what they are about. -/
def chapters : List (String × String) := [
  ("User", include_str "../library/users.md"),
  ("Organization", include_str "../library/organizations.md")]

/-- What the metamodel's readings compile to. -/
def metaSt : St := { ((readSentences metamodel).run { emptySt with inMeta := true }).2 with inMeta := false }

/-- Reads sentences beside those that were read, and once more those that were not. -/
def readOn (st : St) (app : Array Sentence) : St :=
  let speaks := fun (w : String) => (match st.v.names[w]? with | some t => !st.s.types[t]!.isMeta | none => false) || app.any fun sn => sn.toks.any (· == .w w)
  let new := chapters.filter fun (w, _) => !st.chapters.contains w && speaks w && speaks "User"
  let shared := new.foldl (fun acc (w, t) => acc ++ Scan.sentences w t) #[]
  let again := st.s.unread.map (·.1)
  ((readSentences (shared ++ again ++ app)).run { st with s := { st.s with unread := #[] }, chapters := st.chapters ++ new.map (·.1) }).2

/-- What the readings of a package compile to. -/
def readAll (texts : Array (String × String)) : St := readOn metaSt (sentencesOf texts)

/-- The views the app shows: what follows and is not kept. A kind that is defined is a condition, not a view. -/
def views (a : App) : List Nat := (List.range a.s.facts.size).filter fun f =>
  let ft := a.s.facts[f]!
  a.m.used[f]! && !(a.m.rules[f]!).isEmpty && !ft.mark.stored
    && (a.whole[f]! || match ft.kind with | .said => true | _ => false)

/-- The views that only the program asks. -/
def hidden (a : App) (f : Nat) : Bool := ((a.s.facts[f]!.key.parts "ViaTraversals").length > 1) || a.s.facts[f]!.kind != .said

/-- The app as a question to the whole store sees it: what has a view is read from it and not written out, so that a
view is as long as its rules and no longer. -/
def App.byViews (a : App) : App := { a with whole := (views a).foldl (fun w f => w.set! f true) a.whole }

def ddl (a : App) : Array String :=
  let order := (views a).mergeSort fun f g => a.stratum[f]! ≤ a.stratum[g]!
  let v := a.byViews
  (a.m.tables.map Table.ddl).flatten ++ (order.map (viewSql v)).seq

/-- A store under a schema. -/
def liveOf (st : St) (a : App) (db : Db) : Live := Id.run do
  let mut factsIn : Array (List Nat) := Array.replicate a.m.tables.size []
  for f in [0:a.s.facts.size] do
    if let some p := a.m.places[f]! then
      match a.s.facts[f]!.kind with
      | .isA _ => pure ()
      | _ => factsIn := factsIn.modify p.table (· ++ [f])
  return { a, limits := limitsOf a, v := st.v, uses := buildUses a, db, factsIn }

/-- What the definitions of a store say, if it has any of its own. -/
def definitionsIn (db : Db) : Act (Option St) := do
  let rows ← dbQuery db "SELECT name, contents FROM \"\x01DEFS\" ORDER BY place" #[]
  if rows.isEmpty then return none
  -- some at a time, for a language may not take a call with any number of arguments
  let mut ds : Array (String × Ob) := #[]
  let mut i := 0
  while i < rows.size do
    let some' := rows.extract i (i + 500)
    let xs ← Host.object ("S(" ++ ",".between (some'.toList.map (·[1]!)) ++ ")")
    ds := ds ++ (some'.toList.zip xs.items).seq.map fun (r, x) => (r[0]!, x)
    i := i + 500
  return some (Def.installed metaSt ds)

def keepDefinitions (db : Db) (st : St) : Act Unit := do
  dbExec db "DELETE FROM \"\x01DEFS\""
  for (n, x) in Def.all metaSt st do
    let _ ← dbQuery db "INSERT INTO \"\x01DEFS\" (name, contents) VALUES (?,?)" #[n, Def.toText x]

/-- A store under what its readings compile to. -/
def liveBy (st : St) (db : Db) : Live := let st := finished st; liveOf st (buildApp st.s) db

/-! ### Readings

New readings are a command as any other: the schema they come to is admitted, the tables that differ are made again out
of the facts they held, every constraint that is new is asked of all there is, and the step is kept whole or not. -/

/-- Asks constraints of the whole store. -/
def askAll (l : Live) (cs : List Constraint) : S Unit := do
  let s := l.a.s
  let v := l.a.byViews
  for c in cs do
    if let .values t _ := c.shape then
      for f in [0:s.facts.size] do
        let some p := l.a.m.places[f]! | continue
        if s.facts[f]!.kind != .said then continue
        for (q, i) in s.facts[f]!.players.zipIdx do
          if l.limits[q]!.any (·.ty == t) then
            let tb := l.a.m.tables[p.table]!
            let cols := p.roles[i]!.toList.map fun c => sqlName tb.cols[c]!.name
            for r in ← dbQuery l.db s!"SELECT DISTINCT {", ".between cols} FROM {storeName tb.name} WHERE {cols.head!} IS NOT NULL" #[] do
              checkValues l { f := s.isA[q]!, args := [joinId r] }
    if structural l.a c then continue
    for d in c.denials do
      -- what may not change is asked when it changes
      if d.clauses.any fun | .old .. => true | _ => false then continue
      let outs := ((outerAll d.clauses).unique.filter fun v => !(made d.clauses).contains v).take 4
      for row in ← answer l.db (ask v d [] outs (some 3)) #[] do
        let b : Broken := { text := c.text, who := sayWho s (outs.map (d.vars[·]!)) row }
        if c.deontic then warns b else breaks b

/-- What the rules of a kept derived fact type state now. -/
def stated (l : Live) (f : Nat) : Act (Array Fact) := do
  let v := l.a.byViews
  let facts := l.a.s.facts.modify f fun x => { x with mark := { x.mark with stored := false } }
  let a : App := { v with s := { l.a.s with facts }, m := { l.a.m with places := l.a.m.places.set! f none } }
  let ps := l.a.s.facts[f]!.players
  let vs := List.range ps.size
  return (← answer l.db (ask a { vars := ps, clauses := [.fact f (vs.map .var)] } [] vs) #[]).map fun args => { f, args }

/-- Every fact of a type that is kept, as it is kept. -/
def keptFacts (l : Live) (f : Nat) : Act (Array Fact) := do
  let some p := l.a.m.places[f]! | return #[]
  let tb := l.a.m.tables[p.table]!
  let cols := p.roles.toList.map fun cs => cs.toList.map fun c => sqlName tb.cols[c]!.name
  let need := match p.flag with | some c => [s!"{sqlName tb.cols[c]!.name}=1"] | none => []
  let need := need ++ (p.roles.toList.flatMap fun cs => (cs.toList.filter fun c => !tb.cols[c]!.notNull).map fun c => sqlName tb.cols[c]!.name ++ " IS NOT NULL")
  let sql := s!"SELECT {", ".between cols.flatten} FROM {storeName tb.name}" ++ (if need.isEmpty then "" else " WHERE " ++ " AND ".between need)
  let rows ← answer l.db { sql, widths := (cols.map List.length).seq } #[]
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
  let v := l.a.byViews
  let moving := (s.machines.toList.flatMap fun m => m.transitions.toList.map (·.trigger)).unique.filter fun f => s.facts[f]!.mark.derived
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
      for args in ← answer l.db (ask v { vars := s.facts[f]!.players, clauses := [.fact f (vs.map .var)] } [] vs) #[] do
        let x : Fact := { f, args }
        if !seen.contains x then
          seen := seen.insert x; going := true
          trigger l x
  askAll l ask'

structure Compiled where
  live : Live
  outcome : Outcome
  st : St

def refusal (a : App) : Array Broken :=
  ((inadmissible a).map fun (t, f, w) => { text := t, who := a.s.facts[f]!.text a.s ++ " " ++ w }).seq

/-- The tables and the views of a new store, and the facts its readings say. -/
def lay (l : Live) (said : Array Fact) : S Unit := do
  dbExec l.db "CREATE TABLE \"\x01DEFS\" (place INTEGER PRIMARY KEY, name, contents)"
  for sql in ddl l.a do
    dbExec l.db sql
  load l said #[] (l.a.s.constraints.toList.filter mine)

/-- Compiles readings into a new store: its tables, its views, and the facts the readings say. -/
def compileTo (texts : Array (String × String)) (path : String) : Act Compiled := do
  let read := readAll texts
  Host.close path true
  let db : Db := { path }
  dbExec db "PRAGMA page_size=1024"
  dbExec db "PRAGMA journal_mode=WAL"
  dbExec db "PRAGMA synchronous=NORMAL"
  let st := finished read
  let live := liveOf st (buildApp st.s) db
  let bad := refusal live.a
  if !bad.isEmpty then return { live, st, outcome := { broken := bad } }
  let (live, outcome, _) ← whole live do
    lay live st.s.said
    keepDefinitions db read
  return { live, outcome := { outcome with changes := #[] }, st }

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
  for sql in ddl a do if sql.starts "CREATE VIEW" then dbExec l.db sql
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
abbrev World := HashMap String Live

/-- A store under the schema of the one it is in. -/
def inherit' (l : Live) (cell : String) : Live := { l with db := { l.db with cell } }

/-- The names of the cells that a store has. -/
def cellsOf (db : Db) : Act (Array String) := do
  if (← dbQuery db "SELECT 1 FROM sqlite_master WHERE name='\x01CELLS'" #[]).isEmpty then return #[]
  return (← dbQuery db "SELECT name FROM \"\x01CELLS\" ORDER BY name" #[]).map (·[0]!)

def stepsOf (place : String) : List String := (place.parts "/").filter (· != "")
def placeOf (names : List String) : String := String.join (names.map (· ++ "/"))

/-- The store at a place, where there is one, and the world in which it is found at once. -/
def World.find (w : World) (place : String) : Act (World × Option Live) := do
  let some top := w[""]? | Host.fail "there is no app"
  let mut w := w
  let mut l := top
  let mut at' := ""
  for name in stepsOf place do
    let next := at' ++ name ++ "/"
    match w[next]? with
    | some k => l := k
    | none =>
      if !(← cellsOf l.db).contains name then return (w, none)
      let k := inherit' l next
      l := match ← definitionsIn k.db with
        | none => k
        | some st => liveBy st k.db
      w := w.insert next l
    at' := next
  return (w, some l)

/-- Makes a cell in a store: a store of its own, which has the readings of the one it is in until it is given others. -/
def makeCell (l : Live) (name : String) : Act Outcome := do
  if name == "" || (Text.codes name).any (fun c => c == 47 || c < 32) then return { broken := #[{ text := s!"'{name}' is not a name for a cell." }] }
  if (← cellsOf l.db).contains name then return { broken := #[{ text := s!"There is a cell '{name}' already." }] }
  let (_, o, _) ← whole l do
    dbExec l.db "CREATE TABLE IF NOT EXISTS \"\x01CELLS\" (name PRIMARY KEY) WITHOUT ROWID"
    let _ ← dbQuery l.db "INSERT INTO \"\x01CELLS\" VALUES (?)" #[name]
    lay (inherit' l (l.db.cell ++ name ++ "/")) l.a.s.said
  return o

/-- Whether there is a file at a path. -/
def isThere (path : String) : Act Bool := do
  let ps := (path.swap "\\" "/").parts "/"
  let up := if ps.length > 1 then "/".between ps.dropLast else "."
  return ((← Host.folder up).getD #[]).any fun (n, _) => some n == ps.getLast?

/-- The app of a store. -/
def openApp (path : String) : Act World := do
  if !(← isThere path) then Host.fail s!"there is no app at {path}"
  let db : Db := { path }
  dbExec db "PRAGMA synchronous=NORMAL"
  let some st ← definitionsIn db | Host.fail s!"there are no definitions in {path}"
  return ({} : World).insert "" (liveBy st db)

/-- Brings a store, and every cell in it that has no readings of its own, to another schema. -/
partial def moveAll (l l' : Live) (olds st : St) : S (List (String × Live)) := do
  migrate l l' olds st
  let mut out := [(l.db.cell, l')]
  for c in ← cellsOf l.db do
    let k := inherit' l (l.db.cell ++ c ++ "/")
    if (← dbQuery k.db "SELECT 1 FROM \"\x01DEFS\" LIMIT 1" #[]).isEmpty then out := out ++ (← moveAll k (inherit' l' k.db.cell) olds st)
  return out

/-- Gives a store other readings, and with it every cell that has no readings of its own. -/
def World.reread (w : World) (place : String) (read : St) : Act (World × Outcome) := do
  let (w, some l) ← w.find place | return (w, { broken := #[{ text := s!"There is no cell '{place}'." }] })
  let olds : St := { emptySt with s := l.a.s, v := l.v }
  let st := finished read
  let before := olds.s.unread.map fun (s, _) => s.text
  let bad := st.s.unread.filter fun (s, _) => !before.contains s.text
  if !bad.isEmpty then return (w, { broken := bad.map fun (s, why) => { text := s.text, who := why } })
  let a := buildApp st.s
  let bad := refusal a
  if !bad.isEmpty then return (w, { broken := bad })
  let l' := liveOf st a l.db
  let (_, o, news) ← whole { l with probes := {} } do
    let news ← moveAll l l' olds st
    keepDefinitions l.db read
    return news
  return (if o.ok then news.foldl (fun w (c, x) => w.insert c x) w else w, { o with changes := #[] })

/-- Adds readings to a running store. A cell that had none of its own then has those of the store it is in, and these. -/
def World.readMore (w : World) (place : String) (text : String) : Act (World × Outcome) := do
  let (w, some l) ← w.find place | return (w, { broken := #[{ text := s!"There is no cell '{place}'." }] })
  let mut at' := stepsOf place
  let mut st ← definitionsIn l.db
  for _ in stepsOf place do
    if st.isNone then
      at' := at'.dropLast
      st ← definitionsIn { l.db with cell := placeOf at' }
  let some there := st | return (w, { broken := #[{ text := "There are no definitions." }] })
  w.reread place (readOn there (Scan.sentences "said later" text))

end Arest
