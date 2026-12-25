import Arest.Host
import Arest.Machine
/-! One command is one step: its facts are resolved to rows, what follows is derived, every constraint that a change
concerns is asked, and the step is kept whole or not at all. -/
namespace Arest

instance : Key Fact := ⟨fun x => .ofText (nameOf (numeral x.f :: x.args))⟩

/-- The questions that a change of each fact type puts, as far as they were put before. -/
abbrev Probes := HashMap (Nat × Bool) (Array Probe)

/-- The ranges that a value, or a part of what identifies an instance, is in. -/
structure Limit where
  part : Option Nat := none
  ty : Nat
  text : String
  deontic : Bool := false
  ranges : List Range
  deriving Inhabited

/-- What holds of the values of each type: what is said of it, of its supertypes and of the parts that identify it. -/
def limitsOf (a : App) : Array (List Limit) := Id.run do
  let s := a.s
  let mut own : Array (List Limit) := (Array.range s.types.size).map fun t =>
    let d := s.types[t]!.dtype.lower
    if ["decimal", "integer", "number", "money", "float", "real", "unsigned", "signed", "counter", "double"].any fun k => (d.parts k).length > 1 then
      [{ ty := t, text := s!"The data type of {s.types[t]!.name} is {s.types[t]!.dtype}.", ranges := [{ high := some ("", false) }] }] else []
  for c in s.constraints do
    if let .values t ranges := c.shape then own := own.modify t (· ++ [{ ty := t, text := c.text, deontic := c.deontic, ranges }])
  let whole := (Array.range s.types.size).map fun t => if s.types[t]!.supers.isEmpty then own[t]! else (s.up t).flatMap (own[·]!)
  let mut parts := Array.replicate s.types.size []
  for f in s.facts do
    if let .part t i := f.kind then
      if s.types[t]!.objectifies.isNone && width a t == s.types[t]!.ref.size then
        parts := parts.modify t (· ++ (whole[f.players[1]!]!.map fun l => { l with part := some i }))
  return (Array.range s.types.size).map fun t => whole[t]! ++ (if s.types[t]!.supers.isEmpty then parts[t]! else (s.up t).flatMap (parts[·]!))

structure Live where
  a : App
  v : Vocab
  uses : Uses
  db : Db
  probes : Probes := {}
  /-- what holds of the values of each type -/
  limits : Array (List Limit) := #[]
  /-- the fact types kept in each table -/
  factsIn : Array (List Nat)
  deriving Inhabited

/-- What reads the state before the step. -/
def Live.old (l : Live) : Db := { l.db with old := true }

/-- A sentence that a step breaks, and who breaks it. -/
structure Broken where
  text : String
  who : String := ""
  deriving Inhabited, BEq, Repr

structure Outcome where
  broken : Array Broken := #[]
  warned : Array Broken := #[]
  /-- what the step changed: whether each fact came or went -/
  changes : Array (Bool × Fact) := #[]
  deriving Inhabited

def Outcome.ok (o : Outcome) : Bool := o.broken.isEmpty

structure Row where
  table : Nat
  key : Array String
  before : Option (Array String)
  now : Array String
  gone : Bool := false
  deriving Inhabited

structure StepSt where
  out : Outcome := {}
  /-- changes whose consequences are not yet drawn -/
  queue : Array (Bool × Fact) := #[]
  changed : HashMap Fact Bool := {}
  probes : Probes := {}

abbrev S := StateT StepSt Act

def inputs (l : Live) (f : Nat) (args : List String) : Array String :=
  ((args.zip l.a.s.facts[f]!.players.toList).seq.map fun (x, t) => splitId (width l.a t) x).flatten

/-- Asks a statement with the values told. -/
def answer (db : Db) (st : Stmt) (told : Array String) : Act (Array (List String)) := do
  let args := st.args.map fun | .input i => told[i]?.getD nul | .lit s => s
  let rows ← dbQuery db st.sql args
  if st.widths.isEmpty then return rows.map fun _ => []
  return rows.map fun r => Id.run do
    let mut out := []
    let mut k := 0
    for w in st.widths do
      out := out ++ [joinId (r.extract k (k + w))]
      k := k + w
    return out

/-- Whether a fact holds, entered or derived. -/
def holds (l : Live) (db : Db) (x : Fact) : Act Bool := do
  let ps := l.a.s.facts[x.f]!.players
  let vs := List.range ps.size
  let st := ask l.a { vars := ps, clauses := [.fact x.f (vs.map .var)] } vs [] (some 1)
  return !(← answer db st (inputs l x.f x.args)).isEmpty

/-- One sentence is said once, with those who break it. -/
def addBroken (xs : Array Broken) (b : Broken) : Array Broken :=
  match xs.findIdx? (·.text == b.text) with
  | none => xs.push b
  | some i => xs.modify i fun x =>
    let sorted := fun (who : String) => (who.parts ", ").mergeSort fun a b => !(Text.less b a)
    if b.who == "" || x.who.ends "…" || (x.who.parts "; ").any (sorted · == sorted b.who) then x
    else if (x.who.parts "; ").length ≥ 5 then { x with who := x.who ++ "; …" }
    else { x with who := x.who ++ "; " ++ b.who }

def breaks (b : Broken) : S Unit := modify fun st => { st with out := { st.out with broken := addBroken st.out.broken b } }

def warns (b : Broken) : S Unit := modify fun st => { st with out := { st.out with warned := addBroken st.out.warned b } }

def tell (came : Bool) (x : Fact) : S Unit := modify fun st =>
  { st with queue := st.queue.push (came, x), changed := st.changed.insert x came, out := { st.out with changes := st.out.changes.push (came, x) } }

def sayWho (s : Schema) (types : List Nat) (vals : List String) : String :=
  ", ".between <| (types.zip vals).filterMap fun (t, v) => if v == nul then none else some s!"{s.tname t} '{v}'"

def tableCols (l : Live) (t : Nat) (cols : Array Nat) : String :=
  ", ".between (cols.toList.map fun c => sqlName l.a.m.tables[t]!.cols[c]!.name)

def whereKey (l : Live) (t : Nat) (cols : Array Nat) : String :=
  " AND ".between (cols.toList.map fun c => sqlName l.a.m.tables[t]!.cols[c]!.name ++ "=?")

abbrev Rows := HashMap (Nat × String) Row

def rowOf (l : Live) (rows : Rows) (t : Nat) (key : Array String) : Act Row := do
  match rows[(t, joinId key)]? with
  | some r => return r
  | none =>
    let tb := l.a.m.tables[t]!
    let got ← dbQuery l.db s!"SELECT * FROM {storeName tb.name} WHERE {whereKey l t tb.key}" key
    match got[0]? with
    | some r => return { table := t, key, before := some r, now := r }
    | none =>
      let mut now := Array.replicate tb.cols.size nul
      for i in [0:tb.key.size] do now := now.set! tb.key[i]! key[i]!
      return { table := t, key, before := none, now, gone := true }

/-- Whether an instance plays a role in a fact that is not in its own row. -/
def playsElsewhere (l : Live) (t : Nat) (key : Array String) : Act Bool := do
  let some ty := l.a.m.tables[t]!.type | return false
  for f in [0:l.a.s.facts.size] do
    match l.a.m.places[f]!, l.a.s.facts[f]!.kind with
    | some p, .said | some p, .status _ =>
      for i in [0:p.roles.size] do
        let q := l.a.s.facts[f]!.players[i]!
        if l.a.s.root q == ty || l.a.s.isSub q ty then
          if p.table == t && p.roles[i]! == l.a.m.tables[t]!.key then continue
          let sql := s!"SELECT 1 FROM {storeName l.a.m.tables[p.table]!.name} WHERE {whereKey l p.table p.roles[i]!} LIMIT 1"
          if !(← dbQuery l.db sql key).isEmpty then return true
    | _, _ => pure ()
  return false

def said (l : Live) (f : Nat) (roles : List Nat) : String :=
  match l.a.m.uniq[f]!.find? fun (rs, _) => rs.mergeSort == roles.mergeSort with
  | some (_, t) => t
  | none => "Each fact is said once."

/-- Brings the rows of a table, a fact at a time, to what is said, and writes them. -/
partial def applyFacts (l : Live) (adds dels : Array Fact) : S Unit := do
  let s := l.a.s
  let m := l.a.m
  let mut rows : Rows := {}
  let mut order : Array (Nat × String) := #[]
  let mut events : Array (Bool × Fact) := #[]
  let mut looked : Array (Nat × Array String) := #[]
  let put := fun (rows : Rows) (order : Array (Nat × String)) (r : Row) =>
    let k := (r.table, joinId r.key)
    -- asked before the row is put, so that nothing of the old rows is copied
    let order := if rows.contains k then order else order.push k
    (rows.insert k r, order)
  -- what goes, first
  for x in dels do
    let ft := s.facts[x.f]!
    let some p := m.places[x.f]! | continue
    let tb := m.tables[p.table]!
    let parts := (x.args.zip ft.players.toList).map fun (v, t) => splitId (width l.a t) v
    if p.own then
      let key := tb.key.map fun c => Id.run do
        for r in [0:p.roles.size] do
          if let some i := p.roles[r]!.findIdx? (· == c) then return parts[r]![i]!
        return nul
      let r ← rowOf l rows p.table key
      if r.gone || (List.range p.roles.size).any fun i => (p.roles[i]!.map (r.now[·]!)) != parts[i]! then continue
      -- what is said of the fact as an object goes with it
      for g in l.factsIn[p.table]! do
        if g != x.f then if let some q := m.places[g]! then
          if q.flag.isNone && q.roles.size == 2 then
            let o := if q.roles[0]! == tb.key then 1 else 0
            let vals := q.roles[o]!.map (r.now[·]!)
            if vals[0]! != nul then
              events := events.push (false, { f := g, args := if o == 1 then [joinId key, joinId vals] else [joinId vals, joinId key] })
      let (a, b) := put rows order { r with gone := true }
      rows := a; order := b
      if tb.type.isSome then events := events.push (false, { f := s.isA[tb.type.get!]!, args := [joinId key] })
      events := events.push (false, x)
      for i in [0:ft.players.size] do
        for u in s.up ft.players[i]! do
          if s.root u == u then if let some k := m.tableOf[u]! then looked := looked.push (k, parts[i]!)
    else
      let r0 := (p.roles.findIdx? (· == tb.key)).getD 0
      let r ← rowOf l rows p.table parts[r0]!
      if r.gone then continue
      match p.flag with
      | some fl =>
        if r.now[fl]! == nul then continue
        let (a, b) := put rows order { r with now := r.now.set! fl nul }
        rows := a; order := b
      | none =>
        if p.roles.size < 2 then
          -- the instance itself goes
          let (a, b) := put rows order { r with gone := true }
          rows := a; order := b
        else
          let o := 1 - r0
          if (p.roles[o]!.map (r.now[·]!)) != parts[o]! then continue
          let now := p.roles[o]!.foldl (fun n c => n.set! c nul) r.now
          let (a, b) := put rows order { r with now }
          rows := a; order := b
          for u in s.up ft.players[o]! do
            if s.root u == u then if let some k := m.tableOf[u]! then looked := looked.push (k, parts[o]!)
      events := events.push (false, x)
      looked := looked.push (p.table, parts[r0]!)
  -- then what comes; whoever plays a role is there
  let mut todo := adds.toList
  let mut after : Array Fact := #[]
  let mut toldNew : HashSet Fact := {}
  while !(todo.isEmpty && after.isEmpty) do
    match todo with
    | [] => todo := after.toList; after := #[]
    | x :: rest =>
      todo := rest
      if toldNew.contains x then continue
      toldNew := toldNew.insert x
      let ft := s.facts[x.f]!
      let parts := (x.args.zip ft.players.toList).map fun (v, t) => splitId (width l.a t) v
      if let some j := (List.range parts.length).find? fun j => parts[j]!.size != width l.a ft.players[j]! then
        breaks { text := s!"{s.tname ft.players[j]!} is identified by {" and ".between (m.comps[ft.players[j]!]!).toList}.", who := x.args[j]! }
        continue
      match ft.kind with
      | .said | .status _ | .part .. =>
        for t in ft.players, v in x.args do
          for u in s.up t do if (m.places[s.isA[u]!]!).isSome then after := after.push { f := s.isA[u]!, args := [v] }
      | .isA t => for u in s.up t do if u != t && (m.places[s.isA[u]!]!).isSome then todo := { f := s.isA[u]!, args := x.args } :: todo
      let some p := m.places[x.f]! | continue
      let tb := m.tables[p.table]!
      if p.own then
        let key := tb.key.map fun c => Id.run do
          for r in [0:p.roles.size] do
            if let some i := p.roles[r]!.findIdx? (· == c) then return parts[r]![i]!
          return nul
        let r ← rowOf l rows p.table key
        let mut now := r.now
        for i in [0:p.roles.size] do for c in p.roles[i]!, v in parts[i]! do now := now.set! c v
        if !r.gone then
          if now != r.now then breaks { text := said l x.f ((m.uniq[x.f]!.head?.map (·.1)).getD []), who := sayWho s ft.players.toList x.args }
          continue
        let (a, b) := put rows order { r with now, gone := false }
        rows := a; order := b
        events := events.push (true, x)
        if let some t := tb.type then
          events := events.push (true, { f := s.isA[t]!, args := [joinId key] })
          for mc in s.machines do if mc.type == t then todo := { f := mc.status, args := [joinId key, mc.initial] } :: todo
      else
        let r0 := (p.roles.findIdx? (· == tb.key)).getD 0
        let r ← rowOf l rows p.table parts[r0]!
        let isNew := r.gone
        let r := if isNew && r.before.isSome then { r with now := Id.run do
            let mut now := Array.replicate tb.cols.size nul
            for i in [0:tb.key.size] do now := now.set! tb.key[i]! r.key[i]!
            return now } else r
        let r := { r with gone := false }
        if isNew then if let some t := tb.type then
          if p.flag.isSome || p.roles.size == 2 then events := events.push (true, { f := s.isA[t]!, args := [joinId r.key] })
          for mc in s.machines do
            if mc.type == t && !(adds.any fun y => y.f == mc.status && y.args.head? == some (joinId r.key)) then
              todo := { f := mc.status, args := [joinId r.key, mc.initial] } :: todo
        match p.flag with
        | some fl =>
          if r.now[fl]! != nul then
            let (a, b) := put rows order r; rows := a; order := b
            continue
          let (a, b) := put rows order { r with now := r.now.set! fl "1" }
          rows := a; order := b
          events := events.push (true, x)
          if let .isA t := ft.kind then
            for mc in s.machines do if mc.type == t && t != s.root t then todo := { f := mc.status, args := [joinId r.key, mc.initial] } :: todo
        | none =>
          if p.roles.size < 2 then
            let (a, b) := put rows order r; rows := a; order := b
            if isNew then events := events.push (true, x)
          else
            let o := 1 - r0
            let cols := p.roles[o]!
            let was := cols.map (r.now[·]!)
            if was == parts[o]! then
              let (a, b) := put rows order r; rows := a; order := b
              continue
            if was[0]! != nul then
              breaks { text := said l x.f [r0], who := s!"{s.tname ft.players[r0]!} '{joinId r.key}': {s.tname ft.players[o]!} '{joinId was}', '{joinId parts[o]!}'" }
              continue
            let mut now := r.now
            for c in cols, v in parts[o]! do now := now.set! c v
            let (a, b) := put rows order { r with now }
            rows := a; order := b
            events := events.push (true, x)
  for (t, key) in looked do
    let k := (t, joinId key)
    if !rows.contains k then
      let r ← rowOf l rows t key
      if !r.gone then rows := rows.insert k r; order := order.push k
  let missing := fun (r : Row) => Id.run do
    let tb := m.tables[r.table]!
    return (List.range tb.cols.size).filter fun c => tb.cols[c]!.notNull && r.now[c]! == nul
  -- rows that are whole are written, those that changed a key of theirs taken out first
  let writes := order.map (rows[·]!)
  let altered := fun (r : Row) => match r.before with
    | some b => m.tables[r.table]!.alts.any fun (cs, _) => cs.any fun c => b[c]! != r.now[c]!
    | none => false
  let delete := fun (r : Row) => do
    let _ ← dbQuery l.db s!"DELETE FROM {storeName m.tables[r.table]!.name} WHERE {whereKey l r.table m.tables[r.table]!.key}" r.key
  for r in writes do if r.before.isSome && (r.gone || altered r) then delete r
  let mut half : Array Row := #[]
  for r in writes do
    if r.gone then continue
    if !(missing r).isEmpty then half := half.push r; continue
    let tb := m.tables[r.table]!
    let mut clash := false
    for (cs, texts) in tb.alts do
      if cs.any fun c => r.now[c]! == nul then continue
      if r.before.isSome && !altered r then continue
      let got ← dbQuery l.db s!"SELECT 1 FROM {storeName tb.name} WHERE {whereKey l r.table cs} LIMIT 1" (cs.map (r.now[·]!))
      if !got.isEmpty then
        clash := true
        for t in texts do breaks { text := t, who := ", ".between (cs.toList.map fun c => s!"{tb.cols[c]!.name} '{r.now[c]!}'") }
    if clash then continue
    match r.before with
    | some b =>
      if altered r then
        let _ ← dbQuery l.db s!"INSERT INTO {storeName tb.name} VALUES ({", ".between (r.now.toList.map fun _ => "?")})" r.now
      else
        let cs := (Array.range tb.cols.size).filter fun c => b[c]! != r.now[c]!
        if !cs.isEmpty then
          let _ ← dbQuery l.db s!"UPDATE {storeName tb.name} SET {", ".between (cs.toList.map fun c => sqlName tb.cols[c]!.name ++ "=?")} WHERE {whereKey l r.table tb.key}" (cs.map (r.now[·]!) ++ r.key)
    | none => let _ ← dbQuery l.db s!"INSERT INTO {storeName tb.name} VALUES ({", ".between (r.now.toList.map fun _ => "?")})" r.now
  -- of whom nothing more is said, nothing is left
  let tidy := looked.map fun (t, k) => (t, joinId k)
  for r in writes do
    if r.gone then continue
    let tb := m.tables[r.table]!
    let bare := (List.range tb.cols.size).all fun c => tb.key.contains c || r.now[c]! == nul || (match s.machines.find? fun mc => some mc.type == tb.type with
      | some mc => (match m.places[mc.status]! with | some p => p.roles[1]!.contains c | none => false)
      | none => false)
    let holes := missing r
    if tb.type.isSome && bare && tidy.contains (r.table, joinId r.key) && tb.cols.any (fun c => c.notNull && !(tb.key.any fun k => tb.cols[k]! == c)) then
      if !(← playsElsewhere l r.table r.key) then
        if r.before.isSome && holes.isEmpty then delete r
        else if r.before.isSome then delete r
        events := events.push (false, { f := s.isA[tb.type.get!]!, args := [joinId r.key] })
        continue
    if !holes.isEmpty then
      for f in l.factsIn[r.table]! do
        if let some p := m.places[f]! then
          if p.flag.isNone && p.roles.size == 2 && !p.own then
            let r0 := (p.roles.findIdx? (· == tb.key)).getD 0
            if p.roles[1-r0]!.any holes.contains then
              for (rr, t) in m.must[f]! do if rr == r0 then breaks { text := t, who := s!"{tb.name} '{joinId r.key}'" }
      if p0 : holes = [] then let _ := p0; pure ()
  for (came, x) in events do tell came x

/-- Whether the value of every role is one its type may have. -/
def checkValues (l : Live) (x : Fact) : S Unit := do
  for (t, v) in l.a.s.facts[x.f]!.players.toList.zip x.args do
    for m in l.limits[t]! do
      let v := match m.part with | none => v | some i => ((splitId (width l.a t) v)[i]?).getD ""
      if !m.ranges.any (·.has v) then
        let b : Broken := { text := m.text, who := s!"{l.a.s.tname m.ty} '{v}'" }
        if m.deontic then warns b else breaks b

def probesFor (l : Live) (f : Nat) (came : Bool) : S (Array Probe) := do
  match (← get).probes[(f, came)]? with
  | some ps => return ps
  | none =>
    let ps := allProbes l.a l.uses f came
    modify fun st => { st with probes := st.probes.insert (f, came) ps }
    return ps

/-- The answers of a probe to a change. -/
def runProbe (l : Live) (p : Probe) (told : Array String) : Act (Array (List String)) := do
  let db := if p.before then l.old else l.db
  match p.seed with
  | none => answer db p.main told
  | some s =>
    let seedDb := if p.before then l.db else l.old
    let mut out := #[]
    for row in ← dbQuery seedDb s.sql (s.args.map fun | .input i => told[i]?.getD nul | .lit s => s) do
      out := out ++ (← answer db p.main row)
    return out

/-- Moves the machines that a fact triggers. -/
def trigger (l : Live) (x : Fact) : S Unit := do
  let s := l.a.s
  for m in s.machines do
    let ts := m.transitions.filter (·.trigger == x.f)
    if ts.isEmpty then continue
    let who := x.args[ts[0]!.role]!
    let st := ask l.a { vars := s.facts[m.status]!.players, clauses := [.fact m.status [.var 0, .var 1]] } [0] [1] (some 1)
    let some [now] := (← answer l.db st (splitId (width l.a m.type) who))[0]? | continue
    for t in ts do
      if t.source != now then continue
      let mut open' := true
      for g in t.guards do
        let ps := s.facts[g]!.players
        let some r := places s g m.type | continue
        let q := ask l.a { vars := ps, clauses := [.fact g ((List.range ps.size).map .var)] } [r] [] (some 1)
        if (← answer l.db q (splitId (width l.a m.type) who)).isEmpty then open' := false
      if !open' then continue
      if t.source != t.target then
        applyFacts l #[{ f := m.status, args := [who, t.target] }] #[{ f := m.status, args := [who, now] }]
      break

/-- Draws the consequences of the changes until there are none left, and asks the constraints of them all. -/
partial def settle (l : Live) (events : Array Fact) : S Unit := do
  let s := l.a.s
  for x in events do trigger l x
  let mut i := 0
  while i < (← get).queue.size do
    let (came, x) := (← get).queue[i]!
    i := i + 1
    let ps ← probesFor l x.f came
    let told := inputs l x.f x.args
    for p in ps do
      let .head r := p.goal | continue
      let h := s.rules[r]!.head
      for args in ← runProbe l p told do
        let y : Fact := { f := h, args }
        if args.any (· == nul) then continue
        -- a derived fact came if it holds now and did not, and went if it did and does not
        let now ← holdsDerived y
        let was ← if l.a.s.facts[h]!.mark.stored then storedNow y else holds l l.old y
        if now == was then continue
        if (← get).changed[y]? == some now then continue
        if s.facts[h]!.mark.stored then
          if now then applyFacts l #[y] #[] else applyFacts l #[] #[y]
        else tell now y
        if now then trigger l y
  -- the constraints, once everything is said
  let all := (← get).out.changes
  let mut asked : HashSet Fact := {}
  for (came, x) in all do
    if (← get).changed[x]? != some came || asked.contains x then continue
    asked := asked.insert x
    let told := inputs l x.f x.args
    for p in ← probesFor l x.f came do
      let .denial c d := p.goal | continue
      let con := s.constraints[c]!
      if let some row := (← runProbe l p told)[0]? then
        let b : Broken := { text := con.text, who := sayWho s (p.outs.map (d.vars[·]!)) row }
        if con.deontic then warns b else breaks b
where
  storedNow (y : Fact) : S Bool := do
    let a := { l.a with m := { l.a.m with rules := l.a.m.rules.set! y.f [] } }
    holds { l with a } l.db y
  holdsDerived (y : Fact) : S Bool := do
    if !s.facts[y.f]!.mark.stored then return ← holds l l.db y
    -- by its rules, not by the table that keeps it
    let a := { l.a with s := { l.a.s with facts := l.a.s.facts.modify y.f fun f => { f with mark := { f.mark with stored := false } } }
                        m := { l.a.m with places := l.a.m.places.set! y.f none } }
    holds { l with a } l.db y
  s := l.a.s

/-- Runs a step of a store, which is kept whole or not at all. The store remembers the questions it had to make. -/
def whole {α : Type} [Inhabited α] (l : Live) (run : S α) : Act (Live × Outcome × α) := do
  dbExec l.db "BEGIN IMMEDIATE"
  let (x, st) ← run.run { probes := l.probes }
  dbExec l.db (if st.out.ok then "COMMIT" else "ROLLBACK")
  return ({ l with probes := st.probes }, st.out, x)

/-- One command: facts to say and facts to take back. -/
def step (l : Live) (adds dels : Array Fact) : Act (Live × Outcome) := do
  let (l, o, _) ← whole l do
    let adds' := adds.filter (!dels.contains ·)
    let dels' := dels.filter (!adds.contains ·)
    for x in adds' do
      let f := l.a.s.facts[x.f]!
      if f.mark.derived && !f.mark.entered then
        let r := (l.a.m.rules[x.f]!.head?.map fun r => l.a.s.rules[r]!.text).getD f.key
        breaks { text := r, who := sayFact l.a.s x ++ " is derived" }
      else checkValues l x
    if (← get).out.broken.isEmpty then applyFacts l adds' dels'
    if (← get).out.broken.isEmpty then settle l adds'
  return (l, o)

end Arest
