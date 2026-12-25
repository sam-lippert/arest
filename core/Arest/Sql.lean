import Arest.Unfold
/-! A path as one question to the store. Each step reads the rows it concerns by what is bound already. -/
namespace Arest

/-- What stands for a value in a statement: one given with the question, or one the path says itself. -/
inductive Arg where
  | input (i : Nat)
  | lit (s : String)
  deriving Repr, Inhabited, BEq, Hashable

/-- A statement, what its places `?1`, `?2` … stand for, and how many columns make up each answer. -/
structure Stmt where
  sql : String
  args : Array Arg := #[]
  widths : Array Nat := #[]
  deriving Repr, Inhabited

/-- One `SELECT` as it is made. -/
structure Sel where
  from' : Array String := #[]
  conds : Array String := #[]
  /-- what each variable is, by its parts; `true` where it does not vary with the row -/
  binds : HashMap Nat (Array String × Bool) := {}
  /-- the rows open so far: a table, the key they were found by, their name -/
  rows : List (Nat × List String × String) := []
  /-- which types the values in columns are known to be of -/
  plays : List (Array String × Nat) := []
  deriving Inhabited

structure GSt where
  /-- the types of the variables, those of the steps that were opened too -/
  vars : Array Nat := #[]
  args : Array Arg := #[]
  next : Nat := 1
  /-- how many steps were opened -/
  opened : Nat := 0

abbrev G := StateM GSt

def argRef (x : Arg) : G String := do
  let st ← get
  match st.args.findIdx? (· == x) with
  | some i => return s!"?{i+1}"
  | none => set { st with args := st.args.push x }; return s!"?{st.args.size + 1}"

def freshAlias (p : String) : G String := modifyGet fun st => (s!"{p}{st.next}", { st with next := st.next + 1 })

def numeric (x : String) : String :=
  s!"(CASE WHEN typeof({x})='text' AND ltrim({x},'-') NOT GLOB '*[^0-9.]*' AND {x} NOT GLOB '*.*.*' AND {x} GLOB '*[0-9]*' THEN CAST({x} AS REAL) ELSE {x} END)"

def cmpSql : Cmp → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "=" | .ne => "<>"

/-- The functions a platform's store answers, by name. -/
def calcSql (fn : String) (xs : List String) : Option String :=
  let n := numeric
  let after := fun (unit : String) (sign : String) (a b : String) =>
    -- a date stays a date, and a moment a moment
    s!"(CASE WHEN length({b})=10 AND '{unit}'='days' THEN date({b}, '{sign}'||{a}||' {unit}') ELSE strftime('%Y-%m-%dT%H:%M:%SZ', {b}, '{sign}'||{a}||' {unit}') END)"
  match fn, xs with
  | "plus", [a, b] => some s!"({n a}+{n b})"
  | "minus", [a, b] => some s!"({n a}-{n b})"
  | "times", [a, b] => some s!"({n a}*{n b})"
  | "over", [a, b] => some s!"({n a}*1.0/{n b})"
  | "round", [a, b] => some s!"round({n a},{n b})"
  | "join", [a, b] => some s!"({a}||{b})"
  | "daysAfter", [a, b] => some (after "days" "+" a b)
  | "hoursAfter", [a, b] => some (after "hours" "+" a b)
  | "minutesAfter", [a, b] => some (after "minutes" "+" a b)
  | "secondsAfter", [a, b] => some (after "seconds" "+" a b)
  | "daysBefore", [a, b] => some (after "days" "-" a b)
  | "starts", [a, b] => some s!"(substr({a},1,length({b}))={b})"
  | "ends", [a, b] => some s!"(length({b})=0 OR substr({a},-length({b}))={b})"
  | "contains", [a, b] => some s!"(instr({a},{b})>0)"
  | _, _ => none

def width0 (a : App) (t : Nat) : Nat := (a.m.comps[t]?.map (·.size)).getD 1

def width (a : App) (t : Nat) : Nat := width0 a t

/-- The names of the columns that answer a fact type: its nouns, told apart by number. -/
def factCols (a : App) (f : Nat) : Array String := Id.run do
  let ft := a.s.facts[f]!
  let mut out : Array String := #[]
  for i in [0:ft.players.size] do
    let t := ft.players[i]!
    let cs := (a.m.comps[t]?).getD #[]
    let adj := match ft.readings[0]? with
      | some rd => match rd.order.findIdx? (· == i) with | some j => (rd.adjs[j]!).swap "-" "" | none => ""
      | none => ""
    for n in cs do
      let base := if cs.size == 1 then joinWords [adj, a.s.tname t] else n
      let mut x := base
      let mut k := 2
      while out.any fun y => y.lower == x.lower do x := base ++ toString k; k := k + 1
      out := out.push x
  return out

/-- A term's parts, where they are known. -/
def termSql (n : Nat) (sel : Sel) : Term → G (Option (Array String))
  | .var v => return (sel.binds[v]?).map (·.1)
  | .lit s => do return some (← (splitId n s).mapM fun x => argRef (.lit x))

def isConst (sel : Sel) : Term → Bool
  | .var v => ((sel.binds[v]?).map (·.2)).getD false
  | .lit _ => true

def Sel.cond (s : Sel) (c : String) : Sel := if s.conds.contains c then s else { s with conds := s.conds.push c }

/-- Holds a term to columns: the ones it has must be the same, and a variable without any takes these. -/
def hold (sel : Sel) (t : Term) (cols : Array String) (const nullable : Bool) : G Sel := do
  match ← termSql cols.size sel t with
  | some xs =>
    let mut sel := sel
    for i in [0:cols.size] do sel := sel.cond s!"{cols[i]!}={xs[i]!}"
    return sel
  | none =>
    let .var v := t | return sel
    let sel := { sel with binds := sel.binds.insert v (cols, const) }
    return if nullable then sel.cond s!"{cols[0]!} IS NOT NULL" else sel

def Sel.text (s : Sel) (what : String) : String :=
  "SELECT " ++ what ++ (if s.from'.isEmpty then "" else " FROM " ++ ", ".between s.from'.toList)
    ++ (if s.conds.isEmpty then "" else " WHERE " ++ " AND ".between s.conds.toList)

/-- How soon a step can be taken: the more of it is bound, the sooner. -/
def readiness (a : App) (sel : Sel) (c : Clause) : Nat := Id.run do
  let known := fun (t : Term) => match t with | .lit _ => true | .var v => sel.binds.contains v
  match c with
  | .cmp .eq x y => if known x || known y then 100 else 0
  | .cmp _ x y => if known x && known y then 99 else 0
  | .calc _ args out => if args.all known then 98 else let _ := out; 0
  | .old .. => 0
  | .no locals cs => if ((outerAll cs).filter (!locals.contains ·)).all fun v => sel.binds.contains v then 97 else 0
  | .agg _ _ keys _ _ => if keys.all sel.binds.contains then 40 else 2
  | .fact f args | .row f args =>
    let n := (args.filter known).length
    let opened := match c with | .fact .. => a.opened f | _ => false
    if let .part .. := a.s.facts[f]!.kind then return if known args[0]! then 94 else 1
    if n == args.length then return if opened then 93 else 95
    if n == 0 then return if a.whole[f]! then 3 else if opened then 4 else 5
    -- by its key a row is found at once
    let keyed := match a.m.places[f]! with
      | some p => (List.range args.length).any fun i => known args[i]! && p.roles[i]! == a.m.tables[p.table]!.key
      | none => false
    if a.whole[f]! then 30 + n else if opened then 40 + n else if keyed then 90 else 50 + n

/-- Whether that a value is of a type follows from the roles it plays, in the steps taken or in those to come. -/
def follows (a : App) (rest : List Clause) (sel : Sel) : Clause → Bool
  | .fact f [.var v] => match a.s.facts[f]!.kind with
    | .isA t => (match sel.binds[v]? with | some (xs, _) => sel.plays.any fun (ys, u) => ys == xs && a.s.isSub u t | none => false)
        || rest.any fun
          | .fact g args | .row g args => (match a.s.facts[g]!.kind with
            | .isA u => u != t && args == [.var v] && a.s.isSub u t
            | .part .. => false
            | _ => (args.zip a.s.facts[g]!.players.toList).any fun (x, u) => x == .var v && a.s.isSub u t)
          | _ => false
    | _ => false
  | _ => false

mutual
/-- The ways to take the steps of a path, in the order in which they are ready. -/
partial def steps (a : App) (cs : List Clause) (sel : Sel) : G (List Sel) := do
  if cs.isEmpty then return [sel]
  let mut best := 0
  let mut k := 0
  for (c, i) in cs.zipIdx do
    let r := readiness a sel c + 1
    if r > best then best := r; k := i
  let rest := cs.eraseIdx k
  if follows a rest sel cs[k]! then steps a rest sel else step1 a cs[k]! rest sel

/-- Takes a step, then the rest. One whose facts follow is a test where its values are known, and else each way it is
opened into goes on by itself. -/
partial def step1 (a : App) (c : Clause) (rest : List Clause) (sel : Sel) : G (List Sel) := do
  let .fact f args := c | return ← steps a rest (← take a c sel)
  if let .part t _ := a.s.facts[f]!.kind then
    -- the parts of an instance that is not known: every instance, then its parts
    if let some (Term.var x) := args[0]? then if !sel.binds.contains x && !(rest.contains c) then
      return ← step1 a (.fact a.s.isA[t]! [.var x]) (c :: rest) sel
  let st ← get
  if !a.opened f || (st.opened > 40 && (a.s.facts[f]!.kind matches .said) && !a.kept f) then return ← steps a rest (← take a c sel)
  let (vars, ways) := a.opens f args st.vars
  set { st with vars, opened := st.opened + 1 }
  if let [way] := ways then return ← steps a (way ++ rest) sel
  if args.all fun | .var v => sel.binds.contains v | .lit _ => true then
    let mut tests := []
    for way in ways do
      for x in ← steps a way { binds := sel.binds, rows := sel.rows, plays := sel.plays } do tests := tests ++ [s!"EXISTS ({x.text "1"})"]
    return ← steps a rest (sel.cond (if tests.isEmpty then "0" else "(" ++ " OR ".between tests ++ ")"))
  let mut out := []
  for way in ways do out := out ++ (← steps a (way ++ rest) sel)
  return out

partial def take (a : App) (c : Clause) (sel : Sel) : G Sel := do
  let vars := (← get).vars
  let wide := fun (t : Term) => match t with | .var v => width a vars[v]! | .lit _ => 0
  match c with
  | .fact f args | .row f args =>
    if let .part t i := a.s.facts[f]!.kind then return ← partStep a f t i args sel
    let whole := !a.kept f || (match c with | .fact .. => a.whole[f]! | _ => false)
    let sel ← if whole then viewStep a f args sel else rowStep a f args sel
    -- who plays a role is of its type
    let ps := match a.s.facts[f]!.kind with | .isA t => [t] | _ => a.s.facts[f]!.players.toList
    return (args.zip ps).foldl (fun sel (x, p) => match x with
      | .var v => (match sel.binds[v]? with | some (xs, _) => { sel with plays := (xs, p) :: sel.plays } | none => sel)
      | .lit _ => sel) sel
  -- it is told, and never asked
  | .old .. => return sel.cond "0"
  | .no _ cs =>
    let ways ← steps a cs { binds := sel.binds, rows := sel.rows, plays := sel.plays }
    return ways.foldl (fun sel x => sel.cond s!"NOT EXISTS ({x.text "1"})") sel
  | .cmp op x y =>
    let n := max (wide x) (wide y)
    let n := if n == 0 then 1 else n
    match ← termSql n sel x, ← termSql n sel y with
    | some xs, some ys =>
      match op with
      | .eq => return (xs.zip ys).foldl (fun s (p, q) => s.cond s!"{p}={q}") sel
      | .ne => return sel.cond ("(" ++ " OR ".between ((xs.zip ys).toList.map fun (p, q) => s!"{p}<>{q}") ++ ")")
      | _ => return sel.cond s!"{numeric xs[0]!}{cmpSql op}{numeric ys[0]!}"
    | some xs, none => if op == .eq then hold sel y xs (isConst sel x) false else return sel.cond "0"
    | none, some ys => if op == .eq then hold sel x ys (isConst sel y) false else return sel.cond "0"
    | none, none => return sel.cond "0"
  | .calc fn args out =>
    let mut xs := []
    for t in args do
      match ← termSql 1 sel t with
      | some e => xs := xs ++ [e[0]!]
      | none => return sel.cond "0"
    match calcSql fn xs with
    | none => return sel.cond "0"
    | some e => match out with
      | none => return sel.cond e
      | some t =>
        match ← termSql 1 sel t with
        | some y => return sel.cond s!"{y[0]!}={e}"
        | none =>
          let sel ← hold sel t #[e] (args.all (isConst sel)) false
          return sel.cond s!"{e} IS NOT NULL"
  | .agg op over keys cs out =>
    let fn := fun (e : String) => match op with
      | .count => s!"COUNT(DISTINCT {e})" | .sum => s!"SUM({numeric e})" | .max => s!"MAX({e})" | .min => s!"MIN({e})" | .avg => s!"AVG({numeric e})"
    let joined := fun (xs : List String) => if xs.length == 1 then xs[0]! else "||'.'||".between xs
    let bound := keys.all sel.binds.contains
    -- the group that is asked for, or every group and what is given with the question first
    let start : Sel := if bound then { binds := sel.binds, rows := sel.rows, plays := sel.plays }
      else { binds := sel.binds.fold (fun (h : HashMap Nat (Array String × Bool)) v b => if b.2 then h.insert v b else h) {} }
    let inner ← steps a cs start
    let vars := (← get).vars
    let colsOf := fun (x : Sel) (v : Nat) => match x.binds[v]? with | some (xs, _) => xs.toList | none => (List.range (width a vars[v]!)).map fun _ => "NULL"
    let groups := if bound then [] else keys
    let ks := (List.range ((groups.map fun v => width a vars[v]!).foldl (· + ·) 0)).map fun i => s!"k{i+1}"
    let solutions := op == .count && (match over with | .lit _ => true | _ => false)
    let fn := if solutions then fun _ => "COUNT(*)" else fn
    let plain := (op == .count && !solutions) || op == .max || op == .min
    let src ← match inner, plain with
      | [x], true => do
        let gs := groups.flatMap (colsOf x)
        let e := fn (match over with | .var v => joined (colsOf x v) | .lit _ => "1")
        let cols := (gs.zip ks).map fun (e, k) => s!"{e} AS {k}"
        pure (x.text (", ".between (cols ++ [s!"{e} AS o"])) ++ (if gs.isEmpty then "" else " GROUP BY " ++ ", ".between gs))
      | _, _ => do
        -- each solution once, whichever way it is found
        let locals := (outerAll cs).unique.filter fun v => !keys.contains v
        let y ← freshAlias "s"
        let one := fun (x : Sel) => x.text ("DISTINCT " ++ ", ".between
          (((groups.flatMap (colsOf x)).zip ks |>.map fun (e, k) => s!"{e} AS {k}") ++ ((locals.flatMap (colsOf x)).zipIdx.map fun (e, i) => s!"{e} AS l{i+1}")))
        let e := match over with
          | .var v =>
            let before := (locals.takeWhile (· != v)).foldl (fun n u => n + width a vars[u]!) 0
            fn (joined ((List.range (width a vars[v]!)).map fun i => s!"{y}.l{before+i+1}"))
          | .lit _ => fn "1"
        let gs := ks.map fun k => s!"{y}.{k}"
        let from' := if inner.isEmpty then "SELECT 1 WHERE 0" else " UNION ".between (inner.map one)
        pure (s!"SELECT {", ".between (gs ++ [s!"{e} AS o"])} FROM ({from'}) AS {y}" ++ (if gs.isEmpty then "" else " GROUP BY " ++ ", ".between gs))
    -- without a solution there is no value
    let src := if ks.isEmpty then src ++ " HAVING COUNT(*)>0" else src
    if bound then
      match ← termSql 1 sel out with
      | some y => return sel.cond s!"{y[0]!}=({src})"
      | none => do
        let sel ← hold sel out #[s!"({src})"] false false
        return sel.cond s!"({src}) IS NOT NULL"
    let x ← freshAlias "g"
    let mut sel := { sel with from' := sel.from'.push s!"({src}) AS {x}" }
    let mut n := 0
    for v in groups do
      let w := width a vars[v]!
      let from' := n
      sel ← hold sel (.var v) ((Array.range w).map fun i => s!"{x}.k{from'+i+1}") false false
      n := n + w
    hold sel out #[s!"{x}.o"] false false

/-- The row of a fact that is kept: the same one again, or a new one. -/
partial def rowStep (a : App) (f : Nat) (args : List Term) (sel : Sel) : G Sel := do
  let some p := a.m.places[f]! | return sel.cond "0"
  let tb := a.m.tables[p.table]!
  let col := fun (x : String) (i : Nat) => x ++ "." ++ sqlName tb.cols[i]!.name
  let mut found : Option String := none
  let mut keyExprs : List String := []
  for r in [0:args.length] do
    if p.roles[r]! == tb.key then
      if let some xs ← termSql tb.key.size sel args[r]! then
        keyExprs := xs.toList
        found := (sel.rows.find? fun (t, k, _) => t == p.table && k == xs.toList).map (·.2.2)
  if found.isNone && p.own then
    let mut xs := #[]
    for r in [0:args.length] do
      for c in p.roles[r]! do
        if tb.key.contains c then
          match ← termSql p.roles[r]!.size sel args[r]! with
          | some es => xs := xs.push es[(p.roles[r]!.findIdx? (· == c)).getD 0]!
          | none => pure ()
    if xs.size == tb.key.size then
      keyExprs := xs.toList
      found := (sel.rows.find? fun (t, k, _) => t == p.table && k == xs.toList).map (·.2.2)
  let mut sel := sel
  let x ← match found with
    | some x => pure x
    | none => do
      let x ← freshAlias "t"
      sel := { sel with from' := sel.from'.push s!"{storeName tb.name} AS {x}" }
      pure x
  for r in [0:args.length] do
    let cols := p.roles[r]!
    let nullable := cols.any fun i => !tb.cols[i]!.notNull
    if found.isSome && cols == tb.key then continue
    sel ← hold sel args[r]! (cols.map (col x)) false nullable
  if let some fl := p.flag then sel := sel.cond s!"{col x fl}=1"
  if found.isNone then
    sel := { sel with rows := (p.table, tb.key.toList.map (col x), x) :: sel.rows }
    if !keyExprs.isEmpty then sel := { sel with rows := (p.table, keyExprs, x) :: sel.rows }
  return sel

/-- A fact that is read from what answers its type: a recursion from what is given, or its view. -/
partial def viewStep (a : App) (f : Nat) (args : List Term) (sel : Sel) : G Sel := do
  if a.m.rules[f]!.isEmpty then return sel.cond "0"
  let x ← freshAlias "v"
  let consts := (List.range args.length).filter fun r => isConst sel args[r]!
  let src ← match ← (if a.whole[f]! then recursion a f consts args sel else pure none) with
    | some sql => pure s!"({sql})"
    | none => pure (storeName a.s.facts[f]!.key)
  let mut sel := { sel with from' := sel.from'.push s!"{src} AS {x}" }
  let ns := factCols a f
  let mut n := 0
  for r in [0:args.length] do
    let w := width a a.s.facts[f]!.players[r]!
    let from' := n
    sel ← hold sel args[r]! ((Array.range w).map fun i => s!"{x}.{sqlName ns[from'+i]!}") false false
    n := n + w
  return sel

/-- An instance and a part of its identifier: the parts are columns already. -/
partial def partStep (a : App) (f t i : Nat) (args : List Term) (sel : Sel) : G Sel := do
  let [x, y] := args | return sel
  let r := a.s.root t
  let o := a.s.types[r]!
  let n := width a t
  match ← termSql n sel x with
  | none => return sel.cond "0"
  | some xs =>
    -- which of the columns are the part's
    let types := if o.ref.isEmpty then match o.objectifies with
        | some g => ((match a.m.uniq[g]!.head? with | some (rs, _) => rs | none => List.range a.s.facts[g]!.players.size)).map fun j => a.s.facts[g]!.players[j]!
        | none => []
      else []
    if o.ref.size ≤ 1 && types.isEmpty then hold sel y xs (isConst sel x) false
    else
      let p := a.s.facts[f]!.players[1]!
      let w := width a p
      let before := if types.isEmpty then
          (o.ref.toList.take i).foldl (fun n name => n + (match a.s.types.findIdx? fun u => u.name.lower == name.lower with
            | some u => if u == r then 1 else width a u
            | none => 1)) 0
        else
          -- an object of a fact: its key's players in turn
          let k := (types.findIdx? (· == p)).getD 0
          (types.take k).foldl (fun n u => n + width a u) 0
      hold sel y (xs.extract before (before + w)) (isConst sel x) false

/-- A recursion that starts from what is given. The roles that are given and that the recursive step passes on are
followed first (what is asked about), and the facts are followed among those only. -/
partial def recursion (a : App) (f : Nat) (bnd : List Nat) (args : List Term) (sel : Sel) : G (Option String) := do
  -- the rules, over variables of their own
  let mut rules : List Rule := []
  for i in a.m.rules[f]! do
    let r := a.s.rules[i]!
    let st ← get
    let n := st.vars.size
    set { st with vars := st.vars ++ r.body.vars }
    rules := rules ++ [{ r with args := r.args.map (Term.ren (n + ·)), body := { r.body with clauses := renAll (n + ·) r.body.clauses } }]
  let n := a.s.facts[f]!.players.size
  -- each rule speaks of the fact type once at most, and outside any denial
  let count := fun (r : Rule) => (legsAll r.body.clauses).countP (·.1 == f)
  let top := fun (r : Rule) => r.body.clauses.countP fun | .fact g _ => g == f | _ => false
  if rules.any fun r => count r > 1 || top r != count r then return none
  if (rules.flatMap fun r => legsAll r.body.clauses).any fun (g, _) => g != f && a.whole[g]! && a.stratum[g]! == a.stratum[f]! then return none
  if rules.all fun r => count r == 0 then return none
  let widths := a.s.facts[f]!.players.map (width a)
  let names := fun (rs : List Nat) (p : String) => Id.run do
    let mut out := []
    let mut k := 0
    for r in [0:n] do
      for i in [0:widths[r]!] do
        k := k + 1
        if rs.contains r then out := out ++ [s!"{p}c{k}"]
        let _ := i
    return out
  let all := List.range n
  -- the given roles whose value the recursive step knows before it is taken
  let mg ← freshAlias "m"
  let rc ← freshAlias "r"
  let mut magic : List String := []
  let mut useMagic := !bnd.isEmpty
  if useMagic then
    let mut seed := []
    for r in bnd do
      match ← termSql widths[r]! sel args[r]! with
      | some xs => seed := seed ++ xs.toList
      | none => useMagic := false
    magic := ["SELECT " ++ ", ".between seed]
    for r in rules do
      if count r == 1 then
        let some (Clause.fact _ inner) := (r.body.clauses.find? (fun | .fact g _ => g == f | _ => false)) | continue
        let rest := r.body.clauses.filter fun | .fact g _ => g != f | _ => true
        -- the head's given arguments, from the magic set
        let mut s : Sel := { from' := #[mg] }
        let ns := names bnd (mg ++ ".")
        let mut k := 0
        for g in bnd do
          s ← hold s r.args[g]! ((ns.drop k).take widths[g]!).seq false false
          k := k + widths[g]!
        for x in ← steps a rest s do
          let mut outs := []
          for g in bnd do
            match ← termSql widths[g]! x inner[g]! with
            | some xs => outs := outs ++ xs.toList
            | none => useMagic := false
          magic := magic ++ [x.text (", ".between outs)]
  let mut bodies := []
  let mut bases := []
  if a.kept f && !a.s.facts[f]!.mark.stored then
    let mut s : Sel := {}
    if let some p := a.m.places[f]! then
      let tb := a.m.tables[p.table]!
      s := { from' := #[storeName tb.name] }
      let cols := (p.roles.map fun cs => cs.map fun c => storeName tb.name ++ "." ++ sqlName tb.cols[c]!.name)
      if useMagic then
        s := { s with from' := s.from'.push mg }
        let ns := names bnd (mg ++ ".")
        let mut k := 0
        for g in bnd do
          for c in cols[g]! do s := s.cond s!"{c}={ns[k]!}"; k := k + 1
      bases := [s.text (", ".between cols.flatten.toList)]
  for r in rules do
    let mut s : Sel := {}
    if useMagic then
      s := { from' := #[mg] }
      let ns := names bnd (mg ++ ".")
      let mut k := 0
      for g in bnd do
        s ← hold s r.args[g]! ((ns.drop k).take widths[g]!).seq false false
        k := k + widths[g]!
    let rest := r.body.clauses.filter fun | .fact g _ => g != f | _ => true
    if count r == 1 then
      let some (Clause.fact _ inner) := (r.body.clauses.find? (fun | .fact g _ => g == f | _ => false)) | continue
      s := { s with from' := s.from'.push rc }
      let ns := names all (rc ++ ".")
      let mut k := 0
      for g in all do
        s ← hold s inner[g]! ((ns.drop k).take widths[g]!).seq false false
        k := k + widths[g]!
    for x in ← steps a rest s do
      let mut outs := []
      for g in all do
        match ← termSql widths[g]! x r.args[g]! with
        | some xs => outs := outs ++ xs.toList
        | none => return none
      if count r == 1 then bodies := bodies ++ [x.text (", ".between outs)] else bases := bases ++ [x.text (", ".between outs)]
  let cs := ", ".between (names all "")
  let m := if useMagic then s!"{mg}({", ".between (names bnd "")}) AS ({" UNION ".between magic}), " else ""
  let outs := ", ".between ((names all "").zipIdx.map fun (c, i) => s!"{c} AS {sqlName (factCols a f)[i]!}")
  return some s!"WITH RECURSIVE {m}{rc}({cs}) AS ({" UNION ".between (bases ++ bodies)}) SELECT {outs} FROM {rc}"
end

/-- The facts of a derived fact type as its rules state them. -/
def written (a : App) (f : Nat) : G String := do
  let ft := a.s.facts[f]!
  let vs := List.range ft.players.size
  let ns := factCols a f
  let (vars, ways) := a.opens f (vs.map .var) ft.players
  modify fun st => { st with vars }
  let mut out := []
  for way in ways do
    for sel in ← steps a way {} do
      let cols := vs.flatMap fun v => match sel.binds[v]? with
        | some (xs, _) => xs.toList
        | none => (List.range (width a ft.players[v]!)).map fun _ => "NULL"
      out := out ++ [sel.text ("DISTINCT " ++ ", ".between (cols.zipIdx.map fun (c, i) => s!"{c} AS {sqlName ns[i]!}"))]
  return if out.isEmpty then "SELECT " ++ ", ".between (ns.toList.map fun n => s!"NULL AS {sqlName n}") ++ " WHERE 0" else " UNION ".between out

/-- The statement that answers which values of `outs` solve a path, `told` being given with the question. -/
def ask (a : App) (p : Path) (told outs : List Nat) (limit : Option Nat := none) : Stmt := Id.run do
  let (sqls, st) := (do
    let mut sel : Sel := {}
    let mut i := 0
    for v in told do
      let from' := i
      let xs ← (Array.range (width a p.vars[v]!)).mapM fun k => argRef (.input (from' + k))
      sel := { sel with binds := sel.binds.insert v (xs, true) }
      i := i + xs.size
    return (← steps a p.clauses sel).map fun sel =>
      let cols := outs.flatMap fun v => match sel.binds[v]? with
        | some (xs, _) => xs.toList
        | none => (List.range (width a p.vars[v]!)).map fun _ => "NULL"
      sel.text (if cols.isEmpty then "1" else "DISTINCT " ++ ", ".between cols) : G (List String)).run { vars := p.vars }
  let sql := if sqls.isEmpty then "SELECT 1 WHERE 0" else " UNION ".between sqls.unique
  let sql := match limit with | some n => s!"{sql} LIMIT {n}" | none => sql
  return { sql, args := st.args, widths := (outs.map fun v => width a p.vars[v]!).seq }

/-- The view of a derived fact type: what its rules state, and what is entered besides. -/
def viewSql (a : App) (f : Nat) : String := Id.run do
  let (sql, st) := (do
    if a.whole[f]! then if let some sql ← recursion a f [] [] {} then return sql
    written a f : G String).run {}
  -- what the rules say themselves is written into the view
  let mut s := sql
  for i in (List.range st.args.size).reverse do
    s := s.swap s!"?{i+1}" (match st.args[i]! with
      | .lit x => if canonical x then x else sqlText x
      | .input _ => "NULL")
  return s!"CREATE VIEW {storeName a.s.facts[f]!.key} AS {s}"
where
  canonical (x : String) : Bool :=
    let cs := Text.codes x
    cs.size ≤ 15 && (x == "0" || (cs[0]! != 48 && x.isDigits))

end Arest
