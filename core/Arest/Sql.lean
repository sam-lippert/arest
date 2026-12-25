import Arest.Unfold
/-! A path as one question to the store. Each step reads the rows it concerns by what is bound already. -/
namespace Arest
open Std (HashMap)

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
  deriving Inhabited

structure GSt where
  args : Array Arg := #[]
  next : Nat := 1
  ctes : Array String := #[]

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
      | some rd => match rd.order.findIdx? (· == i) with | some j => (rd.adjs[j]!).replace "-" "" | none => ""
      | none => ""
    for n in cs do
      let base := if cs.size == 1 then joinWords [adj, a.s.tname t] else n
      let mut x := base
      let mut k := 2
      while out.any fun y => y.toLower == x.toLower do x := base ++ toString k; k := k + 1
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
  "SELECT " ++ what ++ (if s.from'.isEmpty then "" else " FROM " ++ ", ".intercalate s.from'.toList)
    ++ (if s.conds.isEmpty then "" else " WHERE " ++ " AND ".intercalate s.conds.toList)

/-- How soon a step can be taken: the more of it is bound, the sooner. -/
def readiness (a : App) (sel : Sel) (c : Clause) : Nat :=
  let known := fun (t : Term) => match t with | .lit _ => true | .var v => sel.binds.contains v
  match c with
  | .cmp .eq x y => if known x || known y then 100 else 0
  | .cmp _ x y => if known x && known y then 99 else 0
  | .calc _ args out => if args.all known then 98 else let _ := out; 0
  | .no locals cs => if ((outerAll cs).filter (!locals.contains ·)).all fun v => sel.binds.contains v then 97 else 0
  | .agg _ _ keys _ _ => if keys.all sel.binds.contains then 40 else 2
  | .fact f args =>
    let n := (args.filter known).length
    if n == args.length then 95
    else if n == 0 then (match a.s.facts[f]!.kind with | .part .. => 1 | _ => if a.whole[f]! then 3 else 5)
    else
      -- by its key a row is found at once
      let keyed := match a.m.places[f]! with
        | some p => (List.range args.length).any fun i => known args[i]! && p.roles[i]! == a.m.tables[p.table]!.key
        | none => false
      match a.s.facts[f]!.kind with
      | .part .. => 94
      | _ => if a.whole[f]! then 30 + n else if keyed then 90 else 50 + n

mutual
/-- Takes the steps of a path in the order in which they are ready. -/
partial def steps (a : App) (vars : Array Nat) (cs : List Clause) (sel : Sel) : G Sel := do
  match cs with
  | [] => return sel
  | _ =>
    let mut best := 0
    let mut k := 0
    for (c, i) in cs.zipIdx do
      let r := readiness a sel c + 1
      if r > best then best := r; k := i
    let sel ← take a vars cs[k]! sel
    steps a vars (cs.eraseIdx k) sel

partial def take (a : App) (vars : Array Nat) (c : Clause) (sel : Sel) : G Sel := do
  let wide := fun (t : Term) => match t with | .var v => width a vars[v]! | .lit _ => 0
  match c with
  | .fact f args =>
    match a.s.facts[f]!.kind with
    | .part t i => return ← partStep a vars f t i args sel
    | _ => pure ()
    let whole := a.whole[f]!
    match (if whole then none else a.m.places[f]!) with
    | some p =>
      -- the same row again, or a new one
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
          sel := { sel with from' := sel.from'.push s!"{sqlName tb.name} AS {x}" }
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
    | none =>
      let x ← freshAlias "v"
      let ws := a.s.facts[f]!.players.map (width a)
      let mut cols : Array (Array String) := #[]
      let mut n := 0
      let ns := factCols a f
      for w in ws do
        cols := cols.push ((Array.range w).map fun i => s!"{x}.{sqlName ns[n+i]!}")
        n := n + w
      -- what is given with the question goes into the recursion
      let consts := (List.range args.length).filter fun r => isConst sel args[r]!
      let src ← source a f consts args sel
      let mut sel := { sel with from' := sel.from'.push s!"{src} AS {x}" }
      for r in [0:args.length] do sel ← hold sel args[r]! cols[r]! false false
      return sel
  | .no _ cs =>
    let inner ← steps a vars cs { binds := sel.binds, rows := sel.rows }
    return sel.cond s!"NOT EXISTS ({inner.text "1"})"
  | .cmp op x y =>
    let n := max (wide x) (wide y)
    let n := if n == 0 then 1 else n
    match ← termSql n sel x, ← termSql n sel y with
    | some xs, some ys =>
      match op with
      | .eq => return (xs.zip ys).foldl (fun s (p, q) => s.cond s!"{p}={q}") sel
      | .ne => return sel.cond ("(" ++ " OR ".intercalate ((xs.zip ys).toList.map fun (p, q) => s!"{p}<>{q}") ++ ")")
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
    let locals := ((outerAll cs).eraseDups).filter fun v => !keys.contains v
    let plain := op == .count || op == .max || op == .min
    let overSql := fun (inner : Sel) => match over with
      | .var v => match inner.binds[v]? with
        | some (xs, _) => if xs.size == 1 then xs[0]! else "||'.'||".intercalate xs.toList
        | none => "NULL"
      | .lit _ => "1"
    if keys.all sel.binds.contains then
      -- the group that is asked for; without a solution there is none
      let inner ← steps a vars cs { binds := sel.binds, rows := sel.rows }
      let e ← if plain then pure s!"({inner.text (fn (overSql inner))} HAVING COUNT(*)>0)" else do
        let vs := locals.filter inner.binds.contains
        let x ← freshAlias "s"
        let names := vs.flatMap fun v => (inner.binds[v]!.1).toList
        let k := (match over with | .var v => (vs.takeWhile (· != v)).foldl (fun n u => n + inner.binds[u]!.1.size) 0 | _ => 0)
        let cols := names.zipIdx.map fun (e, i) => s!"{e} AS k{i+1}"
        pure s!"(SELECT {fn s!"{x}.k{k+1}"} FROM ({inner.text ("DISTINCT " ++ ", ".intercalate cols)}) AS {x} HAVING COUNT(*)>0)"
      match ← termSql 1 sel out with
      | some y => return sel.cond s!"{y[0]!}={e}"
      | none => do
        let sel ← hold sel out #[e] false false
        return sel.cond s!"{e} IS NOT NULL"
    else
      -- every group, and what is given with the question first
      let consts := sel.binds.fold (fun (h : HashMap Nat (Array String × Bool)) v b => if b.2 then h.insert v b else h) {}
      let inner ← steps a vars cs { binds := consts }
      let x ← freshAlias "g"
      let mut cols : List String := []
      let mut groups : List String := []
      let mut outs : List (Nat × Array String) := []
      let mut n := 0
      for v in keys do
        let xs := ((inner.binds[v]?).map (·.1)).getD #["NULL"]
        let mut mine := #[]
        for e in xs do
          n := n + 1
          cols := cols ++ [s!"{e} AS k{n}"]; groups := groups ++ [e]; mine := mine.push s!"{x}.k{n}"
        outs := outs ++ [(v, mine)]
      let src ← if plain then
          pure s!"({inner.text (", ".intercalate (cols ++ [s!"{fn (overSql inner)} AS o"]))}{if groups.isEmpty then " HAVING COUNT(*)>0" else " GROUP BY " ++ ", ".intercalate groups})"
        else do
          let y ← freshAlias "s"
          let vs := locals.filter inner.binds.contains
          let names := vs.flatMap fun v => (inner.binds[v]!.1).toList
          let k := (match over with | .var v => (vs.takeWhile (· != v)).foldl (fun n u => n + inner.binds[u]!.1.size) 0 | _ => 0)
          let more := names.zipIdx.map fun (e, i) => s!"{e} AS l{i+1}"
          let ks := (List.range n).map fun i => s!"{y}.k{i+1}"
          pure s!"(SELECT {", ".intercalate (ks ++ [s!"{fn s!"{y}.l{k+1}"} AS o"])} FROM ({inner.text ("DISTINCT " ++ ", ".intercalate (cols ++ more))}) AS {y}{if ks.isEmpty then " HAVING COUNT(*)>0" else " GROUP BY " ++ ", ".intercalate ks})"
      let mut sel := { sel with from' := sel.from'.push s!"{src} AS {x}" }
      for (v, mine) in outs do sel ← hold sel (.var v) mine false false
      hold sel out #[s!"{x}.o"] false false

/-- An instance and a part of its identifier: the parts are columns already. -/
partial def partStep (a : App) (vars : Array Nat) (f t i : Nat) (args : List Term) (sel : Sel) : G Sel := do
  let [x, y] := args | return sel
  let _ := f
  let r := a.s.root t
  let o := a.s.types[r]!
  let n := width a t
  match ← termSql n sel x with
  | none =>
    -- every instance, then its parts
    let sel ← steps a vars [.fact a.s.isA[t]! [x]] sel
    if (← termSql n sel x).isNone then return sel.cond "0"
    partStep a vars f t i args sel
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
          (o.ref.toList.take i).foldl (fun n name => n + (match a.s.types.findIdx? fun u => u.name.toLower == name.toLower with
            | some u => if u == r then 1 else width a u
            | none => 1)) 0
        else
          -- an object of a fact: its key's players in turn
          let k := (types.findIdx? (· == p)).getD 0
          (types.take k).foldl (fun n u => n + width a u) 0
      hold sel y (xs.extract before (before + w)) (isConst sel x) false

/-- What a derived fact type is answered from: a recursion from what is given, its view, or its rules written out. -/
partial def source (a : App) (f : Nat) (consts : List Nat) (args : List Term) (sel : Sel) : G String := do
  if a.whole[f]! then
    match ← recursion a f consts args sel with
    | some sql => return s!"({sql})"
    | none => return sqlName a.s.facts[f]!.key
  return s!"({← written a f})"

/-- The facts of a derived fact type as its rules state them. -/
partial def written (a : App) (f : Nat) : G String := do
  let ft := a.s.facts[f]!
  let vs := List.range ft.players.size
  let ns := factCols a f
  let mut out := []
  for q in ways { a with whole := a.whole.set! f false } { vars := ft.players, clauses := [.fact f (vs.map .var)] } vs do
    let sel ← steps a q.vars q.clauses {}
    let cols := vs.flatMap fun v => match sel.binds[v]? with
      | some (xs, _) => xs.toList
      | none => (List.range (width a ft.players[v]!)).map fun _ => "NULL"
    out := out ++ [sel.text ("DISTINCT " ++ ", ".intercalate (cols.zipIdx.map fun (c, i) => s!"{c} AS {sqlName ns[i]!}"))]
  return if out.isEmpty then "SELECT " ++ ", ".intercalate (ns.toList.map fun n => s!"NULL AS {sqlName n}") ++ " WHERE 0" else " UNION ".intercalate out

/-- A recursion that starts from what is given. The roles that are given and that the recursive step passes on are
followed first (what is asked about), and the facts are followed among those only. -/
partial def recursion (a : App) (f : Nat) (bnd : List Nat) (args : List Term) (sel : Sel) : G (Option String) := do
  -- the bodies over what is kept
  let rules := a.m.rules[f]!.flatMap fun i =>
    let r := a.s.rules[i]!
    (ways a r.body (r.args.flatMap Term.vars)).map fun b => { r with body := b }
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
    magic := ["SELECT " ++ ", ".intercalate seed]
    for r in rules do
      if count r == 1 then
        let some (Clause.fact _ inner) := (r.body.clauses.find? (fun | .fact g _ => g == f | _ => false)) | continue
        let rest := r.body.clauses.filter fun | .fact g _ => g != f | _ => true
        -- the head's given arguments, from the magic set
        let mut s : Sel := { from' := #[mg] }
        let ns := names bnd (mg ++ ".")
        let mut k := 0
        for g in bnd do
          s ← hold s r.args[g]! ((ns.drop k).take widths[g]!).toArray false false
          k := k + widths[g]!
        s ← steps a r.body.vars rest s
        let mut outs := []
        for g in bnd do
          match ← termSql widths[g]! s inner[g]! with
          | some xs => outs := outs ++ xs.toList
          | none => useMagic := false
        magic := magic ++ [s.text (", ".intercalate outs)]
  let mut bodies := []
  let mut bases := []
  if a.kept f && !a.s.facts[f]!.mark.stored then
    let mut s : Sel := {}
    if let some p := a.m.places[f]! then
      let tb := a.m.tables[p.table]!
      s := { from' := #[sqlName tb.name] }
      let cols := (p.roles.map fun cs => cs.map fun c => sqlName tb.name ++ "." ++ sqlName tb.cols[c]!.name)
      if useMagic then
        s := { s with from' := s.from'.push mg }
        let ns := names bnd (mg ++ ".")
        let mut k := 0
        for g in bnd do
          for c in cols[g]! do s := s.cond s!"{c}={ns[k]!}"; k := k + 1
      bases := [s.text (", ".intercalate cols.flatten.toList)]
  for r in rules do
    let mut s : Sel := {}
    if useMagic then
      s := { from' := #[mg] }
      let ns := names bnd (mg ++ ".")
      let mut k := 0
      for g in bnd do
        s ← hold s r.args[g]! ((ns.drop k).take widths[g]!).toArray false false
        k := k + widths[g]!
    let rest := r.body.clauses.filter fun | .fact g _ => g != f | _ => true
    if count r == 1 then
      let some (Clause.fact _ inner) := (r.body.clauses.find? (fun | .fact g _ => g == f | _ => false)) | continue
      s := { s with from' := s.from'.push rc }
      let ns := names all (rc ++ ".")
      let mut k := 0
      for g in all do
        s ← hold s inner[g]! ((ns.drop k).take widths[g]!).toArray false false
        k := k + widths[g]!
    s ← steps a r.body.vars rest s
    let mut outs := []
    for g in all do
      match ← termSql widths[g]! s r.args[g]! with
      | some xs => outs := outs ++ xs.toList
      | none => return none
    if count r == 1 then bodies := bodies ++ [s.text (", ".intercalate outs)] else bases := bases ++ [s.text (", ".intercalate outs)]
  let cs := ", ".intercalate (names all "")
  let m := if useMagic then s!"{mg}({", ".intercalate (names bnd "")}) AS ({" UNION ".intercalate magic}), " else ""
  let outs := ", ".intercalate ((names all "").zipIdx.map fun (c, i) => s!"{c} AS {sqlName (factCols a f)[i]!}")
  return some s!"WITH RECURSIVE {m}{rc}({cs}) AS ({" UNION ".intercalate (bases ++ bodies)}) SELECT {outs} FROM {rc}"
end

/-- The statement that answers which values of `outs` solve one of the ways, `told` being given with the question. -/
def askWays (a : App) (qs : List Path) (vars : Array Nat) (told outs : List Nat) (limit : Option Nat := none) : Stmt := Id.run do
  let one := fun (q : Path) => (do
    let mut sel : Sel := {}
    let mut i := 0
    for v in told do
      let w := width a vars[v]!
      let xs ← (Array.range w).mapM fun k => argRef (.input (i + k))
      sel := { sel with binds := sel.binds.insert v (xs, true) }
      i := i + w
    sel ← steps a q.vars q.clauses sel
    let cols := outs.flatMap fun v => match sel.binds[v]? with
      | some (xs, _) => xs.toList
      | none => (List.range (width a vars[v]!)).map fun _ => "NULL"
    return sel.text (if cols.isEmpty then "1" else "DISTINCT " ++ ", ".intercalate cols) : G String)
  let (sqls, st) := (qs.mapM one).run {}
  let sql := if sqls.isEmpty then "SELECT 1 WHERE 0" else " UNION ".intercalate sqls
  let sql := match limit with | some n => s!"{sql} LIMIT {n}" | none => sql
  return { sql, args := st.args, widths := (outs.map fun v => width a vars[v]!).toArray }

/-- The statement that answers which values of `outs` solve a path. -/
def ask (a : App) (p : Path) (told outs : List Nat) (limit : Option Nat := none) : Stmt :=
  askWays a (ways a p (told ++ outs)) p.vars told outs limit

/-- The view of a derived fact type: what its rules state, and what is entered besides. -/
def viewSql (a : App) (f : Nat) : String := Id.run do
  let (sql, st) := (do
    if a.whole[f]! then if let some sql ← recursion a f [] [] {} then return sql
    written a f : G String).run {}
  -- what the rules say themselves is written into the view
  let mut s := sql
  for i in (List.range st.args.size).reverse do
    s := s.replace s!"?{i+1}" (match st.args[i]! with
      | .lit x => if canonical x then x else "'" ++ x.replace "'" "''" ++ "'"
      | .input _ => "NULL")
  return s!"CREATE VIEW {sqlName a.s.facts[f]!.key} AS {s}"
where
  canonical (x : String) : Bool :=
    let d := x.toList
    x.length ≤ 15 && (d == ['0'] || (match d with | c :: _ => c != '0' | [] => false) && d.all Char.isDigit)

end Arest
