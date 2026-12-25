import Arest.Sql
/-! What a change may bring about. A path that was not solved and now is, is solved by way of a fact that came or of
one that went. So a change of a fact is asked only of the steps that apply its fact type, with its arguments told, and
no question reads more than the facts it concerns. -/
namespace Arest
open Std (HashMap HashSet)

/-- What a path is asked for: whether it offends a constraint, or what a rule states. -/
inductive Goal where
  | denial (c : Nat) (p : Path)
  | head (r : Nat)
  deriving Inhabited

structure Probe where
  goal : Goal
  /-- answered in the state before; each row of it is told to `main` -/
  seed : Option Stmt := none
  main : Stmt
  /-- asked of the state before: what may hold no longer -/
  before : Bool := false
  outs : List Nat := []
  deriving Inhabited

/-- One step of a path that applies a fact type, and what stands around it. -/
structure Occ where
  args : List Term
  /-- the steps beside it, inside the denial or the aggregate it stands in -/
  beside : List Clause
  /-- for a step inside: the variables its denial or aggregate shares with the path -/
  outer : Option (List Nat) := none
  /-- whether a new fact here can solve the path, and whether a lost one can -/
  gain : Bool := true
  loss : Bool := false
  deriving Inhabited

partial def occs (f : Nat) (cs : List Clause) (gain loss : Bool) : List Occ :=
  (cs.zipIdx).flatMap fun (c, i) =>
    let rest := cs.eraseIdx i
    match c with
    | .fact g args => if g == f then [{ args, beside := rest, gain, loss }] else []
    | .no locals inner => (occs f inner loss gain).map fun o =>
        { o with outer := some (o.outer.getD [] |>.append ((outerAll inner).filter (!locals.contains ·)) |>.eraseDups)
                 beside := if o.outer.isSome then rest ++ o.beside else o.beside }
    | .agg _ _ keys inner _ => (occs f inner true true).map fun o =>
        { o with outer := some keys, beside := if o.outer.isSome then rest ++ o.beside else o.beside }
    | _ => []

/-- The questions a change of `f` puts to a path; `came` says whether the fact came or went. -/
def probesOf (a : App) (goal : Goal) (p : Path) (outs : List Nat) (f : Nat) (came : Bool) (limit : Option Nat) : List Probe := Id.run do
  let mut out := []
  let players := a.s.facts[f]!.players
  for w in ways a p outs do
    for o in occs f w.clauses true false do
      -- what may be solved now, and for a rule also what may be solved no more
      let sides := (if (if came then o.gain else o.loss) then [false] else [])
        ++ (match goal with | .head _ => if (if came then o.loss else o.gain) then [true] else [] | _ => [])
      for before in sides do
        let base := w.vars.size
        let vars := w.vars ++ players
        let xs := (List.range players.size).map (base + ·)
        let eqs := (xs.zip o.args).map fun (x, t) => Clause.cmp .eq (.var x) t
        let clean := fun (vars : Array Nat) (cs : List Clause) (keep : List Nat) => ({ vars, clauses := dropTypes a.s (merge keep cs) } : Path)
        match o.outer with
        | none =>
          let q := clean vars (o.beside ++ eqs) (xs ++ outs)
          out := out ++ [{ goal, main := askWays a [q] vars xs outs limit, before, outs }]
        | some shared =>
          let direct := shared.all fun v => o.args.contains (.var v)
          if direct then
            let eqs := (xs.zip o.args).filterMap fun (x, t) => match t with
              | .var v => if shared.contains v then some (Clause.cmp .eq (.var x) t) else none
              | .lit _ => some (Clause.cmp .eq (.var x) t)
            let q := clean vars (w.clauses ++ eqs) (xs ++ outs)
            out := out ++ [{ goal, main := askWays a [q] vars xs outs limit, before, outs }]
          else
            -- who shares in it is asked where the fact holds
            let locals := (varsAll (o.beside ++ eqs)).eraseDups.filter fun v => v < base && !shared.contains v
            let m : HashMap Nat Nat := locals.zipIdx.foldl (fun h (v, i) => h.insert v (vars.size + i)) {}
            let vars' := vars ++ (locals.map fun v => vars[v]!)
            let copy := renAll (fun v => (m[v]?).getD v) (o.beside ++ eqs)
            if came != before then
              let q := clean vars' (w.clauses ++ copy) (xs ++ outs)
              out := out ++ [{ goal, main := askWays a [q] vars' xs outs limit, before, outs }]
            else
              let q := clean vars (o.beside ++ eqs) (xs ++ shared)
              let seed := askWays a [q] vars xs shared
              let r := clean w.vars w.clauses (shared ++ outs)
              out := out ++ [{ goal, seed := some seed, main := askWays a [r] w.vars shared outs limit, before, outs }]
  return out

/-- What speaks of each fact type. -/
structure Uses where
  constraints : HashMap Nat (List (Nat × Nat)) := {}
  rules : HashMap Nat (List Nat) := {}
  /-- derived facts whose changes something waits for -/
  awaited : HashSet Nat := {}
  deriving Inhabited

/-- Whether the mapping holds the constraint by itself: a column holds one value, and a key one row. -/
def structural (a : App) (c : Constraint) : Bool :=
  !c.deontic && match c.shape with
    | .unique f rs => match a.m.places[f]! with
      | some p =>
        let tb := a.m.tables[p.table]!
        !(a.s.facts[f]!.mark.derived) &&
          (rs.isEmpty == false) && (let cols := (rs.toArray.map (p.roles[·]!)).flatten
            cols.toList.mergeSort == tb.key.toList.mergeSort || tb.alts.any fun (k, _) => k.toList.mergeSort == cols.toList.mergeSort)
      | none => false
    | .external parts => a.m.tables.any fun tb => tb.alts.any fun (_, ts) => ts == #[c.text] && !parts.isEmpty
    | .mandatory f r => match a.m.places[f]! with
      | some p =>
        let tb := a.m.tables[p.table]!
        !(a.s.facts[f]!.mark.derived) && !p.own && p.flag.isNone && p.roles[r]! == tb.key && tb.type == some a.s.facts[f]!.players[r]!
          && (p.roles[1 - r]!).all fun c => tb.cols[c]!.notNull
      | none => false
    | _ => false

/-- The app's constraints, but for those of the metamodel. -/
def mine (c : Constraint) : Bool := !c.isMeta

partial def buildUses (a : App) : Uses := Id.run do
  let mut u : Uses := {}
  for (c, i) in a.s.constraints.zipIdx do
    if mine c && !structural a c then
      for (d, j) in c.denials.zipIdx do
        for f in ((legsAll d.clauses).map (·.1)).eraseDups do
          -- a fact cannot close a cycle but by being on it
          if (match c.shape with | .ring _ "acyclic" => a.whole[f]! | _ => false) then continue
          u := { u with constraints := u.constraints.insert f ((i, j) :: (u.constraints[f]?).getD []) }
  let mut todo : List Nat := []
  for f in [0:a.s.facts.size] do
    if a.m.used[f]! then
      for r in a.m.rules[f]! do
        for g in ((legsAll a.s.rules[r]!.body.clauses).map (·.1)).eraseDups do
          u := { u with rules := u.rules.insert g (r :: (u.rules[g]?).getD []) }
      if a.s.facts[f]!.mark.stored then todo := f :: todo
  for m in a.s.machines do
    for t in m.transitions do if a.s.facts[t.trigger]!.mark.derived then todo := t.trigger :: todo
  -- what a constraint asks of a view
  for (f, _) in u.constraints.toList do
    let mut seen : HashSet Nat := {}
    let mut st := [f]
    while !st.isEmpty do
      match st with
      | g :: r =>
        st := r
        if !seen.contains g then
          seen := seen.insert g
          if a.whole[g]! then todo := g :: todo
          else for r in a.m.rules[g]! do st := (legsAll a.s.rules[r]!.body.clauses).map (·.1) ++ st
      | [] => pure ()
  while !todo.isEmpty do
    match todo with
    | f :: rest =>
      todo := rest
      if !u.awaited.contains f then
        u := { u with awaited := u.awaited.insert f }
        let mut seen : HashSet Nat := {}
        let mut st := a.m.rules[f]!.flatMap fun r => (legsAll a.s.rules[r]!.body.clauses).map (·.1)
        while !st.isEmpty do
          match st with
          | g :: r =>
            st := r
            if !seen.contains g then
              seen := seen.insert g
              if a.whole[g]! then todo := g :: todo
              else for r in a.m.rules[g]! do st := (legsAll a.s.rules[r]!.body.clauses).map (·.1) ++ st
          | [] => pure ()
    | [] => pure ()
  return u

/-- The fact types that are unfolded into the application of `f`, itself first. -/
partial def reaches (a : App) (u : Uses) (f : Nat) : List Nat := Id.run do
  let mut seen : List Nat := []
  let mut todo := [f]
  while !todo.isEmpty do
    match todo with
    | g :: rest =>
      todo := rest
      if !seen.contains g then
        seen := g :: seen
        for r in (u.rules[g]?).getD [] do
          let h := a.s.rules[r]!.head
          if !a.whole[h]! && !a.s.facts[h]!.mark.stored then todo := h :: todo
        match a.s.facts[g]!.kind with
        | .said =>
          for p in a.s.facts[g]!.players do
            for t in a.s.up p do
              if !a.kept a.s.isA[t]! && a.m.rules[a.s.isA[t]!]!.isEmpty then todo := a.s.isA[t]! :: todo
        | .isA t =>
          for v in a.s.up t do
            if v != t && !a.kept a.s.isA[v]! && a.m.rules[a.s.isA[v]!]!.isEmpty then todo := a.s.isA[v]! :: todo
          for g in [0:a.s.facts.size] do
            match a.s.facts[g]!.kind with
            | .part u _ => if u == t then todo := g :: todo
            | _ => pure ()
        | _ => pure ()
    | [] => pure ()
  return seen.reverse

/-- Every question that a fact of `f` that came or went puts. -/
def allProbes (a : App) (u : Uses) (f : Nat) (came : Bool) : Array Probe := Id.run do
  let via := reaches a u f
  let mut out := #[]
  let mut seen : HashSet (Nat × Nat) := {}
  let mut rs : HashSet Nat := {}
  for g in via do
    for (i, j) in ((u.constraints[g]?).getD []).reverse do
      if !seen.contains (i, j) then
        seen := seen.insert (i, j)
        let d := a.s.constraints[i]!.denials[j]!
        let outs := ((outerAll d.clauses).eraseDups.filter fun v => !(made d.clauses).contains v).take 4
        out := out ++ (probesOf a (.denial i d) d outs f came (some 1)).toArray
    for r in ((u.rules[g]?).getD []).reverse do
      let rule := a.s.rules[r]!
      if u.awaited.contains rule.head && !rs.contains r then
        rs := rs.insert r
        -- a value the rule says itself is a variable that equals it
        let n := rule.args.length
        let base := rule.body.vars.size
        let vars := rule.body.vars ++ a.s.facts[rule.head]!.players
        let hs := (List.range n).map (base + ·)
        let p : Path := { vars, clauses := rule.body.clauses ++ (hs.zip rule.args).map fun (h, t) => .cmp .eq (.var h) t }
        out := out ++ (probesOf a (.head r) p hs f came none).toArray
  return out

end Arest
