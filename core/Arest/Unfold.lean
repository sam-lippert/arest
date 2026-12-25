import Arest.Map
/-! A path over derived facts, unfolded into paths over the facts that are kept. A derived fact holds when the body of
one of its rules does, so a path with one is as many paths as it has rules. Recursion stops at a fact type that is
followed from itself: it stays one step, answered by a view. -/
namespace Arest
open Std (HashMap)

structure App where
  s : Schema
  m : Map
  /-- follows from itself, or from too many rules to write out: answered by a view -/
  whole : Array Bool := #[]
  /-- the order in which derived facts follow: a fact type after those its rules speak of -/
  stratum : Array Nat := #[]
  deriving Inhabited

/-- Whether facts of the type are kept in a table. -/
def App.kept (a : App) (f : Nat) : Bool := (a.m.places[f]!).isSome

/-- The variables of the path under construction. -/
abbrev U := StateM (Array Nat)

def fresh (ty : Nat) : U Nat := modifyGet fun vs => (vs.size, vs.push ty)

/-- A path's clauses over new variables. -/
def instantiate (p : Path) : U (List Clause × (Nat → Nat)) := do
  let base := (← get).size
  modify fun vs => vs ++ p.vars
  let r := fun i => base + i
  return (renAll r p.clauses, r)

/-- The kinds of `t` whose instances are the rows of a table of their own. -/
def tabledKinds (a : App) (t : Nat) : List Nat :=
  (a.s.down t).filter fun u => u != t && a.s.root u == u && a.m.tableOf[u]!.isSome

/-- The roles that the instances of a type without a table play, but for those its tabled kinds do. -/
def rolesOf (a : App) (t : Nat) : List (Nat × Nat) := Id.run do
  let kinds := tabledKinds a t
  let mut out := []
  for f in [0:a.s.facts.size] do
    if a.m.used[f]! then
      match a.s.facts[f]!.kind with
      | .said => for i in [0:a.s.facts[f]!.players.size] do
          let p := a.s.facts[f]!.players[i]!
          if a.s.isSub p t && !kinds.any (a.s.isSub p) then out := out ++ [(f, i)]
      | _ => pure ()
  return out

/-- Clauses as they are after what follows from a definition is said by it: the type of an instance by the role it
plays. -/
def dropTypes (s : Schema) (cs : List Clause) (known : List (Nat × Nat) := []) : List Clause :=
  let plays := cs.foldl (fun acc c => match c with
    | .fact f args => match s.facts[f]!.kind with
      | .isA _ => acc
      | _ => acc ++ ((args.zip s.facts[f]!.players.toList).filterMap fun (t, p) => match t with | .var v => some (v, p) | _ => none)
    | _ => acc) known
  let kinds := cs.filterMap fun
    | .fact f [.var v] => (match s.facts[f]!.kind with | .isA t => some (v, t) | _ => none)
    | _ => none
  let rec go : List Clause → List (Nat × Nat) → List Clause
    | [], _ => []
    | .fact f [.var v] :: r, ks => match s.facts[f]!.kind with
      | .isA t => if (ks.any fun (u, p) => u == v && s.isSub p t) || (kinds.any fun (u, p) => u == v && p != t && s.isSub p t) then go r ks else .fact f [.var v] :: go r ((v, t) :: ks)
      | _ => .fact f [.var v] :: go r ks
    | c :: r, ks => c :: go r ks
  go cs plays

mutual
/-- The ways to hold of clauses that all hold. -/
partial def unfold (a : App) (cs : List Clause) (depth : Nat := 12) : U (List (List Clause)) := do
  let mut out : List (List Clause) := [[]]
  for c in dropTypes a.s cs do
    let alts ← unfoldClause a c depth
    out := out.flatMap fun x => alts.map (x ++ ·)
  return out.map (dropTypes a.s)

partial def unfoldClause (a : App) (c : Clause) (depth : Nat) : U (List (List Clause)) := do
  match c with
  | .fact f args =>
    match a.s.facts[f]!.kind, args with
    | .part t i, [x, y] => return ← unfoldPart a f t i x y depth
    | _, _ => pure ()
    if a.whole[f]! || depth == 0 then return [[c]]
    let mut out := if a.kept f then [[c]] else []
    if a.s.facts[f]!.mark.stored && a.kept f then return out
    for r in a.m.rules[f]! do
      let rule := a.s.rules[r]!
      let (body, ren) ← instantiate rule.body
      let eqs := (rule.args.zip args).map fun (h, x) => Clause.cmp .eq (h.ren ren) x
      let alts ← unfold a (eqs ++ body) (depth - 1)
      -- where one value is told, the one that is entered stands before the one that follows
      let entered ← match (if a.kept f then a.m.uniq[f]!.head? else none) with
        | some (key, _) => do
          let ps := a.s.facts[f]!.players
          let vs ← (List.range ps.size).mapM fun j => if key.contains j then pure none else some <$> fresh ps[j]!
          if vs.all Option.isNone then pure []
          else
            let inner := Clause.fact f ((List.range ps.size).map fun j => match vs[j]! with | some v => .var v | none => args[j]!)
            pure [Clause.no (vs.filterMap id) [inner]]
        | none => pure []
      out := out ++ alts.map (· ++ entered)
    if let .isA t := a.s.facts[f]!.kind then
      if !a.kept f && a.m.rules[f]!.isEmpty then
        -- a type without a table: whatever plays one of its roles
        out := out ++ (tabledKinds a t).map fun u => [.fact a.s.isA[u]! args]
        for (g, i) in rolesOf a t do
          let ps := a.s.facts[g]!.players
          let vs ← (List.range ps.size).mapM fun j => if j == i then pure none else some <$> fresh ps[j]!
          let app := Clause.fact g (vs.map fun | some v => .var v | none => args[0]!)
          out := out ++ (← if a.s.facts[g]!.mark.derived then pure [] else unfoldClause a app (depth - 1))
    return out
  | .no locals cs =>
    -- none of the ways holds
    let base := (← get).size
    let alts ← unfold a cs depth
    let size := (← get).size
    let news := (List.range (size - base)).map (base + ·)
    return [alts.map fun alt =>
      let vs := varsAll alt
      .no ((locals ++ news).filter vs.contains) alt]
  | .agg op over keys cs out =>
    match ← unfold a cs depth with
    | [alt] => return [[.agg op over keys alt out]]
    | _ => return [[c]]
  | c => return [[c]]

/-- A part of an identifier: an instance and what its identifier says. -/
partial def unfoldPart (a : App) (f t i : Nat) (x y : Term) (depth : Nat) : U (List (List Clause)) := do
  let _ := (t, i, depth)
  return [[.fact f [x, y]]]
end

/-! ### One name for one value -/

def eqVars : List Clause → Option (Nat × Nat)
  | [] => none
  | .cmp .eq (.var a) (.var b) :: _ => if a == b then eqVars [] else some (a, b)
  | _ :: r => eqVars r

mutual
/-- Variables that a path says are the same made one, the one of the outside where there is one. -/
partial def merge (keep : List Nat) (cs : List Clause) : List Clause :=
  let cs := cs.filter fun | .cmp .eq a b => a != b | _ => true
  match cs.findSome? fun | .cmp .eq (.var a) (.var b) => some (a, b) | _ => none with
  | some (a, b) =>
    if keep.contains a && keep.contains b then
      -- two of the outside: the comparison stays, behind the rest
      let (one, rest) := cs.partition fun c => c == .cmp .eq (.var a) (.var b)
      merge keep rest ++ one.take 1
    else
      let (from', to') := if keep.contains a then (b, a) else (a, b)
      merge keep (renAll (fun v => if v == from' then to' else v) cs)
  | none => cs.map (mergeIn keep cs)

partial def mergeIn (keep : List Nat) (cs : List Clause) (c : Clause) : Clause :=
  let _ := cs
  let _ := keep
  match c with
  | .no locals inner =>
    let ks := (varsAll inner).filter (!locals.contains ·)
    let inner := merge ks inner
    .no (locals.filter (varsAll inner).contains) inner
  | .agg op over keys inner out =>
    let ks := keys ++ over.vars
    .agg op over keys (merge ks inner) out
  | c => c
end

/-- The ways a path holds over kept facts. -/
def ways (a : App) (p : Path) (keep : List Nat) : List Path := Id.run do
  let (alts, vars) := (unfold a p.clauses).run p.vars
  return alts.map fun cs => { vars, clauses := dropTypes a.s (merge keep cs) }

/-! ### What follows from what -/

/-- The fact types a rule or a type speaks of. -/
def supports (s : Schema) (m : Map) (f : Nat) : List Nat :=
  (m.rules[f]!.flatMap fun r => (legsAll s.rules[r]!.body.clauses).map (·.1)).eraseDups

/-- The app of a schema: its mapping, and which derived facts follow from themselves. -/
partial def buildApp (s : Schema) : App := Id.run do
  let m := mapSchema s
  let n := s.facts.size
  let sup := (Array.range n).map fun f => if m.used[f]! then supports s m f else []
  -- Tarjan's strongly connected components, in an order in which each follows those it is made from
  let mut index : Array Nat := Array.replicate n 0
  let mut low : Array Nat := Array.replicate n 0
  let mut on : Array Bool := Array.replicate n false
  let mut stratum : Array Nat := Array.replicate n 0
  let mut whole : Array Bool := Array.replicate n false
  let mut stack : List Nat := []
  let mut next := 1
  let mut level := 1
  for f0 in [0:n] do
    if sup[f0]!.isEmpty || index[f0]! != 0 then continue
    let mut work : List (Nat × List Nat) := [(f0, sup[f0]!)]
    index := index.set! f0 next; low := low.set! f0 next; next := next + 1
    stack := f0 :: stack; on := on.set! f0 true
    while !work.isEmpty do
      match work with
      | [] => pure ()
      | (f, []) :: rest =>
        work := rest
        if low[f]! == index[f]! then
          let comp := f :: stack.takeWhile (· != f)
          stack := (stack.dropWhile (· != f)).drop 1
          for g in comp do
            on := on.set! g false; stratum := stratum.set! g level
            if comp.length > 1 || sup[g]!.contains g then whole := whole.set! g true
          level := level + 1
        match rest with
        | (p, _) :: _ => low := low.set! p (min low[p]! low[f]!)
        | [] => pure ()
      | (f, g :: gs) :: rest =>
        if sup[g]!.isEmpty then work := (f, gs) :: rest
        else if index[g]! == 0 then
          index := index.set! g next; low := low.set! g next; next := next + 1
          stack := g :: stack; on := on.set! g true
          work := (g, sup[g]!) :: (f, gs) :: rest
        else
          if on[g]! then low := low.set! f (min low[f]! index[g]!)
          work := (f, gs) :: rest
  for f in [0:n] do
    if m.rules[f]!.length > 6 then whole := whole.set! f true
  return { s, m, whole, stratum }

/-! ### Admission

A schema is admitted when its derivations end: a fact type may follow from itself, but not from its own absence or from
an aggregate over itself, and not by way of a value that a function makes. -/

mutual
/-- The fact types applied under a denial or an aggregate. -/
def Clause.guarded : Clause → List Nat
  | .no _ cs => (legsAll cs).map (·.1)
  | .agg _ _ _ cs _ => (legsAll cs).map (·.1)
  | _ => []
end

/-- The variables that a function or an aggregate gives a value. -/
def made (cs : List Clause) : List Nat := cs.flatMap fun
  | .calc _ _ (some (.var v)) => [v]
  | .agg _ _ _ _ (.var v) => [v]
  | _ => []

/-- The rules that may not end, each with the reason. -/
def inadmissible (a : App) : List (String × Nat × String) := Id.run do
  let mut out := []
  for r in a.s.rules do
    if !a.m.used[r.head]! then continue
    let same := fun (g : Nat) => a.whole[g]! && a.stratum[g]! == a.stratum[r.head]! && a.stratum[g]! != 0
    if !same r.head then continue
    let cs := r.body.clauses
    if (cs.flatMap Clause.guarded).any same then
      out := out ++ [(r.text, r.head, "follows from its own absence")]
    else if (legsAll cs).any (same ·.1) && r.args.any fun t => match t with | .var v => (made cs).contains v | _ => false then
      out := out ++ [(r.text, r.head, "follows from itself with a new value each time")]
  return out

end Arest
