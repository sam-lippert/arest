import Arest.Map
/-! What a derived fact follows from. It holds when the body of one of its rules does, so a step that applies its type is
opened into as many ways as it has rules. A fact type that follows from itself stays one step, answered by a view. -/
namespace Arest

structure App where
  s : Schema
  m : Map
  /-- follows from itself, or from too many rules to write out: answered by a view -/
  whole : Array Bool := #[]
  /-- the order in which derived facts follow: a fact type after those its rules speak of -/
  stratum : Array Nat := #[]
  /-- for each type, the entered fact types and the roles that its instances play, but for those that a kind of it with a
  table of its own plays -/
  plays : Array (List (Nat × Nat)) := #[]
  deriving Inhabited

/-- Whether facts of the type are kept in a table. -/
def App.kept (a : App) (f : Nat) : Bool := (a.m.places[f]!).isSome

/-- The kinds of `t` whose instances are the rows of a table of their own. -/
def tabledKinds (a : App) (t : Nat) : List Nat :=
  (a.s.down t).filter fun u => u != t && a.s.root u == u && a.m.tableOf[u]!.isSome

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

/-- Whether a step that applies the fact type is opened: its facts follow, and are not kept. -/
def App.opened (a : App) (f : Nat) : Bool :=
  !a.whole[f]! && !(a.s.facts[f]!.mark.stored && a.kept f)
    && (!a.m.rules[f]!.isEmpty || (match a.s.facts[f]!.kind with | .isA _ => !a.kept f | _ => false))

/-- The ways for a fact that follows to hold: it is entered, or a rule's body holds. An instance of a type without a table
is what plays one of its roles. `vars` are the variables of the path, and come back with those that are new. -/
def App.opens (a : App) (f : Nat) (args : List Term) (vars : Array Nat) : Array Nat × List (List Clause) := Id.run do
  let ps := a.s.facts[f]!.players
  let mut vars := vars
  let mut out := if a.kept f then [[Clause.row f args]] else []
  for r in a.m.rules[f]! do
    let rule := a.s.rules[r]!
    let base := vars.size
    vars := vars ++ rule.body.vars
    -- a variable of the head is the argument itself
    let to := (rule.args.zip args).foldl (fun (to : List (Nat × Nat)) (h, x) => match h, x with
      | .var v, .var w => if to.any (·.1 == v) then to else (v, w) :: to
      | _, _ => to) []
    let ren := fun v => ((to.find? (·.1 == v)).map (·.2)).getD (base + v)
    let eqs := ((rule.args.zip args).map fun (h, x) => (h.ren ren, x)).filter fun (h, x) => h != x
    let mut way := (eqs.map fun (h, x) => Clause.cmp .eq h x) ++ renAll ren rule.body.clauses
    -- where one value is told, the one that is entered stands before the one that follows
    if a.kept f then if let some (key, _) := a.m.uniq[f]!.head? then
      let free := (List.range ps.size).filter (!key.contains ·)
      if !free.isEmpty then
        let n := vars.size
        vars := vars ++ (free.map (ps[·]!)).seq
        let inner := (args.zipIdx).map fun (x, j) => match free.findIdx? (· == j) with | some i => Term.var (n + i) | none => x
        way := way ++ [.no ((List.range free.length).map (n + ·)) [.row f inner]]
    out := out ++ [way]
  if let .isA t := a.s.facts[f]!.kind then
    if !a.kept f && a.m.rules[f]!.isEmpty then
      out := out ++ (tabledKinds a t).map fun u => [.fact a.s.isA[u]! args]
      for (g, i) in a.plays[t]! do
        let ps := a.s.facts[g]!.players
        let n := vars.size
        vars := vars ++ ps
        out := out ++ [[.fact g ((List.range ps.size).map fun j => if j == i then args[0]! else .var (n + j))]]
  return (vars, out)

/-! ### What follows from what -/

/-- The fact types a rule or a type speaks of. -/
def supports (s : Schema) (m : Map) (f : Nat) : List Nat :=
  (m.rules[f]!.flatMap fun r => (legsAll s.rules[r]!.body.clauses).map (·.1)).unique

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
  let mut plays : Array (List (Nat × Nat)) := Array.replicate s.types.size []
  for f in [0:n] do
    if m.used[f]! && !s.facts[f]!.mark.derived then if let .said := s.facts[f]!.kind then
      for i in [0:s.facts[f]!.players.size] do
        let ups := s.up s.facts[f]!.players[i]!
        for t in ups do
          if m.tableOf[t]!.isNone && !(ups.any fun u => u != t && m.tableOf[u]!.isSome && s.root u == u && s.isSub u t) then
            plays := plays.modify t ((f, i) :: ·)
  return { s, m, whole, stratum, plays }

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
