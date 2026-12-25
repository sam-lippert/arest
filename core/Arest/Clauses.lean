import Arest.Vocab
/-! Clauses: from the items of a sentence to the steps of a path. -/
namespace Arest

/-- What is known while a sentence is read: the variables with their types, the nouns that name them, and the nouns
that were said with a number. -/
structure Env where
  vars : Array Nat := #[]
  names : List (Nat × String × String × Nat) := []
  cards : List (Nat × Quant) := []
  universals : List Nat := []
  /-- a fact is said, so a noun narrower than its role says what kind its instance is -/
  ground : Bool := false
  /-- it is the clause that `each` ranges over, and the one whose numbers are what the sentence says -/
  ranging : Bool := false
  counting : Bool := false
  deriving Inhabited

abbrev P := StateT Env (Except String)

structure Ctx where
  s : Schema
  v : Vocab
  xs : Array Item

def newVar (ty : Nat) : P Nat := modifyGet fun e => (e.vars.size, { e with vars := e.vars.push ty })

def nameVar (y : Slot) (v : Nat) : P Unit := modify fun e => { e with names := e.names ++ [(y.ty, y.sub, y.adj, v)] }

def related (s : Schema) (a b : Nat) : Bool := s.isSub a b || s.isSub b a

/-- The variable a noun refers to. -/
def findVar (s : Schema) (y : Slot) (e : Env) : Option Nat :=
  let ns := e.names
  let pick (p : Nat × String × String × Nat → Bool) : Option Nat := (ns.find? p).map fun (_, _, _, v) => v
  let exact := pick fun (t, sub, adj, _) => t == y.ty && sub == y.sub && adj == y.adj
  exact <|> (if y.adj != "" && y.sub != "" then pick fun (t, sub, adj, _) => t == y.ty && sub == y.sub && adj == "" else none)
    <|> (if y.adj == "" then pick fun (t, sub, _, _) => t == y.ty && sub == y.sub else none)
    <|> (if y.sub == "" then pick fun (t, _, adj, _) => t == y.ty && (y.adj == "" || adj == y.adj) else none)
    <|> (if y.quant == .that then pick (fun (t, sub, _, _) => t != y.ty && related s t y.ty && sub == y.sub && !s.types[t]!.isValue) else none)

/-- The term a noun says, and the subject it stands for where it is elided. -/
def slotTerm (c : Ctx) (y : Slot) (player : Nat) (subject : Option Nat) : P (Term × List Clause) := do
  -- a noun narrower than the role says who may play it here
  let narrower := y.ty != player && !c.s.isSub player y.ty
  if let some l := y.lit then return (.lit l, if narrower && (← get).ground then [.fact c.s.isA[y.ty]! [.lit l]] else [])
  let fresh := do
    let v ← newVar y.ty
    nameVar y v
    let extra := if narrower then [.fact c.s.isA[y.ty]! [.var v]] else []
    return (Term.var v, extra)
  match y.quant with
  | .ref v => return (.var v, [])
  | .itself => match subject with
    | some v => return (.var v, [])
    | none => throw "nothing for itself to refer to"
  | .that | .bare | .article =>
    match findVar c.s y (← get) with
    | some v =>
      -- the variable of a supertype, said as its subtype
      let t := (← get).vars[v]!
      if y.ty != t && !c.s.isSub t y.ty && y.ty != player && !c.s.isSub player y.ty then
        return (.var v, [.fact c.s.isA[y.ty]! [.var v]])
      return (.var v, [])
    | none => fresh
  | .each =>
    if !(← get).ranging then throw "each stands where only some can"
    let r ← fresh
    if let (.var v, _) := r then modify fun e => { e with universals := e.universals ++ [v] }
    return r
  | .some | .no => fresh
  | q =>
    let r ← fresh
    if let (.var v, _) := r then modify fun e => if e.counting then { e with cards := e.cards ++ [(v, q)] } else e
    return r

/-- The sentence's own clause: its `each` ranges over it, and its numbers are kept apart. -/
def ranged {α : Type} [Inhabited α] (p : P α) (counting : Bool := true) : P α := do
  modify fun e => { e with ranging := true, counting }
  let x ← p
  modify fun e => { e with ranging := false, counting := false }
  return x

/-- What stands inside another clause: its numbers are conditions, and nothing ranges over it. -/
def within {α : Type} [Inhabited α] (p : P α) : P α := do
  let e ← get
  set { e with ranging := false, counting := false }
  let x ← p
  modify fun e' => { e' with ranging := e.ranging, counting := e.counting }
  return x

/-- A number said in a condition: how many `v` solve the clauses, for each choice of the rest. -/
def howMany (s : Schema) (v least : Nat) (most : Option Nat) (orNone : Bool) (fresh : Nat) (cs : List Clause) : P (List Clause) := do
  let keys := (outerAll cs).unique.filter (· != v)
  let k ← newVar noType
  let e ← get
  let count := Clause.agg .count (.var v) keys cs (.var k)
  let is := fun (op : Cmp) (n : Nat) => Clause.cmp op (.var k) (.lit (toString n))
  let who := (keys.filter (· ≥ fresh)).map fun u => Clause.fact s.isA[e.vars[u]!]! [.var u]
  if orNone || least == 0 then
    let over := match most with | some n => [Clause.no [k] [count, is .ge (n + 1)]] | none => []
    let under := if least == 0 then [] else [Clause.no [k] [count, is .le (least - 1)]]
    return who ++ over ++ under
  if most == some least then return [count, is .eq least]
  let most := match most with | some n => [is .le n] | none => []
  return count :: (if least == 1 && !most.isEmpty then most else is .ge least :: most)

def delimiters : List String :=
  ["and", "or", "where", "then", "if", "iff", "that", "who", "which", ",", ";", ":", "."]

/-- Whether a clause may end at place `i`. -/
def mayEnd (xs : Array Item) (i : Nat) : Bool :=
  match xs[i]? with
  | none => true
  | some (.w s) => delimiters.contains s
  | _ => false

/-- How well a fact type's players fit the nouns: 0 exactly, more the further off, none where they cannot. -/
def fit (s : Schema) (f : FType) (r : Reading) (slots : Array Slot) : Option Nat := Id.run do
  if slots.size != r.order.size then return none
  let mut cost := 0
  for i in [0:slots.size] do
    let p := f.players[r.order[i]!]!
    let t := slots[i]!.ty
    if t == p || t >= 1000000 then pure ()
    else if s.isSub t p then cost := cost + 1
    else if s.isSub p t then cost := cost + 20
    else return none
  return some cost

/-- The fact type and the reading of a match, the one that fits best. -/
def bestFact (s : Schema) (m : Match) : Option (Nat × Nat) := Id.run do
  let first := (m.slots[0]?.map (·.ty)).getD noType
  let some' := if m.node.facts.size ≤ 8 || first ≥ noType then m.node.facts else
    (s.up first ++ (s.down first).drop 1).foldl (fun out p => out ++ (m.node.led[p]?).getD #[]) #[]
  let mut best : Option (Nat × Nat × Nat) := none
  for (f, r) in some' do
    if let some cost := fit s s.facts[f]! s.facts[f]!.readings[r]! m.slots then
      if (match best with | some (c, g, q) => before [cost, f, r] [c, g, q] | none => true) then best := some (cost, f, r)
  return best.map fun (_, f, r) => (f, r)

/-- What reading one clause gives: its steps, the place after it, its first noun's variable and its last one's. -/
structure Read where
  cs : List Clause
  next : Nat
  first : Option Nat := none
  last : Option Nat := none
  deriving Inhabited

def termVar : Term → Option Nat
  | .var v => some v
  | _ => none

/-- A variable's name for one that another noun now names too. -/
def alias' (c : Ctx) (y : Slot) (v : Nat) : P (List Clause) := do
  nameVar y v
  let t := (← get).vars[v]!
  return if y.ty == t || c.s.isSub t y.ty then [] else [.fact c.s.isA[y.ty]! [.var v]]

/-- One application of a fact type, a comparison or a function, from place `i`. -/
def simple (c : Ctx) (i : Nat) (subject : Option Nat) (elided : Bool) : P Read := do
  let start := (← get).vars.size
  let subj : Option Slot := if elided then subject.map fun v => { quant := .ref v, ty := 1000000 } else none
  let subj ← match subj with
    | some y => match y.quant with
      | .ref v => pure (some { y with ty := (← get).vars[v]! })
      | _ => pure (some y)
    | none => pure none
  let ms := match subj with
    | some y => match c.v.tree[0]!.next[noun]? with
      | some m => c.v.tree.walk c.xs m i #[y] []
      | none => []
    | none => c.v.tree.walk c.xs 0 i #[] []
  let ms := (ms.filter fun m => m.next > i && mayEnd c.xs m.next)
  let some (m, g) := ms.findSome? fun m =>
      match bestFact c.s m with
      | some x => some (m, Sum.inl x)
      | none => m.node.targets[0]?.map fun g => (m, Sum.inr g)
    | throw s!"no fact type reads “{itemsText c.s ((c.xs.extract i c.xs.size).take 14)}”"
  -- reads the nouns in the order they are said
  let read := fun (players : Array Nat) => do
    let mut out : Array Term := #[]
    let mut extra : List Clause := []
    let mut subj := subject
    for j in [0:m.slots.size] do
      let y := m.slots[j]!
      let y := if y.ty >= 1000000 then { y with ty := players[j]! } else y
      let (t, e) ← slotTerm c y players[j]! subj
      if j == 0 then if let .var v := t then subj := some v
      out := out.push t; extra := extra ++ e
    return (out, extra)
  let done := fun (cs : List Clause) (ts : Array Term) =>
    ({ cs, next := m.next, first := ts[0]?.bind termVar, last := ts.back?.bind termVar } : Read)
  match g with
  | .inl (f, r) =>
    let ft := c.s.facts[f]!
    let rd := ft.readings[r]!
    let (ts, extra) ← read (rd.order.map (ft.players[·]!))
    let mut args := Array.replicate ts.size (Term.lit "")
    for j in [0:ts.size] do args := args.set! rd.order[j]! ts[j]!
    let app : Clause := .fact f args.toList
    match (m.slots.zip ts).find? fun (y, _) => y.quant == .no with
    | some (_, .var v) =>
      -- a noun said with no denies that any has it
      return { (done [.no [v] (extra ++ [app])] ts) with last := none }
    | _ =>
      if (← get).counting then return done (extra ++ [app]) ts
      match (m.slots.zip ts).toList.filterMap fun (y, t) => match y.quant, t with | .count a b o, .var v => some (v, a, b, o) | _, _ => none with
      | [] => return done (extra ++ [app]) ts
      | [(v, least, most, orNone)] =>
        return { (done (← howMany c.s v least most orNone start (extra ++ [app])) ts) with last := none }
      | _ => throw "two numbers in one condition"
  | .inr (.cmp op) =>
    let (ts, extra) ← read (m.slots.map (·.ty))
    return done (extra ++ [.cmp op ts[0]! ts[1]!]) ts
  | .inr (.fn name out) =>
    let (ts, extra) ← read (m.slots.map (·.ty))
    if out then return done (extra ++ [.calc name (ts.toList.drop 1) (some ts[0]!)]) ts
    else return done (extra ++ [.calc name ts.toList none]) ts
  | .inr .same =>
    let a := m.slots[0]!
    let b := m.slots[1]!
    let e ← get
    let known := fun (y : Slot) => match y.quant with
      | .ref v => some v
      | .itself => none
      | .that | .bare => if y.lit.isSome then none else findVar c.s y e
      | _ => none
    match known a, known b with
    | some v, some u =>
      if v == u then return { cs := (← alias' c b v), next := m.next, first := some v, last := some v }
      return { cs := [.cmp .eq (.var v) (.var u)], next := m.next, first := some v, last := some u }
    | some v, none =>
      match b.lit with
      | some l => return { cs := [.cmp .eq (.var v) (.lit l)], next := m.next, first := some v, last := some v }
      | none => return { cs := (← alias' c b v), next := m.next, first := some v, last := some v }
    | none, some u => return { cs := (← alias' c a u), next := m.next, first := some u, last := some u }
    | none, none =>
      if b.lit.isSome || a.lit.isSome then
        let (ts, extra) ← read (m.slots.map (·.ty))
        return done (extra ++ [.cmp .eq ts[0]! ts[1]!]) ts
      -- some X is some Y: a new instance of both
      let v ← newVar a.ty
      nameVar a v
      let cs ← alias' c b v
      return { cs := .fact c.s.isA[a.ty]! [.var v] :: cs, next := m.next, first := some v, last := some v }

def wordAt (c : Ctx) (i : Nat) : String := match c.xs[i]? with | some (.w s) => s | _ => ""
def saysAt (c : Ctx) (i : Nat) (ws : List String) : Bool := Id.run do
  let mut i := i
  for w in ws do
    if wordAt c i != w then return false
    i := i + 1
  return true

def aggWord : String → Option Agg
  | "count" | "number" => some .count
  | "sum" | "total" => some .sum
  | "max" | "maximum" | "greatest" | "latest" => some .max
  | "min" | "minimum" | "least" | "earliest" => some .min
  | "average" => some .avg
  | _ => none

mutual
/-- A clause with what is said of its last noun after it: `some Rank that ensures some Access Level`. -/
partial def clause (c : Ctx) (i : Nat) (subject : Option Nat) (elided : Bool) : P Read := do
  for (ws, k) in [(["it", "is", "not", "true", "that"], 5), (["it", "is", "false", "that"], 4),
      (["it", "is", "not", "known", "that"], 5)] do
    if saysAt c i ws then
      let before := (← get).vars.size
      let names := (← get).names
      let mut r ← within (clause c (i + k) none false)
      -- what follows belongs to the denial while it speaks of a noun the denial brought in
      let mut going := true
      while going do
        going := false
        if wordAt c r.next == "where" || wordAt c r.next == "and" then
          let e ← get
          match (within (clause c (r.next + 1) r.first ((c.xs[r.next+1]?.map fun | .w s => s != "it" | _ => false).getD false))).run e with
          | .ok (r2, e2) =>
            let inner := (outerAll r2.cs).any fun v => v ≥ before && v < e.vars.size
            if inner || wordAt c r.next == "where" then
              set e2; r := { r2 with cs := r.cs ++ r2.cs, first := r.first }; going := true
          | .error _ => pure ()
      let e ← get
      let locals := (List.range e.vars.size).filter (· ≥ before)
      set { e with names }
      return { cs := [.no locals r.cs], next := r.next, first := none, last := none }
  -- N is the count of M where ...
  if let some (.s y) := c.xs[i]? then
    if saysAt c (i+1) ["is", "the"] && wordAt c (i+4) == "of" then
      if let some op := aggWord (wordAt c (i+3)) then
        if let some (.s m) := c.xs[i+5]? then
          let (out, _) ← slotTerm c y y.ty none
          let before := (← get).vars.size
          let names := (← get).names
          let v ← newVar m.ty
          nameVar m v
          let r ← if wordAt c (i+6) == "where" || wordAt c (i+6) == "that" then within (conj c (i+7) (some v) (wordAt c (i+6) == "that"))
            else throw "an aggregate without a where"
          -- what speaks of the result stands beside the aggregate, not in it
          let o := termVar out
          let within := r.cs.takeWhile fun c => !(o.any fun v => c.outer.contains v)
          let after := r.cs.drop within.length
          let keys := ((outerAll within).filter (· < before)).unique
          modify fun e => { e with names }
          return { cs := .agg op (.var v) keys within out :: after, next := r.next, first := o }
  let r ← simple c i subject elided
  let mut r := r
  if ["that", "who", "which"].contains (wordAt c r.next) then
    if let some l := r.last then
      let r2 ← clause c (r.next + 1) (some l) true
      r := { r2 with cs := r.cs ++ r2.cs, first := r.first }
  return r

/-- Clauses joined by and, where and commas. -/
partial def conj (c : Ctx) (i : Nat) (subject : Option Nat := none) (elided : Bool := false) : P Read := do
  let mut r ← clause c i subject elided
  let mut going := true
  while going do
    let w := wordAt c r.next
    let k := if w == "," && wordAt c (r.next + 1) == "and" then r.next + 2
      else if w == "and" || w == "where" || w == "," then r.next + 1 else 0
    if k == 0 || k ≥ c.xs.size then going := false
    else
      let elided := match c.xs[k]? with | some (.w s) => s != "it" | _ => false
      let r2 ← clause c k (if elided then r.first else none) elided
      r := { r2 with cs := r.cs ++ r2.cs, first := if elided then r.first else r2.first }
  return r
end

/-- Alternatives joined by or, each a list of clauses. -/
partial def alternatives (c : Ctx) (i : Nat) : P (List (List Clause) × Nat) := do
  let mut r ← conj c i
  let mut out := [r.cs]
  while wordAt c r.next == "or" do
    let k := r.next + 1
    let elided := match c.xs[k]? with | some (.w s) => s != "it" | _ => false
    r ← conj c k (if elided then r.first else none) elided
    out := out ++ [r.cs]
  return (out, r.next)

end Arest
