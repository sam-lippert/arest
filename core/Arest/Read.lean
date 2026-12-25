import Arest.Clauses
/-! From sentences to a schema: every sentence is read as exactly one thing, and what is not read is named. -/
namespace Arest

structure St where
  s : Schema := {}
  v : Vocab := {}
  /-- the readings being read are the metamodel's -/
  inMeta : Bool := false
  deriving Inhabited

abbrev R := StateM St

/-! ### Words of the language -/

def comparisons : List (Cmp × List String) := [
  (.lt, ["is less than", "is before", "is earlier than", "<", "is fewer than", "precedes in value"]),
  (.le, ["is less than or equal to", "is at most", "is no later than", "is no more than", "<="]),
  (.gt, ["is greater than", "is more than", "exceeds", "is after", "is later than", ">"]),
  (.ge, ["is greater than or equal to", "is at least", "is no earlier than", "is no less than", ">="]),
  (.eq, ["is equal to", "=", "equals", "is the same as"]),
  (.ne, ["is not equal to", "<>", "is different from", "differs from", "is not"])]

/-- The functions of a value: the words, the name, and whether the first place is what it answers. -/
def functions : List (List String × String × Bool) := [
  ([noun, "is", noun, "plus", noun], "plus", true), ([noun, "is", noun, "minus", noun], "minus", true),
  ([noun, "is", noun, "times", noun], "times", true), ([noun, "is", noun, "divided", "by", noun], "over", true),
  ([noun, "is", noun, "rounded", "to", noun, "decimals"], "round", true),
  ([noun, "is", noun, "followed", "by", noun], "join", true),
  ([noun, "is", noun, "days", "after", noun], "daysAfter", true), ([noun, "is", noun, "hours", "after", noun], "hoursAfter", true),
  ([noun, "is", noun, "minutes", "after", noun], "minutesAfter", true),
  ([noun, "is", noun, "seconds", "after", noun], "secondsAfter", true),
  ([noun, "is", noun, "days", "before", noun], "daysBefore", true),
  ([noun, "starts", "with", noun], "starts", false), ([noun, "contains", noun], "contains", false),
  ([noun, "ends", "with", noun], "ends", false), ([noun, "is", "in", "address", "block", noun], "inBlock", false)]

def baseTree : Tree := Id.run do
  let mut t : Tree := #[{}]
  for (op, ws) in comparisons do
    for w in ws do t := t.add (noun :: words w ++ [noun]) (.cmp op)
  for (p, n, out) in functions do t := t.add p (.fn n out)
  return t.add [noun, "is", noun] .same

/-! ### Object types and fact types -/

def typeNamed (name : String) : R Nat := do
  let st ← get
  match st.v.names[name]? with
  | some t => return t
  | none =>
    let t := st.s.types.size
    let f := st.s.facts.size
    let ft : FType := { key := camel name, readings := #[{ words := #["", ""], adjs := #[""], order := #[0] }],
                        players := #[t], kind := .isA t, isMeta := st.inMeta }
    set { st with
      s := { st.s with types := st.s.types.push { name, isMeta := st.inMeta }, facts := st.s.facts.push ft, isA := st.s.isA.push f }
      v := (st.v.addType name t) }
    return t

def onType (t : Nat) (g : OType → OType) : R Unit := modify fun st => { st with s := { st.s with types := st.s.types.modify t g } }

def mergeMark (a b : Mark) : Mark := if b.derived then b else a

/-- A fact type by its readings, new or the one that has them. -/
def factType (readings : Array (Reading × List String)) (players : Array Nat) (mark : Mark) (kind : FactKind := .said) : R Nat := do
  let st ← get
  let some (r0, p0) := readings[0]? | return 0
  -- the reading is there already, over the same nouns
  let node := p0.foldl (fun n w => n.bind fun n => st.v.tree[n]!.next[w]?) (some 0)
  let old := node.bind fun n => st.v.tree[n]!.targets.findSome? fun
    | .fact f r => if st.s.facts[f]!.players == players && r == 0 then some f else none
    | _ => none
  match old with
  | some f =>
    modify fun st => { st with s := { st.s with facts := st.s.facts.modify f fun x =>
      { x with mark := mergeMark x.mark mark, isMeta := x.isMeta && st.inMeta } } }
    return f
  | none =>
    let f := st.s.facts.size
    let key := camel (r0.fill fun i => (r0.adjs[i]!).swap "-" "" ++ " " ++ st.s.tname players[r0.order[i]!]!)
    let mut key := key
    let mut n := 2
    while st.v.keys.contains key do key := camel (r0.fill fun i => st.s.tname players[r0.order[i]!]!) ++ toString n; n := n + 1
    let mut tree := st.v.tree
    for i in [0:readings.size] do tree := tree.add readings[i]!.2 (.fact f i)
    set { st with
      s := { st.s with facts := st.s.facts.push { key, readings := readings.map (fun (x : Reading × List String) => x.1), players, mark, kind, isMeta := st.inMeta } }
      v := { st.v with tree, keys := st.v.keys.insert key f
                       adjs := readings.foldl (fun m (x : Reading × List String) => x.1.adjs.foldl (fun m a => if a == "" then m else m.insert a ()) m) st.v.adjs } }
    return f

/-- Splits items at a word. -/
def splitItems (xs : Array Item) (w : String) : Array (Array Item) := Id.run do
  let mut out := #[]
  let mut cur := #[]
  for x in xs do
    if x == .w w then out := out.push cur; cur := #[] else cur := cur.push x
  return out.push cur

/-- Declares a fact type by its readings, the other readings after a stroke. -/
def declareFact (xs : Array Item) (mark : Mark) : R (Option Nat) := do
  let parts := splitItems xs "/"
  let (r0, p0, slots) := readingOf parts[0]!
  if slots.isEmpty then return none
  let players := slots.map (·.ty)
  let mut rs := #[(r0, p0)]
  for part in parts.extract 1 parts.size do
    -- “is a parent of/is a child of” leaves the nouns out where they turn about
    let part := if (part.any fun | .s _ => true | _ => false) then part
      else #[Item.s slots.back!] ++ part ++ (if slots.size > 1 then #[Item.s slots[0]!] else #[])
    let (r, p, ss) := readingOf part
    if ss.size == slots.size then
      -- each place takes the role of its noun; nouns that are the same turn about
      let mut used : List Nat := []
      let mut order := #[]
      let same := players.all (· == players[0]!)
      for j in [0:ss.size] do
        let cand := (List.range players.size).filter fun k => !used.contains k && players[k]! == ss[j]!.ty
        let k := if same then players.size - 1 - j else (cand.head?).getD j
        used := k :: used; order := order.push k
      rs := rs.push ({ r with order }, p)
  return some (← factType rs players mark)

/-- The part of a reference scheme as a fact type of its own: `Room has RoomNr`. -/
def declareParts (t : Nat) : R Unit := do
  let st ← get
  let o := st.s.types[t]!
  for i in [0:o.ref.size] do
    let n := o.ref[i]!
    let known := st.v.names[n]? <|> (st.s.types.findIdx? fun u => u.name.lower == n.lower)
    if o.ref.size == 1 && known.isNone then continue
    let u ← match known with
      | some u => pure u
      | none => do
        let u ← typeNamed (" ".between ((words n).map cap))
        onType u fun x => { x with isValue := true, declared := true }
        pure u
    let r : Reading := { words := #["", "has", ""], adjs := #["", ""], order := #[0, 1] }
    let _ ← factType #[(r, [noun, "has", noun])] #[t, u] {} (.part t i)

def declareInvolves (t : Nat) (f : Nat) : R Unit := do
  let st ← get
  let ps := st.s.facts[f]!.players
  for i in [0:ps.size] do
    let r : Reading := { words := #["", "involves", ""], adjs := #["", ""], order := #[0, 1] }
    let q : Reading := { words := #["", "is involved in", ""], adjs := #["", ""], order := #[1, 0] }
    if (ps.toList.take i).contains ps[i]! then continue
    let _ ← factType #[(r, [noun, "involves", noun]), (q, [noun, "is", "involved", "in", noun])] #[t, ps[i]!] {} (.part t i)

/-! ### Constraints -/

/-- A path over everything the sentence brought in. -/
def pathOf (cs : List Clause) : P Path := do return { vars := (← get).vars, clauses := cs }

/-- The clauses once more, over new variables for these. -/
def again (vs : List Nat) (cs : List Clause) : P (List Clause × (Nat → Nat)) := do
  let mut m : List (Nat × Nat) := []
  for v in vs do
    let u ← newVar (← get).vars[v]!
    m := (v, u) :: m
  let r := fun i => ((m.find? (·.1 == i)).map (·.2)).getD i
  return (renAll r cs, r)

def instances (s : Schema) (vs : List Nat) : P (List Clause) := do
  let e ← get
  return vs.map fun v => .fact s.isA[e.vars[v]!]! [.var v]

/-- One application whose nouns are all different ones: the only one a mapping can read a key or a mandatory role from. -/
def single : List Clause → Option (Nat × List Term)
  | [.fact f args] =>
    let vs := args.filterMap termVar
    if vs.length == args.length && vs.unique.length == vs.length then some (f, args) else none
  | _ => none

def roleOf (args : List Term) (v : Nat) : Option Nat := args.findIdx? (· == .var v)

/-- For each choice of the universals the clauses have a solution. -/
def solved (s : Schema) (text : String) (deontic : Bool) (univ : List Nat) (cs : List Clause) : P Constraint := do
  let denial ← pathOf ((← instances s univ) ++ [.no ((outerAll cs).unique.filter (!univ.contains ·)) cs])
  let shape := match single cs with
    | some (f, args) => match univ.filterMap (roleOf args) with
      | [r] => Shape.mandatory f r
      | _ => .other
    | none => .other
  return { text, deontic, shape, denials := [denial] }

/-- For each choice of the universals so many `v` solve the clauses, where any do. -/
def counted (text : String) (deontic : Bool) (univ : List Nat) (cs : List Clause) (v least : Nat) (most : Option Nat) : P (Option Constraint) := do
  let locals := (outerAll cs).unique.filter (!univ.contains ·)
  let roles := match single cs with
    | some (f, args) => if locals == [v] then some (f, univ.filterMap (roleOf args)) else none
    | none => none
  if most == some 1 then
    let (cs', r) ← again locals cs
    let denial ← pathOf (cs ++ cs' ++ [.cmp .ne (.var v) (.var (r v))])
    let shape := match roles with
      | some (f, rs) => Shape.unique f rs
      | none =>
        -- each fact joins the one that is told apart to one part of the key
        let parts := cs.filterMap fun
          | .fact f [.var a, .var b] => if a == v && univ.contains b then some (f, 1) else if b == v && univ.contains a then some (f, 0) else none
          | _ => none
        if parts.length == cs.length && locals == [v] then .external parts else .other
    return some { text, deontic, shape, denials := [denial] }
  if least ≤ 1 && most.isNone then return none
  let k ← newVar noType
  let count := Clause.agg .count (.var v) univ cs (.var k)
  let over ← match most with | some n => pure [← pathOf [count, .cmp .ge (.var k) (.lit (toString (n + 1)))]] | none => pure []
  let under ← if least ≤ 1 then pure [] else pure [← pathOf [count, .cmp .le (.var k) (.lit (toString (least - 1)))]]
  return some { text, deontic, shape := (match roles with | some (f, rs) => .frequency f rs least most | none => .other), denials := over ++ under }

/-- What a noun said with a number says of the clauses it stands in, for each choice of the universals. -/
def numbered (s : Schema) (text : String) (deontic : Bool) (univ : List Nat) (cs : List Clause) : P (List Constraint) := do
  let cards := (← get).cards
  if cards.isEmpty then return [← solved s text deontic univ cs]
  let mut out := []
  for (v, q) in cards do
    let .count least most orNone := q | continue
    if most.any (· < least) then throw "no number is that great and that small"
    if let some c := ← counted text deontic univ cs v least most then out := out ++ [c]
    if least > 0 && !orNone && !(out.any fun c => match c.shape with | .mandatory .. => true | _ => false) then out := out ++ [← solved s text deontic univ cs]
  return out

/-- Reads the sentence's own clause. Where one of its numbers belongs to a noun that another noun brought in, the numbers
are conditions on that noun. -/
def ownClause (c : Ctx) (i : Nat) (us : List Nat) : P Read := do
  let e ← get
  let r ← ranged (conj c i)
  let e' ← get
  let univ := us ++ e'.universals
  if r.cs.length > 1 && e'.cards.any (fun (v, _) => (outerAll r.cs).any fun u => u < v && !univ.contains u && !(e'.cards.any (·.1 == u))) then
    set e
    return ← ranged (conj c i) false
  return r

/-- What may not be. “More than one” and “no” say from the other side what “at most one” and “some” say. -/
def negative (c : Ctx) (text : String) (deontic : Bool) (i : Nat) (us : List Nat) : P (List Constraint) := do
  let e ← get
  let s := c.s
  let all := fun (r : Read) => if r.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract r.next c.xs.size)}”" else pure r
  modify fun e => { e with counting := true }
  let r ← all (← conj c i)
  modify fun e => { e with counting := false }
  let others := fun (cs : List Clause) (v : Option Nat) => if us.isEmpty then (outerAll cs).unique.filter (some · != v) else us
  match (← get).cards, r.cs with
  | [(v, .count least none false)], cs =>
    if least ≥ 2 then
      if let some x := ← counted text deontic (others cs (some v)) cs v 0 (some (least - 1)) then return [x]
  | [], [.no _ cs] => return [← solved s text deontic (others r.cs none) cs]
  | _, _ => pure ()
  set e
  let r ← all (← conj c i)
  let shape := match r.cs with
    | [.fact f [.var a, .var b]] => if a == b then Shape.ring f "irreflexive" else .exclusion
    | _ => .exclusion
  return [{ text, deontic, shape, denials := [← pathOf r.cs] }]

def negateCmp : Cmp → Cmp
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq

def isCmp : Clause → Bool
  | .cmp .. => true
  | _ => false

/-- What offends “if these then those”. -/
def implied (body head : List Clause) (before : Nat) : P (List Path) := do
  let e ← get
  let locals := ((outerAll head).filter fun v => v ≥ before && v < e.vars.size).unique
  if locals.isEmpty && head.length > 1 then
    head.mapM fun h => match h with
      | .cmp op a b => pathOf (body ++ [.cmp (negateCmp op) a b])
      | h => pathOf (body ++ [.no [] [h]])
  else match head with
    | [.cmp op a b] => return [← pathOf (body ++ [.cmp (negateCmp op) a b])]
    | [.no _ cs] => return [← pathOf (body ++ cs)]
    | _ => return [← pathOf (body ++ [.no locals head])]

/-- “if A then it is impossible that B” denies the two together, “then it is obligatory that” only warns. -/
def modalImplication (c : Ctx) (text : String) (b : Read) (k : Nat) : P (Option (List Constraint)) := do
  if !(saysAt c k ["it", "is"] && wordAt c (k+3) == "that") then return none
  let m := wordAt c (k+2)
  if !["impossible", "forbidden", "obligatory", "necessary"].contains m then return none
  let deontic := m == "forbidden" || m == "obligatory"
  let before := (← get).vars.size
  let h ← conj c (k+4)
  if h.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract h.next c.xs.size)}”"
  if m == "impossible" || m == "forbidden" then
    return some [{ text, deontic, shape := .exclusion, denials := [← pathOf (b.cs ++ h.cs)] }]
  return some [{ text, deontic, shape := .subset, denials := ← implied b.cs h.cs before }]

def ringDenials (f : Nat) (ty : Nat) (kind : String) (closure : Nat) : P (List Path) := do
  let x ← newVar ty; let y ← newVar ty; let z ← newVar ty
  let a := fun (p q : Nat) => Clause.fact f [.var p, .var q]
  let p ← match kind with
    | "irreflexive" => pure [[a x x]]
    | "asymmetric" => pure [[a x y, a y x]]
    | "antisymmetric" => pure [[a x y, a y x, .cmp .ne (.var x) (.var y)]]
    | "symmetric" => pure [[a x y, .no [] [a y x]]]
    | "transitive" => pure [[a x y, a y z, .no [] [a x z]]]
    | "intransitive" => pure [[a x y, a y z, a x z]]
    | "reflexive" => pure [[a x y, .no [] [a x x]], [a x y, .no [] [a y y]]]
    | "purely reflexive" => pure [[a x y, .cmp .ne (.var x) (.var y)]]
    | "acyclic" => pure [[a x x], [a x y, .fact closure [.var y, .var x]]]
    | "strongly intransitive" => pure [[a x y, a x z, .fact closure [.var z, .var y]]]
    | _ => throw s!"no ring constraint is called {kind}"
  p.mapM pathOf

def ringKinds : List String :=
  ["irreflexive", "asymmetric", "antisymmetric", "symmetric", "transitive", "intransitive", "reflexive", "purely reflexive",
    "acyclic", "strongly intransitive"]

/-- What a sentence comes to. -/
inductive Meaning where
  | constraints (cs : List Constraint)
  | rules (rs : List Rule)
  | facts (fs : List Fact)
  | nothing
  deriving Inhabited

def itemWord : Item → String
  | .w s => s
  | _ => ""

def findSeq (xs : Array Item) (ws : List String) (from' : Nat := 0) : Option Nat := Id.run do
  let n := ws.length
  for i in [from':xs.size + 1 - n] do
    if (List.range n).all fun k => itemWord xs[i + k]! == ws[k]! then return some i
  return none

/-- The roles a list of nouns names in an application, each noun taking the first role of its kind that is left. -/
def rolesNamed (s : Schema) (slots : Array Slot) (nouns : Array Slot) : Option (List Nat) := Id.run do
  let mut used : List Nat := []
  for n in nouns do
    let cand := (List.range slots.size).filter fun j =>
      !used.contains j && related s slots[j]!.ty n.ty && (n.sub == "" || slots[j]!.sub == "" || slots[j]!.sub == n.sub)
    let cand := (cand.filter fun j => slots[j]!.ty == n.ty && (n.adj == "" || slots[j]!.adj == n.adj)) ++ cand
    match cand.head? with
    | some j => used := used ++ [j]
    | none => return none
  return some used

/-- How often what fills the roles occurs in the population of a fact type. -/
def population (s : Schema) (text : String) (deontic : Bool) (f : Nat) (roles : List Nat) (least : Nat) (most : Option Nat) : P (List Constraint) := do
  let ps := s.facts[f]!.players
  let n := ps.size
  let xs ← (List.range n).mapM fun i => newVar ps[i]!
  let others := (List.range n).filter (!roles.contains ·)
  if most == some 1 && least ≤ 1 then
    let ys ← (List.range n).mapM fun i => if roles.contains i then pure xs[i]! else newVar ps[i]!
    let denials ← others.mapM fun i => pathOf [.fact f (xs.map .var), .fact f (ys.map .var), .cmp .ne (.var xs[i]!) (.var ys[i]!)]
    return [{ text, deontic, shape := .unique f roles, denials }]
  if others.isEmpty then throw "a fact occurs in a population once"
  let over := match others with | [o] => Term.var xs[o]! | _ => .lit ""
  let k ← newVar noType
  let count := Clause.agg .count over (roles.map (xs[·]!)) [.fact f (xs.map .var)] (.var k)
  let over ← match most with | some n => pure [← pathOf [count, .cmp .ge (.var k) (.lit (toString (n + 1)))]] | none => pure []
  let under ← if least ≤ 1 then pure [] else pure [← pathOf [count, .cmp .le (.var k) (.lit (toString (least - 1)))]]
  return [{ text, deontic, shape := .frequency f roles least most, denials := over ++ under }]

/-- How many instances may play the one role of `f`. -/
def cardinality (s : Schema) (text : String) (deontic : Bool) (f : Nat) (least : Nat) (most : Option Nat) : P (List Constraint) := do
  let v ← newVar s.facts[f]!.players[0]!
  let k ← newVar noType
  let some' := Clause.fact f [.var v]
  let count := Clause.agg .count (.var v) [] [some'] (.var k)
  let over ← match most with
    | some 0 => pure [← pathOf [some']]
    | some n => pure [← pathOf [count, .cmp .ge (.var k) (.lit (toString (n + 1)))]]
    | none => pure []
  let none' ← if least == 0 then pure [] else pure [← pathOf [.no [v] [some']]]
  let under ← if least ≤ 1 then pure [] else pure [← pathOf [count, .cmp .le (.var k) (.lit (toString (least - 1)))]]
  return [{ text, deontic, shape := .cardinality f least most, denials := over ++ none' ++ under }]

def slotAt (xs : Array Item) (i : Nat) : Option Slot := match xs[i]? with | some (.s y) => some y | _ => none

/-- The nouns of “A, B and C” from place `i`, and the place after them. -/
def nounList (xs : Array Item) (i : Nat) : Array Slot × Nat := Id.run do
  let mut out := #[]
  let mut j := i
  while j < xs.size do
    match xs[j]! with
    | .s y => out := out.push y; j := j + 1
    | _ => break
    let w := match xs[j]? with | some x => itemWord x | none => ""
    let more := fun (k : Nat) => match slotAt xs k with | some y => y.quant == .bare || y.quant == .article || y.quant == .each | none => false
    if (w == "," || w == "and") && more (j+1) then j := j + 1
    else if w == "," && (xs[j+1]?.map itemWord) == some "and" && more (j+2) then j := j + 2
    else break
  return (out, j)

def universal (y : Slot) : P Nat := do
  let v ← newVar y.ty
  nameVar { y with adj := y.adj } v
  modify fun e => { e with universals := e.universals ++ [v] }
  return v

/-- The clauses that stand between semicolons, each with nouns of its own. -/
partial def choices (c : Ctx) (i : Nat) : P (List (List Clause × List Nat)) := do
  let names := (← get).names
  let before := (← get).vars.size
  let r ← conj c i
  let locals := (outerAll r.cs).unique.filter (· ≥ before)
  modify fun e => { e with names }
  let k := if wordAt c r.next == ";" || wordAt c r.next == "or" then r.next + 1 else r.next
  let k := if k > r.next && (wordAt c k == "or" || wordAt c k == "and") then k + 1 else k
  if k > r.next then return (r.cs, locals) :: (← choices c k)
  if r.next < c.xs.size then throw "words are left over"
  return [(r.cs, locals)]

def chosen (s : Schema) (text : String) (deontic : Bool) (most least : Bool) (univ : List Nat) (cs : List (List Clause × List Nat)) :
    P (List Constraint) := do
  let mut out := []
  if most then
    let mut ds := []
    for i in [0:cs.length] do
      for j in [i+1:cs.length] do ds := ds ++ [← pathOf (cs[i]!.1 ++ cs[j]!.1)]
    out := out ++ [{ text, deontic, shape := .exclusion, denials := ds }]
  if least then
    let denial ← pathOf ((← instances s univ) ++ cs.map fun (c, l) => .no l c)
    out := out ++ [{ text, deontic, denials := [denial] }]
  return out

/-- “at most once”, “exactly 2 times”, “at least 2 and at most 5 times” from place `i`. -/
def times (c : Ctx) (i : Nat) : Option (Nat × Option Nat × Nat) :=
  (countAt (wordAt c) (fun w => if w == "once" then some 1 else if w == "twice" then some 2 else numberWord w) i).bind fun (a, b, k) =>
    if wordAt c k == "times" then some (a, b, k + 1) else if ["once", "twice"].contains (wordAt c (k - 1)) then some (a, b, k) else none

/-- A fact type named from place `i` to `j`, with the role of each noun in it. -/
def factSaid (c : Ctx) (i j : Nat) : Option (Nat × Array Slot × Array Nat) :=
  let xs : Array Item := c.xs.extract i j
  let xs : Array Item := match xs[0]? with
    | some (Item.q q) => if xs.size == 1 then c.v.items (((Scan.sentences "" q)[0]?.map (·.toks)).getD #[]) else xs
    | _ => xs
  (c.v.tree.walk xs 0 0 #[] []).findSome? fun m =>
    if m.next == xs.size then (bestFact c.s m).map fun (f, r) => (f, m.slots, c.s.facts[f]!.readings[r]!.order) else none

/-- The fact type from `i` to `j` and the roles that the nouns name in it. -/
def rolesIn (c : Ctx) (i j : Nat) (nouns : Array Slot) : P (Nat × List Nat) := do
  let some (f, slots, order) := factSaid c i j | throw "it names no declared fact type"
  let some places := rolesNamed c.s slots nouns | throw "a noun plays no role in the fact type"
  return (f, places.map (order[·]!))

/-- The clauses from place `i` that commas, semicolons and `and` join. -/
partial def listed' (c : Ctx) (i : Nat) : P Read := do
  let r ← conj c i
  if wordAt c r.next == ";" then
    let r2 ← listed' c (if wordAt c (r.next + 1) == "and" then r.next + 2 else r.next + 1)
    return { r2 with cs := r.cs ++ r2.cs }
  return r

/-- “Context: ... In this context, each A, B combination is associated with at most one C.” -/
def inContext (c : Ctx) (text : String) (deontic : Bool) (i : Nat) : P (List Constraint) := do
  let r ← listed' c i
  if wordAt c r.next != "." || !saysAt c (r.next + 1) ["In", "this", "context", ","] then throw "no context is closed"
  let k := r.next + 5
  let (nouns, k) := nounList c.xs k
  if nouns.isEmpty then throw "no noun after the context"
  let known := fun (y : Slot) => do
    let some v := findVar c.s { y with quant := .that } (← get) | throw "a noun is not of the context"
    return v
  let us ← nouns.toList.mapM known
  let k := if wordAt c k == "combination" then k + 1 else k
  if saysAt c k ["is", "associated", "with"] then
    let some y := slotAt c.xs (k + 3) | throw "no noun is told apart"
    let .count least most _ := y.quant | throw "no number"
    if k + 4 < c.xs.size then throw "words are left over"
    let v ← known y
    let some x ← counted text deontic us r.cs v least most | throw "it says nothing"
    return [x]
  if wordAt c k == "occurs" then
    if let some (least, most, n) := times c (k + 1) then
      if n == c.xs.size then
        let k ← newVar noType
        let count := Clause.agg .count (.lit "") us r.cs (.var k)
        let over ← match most with | some n => pure [← pathOf [count, .cmp .ge (.var k) (.lit (toString (n + 1)))]] | none => pure []
        let under ← if least ≤ 1 then pure [] else pure [← pathOf [count, .cmp .le (.var k) (.lit (toString (least - 1)))]]
        return [{ text, deontic, denials := over ++ under }]
  throw "it says neither how many nor how often"

/-! ### The values a type or a role may have -/

inductive Lex where
  | v (s : String)
  | w (s : String)
  deriving BEq, Repr, Inhabited

/-- The values, brackets and words of a list of values. -/
def lexValues (ts : List Tok) : List Lex :=
  ts.flatMap fun
    | .q s | .qq s => [.v s]
    | .w s => Id.run do
      let cs := Text.codes s
      let mut out : List Lex := []
      let mut from' := 0
      let mut i := 0
      let word := fun (a b : Nat) => if a == b then [] else
        let x := Text.ofCodes (cs.extract a b)
        [if isNumeral x then Lex.v x else .w x]
      while i < cs.size do
        let c := cs[i]!
        let n := if [40, 41, 44, 91, 93, 123, 125].contains c then 1 else if c == 46 && i + 1 < cs.size && cs[i+1]! == 46 then 2 else 0
        if n == 0 then i := i + 1
        else
          out := out ++ word from' i ++ [.w (Text.ofCodes (cs.extract i (i + n)))]
          i := i + n; from' := i
      return out ++ word from' cs.size

def greatest (a : String × Bool) : List Lex → Range × List Lex
  | .w "to" :: .v b :: r => ({ low := some a, high := some (b, true) }, r)
  | .w "to" :: .w "at" :: .w "most" :: .v b :: r | .w "and" :: .w "at" :: .w "most" :: .v b :: r
    => ({ low := some a, high := some (b, true) }, r)
  | .w "to" :: .w "below" :: .v b :: r | .w "and" :: .w "below" :: .v b :: r => ({ low := some a, high := some (b, false) }, r)
  | r => ({ low := some a }, r)

/-- “'a', 'b'”, “at least 0 and below 10”, “[20..270]”, “(0..1], 5”: every value and every range. -/
partial def ranges (xs : List Lex) (out : List Range) : Except String (List Range) := do
  let one := fun (r : Range) (rest : List Lex) => do
    if let (some (a, ca), some (b, cb)) := (r.low, r.high) then
      if valueLess b a || (!(ca && cb) && !valueLess a b) then throw s!"no value is from {a} to {b}"
    ranges rest (out ++ [r])
  match xs with
  | [] => if out.isEmpty then throw "it names no value" else return out
  | .w "," :: r | .w "and" :: r | .w "or" :: r => if out.isEmpty then throw "it names no value first" else ranges r out
  | .w "at" :: .w "least" :: .v a :: r => let (x, r) := greatest (a, true) r; one x r
  | .w "above" :: .v a :: r => let (x, r) := greatest (a, false) r; one x r
  | .w "at" :: .w "most" :: .v b :: r => one { high := some (b, true) } r
  | .w "below" :: .v b :: r => one { high := some (b, false) } r
  | .w o :: .v a :: .w ".." :: .v b :: .w c :: r =>
    if ["[", "("].contains o && ["]", ")"].contains c then one { low := some (a, o == "["), high := some (b, c == "]") } r else throw s!"“{o}” is no value"
  | .w o :: .v a :: .w ".." :: .w c :: r =>
    if ["[", "("].contains o && ["]", ")"].contains c then one { low := some (a, o == "[") } r else throw s!"“{o}” is no value"
  | .w o :: .w ".." :: .v b :: .w c :: r =>
    if ["[", "("].contains o && ["]", ")"].contains c then one { high := some (b, c == "]") } r else throw s!"“{o}” is no value"
  | .w "{" :: r => ranges r out
  | [.w "}"] => ranges [] out
  | .v a :: .w ".." :: .v b :: r | .v a :: .w "to" :: .v b :: r => one { low := some (a, true), high := some (b, true) } r
  | .v a :: .w ".." :: r => one { low := some (a, true) } r
  | .w ".." :: .v b :: r => one { high := some (b, true) } r
  | .v a :: r => one { low := some (a, true), high := some (a, true) } r
  | .w x :: _ => throw s!"“{x}” is no value"

/-- The clauses that a value in a range solves. A range of numbers holds no text, which stands after every number. -/
def Range.holds (r : Range) (v : Term) : List Clause :=
  match r.low, r.high with
  | some (a, true), some (b, true) =>
    if a == b && !isNumeral a then [.cmp .eq v (.lit a)] else [.cmp .ge v (.lit a), .cmp .le v (.lit b)]
  | low, high =>
    (match low with
      | some (a, closed) => Clause.cmp (if closed then .ge else .gt) v (.lit a) :: (if high.isNone && isNumeral a then [.cmp .lt v (.lit "")] else [])
      | none => [])
    ++ (match high with | some (b, closed) => [.cmp (if closed then .le else .lt) v (.lit b)] | none => [])

/-! What an instance has by the name of a role: `salary` for the Salary that an Employee has. -/

/-- `endDate` for the End Date in Project has End Date, `firstName` where it has first- Name. -/
def roleName (adj name : String) : String :=
  let x := camel (adj.swap "-" "" ++ " " ++ name)
  (x.upto 1).lower ++ x.rest 1

/-- The fact types in which an instance of `t` has something by a name, each with its role and the other one. -/
def attributes (s : Schema) (t : Nat) (name : String) : List (Nat × Nat × Nat) :=
  let name := (name.parts "(").headD name
  (List.range s.facts.size).flatMap fun f =>
    let ft := s.facts[f]!
    if ft.players.size != 2 || ft.kind != .said then [] else
    [(0, 1), (1, 0)].filterMap fun (a, b) =>
      let adjs := ft.readings.toList.filterMap fun r => (r.order.findIdx? (· == b)).map fun j => r.adjs[j]!
      if s.isSub t ft.players[a]! && ("" :: adjs).any (fun adj => roleName adj (s.tname ft.players[b]!) == name) then some (f, a, b) else none

structure Side where
  term : Term
  cs : List Clause

/-- “new salary”, “old salary”, “salary” or a value from place `i`, of the instance `x` names. -/
def side (c : Ctx) (t x i : Nat) : P (Side × Nat) := do
  let when' := wordAt c i
  let k := if ["new", "old", "existing"].contains when' then i + 1 else i
  match c.xs[k]? with
  | some (.q q) => return ({ term := .lit q, cs := [] }, k + 1)
  | some item =>
    let name := match item with | .s y => roleName y.adj (c.s.tname y.ty) | .w w => w | .q q => q
    if k == i && isNumeral name then return ({ term := .lit name, cs := [] }, k + 1)
    match attributes c.s t name with
    | [(f, a, b)] =>
      let v ← newVar c.s.facts[f]!.players[b]!
      let args := if a < b then [Term.var x, .var v] else [.var v, .var x]
      return ({ term := .var v, cs := [if when' == "old" then .old f args else .fact f args] }, k + 1)
    | [] => throw s!"{c.s.tname t} has no {name}"
    | _ => throw s!"{c.s.tname t} has {name} in two ways"
  | none => throw "a side is missing"

def comparator (c : Ctx) (i : Nat) : Option (Cmp × Nat) :=
  let ways := comparisons.flatMap fun (op, ws) => ws.map fun w => (op, words w)
  let ways := ways.filter fun (_, ws) => saysAt c i ws
  (ways.foldl (fun (best : Option (Cmp × Nat)) (op, ws) => match best with
    | some (_, n) => if ws.length > n then some (op, ws.length) else best
    | none => some (op, ws.length)) none).map fun (op, n) => (op, i + n)

/-- “new salary >= old salary” and “in case old status = 'a': new status = 'b' ... end cases”, for an instance. -/
def change (c : Ctx) (text : String) (deontic : Bool) (y : Slot) (i : Nat) : P (List Constraint) := do
  let x ← newVar y.ty
  if !saysAt c i ["in", "case"] then
    let (a, k) ← side c y.ty x i
    let some (op, k) := comparator c k | throw "no comparison"
    let (b, k) ← side c y.ty x k
    if (a.cs ++ b.cs).countP (fun | .old .. => true | _ => false) > 1 then throw "it compares what was with what was"
    if k < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract k c.xs.size)}”"
    return [{ text, deontic, denials := [← pathOf (a.cs ++ b.cs ++ [.cmp (negateCmp op) a.term b.term])] }]
  let (a, k) ← side c y.ty x (i + 2)
  if !(a.cs.any fun | .old .. => true | _ => false) || wordAt c k != "=" then throw "a case is of an old value"
  let mut k := k + 1
  let mut new' : Option Side := none
  let mut ways : List (String × String) := []
  while !(saysAt c k ["end", "cases"] || saysAt c k ["end", "case"]) do
    let some (.q from') := c.xs[k]? | throw "no old value"
    if wordAt c (k + 1) != ":" || wordAt c (k + 2) != "new" then throw "no new value"
    let (b, j) ← side c y.ty x (k + 2)
    let b := match new' with | some b => b | none => b
    new' := some b
    if wordAt c j == "=" then
      let some (.q to) := c.xs[j + 1]? | throw "no new value"
      ways := ways ++ [(from', to)]; k := j + 2
    else if wordAt c j == "in" && wordAt c (j + 1) == "(" then
      k := j + 2
      while wordAt c k != ")" do
        let some (.q to) := c.xs[k]? | throw "no new value"
        ways := ways ++ [(from', to)]
        k := if wordAt c (k + 1) == "," then k + 2 else k + 1
      k := k + 1
    else throw "a new value is one, or in a list"
  if k + 2 < c.xs.size then throw "words are left over"
  let some b := new' | throw "no case"
  let others := ways.map fun (o, n) => Clause.no [] [.cmp .eq a.term (.lit o), .cmp .eq b.term (.lit n)]
  return [{ text, deontic, denials := [← pathOf (a.cs ++ b.cs ++ others)] }]

/-- “it is obligatory that” and the like at place `i`: what it says, and the place after it. -/
def modal (c : Ctx) (i : Nat) : Option (String × Nat) :=
  if saysAt c i ["it", "is"] && wordAt c (i+3) == "that" && wordAt c (i+2) != "not" then some (wordAt c (i+2), i + 4) else none

/-- Whether what is said on one side is said on the other, for each choice of the universals. -/
def bothWays (text : String) (deontic : Bool) (us : List Nat) (a b : List Clause) : P Constraint := do
  let no := fun (cs : List Clause) => Clause.no ((outerAll cs).unique.filter (!us.contains ·)) cs
  return { text, deontic, shape := .subset, denials := [← pathOf (a ++ [no b]), ← pathOf (b ++ [no a])] }

/-- A sentence that constrains, from place `i`, its modality already read. -/
partial def constraint (c : Ctx) (text : String) (deontic : Bool) (i : Nat) : P (List Constraint) := do
  let w := wordAt c i
  let n := c.xs.size
  let left := fun {α : Type} (k : Nat) => (throw s!"words are left over: “{itemsText c.s (c.xs.extract k n)}”" : P α)
  let whole := fun (r : Read) => if r.next < n then left r.next else pure r
  if w == "context" && wordAt c (i+1) == ":" then return ← inContext c text deontic (i+2)
  if w == "if" then
    let b ← conj c (i+1)
    let k := if wordAt c b.next == "," then b.next + 1 else b.next
    if wordAt c k != "then" then throw "an if without a then"
    let before := (← get).vars.size
    if let some cs := ← modalImplication c text b (k+1) then return cs
    let (hs, k) ← alternatives c (k+1)
    if k < n then left k
    match hs with
    | [h] => return [{ text, deontic, shape := .subset, denials := ← implied b.cs h before }]
    | _ =>
      let nos := hs.map fun h => Clause.no ((outerAll h).unique.filter (· ≥ before)) h
      return [{ text, deontic, shape := .subset, denials := [← pathOf (b.cs ++ nos)] }]
  if saysAt c i ["for", "each", "population", "of"] then
    -- “for each population of "R", the number of A instances is at most 3”
    let some k := findSeq c.xs [",", "the", "number", "of"] i | throw "no number of instances"
    let some y := slotAt c.xs (k+4) | throw "no noun"
    let (f, rs) ← rolesIn c (i+4) k #[y]
    if c.s.facts[f]!.players.size != 1 || rs.length != 1 then throw "its fact type has not one role"
    if !saysAt c (k+5) ["instances", "is"] then throw "no number of instances"
    let some (least, most, j) := countAt (wordAt c) numberWord (k+7) | throw "no number"
    if j < n then left j
    return ← cardinality c.s text deontic f least most
  if saysAt c i ["each", "population", "of"] then
    let some y := slotAt c.xs (i+3) | throw "no noun"
    if wordAt c (i+4) != "contains" then throw "it says not what a population contains"
    let some (least, most, j) := countAt (wordAt c) numberWord (i+5) | throw "no number"
    if !["instance", "instances"].contains (wordAt c j) then throw "no number of instances"
    if j + 1 < n then left (j+1)
    return ← cardinality c.s text deontic c.s.isA[y.ty]! least most
  if w == "for" then
    let j := if saysAt c (i+1) ["each", "pair", "of"] then i + 4 else i + 1
    let (nouns, k) := nounList c.xs j
    if nouns.isEmpty then throw "no noun after for each"
    let k := if wordAt c k == "," then k + 1 else k
    if nouns.size == 1 && (["new", "old", "existing"].contains (wordAt c k) || saysAt c k ["in", "case"]
        || (wordAt c k != "" && !(attributes c.s nouns[0]!.ty (wordAt c k)).isEmpty)) then
      return ← change c text deontic nouns[0]! k
    let us ← nouns.toList.mapM universal
    if let some (m, j) := modal c k then
      match m with
      | "possible" | "permitted" => return []
      | "impossible" | "forbidden" => return ← negative c text (m == "forbidden") j us
      | "obligatory" | "necessary" => return ← forEach (m == "obligatory") us j
      | _ => throw s!"no modality is called {m}"
    return ← forEach deontic us k
  if saysAt c i ["in", "each", "population", "of"] then
    let some k := findSeq c.xs [","] i | throw "no comma after the population"
    let (nouns, j) := nounList c.xs (k+1)
    if nouns.isEmpty then throw "no noun"
    let j := if wordAt c j == "combination" then j + 1 else j
    if wordAt c j != "occurs" then throw "it says not how often"
    let some (least, most, e) := times c (j+1) | throw "it says not how often"
    if e < n then left e
    let (f, rs) ← rolesIn c (i+4) k nouns
    return ← population c.s text deontic f rs least most
  let (nouns, k) := nounList c.xs i
  if nouns.size > 0 && nouns[0]!.quant == .each then
    let k := if wordAt c k == "combination" then k + 1 else k
    if saysAt c k ["in", "the", "population", "of"] then
      let some j := findSeq c.xs ["occurs", "there"] k | throw "it says not how often"
      let some (least, most, e) := times c (j+2) | throw "it says not how often"
      if e < n then left e
      let (f, rs) ← rolesIn c (k+4) j nouns
      return ← population c.s text deontic f rs least most
    if wordAt c k == "occurs" then
      let some (least, most, e) := times c (k+1) | throw "it says not how often"
      if !saysAt c e ["in", "the", "population", "of"] then throw "no population"
      let (f, rs) ← rolesIn c (e+4) n nouns
      return ← population c.s text deontic f rs least most
  if nouns.size > 1 && saysAt c k ["are", "mutually", "exclusive"] then
    if !(saysAt c (k+3) ["subtypes", "of"] && k + 6 == n) && k + 3 != n then left (k+3)
    return [← apart nouns]
  match slotAt c.xs i with
  | some y =>
    if saysAt c (i+1) ["is", "partitioned", "into"] then
      let (parts, k) := nounList c.xs (i+4)
      if k < n || parts.size < 2 then throw "it says not into what"
      let v ← newVar y.ty
      let none' ← pathOf (Clause.fact c.s.isA[y.ty]! [.var v] :: parts.toList.map fun p => .no [] [.fact c.s.isA[p.ty]! [.var v]])
      return [← apart parts, { text, deontic, denials := [none'] }]
    if y.quant == .no then
      -- none does, not even one that another noun names
      if saysAt c (i+1) ["may", "cycle", "back", "to", "itself"] then
        let k := i + 6
        let k := if saysAt c k ["via", "one", "or", "more", "traversals"] then k + 5 else k
        if wordAt c k != "through" then throw "no fact type to go through"
        let some (f, _, _) := factSaid c (k+1) n | throw "it goes through no declared fact type"
        if c.s.facts[f]!.players.size != 2 then throw "its fact type has not two roles"
        return [{ text, deontic, shape := .ring f "acyclic" }]
      -- “No Person wrote and reviewed the same Book”
      if let some z := slotAt c.xs (n-1) then
        if z.art == "the same" then
          let between := splitItems (c.xs.extract (i+1) (n-1)) "and"
          if between.size > 1 && between.all (fun part => part.size > 0 && part.all fun | .w _ => true | _ => false) then
            let u ← universal y
            let v ← universal z
            let cs ← between.toList.mapM fun part => do
              let c' := { c with xs := #[Item.s { y with quant := .ref u }] ++ part ++ #[.s { z with quant := .ref v }] }
              let r ← conj c' 0
              if r.next < c'.xs.size then throw "words are left over"
              return r.cs
            return [{ text, deontic, shape := .exclusion, denials := [← pathOf cs.flatten] }]
      return ← negative { c with xs := c.xs.set! i (.s { y with quant := .some }) } text deontic i []
    -- one or the other
    if (findSeq c.xs ["or"] i).isSome then
      if y.quant != .each then throw "it says not of whom"
      let u ← universal y
      let c' := { c with xs := c.xs.set! i (.s { y with quant := .ref u }) }
      let (alts, k) ← alternatives c' i
      if k < n then left k
      return ← chosen c.s text deontic false true [u] (alts.map fun a => (a, (outerAll a).unique.filter (· != u)))
    let r ← whole (← ownClause c i [])
    let e ← get
    if e.universals.isEmpty && e.cards.isEmpty then throw "it says neither each nor how many"
    return ← numbered c.s text deontic e.universals r.cs
  | none => throw "it opens with no noun"
where
  apart (nouns : Array Slot) : P Constraint := do
    let v ← newVar nouns[0]!.ty
    let pairs := (List.range nouns.size).flatMap fun a => ((List.range nouns.size).filter (a < ·)).map fun b => (a, b)
    let is := fun (k : Nat) => Clause.fact c.s.isA[nouns[k]!.ty]! [.var v]
    return { text, deontic, shape := .exclusion, denials := ← pairs.mapM fun (a, b) => pathOf [is a, is b] }
  /-- what is said for each of the nouns before, from place `k` -/
  forEach (deontic : Bool) (us : List Nat) (k : Nat) : P (List Constraint) := do
    let n := c.xs.size
    let left := fun {α : Type} (k : Nat) => (throw s!"words are left over: “{itemsText c.s (c.xs.extract k n)}”" : P α)
    for (ws, most, least) in [(["at", "most", "one", "of", "the", "following", "holds"], true, false),
        (["exactly", "one", "of", "the", "following", "holds"], true, true),
        (["at", "least", "one", "of", "the", "following", "holds"], false, true)] do
      if saysAt c k ws then
        let m := k + ws.length
        return ← chosen c.s text deontic most least us (← choices c (if wordAt c m == ":" then m + 1 else m))
    if saysAt c k ["all", "or", "none", "of", "the", "following", "hold"] then
      let m := k + 7
      let cs := (← choices c (if wordAt c m == ":" then m + 1 else m)).map (·.1)
      let no := fun (cs : List Clause) => Clause.no ((outerAll cs).unique.filter (!us.contains ·)) cs
      let denials ← (List.range cs.length).mapM fun i => pathOf (cs[i]! ++ [no cs[(i+1) % cs.length]!])
      return [{ text, deontic, shape := .subset, denials }]
    if wordAt c k == "if" then return ← constraint c text deontic k
    for ws in [["if", "and", "only", "if"], ["iff"]] do
      if let some p := findSeq c.xs ws k then
        let a ← conj { c with xs := c.xs.extract 0 p } k
        if a.next < p then left a.next
        let b ← conj c (p + ws.length)
        if b.next < n then left b.next
        return [← bothWays text deontic us a.cs b.cs]
    -- “that A owns that B at most once”
    if let some p := findSeq c.xs ["at", "most", "once"] k then
      if p + 3 == n then
        let r ← conj { c with xs := c.xs.extract 0 p } k
        match r.cs with
        | [.fact f args] => return ← population c.s text deontic f (us.filterMap (roleOf args)) 0 (some 1)
        | _ => throw "it names no declared fact type"
    if (findSeq c.xs ["or"] k).isSome then
      let (alts, j) ← alternatives c k
      if j < n then left j
      return ← chosen c.s text deontic false true us (alts.map fun a => (a, (outerAll a).unique.filter (!us.contains ·)))
    let r ← ownClause c k us
    if r.next < n then left r.next
    return ← numbered c.s text deontic (us ++ (← get).universals).unique r.cs

/-! ### Rules -/

/-- The head and the bodies of “H if B”, “H iff B” and “if B then H”. -/
def ruleParts (c : Ctx) : Option (Nat × Nat × Nat × Bool) :=
  -- where the head starts and ends, where the body starts, and whether it is the only condition
  if itemWord c.xs[0]! == "if" then
    (findSeq c.xs ["then"]).map fun k => (k + 1, c.xs.size, 1, false)
  else
    match findSeq c.xs ["if", "and", "only", "if"] with
    | some k => some (0, k, k + 4, true)
    | none => match findSeq c.xs ["iff"] with
      | some k => some (0, k, k + 1, true)
      | none => (findSeq c.xs ["if"]).map fun k => (0, k, k + 1, false)

/-- A sentence that says what follows from what. It gives rules where its conclusion is a derived fact type and every
noun of it is bound, and a constraint where the conclusion is entered. -/
def implication (c : Ctx) (text : String) (marked : Bool) : P Meaning := do
  let some (h0, h1, b0, only) := ruleParts c | throw "no if"
  let bodyFirst := h0 > b0
  if bodyFirst && saysAt c h0 ["it", "is"] && wordAt c (h0+3) == "that" && wordAt c (h0+2) != "not" && !marked then
    let b ← conj { c with xs := c.xs.extract 0 (h0 - 1) } b0
    if let some cs := ← modalImplication c text b h0 then return .constraints cs
  let cb := if bodyFirst then { c with xs := c.xs.extract 0 (h0 - 1) } else c
  let ch := { c with xs := c.xs.extract 0 h1 }
  let readHead := do
    let r ← ranged (conj ch h0) false
    if r.next < h1 then throw s!"words are left over: “{itemsText c.s (ch.xs.extract r.next h1)}”"
    return r
  let readBody := do
    let (alts, n) ← alternatives cb b0
    if n < cb.xs.size then throw s!"words are left over: “{itemsText c.s (cb.xs.extract n cb.xs.size)}”"
    return alts
  let (head, alts, mid) ← if bodyFirst then do
      let b ← readBody
      let mid := (← get).vars.size
      pure ((← readHead), b, mid)
    else do
      let h ← readHead
      let mid := (← get).vars.size
      pure (h, (← readBody), mid)
  let e ← get
  let derived := fun (f : Nat) => c.s.facts[f]!.mark.derived
  -- a noun of the head narrower than its role is a condition of the rule
  let isIsA := fun (x : Clause) => match x with | .fact f _ => (match c.s.facts[f]!.kind with | .isA _ => true | _ => false) | _ => false
  let facts := head.cs.filter fun x => !isIsA x
  -- “Academic is a Teacher” concludes the kind, the noun says what it is a kind of
  let kinds := head.cs.filterMap fun | .fact f _ => (match c.s.facts[f]!.kind with | .isA t => some t | _ => none) | _ => none
  let above := fun (x : Clause) => match x with
    | .fact f _ => (match c.s.facts[f]!.kind with | .isA t => kinds.any fun u => u != t && c.s.isSub u t | _ => false)
    | _ => false
  let facts := if facts.isEmpty then head.cs.filter (!above ·) else facts
  let conds := head.cs.filter fun x => !facts.contains x && !(above x && facts.length == 1)
  let bound := fun (b : List Clause) (args : List Term) => (args.filterMap termVar).all (outerAll (b ++ conds)).contains
  let isRule := match facts with
    | [.fact f args] => (marked || derived f) && alts.all fun b => bound b args
    | _ => false
  if isRule then
    match facts with
    | [.fact f args] =>
      return .rules (alts.map fun b => { text, head := f, args, body := { vars := e.vars, clauses := b ++ conds } })
    | _ => throw "no conclusion"
  if marked then
    match facts with
    | [.fact _ args] => throw s!"its conclusion names what its condition does not: {args.length} places"
    | _ => throw "its conclusion is not one fact"
  let [b] := alts | throw "a constraint with an or in its condition"
  -- “H if B” reads the head first, so what only it names stands before the body's nouns
  let headOnly := (outerAll head.cs).unique.filter (!(outerAll b).contains ·)
  let _ := mid
  let one : P (List Path) := do
    if headOnly.isEmpty then implied b head.cs e.vars.size
    else return [← pathOf (b ++ [.no headOnly head.cs])]
  let mut cs : List Constraint := [{ text, shape := .subset, denials := ← one }]
  if only then
    let bodyOnly := (outerAll b).unique.filter (!(outerAll head.cs).contains ·)
    cs := cs ++ [{ text, shape := .subset, denials := [← pathOf (head.cs ++ [.no bodyOnly b])] }]
  return .constraints cs

/-- “Each Teacher is an Academic that teaches some Subject.” and “Each TeachingProf is both a Teacher and a Professor.” -/
def subtypeRule (c : Ctx) (text : String) : P (Option Rule) := do
  let some y := slotAt c.xs 0 | return none
  if y.quant != .each || wordAt c 1 != "is" then return none
  let v ← newVar y.ty
  let head := c.s.isA[y.ty]!
  let mk := fun (cs : List Clause) => do
    let vars := (← get).vars
    -- the variable ranges over the supertype while the condition is read
    return some ({ text, head, args := [.var v], body := { vars, clauses := cs } } : Rule)
  if wordAt c 2 == "both" then
    let (ns, k) := nounList c.xs 3
    if k < c.xs.size || ns.size < 2 then return none
    return ← mk (ns.toList.map fun n => .fact c.s.isA[n.ty]! [.var v])
  let some u := slotAt c.xs 2 | return none
  if u.quant != .article || !(c.s.isSub y.ty u.ty) then return none
  nameVar u v; nameVar { y with quant := .bare } v
  modify fun e => { e with vars := e.vars.set! v u.ty }
  let isa := Clause.fact c.s.isA[u.ty]! [.var v]
  if c.xs.size == 3 then return none
  if !["that", "who", "which", "where"].contains (wordAt c 3) then return none
  let r ← conj c 4 (some v) (wordAt c 3 != "where")
  if r.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract r.next c.xs.size)}”"
  mk (isa :: r.cs)

/-! ### Facts -/

def groundFact : Clause → Option Fact
  | .fact f args => (args.mapM fun | Term.lit s => some s | _ => none).map fun a => { f, args := a }
  | _ => none

/-- A sentence that says facts: every noun of it with its value. -/
def factsSaid (c : Ctx) : Except String (List Fact) := do
  if c.xs.size == 3 && wordAt c 1 == "is" then
    if let (some a, some b) := (slotAt c.xs 0, slotAt c.xs 2) then
      if let some l := a.lit then
        if b.lit.isNone && related c.s a.ty b.ty then return [{ f := c.s.isA[b.ty]!, args := [l] }]
  if c.xs.size == 1 then
    if let some a := slotAt c.xs 0 then
      if let some l := a.lit then return [{ f := c.s.isA[a.ty]!, args := [l] }]
  let (r, _) ← (conj c 0).run { ground := true }
  if r.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract r.next c.xs.size)}”"
  -- who is of a kind that is defined is told by its definition
  let cs := r.cs.filter fun x => r.cs.length == 1 || match x with
    | .fact f _ => (match c.s.facts[f]!.kind with | .isA _ => !(c.s.facts[f]!.mark.derived && !c.s.facts[f]!.mark.entered) | _ => true)
    | _ => true
  cs.mapM fun x => match groundFact x with
    | some f => .ok f
    | none => match x with
      | .fact .. => .error "a noun of it has no value"
      | _ => .error "it says more than facts"

/-! ### Sentences -/

def meaning (c : Ctx) (sn : Sentence) : Except String Meaning := do
  let text := sayToks sn.toks ++ "."
  let full := (if sn.lead == "" then "" else sn.lead ++ " ") ++ text
  let run := fun (p : P Meaning) => (p.run {}).map (·.1)
  if let some (m, i) := modal c 0 then
    match m with
    | "possible" | "permitted" => return .nothing
    | "obligatory" | "necessary" => return ← run (.constraints <$> constraint c text (m == "obligatory") i)
    | "forbidden" | "impossible" => return ← run do
      let deontic := m == "forbidden"
      if wordAt c i == "if" then return .constraints (← constraint c text deontic i)
      return .constraints (← negative c text deontic i [])
    | _ => throw s!"no modality is called {m}"
  let marked := sn.lead != ""
  if marked || (match slotAt c.xs 0 with | some y => y.quant == .each | none => false) then
    if let .ok (some r, _) := (subtypeRule c full).run {} then
      let mark := Mark.ofString sn.lead
      if marked && mark.derived then return .rules [r]
      -- said without a mark, it constrains who is asserted to be one
      let locals := (outerAll r.body.clauses).unique.filter fun v => !r.args.contains (Term.var v)
      let denial : Path := { vars := r.body.vars, clauses := [.fact r.head r.args, .no locals r.body.clauses] }
      return .constraints [{ text, shape := .subtype 0, denials := [denial] }]
  if (findSeq c.xs ["if"]).isSome || (findSeq c.xs ["iff"]).isSome then
    if itemWord c.xs[0]! != "for" then return ← run (implication c full marked)
  if marked then throw "a rule without an if"
  return ← run (.constraints <$> constraint c text false 0)

end Arest
