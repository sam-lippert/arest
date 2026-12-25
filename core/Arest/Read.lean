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
    let key := camel (r0.fill fun i => (r0.adjs[i]!).replace "-" "" ++ " " ++ st.s.tname players[r0.order[i]!]!)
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
    let known := st.v.names[n]? <|> (st.s.types.findIdx? fun u => u.name.toLower == n.toLower)
    if o.ref.size == 1 && known.isNone then continue
    let u ← match known with
      | some u => pure u
      | none => do
        let u ← typeNamed (" ".intercalate ((words n).map cap))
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

/-- What a noun said with a number says of the clauses it stands in, for each choice of the universals. -/
def numbered (s : Schema) (text : String) (deontic : Bool) (univ : List Nat) (cs : List Clause) : P (List Constraint) := do
  let e ← get
  let mk := fun shape (ds : List Path) => ({ text, deontic, shape, denials := ds } : Constraint)
  let locals := (outerAll cs).eraseDups.filter (!univ.contains ·)
  let roleOf := fun (args : List Term) (v : Nat) => args.findIdx? (· == .var v)
  -- the one application a mapping can read a key or a mandatory role from
  let single := match cs with
    | [.fact f args] =>
      let vs := args.filterMap termVar
      if vs.length == args.length && vs.eraseDups.length == vs.length then some (f, args) else none
    | _ => none
  let some' : P Constraint := do
    let denial ← pathOf ((← instances s univ) ++ [.no locals cs])
    let shape := match single with
      | some (f, args) => match univ.filterMap (roleOf args) with
        | [r] => Shape.mandatory f r
        | _ => .other
      | none => .other
    return mk shape [denial]
  let atMost1 := fun (v : Nat) => do
    let (cs', r) ← again locals cs
    let denial ← pathOf (cs ++ cs' ++ [.cmp .ne (.var v) (.var (r v))])
    let shape := match single with
      | some (f, args) => if locals == [v] then .unique f (univ.filterMap (roleOf args)) else .other
      | none =>
        -- each fact joins the one that is told apart to one part of the key
        let parts := cs.filterMap fun
          | .fact f [.var a, .var b] => if a == v && univ.contains b then some (f, 1) else if b == v && univ.contains a then some (f, 0) else none
          | _ => none
        if parts.length == cs.length && locals == [v] then .external parts else .other
    return mk shape [denial]
  let counted := fun (v : Nat) (op : Cmp) (n : Nat) (zero : Bool) => do
    let k ← newVar e.vars[v]!
    let some' ← if zero then instances s univ else pure []
    let denial ← pathOf (some' ++ [.agg .count (.var v) univ cs (.var k), .cmp op (.var k) (.lit (toString n))])
    return mk .frequency [denial]
  match e.cards with
  | [] => return [← some']
  | cards =>
    let mut out := []
    for (v, q) in cards do
      match q with
      | .atMost 1 => out := out ++ [← atMost1 v]
      | .exactly 1 => out := out ++ [← atMost1 v, ← some']
      | .atLeast 1 => out := out ++ [← some']
      | .atMost n => out := out ++ [← counted v .gt n false]
      | .atLeast n => out := out ++ [← some', ← counted v .lt n false]
      | .exactly n => out := out ++ [← some', ← counted v .ne n false]
      | .moreThan n => out := out ++ [← some', ← counted v .le n false]
      | _ => pure ()
    return out

def negateCmp : Cmp → Cmp
  | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .eq => .ne | .ne => .eq

def isCmp : Clause → Bool
  | .cmp .. => true
  | _ => false

/-- What offends “if these then those”. -/
def implied (body head : List Clause) (before : Nat) : P (List Path) := do
  let e ← get
  let locals := ((outerAll head).filter fun v => v ≥ before && v < e.vars.size).eraseDups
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
    | "acyclic" => pure [[a x x], [a x y, .fact closure [.var y, .var x]]]
    | _ => throw s!"no ring constraint is called {kind}"
  p.mapM pathOf

def ringKinds : List String := ["irreflexive", "asymmetric", "antisymmetric", "symmetric", "transitive", "intransitive", "reflexive", "acyclic"]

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

/-- “... combination occurs at most once in the population of R”, and the like. -/
def spanning (c : Ctx) (text : String) (deontic : Bool) (nouns : Array Slot) (at' : Nat) : P (List Constraint) := do
  let ms := c.v.tree.walk c.xs 0 at' #[] []
  let some (m, f, r) := ms.findSome? fun m => if m.next == c.xs.size || itemWord c.xs[m.next]! == ","
      then (bestFact c.s m).map (m, ·) else none
    | throw "it names no declared fact type"
  let some places := rolesNamed c.s m.slots nouns | throw "a noun plays no role in the fact type"
  let ft := c.s.facts[f]!
  let order := ft.readings[r]!.order
  let roles := places.map (order[·]!)
  let n := ft.players.size
  let xs ← (List.range n).mapM fun i => newVar ft.players[i]!
  let ys ← (List.range n).mapM fun i => if roles.contains i then pure xs[i]! else newVar ft.players[i]!
  let others := (List.range n).filter (!roles.contains ·)
  let denials ← others.mapM fun i => pathOf [.fact f (xs.map .var), .fact f (ys.map .var), .cmp .ne (.var xs[i]!) (.var ys[i]!)]
  return [{ text, deontic, shape := .unique f roles, denials }]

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
  let locals := (outerAll r.cs).eraseDups.filter (· ≥ before)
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

/-- A sentence that constrains, from place `i`, its modality already read. -/
partial def constraint (c : Ctx) (text : String) (deontic : Bool) (i : Nat) : P (List Constraint) := do
  let w := wordAt c i
  let whole := fun (r : Read) => if r.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract r.next c.xs.size)}”" else pure r
  if w == "if" then
    let b ← conj c (i+1)
    let k := if wordAt c b.next == "," then b.next + 1 else b.next
    if wordAt c k != "then" then throw "an if without a then"
    let before := (← get).vars.size
    if let some cs := ← modalImplication c text b (k+1) then return cs
    let (hs, n) ← alternatives c (k+1)
    if n < c.xs.size then throw "words are left over"
    match hs with
    | [h] => return [{ text, deontic, shape := .subset, denials := ← implied b.cs h before }]
    | _ =>
      let nos := hs.map fun h => Clause.no ((outerAll h).eraseDups.filter (· ≥ before)) h
      return [{ text, deontic, shape := .subset, denials := [← pathOf (b.cs ++ nos)] }]
  if w == "for" then
    let j := if saysAt c (i+1) ["each", "pair", "of"] then i + 4 else i + 1
    let (nouns, k) := nounList c.xs j
    if nouns.isEmpty then throw "no noun after for each"
    let us ← nouns.toList.mapM universal
    let k := if wordAt c k == "," then k + 1 else k
    for (ws, most, least) in [(["at", "most", "one", "of", "the", "following", "holds"], true, false),
        (["exactly", "one", "of", "the", "following", "holds"], true, true),
        (["at", "least", "one", "of", "the", "following", "holds"], false, true)] do
      if saysAt c k ws then
        let m := k + ws.length
        return ← chosen c.s text deontic most least us (← choices c (if wordAt c m == ":" then m + 1 else m))
    if wordAt c k == "if" then return ← constraint c text deontic k
    -- “that A owns that B at most once”
    let n := c.xs.size
    if n ≥ 3 && saysAt c (n-3) ["at", "most", "once"] then
      let c' := { c with xs := c.xs.extract 0 (n-3) }
      let r ← conj c' k
      match r.cs with
      | [.fact f args] =>
        let roles := us.filterMap fun v => args.findIdx? (· == .var v)
        return ← spanningOf c.s text deontic f roles
      | _ => throw "it names no declared fact type"
    let (alts, n) ← alternatives c k
    if n < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract n c.xs.size)}”"
    if let [cs] := alts then return ← numbered c.s text deontic us cs
    return ← chosen c.s text deontic false true us (alts.map fun a => (a, (outerAll a).eraseDups.filter (!us.contains ·)))
  if saysAt c i ["in", "each", "population", "of"] then
    let some k := findSeq c.xs [","] i | throw "no comma after the population"
    let some y := slotAt c.xs (k+1) | throw "no noun"
    let _ := y
    let (nouns, _) := nounList c.xs (k+1)
    return ← spanning { c with xs := c.xs.extract 0 k } text deontic nouns (i+4)
  let (nouns, k) := nounList c.xs i
  if nouns.size > 0 && (nouns[0]!.quant == .each) then
    if (wordAt c k).startsWith "combination" then
      let some p := findSeq c.xs ["population", "of"] k | throw "no population"
      return ← spanning c text deontic nouns (p+2)
  match slotAt c.xs i with
  | some y =>
    if y.quant == .no then
      -- none does, not even one that another noun names
      if saysAt c (i+1) ["may", "cycle", "back", "to", "itself"] then
        let some p := findSeq c.xs ["through"] i | throw "no fact type to go through"
        let ms := c.v.tree.walk c.xs 0 (p+1) #[] []
        let some (_, f, _) := ms.findSome? fun m => if m.next == c.xs.size then (bestFact c.s m).map (m, ·) else none
          | throw "it goes through no declared fact type"
        return [{ text, deontic, shape := .ring f "acyclic" }]
      let c' := { c with xs := c.xs.set! i (.s { y with quant := .some }) }
      let r ← whole (← conj c' i)
      let shape := match r.cs with
        | [.fact f [.var a, .var b]] => if a == b then Shape.ring f "irreflexive" else .exclusion
        | _ => .exclusion
      return [{ text, deontic, shape, denials := [← pathOf r.cs] }]
    -- one or the other
    if (findSeq c.xs ["or"] i).isSome then
      let u ← universal y
      let c' := { c with xs := c.xs.set! i (.s { y with quant := .ref u }) }
      let (alts, n) ← alternatives c' i
      if n < c.xs.size then throw "words are left over"
      return ← chosen c.s text deontic false true [u] (alts.map fun a => (a, (outerAll a).eraseDups.filter (· != u)))
    let r ← whole (← conj c i)
    let e ← get
    if e.universals.isEmpty && e.cards.isEmpty then throw "it says neither each nor how many"
    return ← numbered c.s text deontic e.universals r.cs
  | none => throw "it opens with no noun"
where
  spanningOf (s : Schema) (text : String) (deontic : Bool) (f : Nat) (roles : List Nat) : P (List Constraint) := do
    let n := s.facts[f]!.players.size
    let ps := s.facts[f]!.players
    let xs ← (List.range n).mapM fun i => newVar ps[i]!
    let ys ← (List.range n).mapM fun i => if roles.contains i then pure xs[i]! else newVar ps[i]!
    let others := (List.range n).filter (!roles.contains ·)
    let denials ← others.mapM fun i => pathOf [.fact f (xs.map .var), .fact f (ys.map .var), .cmp .ne (.var xs[i]!) (.var ys[i]!)]
    return [{ text, deontic, shape := .unique f roles, denials }]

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
    let r ← conj ch h0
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
  let headOnly := (outerAll head.cs).eraseDups.filter (!(outerAll b).contains ·)
  let _ := mid
  let one : P (List Path) := do
    if headOnly.isEmpty then implied b head.cs e.vars.size
    else return [← pathOf (b ++ [.no headOnly head.cs])]
  let mut cs : List Constraint := [{ text, shape := .subset, denials := ← one }]
  if only then
    let bodyOnly := (outerAll b).eraseDups.filter (!(outerAll head.cs).contains ·)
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

def modality (c : Ctx) : Option (String × Nat) :=
  if saysAt c 0 ["it", "is"] && wordAt c 3 == "that" then some (wordAt c 2, 4) else none

def meaning (c : Ctx) (sn : Sentence) : Except String Meaning := do
  let text := sayToks sn.toks ++ "."
  let full := (if sn.lead == "" then "" else sn.lead ++ " ") ++ text
  let run := fun (p : P Meaning) => (p.run {}).map (·.1)
  if let some (m, i) := modality c then
    match m with
    | "possible" | "permitted" => return .nothing
    | "obligatory" | "necessary" => return .constraints (← ((constraint c text (m == "obligatory") i).run {})).1
    | "forbidden" | "impossible" =>
      return ← run do
        let deontic := m == "forbidden"
        if wordAt c i == "if" then return .constraints (← constraint c text deontic i)
        let r ← conj c i
        if r.next < c.xs.size then throw s!"words are left over: “{itemsText c.s (c.xs.extract r.next c.xs.size)}”"
        let e ← get
        let mut cs := r.cs
        for (v, q) in e.cards do
          if let .moreThan 1 := q then
            let (cs', rn) ← again [v] cs
            cs := cs ++ cs' ++ [.cmp .ne (.var v) (.var (rn v))]
        return .constraints [{ text, deontic, shape := .exclusion, denials := [← pathOf cs] }]
    | _ => throw s!"no modality is called {m}"
  let marked := sn.lead != ""
  if marked || (match slotAt c.xs 0 with | some y => y.quant == .each | none => false) then
    if let .ok (some r, _) := (subtypeRule c full).run {} then
      let mark := Mark.ofString sn.lead
      if marked && mark.derived then return .rules [r]
      -- said without a mark, it constrains who is asserted to be one
      let locals := (outerAll r.body.clauses).eraseDups.filter fun v => !r.args.contains (Term.var v)
      let denial : Path := { vars := r.body.vars, clauses := [.fact r.head r.args, .no locals r.body.clauses] }
      return .constraints [{ text, shape := .subtype 0, denials := [denial] }]
  if (findSeq c.xs ["if"]).isSome || (findSeq c.xs ["iff"]).isSome then
    if itemWord c.xs[0]! != "for" then return ← run (implication c full marked)
  if marked then throw "a rule without an if"
  return .constraints (← ((constraint c text false 0).run {})).1

end Arest
