import Arest.Read
/-! A schema out of readings: first the object types, whose names every other sentence is read by, then the fact types,
then all that is said of them. -/
namespace Arest

def typeWords (ts : Array Tok) : Option (Array String) := ts.mapM fun | .w s => some s | _ => none

/-- The names that a list with commas and `and` says. -/
def nameList (ws : List String) : List String :=
  let flush := fun (cur : List String) (out : List String) => if cur.isEmpty then out else " ".between cur.reverse :: out
  let rec go : List String → List String → List String → List String
    | [], cur, out => (flush cur out).reverse
    | w :: r, cur, out => if w == "," || w == "and" then go r [] (flush cur out) else go r (w :: cur) out
  go ws [] []

/-- The reference scheme in the parentheses after a type's name. -/
def refOf (ws : List String) : String × Array String :=
  match ws.span (· != "(") with
  | (n, _ :: r) =>
    let inner := r.takeWhile (· != ")")
    let parts := nameList inner
    (" ".between n, (parts.map fun p => (if p.starts "." then p.rest 1 else p).strip).seq)
  | (n, []) => (" ".between n, #[])

def endsWith (ws : List String) (e : List String) : Bool := ws.length > e.length && ws.drop (ws.length - e.length) == e

/-- A sentence that declares an object type, or says a type of another. -/
def declareType (sn : Sentence) : R Bool := do
  let some wsA := typeWords sn.toks | declareObjectified
  let ws := wsA.toList
  let n := ws.length
  let kind := fun (k : Nat) (value : Bool) => do
    let (name, ref) := refOf (ws.take (n - k))
    if name == "" then return false
    let t ← typeNamed name
    let st ← get
    onType t fun o => { o with isValue := value, declared := true, ref := if ref.isEmpty then o.ref else ref, isMeta := o.isMeta && st.inMeta }
    if st.inMeta == false then
      modify fun st => { st with s := { st.s with facts := st.s.facts.modify st.s.isA[t]! fun f => { f with isMeta := false } } }
    return true
  if endsWith ws ["is", "an", "entity", "type"] then return ← kind 4 false
  if endsWith ws ["is", "a", "value", "type"] then return ← kind 4 true
  if endsWith ws ["is", "abstract"] then
    let _ ← typeNamed (" ".between (ws.take (n - 2))); return true
  let find := fun (pat : List String) => (List.range n).find? fun i => (ws.drop i).take pat.length == pat
  let sub := fun (a b : String) => do
    let u ← typeNamed b
    let t ← typeNamed a
    onType t fun o => { o with supers := if o.supers.contains u || t == u then o.supers else o.supers.push u }
  if ws.head? != some "If" && ws.head? != some "It" && ws.head? != some "Each" && ws.head? != some "No" then
    if let some i := find ["is", "a", "subtype", "of"] then
      if i > 0 && i + 4 < n && !(ws.drop (i+4)).contains "is" then
        sub (" ".between (ws.take i)) (" ".between (ws.drop (i+4))); return true
    if let some i := find ["are", "mutually", "exclusive", "subtypes", "of"] then
      for a in nameList (ws.take i) do sub a (" ".between (ws.drop (i+5)))
      return false
    if let some i := find ["is", "partitioned", "into"] then
      for a in nameList (ws.drop (i+3)) do sub a (" ".between (ws.take i))
      return false
  return false
where
  declareObjectified : R Bool := do
    let n := sn.toks.size
    if n ≥ 3 && sn.toks[n-2]! == .w "objectifies" then
      let some ws := typeWords (sn.toks.extract 0 (n-2)) | return false
      let t ← typeNamed (" ".between ws.toList)
      let st ← get
      onType t fun o => { o with declared := true, isMeta := o.isMeta && st.inMeta }
    return false

def note (sn : Sentence) (why : String) : R Unit :=
  modify fun st => { st with s := { st.s with unread := st.s.unread.push (sn, why) } }

def isFactDecl (xs : Array Item) : Bool :=
  let slots := xs.filterMap fun | .s y => some y | _ => none
  let w0 := match xs[0]? with | some x => itemWord x | none => ""
  slots.size > 0 && slots.all (fun y => y.lit.isNone && (y.quant == .bare || y.quant == .article))
    && !(xs.any fun | .q _ => true | .w s => ["if", "iff", "then", ":", ";"].contains s | _ => false)
    && !["for", "it", "in", "if", "each", "no", "not", "some", "all", "context"].contains w0
    && (findSeq xs ["are", "mutually", "exclusive"]).isNone && (findSeq xs ["is", "partitioned", "into"]).isNone
    && xs.any fun | .w _ => true | _ => false

/-- Where in a sentence its values start, and what they are the values of: a type, or a role of a fact type. -/
def valuesOf (v : Vocab) (s : Schema) (ts : Array Tok) (i : Nat) : Except String (Nat × (Nat ⊕ Nat × Nat)) := do
  let is := fun (k : Nat) => ts[k]? == some (.w "are") || ts[k]? == some (.w "is")
  let roleOfNoun := fun (f : Nat) (t : Nat) => match (List.range s.facts[f]!.players.size).filter fun r => s.facts[f]!.players[r]! == t with
    | [r] => some r
    | _ => none
  if let some (t, _, j) := v.nounAt ts i then
    if is j then return (j + 1, .inl t)
    if ts[j]? == some (.w "in") then
      let c : Ctx := { s, v, xs := #[] }
      for k in (List.range ts.size).reverse do
        if k > j + 1 && is k then
          let xs := v.items (ts.extract (j+1) k)
          if let some (f, _, _) := factSaid { c with xs } 0 xs.size then
            let some r := roleOfNoun f t | throw "its noun plays not one role in the fact type"
            return (k + 1, .inr (f, r))
      throw "it names no declared fact type"
  -- “Person.height(cm)” and “Temperature(Celsius)”
  let some k := (List.range ts.size).find? fun k => k > i && is k | throw "it says no values"
  let name := " ".between ((ts.extract i k).toList.map Tok.text)
  let name := ((name.parts "(").headD name).strip
  if let some t := v.names[name]? then return (k + 1, .inl t)
  if let [a, b] := name.parts "." then
    let some t := v.names[a]? | throw "it names no declared object type"
    match attributes s t b with
    | [(f, _, r)] => return (k + 1, .inr (f, r))
    | [] => throw s!"{a} has no {b}"
    | _ => throw s!"{a} has {b} in two ways"
  throw "it names no declared object type"

/-- Whether a sentence is of values, before what it names is known. -/
def ofValues (sn : Sentence) : Bool :=
  let says := fun (ws : List String) => (sn.toks.toList.take ws.length) == ws.map Tok.w
  says ["The", "possible", "values", "of"] || says ["The", "possible", "value", "of"] || says ["The", "data", "type", "of"]

/-- “The possible values of Rank are 'P', 'SL', 'L'.” and “The possible values of Person.height(cm) are [20..270].” -/
def declareValues (sn : Sentence) : R Bool := do
  let ts := sn.toks
  let says := fun (i : Nat) (ws : List String) => ((ts.toList.drop i).take ws.length) == ws.map Tok.w
  let deontic := says 0 ["It", "is", "obligatory", "that", "the"]
  let i := if deontic || says 0 ["It", "is", "necessary", "that", "the"] then 5 else if says 0 ["The"] then 1 else 0
  if i == 0 then return false
  if says i ["data", "type", "of"] then
    match (← get).v.nounAt ts (i + 3) with
    | none => note sn "it names no declared object type"
    | some (t, _, j) => onType t fun o => { o with dtype := " ".between ((ts.toList.drop (j+1)).map Tok.text) }
    return true
  let i := if says i ["possible"] then i + 1 else if i == 5 then i else 0
  if i == 0 || !(says i ["values", "of"] || says i ["value", "of"]) then return false
  let st ← get
  let text := sayToks ts ++ "."
  let push := fun (c : Constraint) => modify fun st => { st with s := { st.s with constraints := st.s.constraints.push { c with isMeta := st.inMeta } } }
  match (do let (k, x) ← valuesOf st.v st.s ts (i + 2); return (x, ← ranges (lexValues (ts.toList.drop k)) []) : Except String _) with
  | .error e => note sn e
  | .ok (.inl t, rs) => push { text, deontic, shape := .values t rs }
  | .ok (.inr (f, r), rs) =>
    let ps := st.s.facts[f]!.players
    let denial : Path := { vars := ps, clauses := .fact f ((List.range ps.size).map .var) :: rs.map fun x => .no [] (x.holds (.var r)) }
    push { text, deontic, shape := .valuesOf f r rs, denials := [denial] }
  return true

/-- The closure of a fact type that is said to be acyclic: who is reached from whom. -/
def closureOf (f : Nat) : R Nat := do
  let st ← get
  let ft := st.s.facts[f]!
  let r0 := ft.readings[0]!
  let r : Reading := { r0 with words := r0.words.modify (r0.words.size - 1) fun w => if w == "" then "via traversals" else w ++ " via traversals" }
  let path := (r0.words.toList.zipIdx.flatMap fun (w, i) => words w ++ (if i < r0.order.size then (if r0.adjs[i]! == "" then [noun] else [r0.adjs[i]!, noun]) else []))
    ++ ["via", "traversals"]
  let have' := st.s.facts.size
  let t ← factType #[(r, path)] ft.players { derived := true, entered := false }
  let st ← get
  if t ≥ have' then
    let ty := ft.players[0]!
    let v := fun i => Term.var i
    let rules := #[
      { text := "", head := t, args := [v 0, v 1], body := { vars := #[ty, ty], clauses := [.fact f [v 0, v 1]] } },
      { text := "", head := t, args := [v 0, v 2], body := { vars := #[ty, ty, ty], clauses := [.fact f [v 0, v 1], .fact t [v 1, v 2]] } }]
    set { st with s := { st.s with rules := st.s.rules ++ rules.map fun (r : Rule) => { r with isMeta := st.inMeta } } }
  return t

def addMeaning (sn : Sentence) (m : Meaning) : R Unit := do
  match m with
  | .nothing => pure ()
  | .constraints cs =>
    for c in cs do
      let c ← match c.shape with
        | .ring f kind => do
          let st ← get
          if !ringCloses kind then pure c
          else if st.s.facts[f]!.players.size != 2 then note sn "its fact type has not two roles"; pure c
          else
            let t ← closureOf f
            match (ringDenials f st.s.facts[f]!.players[0]! kind t).run {} with
            | .ok (ds, _) => pure { c with denials := ds }
            | .error _ => pure c
        | _ => pure c
      modify fun st => { st with s := { st.s with constraints := st.s.constraints.push { c with isMeta := st.inMeta } } }
  | .rules rs =>
    let mark := Mark.ofString sn.lead
    for r in rs do
      modify fun st => { st with s := { st.s with
        rules := st.s.rules.push { r with isMeta := st.inMeta }
        facts := st.s.facts.modify r.head fun f =>
          if f.mark.derived then f else { f with mark := if mark.derived then mark else { derived := true } } } }
  | .facts fs =>
    for f in fs do
      modify fun st => if st.s.facts[f.f]!.isMeta then { st with s := { st.s with saidMeta := st.s.saidMeta.push f } }
        else { st with s := { st.s with said := st.s.said.push f } }

/-- The kind that “R is purely reflexive” ends with, and where R ends. -/
def ringKind (xs : Array Item) : Option (String × Nat) :=
  let n := xs.size
  if n ≥ 4 && itemWord xs[n-2]! == "is" && ringKinds.contains (itemWord xs[n-1]!) then some (itemWord xs[n-1]!, n - 2) else
  let kind := if n ≥ 5 then itemWord xs[n-2]! ++ " " ++ itemWord xs[n-1]! else ""
  if n ≥ 5 && itemWord xs[n-3]! == "is" && ringKinds.contains kind then some (kind, n - 3) else none

/-- A context and the sentence that speaks of it are one. -/
def joinContexts (ss : Array Sentence) : Array Sentence :=
  ss.foldl (fun out sn => match out.back? with
    | some c => if c.toks[0]? == some (.w "Context") && c.toks[1]? == some (.w ":") && !c.toks.contains (.w ".")
        then out.pop.push { c with toks := c.toks.push (.w ".") ++ sn.toks } else out.push sn
    | none => out.push sn) #[]

/-- “R is irreflexive.” -/
def ringSentence (xs : Array Item) (text : String) : R (Option (List Constraint)) := do
  let st ← get
  let some (kind, n) := ringKind xs | return none
  let ys := xs.extract 0 n
  let ms := st.v.tree.walk ys 0 0 #[] []
  let some f := ms.findSome? fun m => if m.next == ys.size then (bestFact st.s m).map (·.1) else none | return none
  if st.s.facts[f]!.players.size != 2 then return none
  if ringCloses kind then return some [{ text, shape := .ring f kind }]
  match (ringDenials f st.s.facts[f]!.players[0]! kind 0).run {} with
  | .ok (ds, _) => return some [{ text, shape := .ring f kind, denials := ds }]
  | .error _ => return none

/-- Reads sentences into the schema so far. -/
def readSentences (ss : Array Sentence) : R Unit := do
  let mut rest : Array Sentence := #[]
  for sn in joinContexts ss do
    if !(← declareType sn) then rest := rest.push sn
  -- a definition brings its subtype in: “* Each Teacher is an Academic that ...”
  for sn in rest do
    if sn.lead != "" && sn.toks[0]? == some (.w "Each") then
      if let some i := (List.range sn.toks.size).find? fun i => i > 1 && sn.toks[i]! == .w "is" then
        if sn.toks[i+1]? == some (.w "a") || sn.toks[i+1]? == some (.w "an") then
          let st ← get
          if (st.v.nounAt sn.toks 1).isNone then
            if let (some ws, some (u, _, _)) := (typeWords (sn.toks.extract 1 i), st.v.nounAt sn.toks (i+2)) then
              let t ← typeNamed (" ".between ws.toList)
              onType t fun o => { o with supers := #[u], declared := true }
  -- what identifies a type is a fact type too
  for t in [0:(← get).s.types.size] do
    if (← get).s.types[t]!.ref.size > 0 then declareParts t
  let mut left : Array (Sentence × Array Item) := #[]
  let mut later : Array (Sentence × Array Item) := #[]
  for sn in rest do
    let xs := (← get).v.items sn.toks
    if sn.lead == "" && !ofValues sn && isFactDecl xs then
      if (ringKind xs).isSome then later := later.push (sn, xs)
      else match ← declareFact xs (Mark.ofString sn.trail) with
        | some _ => pure ()
        | none => note sn "it names no declared object type"
    else left := left.push (sn, xs)
  for (sn, xs) in later do
    match ← ringSentence xs (sayToks sn.toks ++ ".") with
    | some cs => addMeaning sn (.constraints cs)
    | none => match ← declareFact xs (Mark.ofString sn.trail) with
      | some _ => pure ()
      | none => note sn "it names no declared object type"
  -- which facts are objects
  for (sn, xs) in left do
    let n := xs.size
    if n == 3 && itemWord xs[1]! == "objectifies" then
      if let (some y, .q r) := (slotAt xs 0, xs[2]!) then
        let st ← get
        let ys := st.v.items ((Scan.sentences "" r)[0]?.map (·.toks) |>.getD #[])
        let ms := st.v.tree.walk ys 0 0 #[] []
        match ms.findSome? fun m => if m.next == ys.size then (bestFact st.s m).map (·.1) else none with
        | some f =>
          onType y.ty fun o => { o with objectifies := some f, isMeta := o.isMeta && st.inMeta }
          declareInvolves y.ty f
        | none => note sn "it names no declared fact type"
  let isObj := fun (xs : Array Item) => xs.size == 3 && itemWord xs[1]! == "objectifies"
  -- a trigger names the fact type of its event, declared or not
  for (sn, xs) in left do
    if isObj xs || (← declareValues sn) then continue
    let st ← get
    let c : Ctx := { s := st.s, v := st.v, xs }
    if sn.lead == "" && xs.any (fun | .s y => y.lit.isSome | _ => false)
        && !(xs.any fun | .w s => ["if", "iff", "then"].contains s | .s y => y.quant != .bare && y.quant != .article | _ => false)
        && !["it", "for", "in"].contains (itemWord xs[0]!) then
      match factsSaid c with
      | .ok fs => addMeaning sn (.facts fs)
      | .error e => note sn e
    else match meaning c sn with
      | .ok m => addMeaning sn m
      | .error e => note sn e

def emptySt : St := { v := { tree := baseTree } }

end Arest
