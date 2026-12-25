import Arest.Read
/-! A schema out of readings: first the object types, whose names every other sentence is read by, then the fact types,
then all that is said of them. -/
namespace Arest

def typeWords (ts : Array Tok) : Option (Array String) := ts.mapM fun | .w s => some s | .q _ => none

/-- The names that a list with commas and `and` says. -/
def nameList (ws : List String) : List String :=
  let flush := fun (cur : List String) (out : List String) => if cur.isEmpty then out else " ".intercalate cur.reverse :: out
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
    (" ".intercalate n, (parts.map fun p => (p.dropWhile fun c => c == '.' || c == ' ').toString).toArray)
  | (n, []) => (" ".intercalate n, #[])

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
    let _ ← typeNamed (" ".intercalate (ws.take (n - 2))); return true
  let find := fun (pat : List String) => (List.range n).find? fun i => (ws.drop i).take pat.length == pat
  let sub := fun (a b : String) => do
    let u ← typeNamed b
    let t ← typeNamed a
    onType t fun o => { o with supers := if o.supers.contains u || t == u then o.supers else o.supers.push u }
  if ws.head? != some "If" && ws.head? != some "It" && ws.head? != some "Each" && ws.head? != some "No" then
    if let some i := find ["is", "a", "subtype", "of"] then
      if i > 0 && i + 4 < n && !(ws.drop (i+4)).contains "is" then
        sub (" ".intercalate (ws.take i)) (" ".intercalate (ws.drop (i+4))); return true
    if let some i := find ["are", "mutually", "exclusive", "subtypes", "of"] then
      for a in nameList (ws.take i) do sub a (" ".intercalate (ws.drop (i+5)))
      return false
    if let some i := find ["is", "partitioned", "into"] then
      for a in nameList (ws.drop (i+3)) do sub a (" ".intercalate (ws.take i))
      return false
  return false
where
  declareObjectified : R Bool := do
    let n := sn.toks.size
    if n ≥ 3 && sn.toks[n-2]! == .w "objectifies" then
      let some ws := typeWords (sn.toks.extract 0 (n-2)) | return false
      let t ← typeNamed (" ".intercalate ws.toList)
      let st ← get
      onType t fun o => { o with declared := true, isMeta := o.isMeta && st.inMeta }
    return false

def note (sn : Sentence) (why : String) : R Unit :=
  modify fun st => { st with s := { st.s with unread := st.s.unread.push (sn, why) } }

def isFactDecl (xs : Array Item) : Bool :=
  let slots := xs.filterMap fun | .s y => some y | _ => none
  let w0 := match xs[0]? with | some x => itemWord x | none => ""
  slots.size > 0 && slots.all (fun y => y.lit.isNone && (y.quant == .bare || y.quant == .article))
    && !(xs.any fun | .q _ => true | .w s => ["if", "iff", "then"].contains s | _ => false)
    && !["for", "it", "in", "if", "each", "no", "not", "some"].contains w0
    && xs.any fun | .w _ => true | _ => false

/-- “The possible values of Rank are 'P', 'SL', 'L'.” and “The data type of Amount is decimal.” -/
def declareValues (sn : Sentence) : R Bool := do
  let ts := sn.toks
  let st ← get
  let says := fun (ws : List String) => (ts.toList.take ws.length) == ws.map Tok.w
  if says ["The", "possible", "values", "of"] || says ["The", "possible", "value", "of"] then
    match st.v.nounAt ts 4 with
    | none => note sn "it names no declared object type"
    | some (t, _, j) =>
      let mut vs : Array (String × Option String) := #[]
      let mut lo : Option String := none
      for x in ts.toList.drop (j+1) do
        match x with
        | .w "," | .w "and" | .w "or" => pure ()
        | .w "to" | .w ".." => match vs.back? with
          | some (a, none) => vs := vs.pop; lo := some a
          | _ => pure ()
        | .q s => match lo with
          | some a => vs := vs.push (a, some s); lo := none
          | none => vs := vs.push (s, none)
        | .w s => match lo with
          | some a => vs := vs.push (a, some s); lo := none
          | none => match s.splitOn ".." with
            | [a, b] => vs := vs.push (a, some b)
            | _ => vs := vs.push (s, none)
      onType t fun o => { o with values := vs }
      modify fun st => { st with s := { st.s with constraints := st.s.constraints.push { text := sayToks ts ++ ".", shape := .values t, isMeta := st.inMeta } } }
    return true
  if says ["The", "data", "type", "of"] then
    match st.v.nounAt ts 4 with
    | none => note sn "it names no declared object type"
    | some (t, _, j) => onType t fun o => { o with dtype := " ".intercalate ((ts.toList.drop (j+1)).map Tok.text) }
    return true
  return false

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
        | .ring f "acyclic" => do
          let st ← get
          if st.s.facts[f]!.players.size != 2 then note sn "its fact type has not two roles"; pure c
          else
            let t ← closureOf f
            match (ringDenials f st.s.facts[f]!.players[0]! "acyclic" t).run {} with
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

/-- “R is irreflexive.” -/
def ringSentence (xs : Array Item) (text : String) : R (Option (List Constraint)) := do
  let st ← get
  let n := xs.size
  if n < 4 || itemWord xs[n-2]! != "is" || !ringKinds.contains (itemWord xs[n-1]!) then return none
  let ys := xs.extract 0 (n-2)
  let ms := st.v.tree.walk ys 0 0 #[] []
  let some f := ms.findSome? fun m => if m.next == ys.size then (bestFact st.s m).map (·.1) else none | return none
  if st.s.facts[f]!.players.size != 2 then return none
  let kind := itemWord xs[n-1]!
  if kind == "acyclic" then return some [{ text, shape := .ring f kind }]
  match (ringDenials f st.s.facts[f]!.players[0]! kind 0).run {} with
  | .ok (ds, _) => return some [{ text, shape := .ring f kind, denials := ds }]
  | .error _ => return none

/-- Reads sentences into the schema so far. -/
def readSentences (ss : Array Sentence) : R Unit := do
  let mut rest : Array Sentence := #[]
  for sn in ss do
    if !(← declareType sn) then rest := rest.push sn
  -- a definition brings its subtype in: “* Each Teacher is an Academic that ...”
  for sn in rest do
    if sn.lead != "" && sn.toks[0]? == some (.w "Each") then
      if let some i := (List.range sn.toks.size).find? fun i => i > 1 && sn.toks[i]! == .w "is" then
        if sn.toks[i+1]? == some (.w "a") || sn.toks[i+1]? == some (.w "an") then
          let st ← get
          if (st.v.nounAt sn.toks 1).isNone then
            if let (some ws, some (u, _, _)) := (typeWords (sn.toks.extract 1 i), st.v.nounAt sn.toks (i+2)) then
              let t ← typeNamed (" ".intercalate ws.toList)
              onType t fun o => { o with supers := #[u], declared := true }
  -- what identifies a type is a fact type too
  for t in [0:(← get).s.types.size] do
    if (← get).s.types[t]!.ref.size > 0 then declareParts t
  let mut left : Array (Sentence × Array Item) := #[]
  let mut later : Array (Sentence × Array Item) := #[]
  for sn in rest do
    if ← declareValues sn then continue
    let xs := (← get).v.items sn.toks
    if sn.lead == "" && isFactDecl xs then
      let n := xs.size
      if n > 3 && ringKinds.contains (itemWord xs[n-1]!) && itemWord xs[n-2]! == "is" then later := later.push (sn, xs)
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
    if isObj xs then continue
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
