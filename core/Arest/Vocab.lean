import Arest.Schema
/-! The words of the app: its object types, found by their longest name, and its readings, kept as one tree that is
walked word by word. A noun with its quantifier is one step of the walk, so `Each Person lives in some City` and
`Person 'Terry' lives in City 'Seattle'` take the way that `Person lives in City` laid. -/
namespace Arest

/-- How a noun is introduced. -/
inductive Quant where
  | bare | each | some | that | no | article
  /-- at least so many and, where that is said, at most so many; or none at all -/
  | count (least : Nat) (most : Option Nat) (orNone : Bool)
  /-- the subject said before: an elided one, or `itself` -/
  | ref (v : Nat)
  | itself
  deriving BEq, Repr, Inhabited

/-- A noun in a sentence. -/
structure Slot where
  quant : Quant := .bare
  ty : Nat := 0
  sub : String := ""
  adj : String := ""
  lit : Option String := none
  /-- the article it was written with -/
  art : String := ""
  deriving Repr, Inhabited, BEq

inductive Item where
  | w (s : String)
  | q (s : String)
  | s (x : Slot)
  deriving Repr, Inhabited, BEq

/-- What a way through the tree leads to beside the fact types. -/
inductive Target where
  | cmp (op : Cmp)
  /-- the one is the other -/
  | same
  /-- a function; `out` says whether the first place is what it answers -/
  | fn (name : String) (out : Bool)
  deriving Repr, Inhabited, BEq

structure Node where
  next : HashMap String Nat := {}
  /-- the hyphened words that lead to a noun -/
  adjs : List String := []
  targets : Array Target := #[]
  /-- the fact types whose reading ends here, each with which of its readings that is -/
  facts : Array (Nat × Nat) := #[]
  /-- the same by the type at the first place, for a reading such as `has` belongs to very many -/
  led : HashMap Nat (Array (Nat × Nat)) := {}
  deriving Inhabited

abbrev Tree := Array Node

def noun : String := Text.ofCodes #[1]

def Tree.add (t : Tree) (path : List String) (g : Node → Node) : Tree := Id.run do
  let mut t := if t.isEmpty then #[{}] else t
  let mut at' := 0
  for p in path do
    match t[at']!.next[p]? with
    | some n => at' := n
    | none =>
      let n := t.size
      t := t.push {}
      t := t.modify at' fun x => { x with next := x.next.insert p n, adjs := if p.ends "-" then p :: x.adjs else x.adjs }
      at' := n
  return t.modify at' g

def Tree.addTarget (t : Tree) (path : List String) (g : Target) : Tree := t.add path fun x => { x with targets := x.targets.push g }

structure Vocab where
  names : HashMap String Nat := {}
  /-- the first of the types that a name says where its capitals do not count -/
  low : HashMap String Nat := {}
  /-- by its first word, each name as its words and its type, the longest first -/
  first : HashMap String (List (List String × Nat)) := {}
  tree : Tree := #[{}]
  keys : HashMap String Nat := {}
  /-- the words that a hyphen binds to a noun -/
  adjs : HashMap String Unit := {}
  deriving Inhabited

def Vocab.addType (v : Vocab) (name : String) (t : Nat) : Vocab :=
  let ws := words name
  match ws with
  | [] => v
  | h :: _ =>
    let l := (v.first[h]?).getD []
    let l := (l.takeWhile fun x => x.1.length > ws.length) ++ [(ws, t)] ++ (l.dropWhile fun x => x.1.length > ws.length)
    { v with names := v.names.insert name t, low := v.low.insertIfNew name.lower t, first := v.first.insert h l }

def digitsOnly (s : String) : Bool := s.isDigits

/-- A word without the characters at its end that are of a kind. -/
def withoutEnd (s : String) (p : Nat → Bool) : String := Id.run do
  let cs := Text.codes s
  let mut n := cs.size
  for _ in [0:cs.size] do if 0 < n && p cs[n-1]! then n := n - 1
  return s.upto n

/-- The type a name says from place `i`, its subscript, and the place after it. -/
def Vocab.nounAt (v : Vocab) (ts : Array Tok) (i : Nat) : Option (Nat × String × Nat) := Id.run do
  let some (.w h) := ts[i]? | return none
  let try1 := fun (key : String) => Id.run do
    let some l := v.first[key]? | return none
    for (ws, t) in l do
      let n := ws.length
      if i + n > ts.size then continue
      let mut j := i
      let mut ok := true
      let mut sub := ""
      for w in ws do
        match ts[j]! with
        | .w x =>
          if x == w then pure ()
          else if j + 1 == i + n && x.starts w && digitsOnly (x.rest w.length) then sub := (x.rest w.length)
          else ok := false
        | _ => ok := false
        if !ok then break
        j := j + 1
      if ok then return some (t, sub, j)
    return none
  match try1 h with
  | some r => return some r
  | none => return if isDigit h.last then try1 (withoutEnd h isDigit) else none

def numberWord (s : String) : Option Nat :=
  match s with
  | "one" => some 1 | "two" => some 2 | "three" => some 3 | "four" => some 4 | "five" => some 5 | "six" => some 6
  | "seven" => some 7 | "eight" => some 8 | "nine" => some 9 | "ten" => some 10
  | _ => if digitsOnly s then s.nat? else none

/-- “at most 5”, “at least 2 and at most 5”, “exactly one”, “more than 2” from place `i`: the least, the greatest and the
place after it. -/
def countAt (word : Nat → String) (num : String → Option Nat) (i : Nat) : Option (Nat × Option Nat × Nat) :=
  let two := fun (a b : String) => word i == a && word (i+1) == b
  let n := num (word (i+2))
  if two "at" "least" then n.bind fun n =>
    if word (i+3) == "and" && word (i+4) == "at" && word (i+5) == "most" then (num (word (i+6))).map fun m => (n, some m, i+7)
    else some (n, none, i+3)
  else if two "at" "most" then n.map fun n => (0, some n, i+3)
  else if two "more" "than" then n.map fun n => (n+1, none, i+3)
  else if two "fewer" "than" || two "less" "than" then n.bind fun n => if n == 0 then none else some (0, some (n-1), i+3)
  else if word i == "exactly" then (num (word (i+1))).map fun n => (n, some n, i+2)
  else none

/-- A number of a noun from place `i`, and the place of the noun: “at least 2”, “at most 5 instances of”. -/
def countOf (word : Nat → String) (i : Nat) : Option (Quant × Nat) :=
  let orNone := word i == "either" && word (i+1) == "0" && word (i+2) == "," && word (i+3) == "or"
  (countAt word numberWord (if orNone then i + 4 else i)).map fun (least, most, k) =>
    (.count least most orNone, if (word k == "instances" || word k == "instance") && word (k+1) == "of" then k + 2 else k)

/-- The words after which `that` opens a clause. -/
def modalWords : List String :=
  ["true", "false", "known", "impossible", "possible", "obligatory", "forbidden", "necessary", "permitted"]

/-- The words that may say how a noun is meant. -/
def leading : HashSet String :=
  ["each", "every", "some", "that", "no", "any", "what", "which", "a", "an", "the", "one", "at", "more", "fewer", "less", "exactly", "either"].foldl (·.insert ·) {}

/-- The words of a sentence with each noun, its quantifier and what it is said of made one. -/
partial def Vocab.items (v : Vocab) (ts : Array Tok) : Array Item := Id.run do
  let mut out : Array Item := #[]
  let mut i := 0
  let word := fun (i : Nat) => match ts[i]? with | some (.w s) => if i == 0 then (s.upto 1).lower ++ s.rest 1 else s | _ => ""
  let nouns := (Array.range ts.size).map fun i => v.nounAt ts i
  let nounAt := fun (i : Nat) => nouns[i]?.bind id
  -- a noun, with a hyphened word before it
  let nounOrAdj := fun (i : Nat) =>
    match nounAt i with
    | some (t, s, j) => some (t, s, "", j)
    | none => match ts[i]? with
      | some (.w a) =>
        if a.length > 1 && a.ends "-" then (nounAt (i+1)).map fun (t, s, j) => (t, s, a, j)
        else if v.adjs.contains (a ++ "-") then (nounAt (i+1)).map fun (t, s, j) => (t, s, a ++ "-", j)
        else none
      | _ => none
  -- a number said before the words that lead to its noun: `at most one lower Bound`
  let mut pending : Option Quant := none
  while i < ts.size do
    match ts[i]! with
    | .q s | .qq s => out := out.push (.q s); i := i + 1
    | .w raw =>
      let a := word i
      if a == "that" && (match out.back? with | some (.w w) => modalWords.contains w | _ => false) then
        out := out.push (.w a); i := i + 1; continue
      let b := word (i+1)
      let mut found : Option (Quant × Nat × String) := none
      let one := fun (q : Quant) (k : Nat) (art : String) => if (nounOrAdj k).isSome then some (q, k, art) else none
      let here := nounOrAdj i
      if here.isNone && !leading.contains a then
        out := out.push (.w (if i == 0 then a else raw)); i := i + 1; continue
      if here.isNone || a == "each" || a == "some" || a == "no" then
        found := match a with
          | "each" | "every" => one .each (i+1) ""
          | "some" => one .some (i+1) ""
          | "that" => one .that (i+1) ""
          | "no" => one .no (i+1) ""
          | "any" => one .some (i+1) ""
          | "what" | "which" => if i == 0 || a == "what" then one .some (i+1) "what" else none
          | "a" | "an" => one .article (i+1) a
          | "the" => if b == "same" then one .that (i+2) "the same" else one .article (i+1) a
          | "one" => if b == "or" && word (i+2) == "more" then one .some (i+3) "" else none
          | _ => (countOf word i).bind fun (q, k) => one q k ""
      if found.isNone && here.isSome then found := some (.bare, i, "")
      match found with
      | some (q, k, art) =>
        let some (t, s, adj, j) := nounOrAdj k | i := i + 1
        let mut j := j
        let mut lit : Option String := none
        let mut parts : Array String := #[]
        while j < ts.size do
          match ts[j]! with
          | .q x | .qq x => parts := parts.push x; j := j + 1
          | .w x => if parts.isEmpty && isNumeral x then lit := some x; j := j + 1; break else break
        if parts.size > 0 then lit := some (joinId parts)
        let q := match pending with | some p => if q == .bare then p else q | none => q
        pending := none
        out := out.push (.s { quant := q, ty := t, sub := s, adj, lit, art })
        i := j
      | none =>
        let ahead := fun (k : Nat) => (List.range 3).any fun d => (nounOrAdj (k + d + 1)).isSome
        let num := if a == "some" then some (.some, i+1) else countOf word i
        match num with
        | some (q, k) => if ahead k then pending := some q; i := k else out := out.push (.w (if i == 0 then a else raw)); i := i + 1
        | none => out := out.push (.w (if i == 0 then a else raw)); i := i + 1
  return out

/-- A sentence's items as they are read aloud. -/
def itemsText (s : Schema) (xs : Array Item) : String :=
  " ".between <| xs.toList.map fun
    | .w s => s
    | .q s => "'" ++ s ++ "'"
    | .s x => (if x.adj == "" then "" else x.adj ++ " ") ++ s.tname x.ty ++ x.sub
        ++ (match x.lit with | some l => " '" ++ l ++ "'" | none => "")

/-! ### Readings -/

/-- A declared reading out of its items, and its nouns. -/
def readingOf (xs : Array Item) : Reading × Array Slot := Id.run do
  let mut ws : Array String := #[]
  let mut cur : List String := []
  let mut slots := #[]
  for x in xs do
    match x with
    | .w s => cur := s :: cur
    | .q s => cur := ("'" ++ s ++ "'") :: cur
    | .s y =>
      ws := ws.push (" ".between (if y.art == "" then cur else y.art :: cur).reverse); cur := []
      slots := slots.push y
  ws := ws.push (" ".between cur.reverse)
  return ({ words := ws, adjs := slots.map (·.adj), order := (Array.range slots.size) }, slots)

/-- The way of a reading through the tree: its words and its nouns, without their articles. -/
def Reading.path (r : Reading) : List String :=
  (List.range r.words.size).flatMap fun i =>
    let ws := Arest.words r.words[i]!
    if i ≥ r.order.size then ws else
    let ws := match ws.reverse with
      | "same" :: "the" :: r | "a" :: r | "an" :: r | "the" :: r => r.reverse
      | _ => ws
    ws ++ (if r.adjs[i]! == "" then [noun] else [r.adjs[i]!, noun])

/-- What is known of a fact type by its readings. -/
def Vocab.addFact (v : Vocab) (f : Nat) (key : String) (players : Array Nat) (rs : Array Reading) : Vocab := Id.run do
  let mut tree := v.tree
  let mut adjs := v.adjs
  for i in [0:rs.size] do
    let p := (players[(rs[i]!.order[0]?).getD 0]?).getD 0
    tree := tree.add rs[i]!.path fun x => { x with facts := x.facts.push (f, i), led := x.led.insert p (((x.led[p]?).getD #[]).push (f, i)) }
    adjs := rs[i]!.adjs.foldl (fun m a => if a == "" then m else m.insert a ()) adjs
  return { v with tree, adjs, keys := v.keys.insert key f }

/-- A reading with something said at each place, in the order of its places. -/
def Reading.fill (r : Reading) (at' : Nat → String) : String := Id.run do
  let mut out : List String := []
  for i in [0:r.words.size] do
    let w := r.words[i]!
    if w != "" then out := w :: out
    if i < r.order.size then out := at' i :: out
  return " ".between out.reverse

def FType.text (s : Schema) (f : FType) (r : Nat := 0) : String :=
  match f.readings[r]? with
  | some rd => rd.fill fun i => (if rd.adjs[i]! == "" then "" else rd.adjs[i]! ++ " ") ++ s.tname (f.players[rd.order[i]!]!)
  | none => f.key

/-- A fact as a sentence. -/
def sayFact (s : Schema) (x : Fact) (r : Nat := 0) : String :=
  match s.facts[x.f]? with
  | none => "?"
  | some f => match f.readings[r]? with
    | none => f.key
    | some rd => rd.fill fun i =>
      (if rd.adjs[i]! == "" then "" else rd.adjs[i]! ++ " ") ++ s.tname (f.players[rd.order[i]!]!) ++ " '" ++
        ((x.args[rd.order[i]!]?).getD "").swap "'" "''" ++ "'"

/-! ### Walking the tree -/

structure Match where
  node : Node
  slots : Array Slot
  next : Nat
  deriving Inhabited

/-- Every way from place `i`, the longest first. -/
partial def Tree.walk (t : Tree) (xs : Array Item) (node i : Nat) (slots : Array Slot) (acc : List Match) : List Match :=
  let n := t[node]!
  let acc := if n.targets.isEmpty && n.facts.isEmpty then acc else { node := n, slots, next := i } :: acc
  let into := fun (from' : Nat) (y : Slot) (acc : List Match) =>
    match t[from']!.next[noun]? with
    | some m => t.walk xs m (i+1) (slots.push y) acc
    | none => acc
  match xs[i]? with
  | none => acc
  | some (.s y) =>
    if y.adj != "" then
      -- bound to the noun, or a word of the reading as any other
      let plain := withoutEnd y.adj (· == 45)
      let acc := match n.next[plain]? with
        | some m => into m { y with adj := "" } acc
        | none => acc
      match n.next[y.adj]? with
      | some m => into m y acc
      | none => into node y acc
    else if n.next.contains noun then into node y acc
    else n.adjs.foldl (fun acc a => match n.next[a]? with | some m => into m y acc | none => acc) acc
  | some (.q s) => into node { quant := .bare, lit := some s, ty := 1000000 } acc
  | some (.w s) =>
    let acc := match n.next[s]? with
      | some m => t.walk xs m (i+1) slots acc
      | none => acc
    if isNumeral s then into node { quant := .bare, lit := some s, ty := 1000000 } acc
    else if s == "itself" || s == "himself" || s == "herself" || s == "themselves" then into node { quant := .itself, ty := 1000000 } acc
    else acc

end Arest
