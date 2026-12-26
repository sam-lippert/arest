import Ast.Kinds
/-! What an object says, as the sentence that it was read from: the same relations of the metamodel, the other way around. A
variable is called by its type, and by a number too where the sentence speaks of more than one of the type. -/
namespace Ast
open Sq

/-! ### Names -/

def typeOf (ts : List Ob) (v : Ob) : Ob := (drop (v.number - 1) ts).headD .nil
def howMany (t : Ob) (ts : List Ob) : Nat := (keep (· == t) ts).length
/-- What the variables of these types are called, where some have a name already, `before`, and things of the types `used` are spoken of. -/
def callRest (ts : List Ob) (before : List (Ob × String)) (used : List Ob) : List String :=
  let own := keep (fun v => !any (fun g => g.1 == v) before) (upTo ts.length)
  let all' := used ++ each (typeOf ts) own
  each (fun v => match find? (fun g => g.1 == v) before with
    | some g => g.2
    | none =>
      let t := typeOf ts v
      if howMany t all' < 2 then t.shown else t.shown ++ (Ob.ofNat (howMany t used + howMany t (each (typeOf ts) (keep (fun u => u.number ≤ v.number) own)))).shown) (upTo ts.length)
def callAll (ts : List Ob) : List String := callRest ts [] []

/-- A name and the quantifier before it. -/
abbrev Phrase := String × String
def phrase (p : Phrase) : String := if Text.same p.1 "" then p.2 else p.1 ++ " " ++ p.2
def article (t : Ob) : String := (if member (.ofText (Text.sub t.shown 0 1)) ["A", "E", "I", "O"] then "an " else "a ") ++ t.shown

/-- A reading with a phrase in place of each role. The quantifier stands before a word that a hyphen binds to the name. -/
def sayReading (row : Ob) (said : List Phrase) : String :=
  let (out, _) := fold (fun (s : List String × List String × List Ob) w =>
    let (out, bound, order) := s
    if Text.same w "_" then
      let p := (drop ((order.headD .nil).number - 1) said).headD ("", "")
      (out ++ [phrase (p.1, Text.join " " (bound ++ [p.2]))], [], drop 1 order)
    else if binds (.ofText w) then (out, bound ++ [w], order)
    else (out ++ bound ++ [w], [], order)) ([], [], (row.part 3).items) (Text.split (row.part 5).shown " ")
  Text.join " " out
/-- Of a fact type the reading that starts with role `r`, where there is one; of a type that something is one. -/
def sayFact (schema : Store) (f : Ob) (r : Nat) (said : List Phrase) : String :=
  match schema.rows "Reading" [(2, f)] with
  | [] => phrase (said.headD ("", "")) ++ " is " ++ article f
  | rows => sayReading ((keep (fun x => ((x.part 3).part 1).number == r) rows ++ rows).headD .nil) said

def putAll (xs : List (Ob × Ob)) (out : List Ob) : List Ob := fold (fun out (v, x) => put v.number x out) out xs

/-! ### Paths. What is called by a quantifier when it first comes up is 'that' from then on. -/

structure Spoken where
  text : List String := []
  /-- the variables that came up, and those of them that a quantifier brought in -/
  known : List Ob := []
  some' : List Ob := []
  /-- the quantifier with which a variable comes up, where it is not 'some' -/
  first : List (Ob × String) := []
  /-- how many there are to be of what a number counts that has no name -/
  range : List (Ob × Ob) := []

def sayTerm (ns : List String) (type : Ob) (s : Spoken) (t : Ob) : Phrase × Spoken :=
  if !t.atomic then (("", type.shown ++ " " ++ quoted (written (t.part 2))), s) else
  let n := (drop (t.number - 1) ns).headD ""
  if member t s.some' then (("that", n), s)
  else if member t s.known then ((if Text.same (subscript n).2 "" then "that" else "", n), s)
  else ((match find? (fun q => q.1 == t) s.first with | some q => q.2 | none => "some", n), { s with known := t :: s.known, some' := t :: s.some' })
/-- The terms in the order in which the first reading names their roles. A thing that is there twice is 'itself'. -/
def sayTerms (w : World) (ns : List String) (f : Ob) (s : Spoken) (terms : List Ob) : String × Spoken :=
  let order := match w.schema.rows "Reading" [(2, f)] with | r :: _ => (r.part 3).items | [] => [1]
  let first := (drop ((order.headD .nil).number - 1) terms).headD .nil
  let (out, s) := fold (fun (out, s) r =>
    let t := (drop (r.number - 1) terms).headD .nil
    let (x, s) := if t == first && t.atomic && !out.isEmpty && order.length == 2 then (("", "itself"), s) else sayTerm ns (typeOf (w.typesOf f) r) s t
    ((r, x) :: out, s)) (([] : List (Ob × Phrase)), s) order
  (sayFact w.schema f ((order.headD .nil).number) (each (fun r => match find? (fun x => x.1 == r) out with | some x => x.2 | none => ("", "")) (upTo terms.length)), s)

/-- With the names of the variables. -/
abbrev Teller := List String → Spoken → List Ob → Spoken
/-- What a thing is that is called by its type, its name says. -/
def factTold (_o : Ob) (_again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  let v := leg.part 2
  if w.schema.isType (leg.part 1) && v.atomic && Text.same (subscript ((drop (v.number - 1) ns).headD "")).1 (leg.part 1).shown then s else
  let (x, s) := sayTerms w ns (leg.part 1) s leg.items.tail
  { s with text := s.text ++ [x] }
/-- That things occur together goes without saying where something is counted for them, but not that one thing is another. -/
def ruleTold (o : Ob) (_again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  if !(o.part 2 == .ofList [1, 1]) then s else
  let t := ((o.part 3).part 1).part 1
  let (a, s) := sayTerm ns t s (leg.part 2)
  let (b, s) := sayTerm ns .nil s (leg.part 3)
  let goesBy := Ob.ofList (w.schema.partsOf t) == .ofList [.ofText (subscript b.2).1]
  { s with text := s.text ++ [phrase a ++ (if goesBy then " is identified by " else " is ") ++ phrase b] }
/-- What two terms are to each other, a variable first. -/
def comparedTold (ns : List String) (s : Spoken) (how turned : String) (a b : Ob) : Spoken :=
  let say := fun (t : Ob) => if t.atomic then phrase (sayTerm ns .nil { s with known := [t], some' := keep (fun v => v == t) s.some' } t).1 else quoted (written (t.part 2))
  { s with text := s.text ++ [if a.atomic then say a ++ " is " ++ how ++ say b else say b ++ " is " ++ turned ++ say a] }
def noneTold (_o : Ob) (again : Teller) (_w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  let x := (leg.part 2).part 1
  if (x.part 1).is "precedes" then comparedTold ns s "at least " "at most " (x.part 2) (x.part 3)
  else if (x.part 1).is "other" then comparedTold ns s "" "" ((x.part 2).part 1) ((x.part 3).part 1)
  else
    let inner := again ns { s with text := [] } (leg.part 2).items
    { s with text := s.text ++ [(let x := Text.join " and " inner.text; "it is not true " ++ (if Text.starts x "that " then x else "that " ++ x))] }
def otherTold (_o : Ob) (_again : Teller) (_w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  comparedTold ns s "not " "not " ((leg.part 2).part 1) ((leg.part 3).part 1)
/-- A number of its own is called by its kind, which no type is called. -/
def unnamed (ns : List String) (v : Ob) : Bool := v.atomic && Text.same (subscript ((drop (v.number - 1) ns).headD "")).1 "count"
def precedesTold (_o : Ob) (_again : Teller) (_w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  if unnamed ns (leg.part 2) || unnamed ns (leg.part 3) then s else comparedTold ns s "less than " "more than " (leg.part 2) (leg.part 3)
/-- What a path asks of the numbers that have no name, as ⟨least, most⟩. -/
def rangesIn (ns : List String) (legs : List Ob) : List (Ob × Ob) :=
  fold (fun out leg =>
    if !(leg.part 1).is "precedes" then out else
    let a := leg.part 2
    let b := leg.part 3
    let grown := fun (v : Ob) (f : Ob → Ob) =>
      (v, f (match find? (fun x => x.1 == v) out with | some x => x.2 | none => .ofList [0, .nil])) :: keep (fun x => !(x.1 == v)) out
    if unnamed ns b then grown b fun r => .ofList [.ofNat ((a.part 2).number + 1), r.part 2]
    else if unnamed ns a then grown a fun r => .ofList [r.part 1, .ofNat ((b.part 2).number - 1)] else out) [] legs
def rangeSaid (range : Ob) : String :=
  let n := fun (x : Ob) => if x == 1 then "one" else x.shown
  let a := range.part 1
  let b := range.part 2
  if a == b then "exactly " ++ n a else if b.isNil then "at least " ++ n a else if a.number == 0 then "at most " ++ n b else "at least " ++ n a ++ " and at most " ++ n b
def countTold (_o : Ob) (again : Teller) (_w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  let over := (leg.part 3).items
  let named := fun (v : Ob) => (drop (v.number - 1) ns).headD ""
  if unnamed ns (leg.part 2) then
    let range := match find? (fun x => x.1 == leg.part 2) s.range with | some x => x.2 | none => .ofList [0, .nil]
    let inner := again ns { s with text := [], first := each (fun v => (v, rangeSaid range)) over ++ s.first } (leg.part 4).items
    let subject := "that " ++ Text.join " " (each named over) ++ " "
    let rest := each (fun x => if Text.starts x subject then Text.rest x (Text.size subject) else x) (drop 1 inner.text)
    { inner with text := s.text ++ [inner.text.headD "" ++ (if rest.isEmpty then "" else " that " ++ Text.join " and " rest)], first := s.first }
  else
  let inner := again ns { s with text := [], known := over ++ s.known } (leg.part 4).items
  let x := named (leg.part 2) ++ " is the " ++ (leg.part 1).shown ++ " of " ++ Text.join " and " (each named over) ++ " where " ++ Text.join " and " inner.text
  { s with text := s.text ++ [x], known := leg.part 2 :: s.known }
/-- Of what is added only the first is named: the others stand there for the facts that they are in. -/
def sumTold (o : Ob) (again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  countTold o again w ns s (.ofList (put 3 (.ofList (take 1 (leg.part 3).items)) leg.items))
/-- The type of each variable of a path, by the first role that it fills. -/
def typesIn (w : World) : Nat → List Ob → List Ob → List Ob
  | 0, out, _ => out
  | k + 1, out, legs => fold (fun out leg =>
    let ts := if (leg.part 1).is "precedes" then [] else leg.items.tail
    let out := typesIn w k out (gather Ob.items (keep (fun t => !t.atomic && !(t.part 1).atomic) ts))
    -- what is counted is called as it is said to be
    let called := (leg.part 6).atomic && any (leg.part 1).is aggregates
    fold (fun out (t, u) => if t.atomic && t.number != 0 && (typeOf out t).isNil then put t.number u out else out) out (zip ts (if called then [leg.part 6] else w.typesOf (leg.part 1)))) out legs
def nameIn (ns : List String) (v : Ob) : String := (drop (v.number - 1) ns).headD ""
/-- 'that Word1 has post_synonym that Word2 or that Word2 has post_synonym that Word1', each side with names for its own things. -/
def anyTold (o : Ob) (again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  if (leg.part 1).atomic then factTold o again w ns s leg else
  let vs := leg.items.tail
  let used := each (fun n => Ob.ofText (subscript n).1) ns
  let side := fun (s : Spoken) (x : Ob) =>
    let ts := typesIn w 20 (putAll (zip (x.part 2).items (x.part 5).items) []) (x.part 3).items
    let s := again (callRest ts (each (fun (h, v) => (h, nameIn ns v)) (zip (x.part 2).items vs)) used) { s with text := [] } (x.part 3).items
    { s with text := [Text.join " and " s.text] }
  match o.items.tail with
  | [] => s
  | a :: more =>
    let first := side s a
    -- what the first brings up, the others leave out
    let new := each (fun v => "that " ++ nameIn ns v ++ " ") (keep (fun v => !member v s.known) vs)
    let others := each (fun x => let t := (side first x).text.headD ""; match find? (Text.starts t) new with | some p => Text.rest t (Text.size p) | none => t) more
    { s with text := s.text ++ [Text.join " or " (first.text.headD "" :: others)], known := first.known, some' := first.some' }
/-- What a leg says behind what was said before it. -/
ability tolds (o : Ob) (again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken := factTold o again w ns s leg where
  "none" => noneTold, "count" => countTold, "sum" => sumTold, "min" => sumTold, "max" => sumTold, "precedes" => precedesTold, "other" => otherTold,
  "rule" => ruleTold, "any" => anyTold
def sayPath (w : World) : Nat → Teller
  | 0, _, s, _ => s
  | k + 1, ns, s, legs => { fold (fun s leg => tolds (w.look (leg.part 1)) (sayPath w k) w ns s leg) { s with range := rangesIn ns legs } legs with range := s.range }
def pathSaid (w : World) (ns : List String) (s : Spoken) (legs : List Ob) : String := Text.join " and " (sayPath w 20 ns s legs).text

/-- The clauses of a path as they are read, with the thing left out that the one before speaks of: 'that Advisor speaks some Language that is used by that
Country', 'that Machine is faulty and is in use'. -/
def joined (clauses : List String) : String := match clauses with
  | [] => ""
  | c :: cs => (fold (fun (out, subject) c =>
      let ws := Text.split out " "
      let object := (last? ws).getD ""
      let behind := fun (name : String) => if Text.same name "" then none else
        let p := "that " ++ name ++ " "
        if Text.starts c p then some (Text.rest c (Text.size p)) else none
      match (if Text.same subject "" then none else behind object), behind subject with
      | some rest, _ => (out ++ " that " ++ rest, "")
      | none, some rest => (out ++ " and " ++ rest, subject)
      | none, none => (out ++ " and " ++ c, "")) (c, subjectOf c) cs).1
where subjectOf (c : String) : String := match Text.split c " " with
  | q :: n :: _ => if member (.ofText q) ["that", "some", "Each", "each"] then n else ""
  | _ => ""

/-! ### Sentences, in the words of NORMA -/

/-- What a constraint is about, as legs: with the variable of each role, and the type of each variable. -/
def opened (w : World) (p : Ob) : List Ob × List Ob × List Ob :=
  if p.atomic then let ts := w.typesOf p; ([.ofList (p :: upTo ts.length)], upTo ts.length, ts)
  else ((p.part 3).items, (p.part 2).items, typesIn w 20 (putAll (zip (p.part 2).items (p.part 5).items) []) (p.part 3).items)
def rolesAt (heads : List Ob) (rs : List Ob) : List Ob := each (fun r => typeOf heads r) rs
def leads (w : World) (p r : Ob) : Bool := p.atomic && any (fun x => (x.part 3).part 1 == r) (w.schema.rows "Reading" [(2, p)])
def forEachSaid (ns : List String) : String := "For each " ++ Text.join " and " ns ++ ", "
def saidOfPath (w : World) (ns : List String) (s : Spoken) (legs : List Ob) : String := joined (sayPath w 20 ns s legs).text

/-- The legs that say something of a variable and of what these bring up besides, without what is given; the others first. -/
def lotOf (w : World) (fixed : List Ob) : Nat → List Ob → List Ob → List Ob × List Ob
  | 0, _, legs => ([], legs)
  | k + 1, vs, legs =>
    let on := fun (leg : Ob) => any (fun v => member v vs) (speaks (w.look (leg.part 1)) leg)
    let more := keep (fun v => !member v fixed && !member v vs) (distinct (gather (fun leg => if on leg then speaks (w.look (leg.part 1)) leg else []) legs))
    if more.isEmpty then (keep (fun l => !on l) legs, keep on legs) else lotOf w fixed k (vs ++ more) legs

/-- How often what is in these roles is there. -/
def occursTell (w : World) (p : Ob) (keys : List Ob) (range : Ob) : String :=
  let ts := w.typesOf p
  let ns := callAll ts
  let names := Text.join ", " (each (nameIn ns) keys) ++ (if keys.length < 2 then "" else " combination")
  let said := sayFact w.schema p 1 (each (fun n => ("", n)) ns)
  if keys.length == ts.length && range.part 2 == 1 then "In each population of " ++ said ++ ", each " ++ names ++ " occurs at most once"
  else "Each " ++ names ++ " in the population of “" ++ said ++ "” occurs there " ++ (if range.part 2 == 1 then "at most once" else rangeSaid range ++ " times")
/-- That there are so many for each of these roles. -/
def boundTell (w : World) (p : Ob) (keys : List Ob) (range : Ob) : String :=
  let (legs, heads, ts) := opened w p
  let ks := rolesAt heads keys
  match keep (fun v => !member v ks) heads, keys with
  | [other], k :: more =>
    if more.isEmpty && ts.length == 2 && leads w p k then sayFact w.schema p k.number (each (fun (i, t) => (if i == k.number then "Each" else rangeSaid range, t.shown)) (numbered ts))
    else
      let ns := callAll ts
      let (given, lot) := lotOf w ks legs.length [other] legs
      let s := sayPath w 20 ns { known := ks } given
      forEachSaid (each (nameIn ns) ks) ++ (if given.isEmpty then "" else "if " ++ joined s.text ++ " then ") ++ saidOfPath w ns { s with text := [], first := [(other, rangeSaid range)] } lot
  | _, _ => occursTell w p keys range
def uniquenessTell (o : Ob) (w : World) (must : Bool) : String := boundTell w (o.part 2) (o.part 3).items (.ofList [if must then 1 else 0, 1])
/-- How many things of a type there are, or how many fill a role. -/
def cardinalityTell (w : World) (p range : Ob) : String :=
  if w.schema.isType p then "Each population of " ++ p.shown ++ " contains " ++ rangeSaid range ++ " instances" else
  let (legs, heads, ts) := opened w p
  let leg := legs.headD .nil
  "For each population of “" ++ sayFact w.schema (leg.part 1) 1 (each (fun n => ("", n)) (callAll (w.typesOf (leg.part 1)))) ++ "”, the number of "
    ++ (typeOf ts (heads.headD .nil)).shown ++ " instances is " ++ rangeSaid range
def frequencyTell (o : Ob) (w : World) (must : Bool) : String :=
  let p := o.part 2
  let keys := (o.part 3).items
  if keys.isEmpty then cardinalityTell w p (o.part 4)
  else if must then boundTell w p keys (.ofList [if ((o.part 4).part 1).number == 0 then 1 else (o.part 4).part 1, (o.part 4).part 2])
  else if p.atomic then occursTell w p keys (o.part 4) else boundTell w p keys (o.part 4)

/-- One of the things that hold for things of these types: ⟨fact type, role⟩, or ⟨fact type, ⟨role, …⟩⟩. -/
def altSaid (w : World) (types : List Ob) (a : Ob) : String :=
  let (legs, heads, ts) := opened w (a.part 1)
  let vs := rolesAt heads (rolesIn a)
  saidOfPath w (callRest (putAll (zip vs types) ts) (zip vs (callAll types)) types) { known := vs } legs
/-- What several fact types have to do with each other, of one thing or of several together. -/
def altsTell (w : World) (type : Ob) (alts : List Ob) (how : String) : String :=
  let a := alts.headD .nil
  let types := if type.isNil then rolesAt (w.typesOf (a.part 1)) (rolesIn a) else [type]
  forEachSaid (callAll types) ++ (match alts with
    | [a] => altSaid w types a
    | [a, b] => if Text.same how "" then altSaid w types a ++ " if and only if " ++ altSaid w types b else listed types
    | _ => listed types)
where listed (types : List Ob) : String :=
  let how := if Text.same how "" then "all or none" else how
  how ++ " of the following " ++ (if Text.same how "all or none" then "hold" else "holds") ++ ": " ++ Text.join "; " (each (altSaid w types) alts)
def mandatoryTell (o : Ob) (w : World) (_must : Bool) : String :=
  let t := o.part 2
  let alts := drop 2 o.items
  let direct := all (fun a => leads w (a.part 1) (rolesIn a |>.headD .nil)) alts
  if !direct then altsTell w t alts "at least one" else
    let said := each (fun a =>
      let r := (rolesIn a).headD .nil
      sayFact w.schema (a.part 1) r.number (each (fun (i, u) => if i == r.number then ("Each", t.shown) else ("some", u.shown)) (numbered (w.typesOf (a.part 1))))) alts
    Text.join " or " (said.headD "" :: each (fun x => Text.rest x (Text.size ("Each " ++ t.shown ++ " "))) said.tail)
/-- 'If some A … then …' of the one path and the others, ⟨fact type, ⟨role, …⟩⟩, which speak of the same things. Things of one type are called by their
numbers. -/
def ifTell (w : World) (a : Ob) (bs : List Ob) (how : String) : String :=
  let (legs, heads, ts) := opened w (a.part 1)
  let ns := callAll ts
  let vs := rolesAt heads (rolesIn a)
  let spoken := gather (fun leg => leg.items.tail) legs
  let ring := all (fun t => t == ts.headD .nil) ts && 1 < ts.length
  let bare := if ring then keep (fun v => member v vs || 1 < (keep (fun t => t == v) spoken).length) (upTo ts.length) else []
  "If " ++ saidOfPath w ns { known := bare } legs ++ " then " ++ how ++ Text.join " or " (each (fun b =>
    let (legs', heads', ts') := opened w (b.part 1)
    let us := rolesAt heads' (rolesIn b)
    let ns' := callRest ts' (each (fun (u, v) => (u, nameIn ns v)) (zip us vs)) ts
    saidOfPath w ns' { known := us, some' := if ring then [] else us } legs') bs)
def exclusionTell (o : Ob) (w : World) (must : Bool) : String :=
  let how := if must then "exactly one" else "at most one"
  match o.items.tail with
  | [a, b] =>
    let types := rolesAt (w.typesOf (a.part 1)) (rolesIn a)
    let verb := fun (x : Ob) => match w.schema.rows "Reading" [(2, x.part 1)] with
      | r :: _ => (match Text.split (r.part 1).shown "_" with
        | [p, v, q] => if Text.same p "" && Text.same q "" && r.part 3 == x.part 2 then Text.strip v else ""
        | _ => "")
      | [] => ""
    if types.length == 2 && !(types.headD .nil == typeOf types 2) && !Text.same (verb a) "" && !Text.same (verb b) "" then
      "No " ++ (types.headD .nil).shown ++ " " ++ verb a ++ " and " ++ verb b ++ " the same " ++ (typeOf types 2).shown
    else match find? (fun leg => !(repeats (leg.part 1)).isNil) ((b.part 1).part 3).items with
    | some _ =>
      let ns := callAll (w.typesOf (a.part 1))
      "If " ++ saidOfPath w ns { known := [1] } [.ofList [a.part 1, 1, 2]] ++ " then it is not true that " ++ nameIn ns 1 ++ " is indirectly related to " ++ nameIn ns 2
        ++ " by repeatedly applying this fact type"
    | none => if types.length < 2 && !w.schema.isType (a.part 1) then altsTell w .nil [a, b] how else ifTell w a [b] "it is impossible that "
  | alts => altsTell w .nil alts how
def equalityTell (o : Ob) (w : World) (_must : Bool) : String := altsTell w .nil o.items.tail ""
def subsetTell (o : Ob) (w : World) (_must : Bool) : String := ifTell w (o.part 2) (drop 2 o.items) ""

def valueSaid (v : Ob) : String := if isNumber v then v.shown else quoted (written v)
/-- 'at least 10 to at most 20', of variable 1. -/
def boundsSaid (legs : List Ob) : String := Text.join " to " (each (fun leg =>
  let not := (leg.part 1).is "none"
  let x := if not then (leg.part 2).part 1 else leg
  let turned := !(x.part 2).atomic
  let v := (if turned then x.part 2 else x.part 3).part 2
  (match find? (fun (_, t, n) => t == turned && n == not) boundsOf with | some (ws, _) => Text.join " " ws | none => "") ++ " " ++ valueSaid v) legs)
def possibleTell (o : Ob) (w : World) (_must : Bool) : String :=
  let a := o.part 2
  let p := a.part 1
  let ts := w.typesOf p
  let ns := callAll ts
  let place := if w.schema.isType p then p.shown ++ (match w.schema.partsOf p with | [q] => "_" ++ q.shown | _ => "")
    else nameIn ns (a.part 2) ++ " in " ++ sayFact w.schema p 1 (each (fun n => ("", n)) ns)
  "The possible values of " ++ place ++ " are " ++ Text.join ", " (each (fun x => if (x.part 1).is "CONST" then valueSaid (x.part 2) else boundsSaid x.items) (drop 2 o.items))
def independentTell (o : Ob) (_w : World) (_must : Bool) : String := (o.part 2).shown ++ " is independent (it may have instances that play no other roles)"
def impossibleTell (o : Ob) (w : World) (_must : Bool) : String :=
  let (legs, _, ts) := opened w (o.part 2)
  match legs with
  | [leg] => match leg.items.tail with
    | [a, b] => if !(repeats (leg.part 1)).isNil then
        let t := (typeOf ts a).shown
        "No " ++ t ++ " may cycle back to itself via " ++ repeating ++ sayFact w.schema (repeats (leg.part 1)) 1 [("", t), ("", t)]
      else if a == b && a.atomic then sayFact w.schema (leg.part 1) 1 [("No", (typeOf ts a).shown), ("the same", (typeOf ts a).shown)] else fact ts legs a
    | a :: _ => fact ts legs a
    | [] => ""
  | _ => "It is impossible that " ++ saidOfPath w (callAll ts) {} legs
where fact (ts legs : List Ob) (a : Ob) : String := saidOfPath w (callAll ts) { first := [(a, "No")] } legs

/-- 'Each Teacher is an Academic that …': what a type is defined as, said of itself. -/
def definitionTell (o : Ob) (w : World) (t : Ob) : String :=
  let legs := (o.part 3).items
  let ts := typesIn w 20 [t] legs
  let ns := callRest ts [(1, t.shown)] [t]
  let isType := fun (leg : Ob) => (w.schema.rows "Reading" [(2, leg.part 1)]).isEmpty
  let subject := "that " ++ t.shown ++ " "
  let said := each (fun x => if Text.starts x subject then Text.rest x (Text.size subject) else x) (sayPath w 20 ns { known := [1], some' := [1] } legs).text
  "Each " ++ t.shown ++ " " ++ (match legs with
    | [a, b] => if isType a && isType b then "is both " ++ article (a.part 1) ++ " and " ++ article (b.part 1) else more (isType a) said
    | a :: _ => more (isType a) said
    | [] => "")
where more (first : Bool) (said : List String) : String := match said with
  | x :: y :: ys => if first then x ++ " that " ++ Text.join " and " (y :: ys) else Text.join " and " said
  | _ => Text.join " and " said
/-- What a constraint says that a fact type has the facts of, `x` as ⟨fact type, path⟩. -/
def pathTell (w : World) (x : Ob) (how : String) : String :=
  let f := x.part 1
  let heads := ((x.part 2).part 2).items
  let legs := ((x.part 2).part 3).items
  if w.schema.isType f then definitionTell (x.part 2) w f else
  let ns := callAll (typesIn w 20 [] (.ofList (f :: heads) :: legs))
  let said := each (fun (t, u) => ("", if t.atomic then nameIn ns t else u.shown ++ " " ++ quoted (written (t.part 2)))) (zip heads (w.typesOf f))
  let lead := match w.schema.rows "Reading" [(2, f)] with | r :: _ => ((r.part 3).part 1).number | [] => 1
  sayFact w.schema f lead said ++ how ++ pathSaid w ns { known := heads } legs

/-- The sentence of a constraint. `must` says that there has to be one too, which is a constraint of its own beside it. -/
ability tells (o : Ob) (w : World) (must : Bool) : String := "" where
  "uniqueness" => uniquenessTell, "mandatory" => mandatoryTell, "subset" => subsetTell, "equality" => equalityTell, "exclusion" => exclusionTell,
  "frequency" => frequencyTell, "possible" => possibleTell, "impossible" => impossibleTell, "independent" => independentTell
def aloneCouples (_o _m : Ob) (_w : World) : Bool := false
/-- What there has to be is what is counted. -/
def countCouples (o m : Ob) (w : World) : Bool :=
  let (hs, legs, _) := asPath w (o.part 2)
  match drop 2 m.items with
  | [b] =>
    let (gs, there, _) := asPath w (b.part 1)
    Ob.ofList (rolesAt gs (rolesIn b)) == .ofList (rolesAt hs (o.part 3).items) && (fewer legs there).isEmpty
  | _ => false
def exclusionCouples (o m : Ob) (_w : World) : Bool := Ob.ofList (drop 2 m.items) == .ofList o.items.tail
/-- Whether one sentence says a constraint together with the one before it, by which there has to be what it speaks of. -/
ability couples (o : Ob) (m : Ob) (w : World) : Bool := aloneCouples o m w where "uniqueness" => countCouples, "frequency" => countCouples, "exclusion" => exclusionCouples

/-- What constraints say, each in a sentence, or two in one. What it is to lead on by one or more facts needs none. -/
def sayingAll (w : World) : List Ob → List String
  | m :: o :: rest => if couples o m w then (tells o w true ++ ".") :: sayingAll w rest else (tells m w false ++ ".") :: sayingAll w (o :: rest)
  | [o] => [tells o w false ++ "."]
  | [] => []
def saying (w : World) (os : List Ob) : List String := sayingAll w (keep (fun o => !((o.part 1).is "subset" && !(repeats ((o.part 3).part 1)).isNil)) os)
/-- The sentences of what a sentence of the readings says. A rule is said with its mark, as what it supplies. -/
def sentence (w : World) (text : Ob) : List String :=
  let names := each (·.part 1) (w.schema.rows "Constraint" [(3, text)])
  match gather (fun n => keep (fun r => !(r.part 3).isNil) (w.schema.rows "Rule" [(1, n)])) names with
  | r :: _ =>
    let o := w.look (r.part 1)
    (match supplies o w with
    | x :: _ => [(r.part 3).shown ++ " " ++ pathTell w x (if (o.part 1).is "subset" then " if " else " iff ") ++ "."]
    | [] => [])
  | [] => saying w (each w.look names)

def sayType (row : Ob) : String :=
  let ps := (row.part 5).items
  (row.part 1).shown ++ (if ps.isEmpty then "" else "(" ++ Text.join ", " (each (fun p => "." ++ p.shown) ps) ++ ")")
    ++ " is " ++ (if (row.part 2).is "entity" then "an entity" else "a value") ++ " type."
def sayFactType (w : World) (row : Ob) : String :=
  let f := row.part 1
  let types := each (fun (t : Ob) => ("", t.shown)) (w.schema.rolesOf f)
  Text.join " / " (each (fun r => sayReading r types) (w.schema.rows "Reading" [(2, f)])) ++ "."
    ++ (if (row.part 2).isNil then "" else " " ++ (row.part 2).shown)
def sayFactOf (w : World) (f : Ob) (vs : List Ob) : String := (sayTerms w [] f {} (each (fun v => .ofList ["CONST", v]) vs)).1 ++ "."

/-- The readings of an app, said again from what it holds of them: its types, its fact types and its constraints. -/
def readings (w : World) : List String :=
  let schema := w.schema
  let own := fun t => keep (fun r => (schema.rows "Library" [(1, r.part 1)]).isEmpty) (schema.rows t [])
  let as := schema.rows "Objectifies" []
  each sayType (keep (fun r => !(r.part 2).isNil && !any (fun a => a.part 1 == r.part 1) as) (own "Object Type"))
    ++ each (fun r => "The data type of " ++ (r.part 1).shown ++ " is " ++ (r.part 2).shown ++ ".") (own "Data Type")
    ++ each (fun r => (r.part 1).shown ++ " is a subtype of " ++ (r.part 2).shown ++ ".") (own "Subtype")
    ++ each (sayFactType w) (keep (fun r => (repeats (r.part 1)).isNil) (own "Fact Type")) ++ each (fun a => (a.part 3).shown) as
    ++ gather (sentence w) (distinct (each (·.part 3) (keep (fun r => !any (fun a => a.part 3 == r.part 3) as) (own "Constraint"))))

/-- The sentences of an app that say something else when they are said again from its objects, and read again. -/
def misread (w again : World) : List String :=
  let sames := fun (t : String) => pick (fun (r, s) => if w.look (r.part 1) == again.look (s.part 1) then none else some ((r.part 1).shown ++ "\nis said as\n" ++ (s.part 1).shown))
    (zip (w.schema.rows t []) (again.schema.rows t []))
  pick (fun t => if Ob.ofList (w.schema.rows t []) == .ofList (again.schema.rows t []) then none else some (t ++ " has other rows")) ["Object Type", "Subtype", "Objectifies", "Role", "Reading", "Column"]
    ++ pick (fun t => if (w.schema.rows t []).length == (again.schema.rows t []).length then none else some (t ++ " has more or fewer rows")) ["Constraint", "Rule"]
    ++ sames "Constraint"

end Ast
