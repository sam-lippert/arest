import Arest.Machine
/-! An app as definitions, in the language of the shared file. Each type and each fact type is one, by its name, and so
are each rule and each constraint, by its sentence. A fact type is applied to its arguments: `S(A("COMP"),
A("PersonLivesInCity"), S(A("CONS"), N(1), N(2)))` is whether the first variable lives in the second. A path is the types
of its variables and what has to hold of them. An app is written like this in its store, and read from there. -/
namespace Arest
namespace Def

def t (s : String) : Ob := .ofText s
def n (i : Nat) : Ob := .ofNat i
def l (xs : List Ob) : Ob := .ofList xs
def texts (xs : List String) : Ob := l (xs.map t)
def places (xs : List Nat) : Ob := l (xs.map fun i => n (i + 1))
def flag (b : Bool) : Ob := t (if b then "T" else "F")

/-! ### Written -/

def cmpName : Cmp → String | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "=" | .ne => "<>"
def aggName : Agg → String | .count => "count" | .sum => "sum" | .max => "max" | .min => "min" | .avg => "avg"
def typeName (s : Schema) (i : Nat) : Ob := if i == noType then l [] else t (s.tname i)
def factName (s : Schema) (f : Nat) : Ob := match s.facts[f]!.kind with | .isA i => t (s.tname i) | _ => t s.facts[f]!.key

def term : Term → Ob
  | .var i => n (i + 1)
  | .lit x => l [t "CONST", t x]
def applied (f : Ob) (xs : List Term) : Ob := l [t "COMP", f, l (t "CONS" :: xs.map term)]

mutual
def clause (s : Schema) : Clause → Ob
  | .fact f xs => applied (factName s f) xs
  | .row f xs => applied (l [t "kept", factName s f]) xs
  | .old f xs => applied (l [t "old", factName s f]) xs
  | .no ls cs => l (t "none" :: places ls :: clauses s cs)
  | .cmp op a b => applied (t (cmpName op)) [a, b]
  | .calc f xs none => applied (t f) xs
  | .calc f xs (some y) => l [t "is", term y, applied (t f) xs]
  | .agg op x keys cs y => l [t "is", term y, l (t (aggName op) :: term x :: places keys :: clauses s cs)]
def clauses (s : Schema) : List Clause → List Ob
  | [] => []
  | c :: cs => clause s c :: clauses s cs
end

def path (s : Schema) (p : Path) : Ob := l (l (p.vars.toList.map (typeName s)) :: clauses s p.clauses)

def range (r : Range) : Ob :=
  let one := fun (e : Option (String × Bool)) => match e with | some (v, c) => l [t v, flag c] | none => l []
  l [one r.low, one r.high]

def most (m : Option Nat) : Ob := match m with | some m => n m | none => l []

def shape (s : Schema) : Shape → Ob
  | .unique f rs => l [t "unique", factName s f, places rs]
  | .mandatory f r => l [t "mandatory", factName s f, n (r + 1)]
  | .values i rs => l [t "values", typeName s i, l (rs.map range)]
  | .valuesOf f r rs => l [t "values-of", factName s f, n (r + 1), l (rs.map range)]
  | .ring f kind => l [t "ring", factName s f, t kind]
  | .subset => l [t "subset"]
  | .exclusion => l [t "exclusion"]
  | .external ps => l (t "external" :: ps.map fun (f, r) => l [factName s f, n (r + 1)])
  | .frequency f rs a b => l [t "frequency", factName s f, places rs, n a, most b]
  | .cardinality f a b => l [t "cardinality", factName s f, n a, most b]
  | .subtype i => l [t "subtype", typeName s i]
  | .other => l []

def type (s : Schema) (o : OType) (m : Mark) : Ob :=
  l [t "type", t (if o.isValue then "value" else "entity"), texts o.ref.toList, l (o.supers.toList.map (typeName s)), t o.dtype,
    (match o.objectifies with | some f => factName s f | none => l []), t m.text, flag o.declared, flag o.isMeta]

def factType (s : Schema) (f : FType) : Ob :=
  l [t "fact-type", l (f.players.toList.map (typeName s)),
    l (f.readings.toList.map fun r => l [texts r.words.toList, texts r.adjs.toList, places r.order.toList]), t f.mark.text,
    (match f.kind with | .part i k => l [t "part", typeName s i, n (k + 1)] | .status i => l [t "status", typeName s i] | _ => l []), flag f.isMeta]

/-- The definitions of an app: what its readings add to the ones that speak of readings. -/
def all (base st : St) : Array (String × Ob) := Id.run do
  let s := st.s
  let mut out : Array (String × Ob) := #[]
  for (f, i) in s.facts.zipIdx do
    if i < base.s.facts.size && f == base.s.facts[i]! && (match f.kind with | .isA k => { s.types[k]! with subs := #[] } == { base.s.types[k]! with subs := #[] } | _ => true) then continue
    out := out.push (match f.kind with | .isA k => (s.tname k, type s s.types[k]! f.mark) | _ => (f.key, factType s f))
  for r in s.rules.extract base.s.rules.size s.rules.size do
    out := out.push (r.text, l [t "rule", factName s r.head, l (r.args.map term), path s r.body])
  for c in s.constraints.extract base.s.constraints.size s.constraints.size do
    out := out.push (c.text, l (t "constraint" :: t (if c.deontic then "obligatory" else "necessary") :: shape s c.shape :: c.denials.map (path s)))
  let mut said : HashMap Nat (List Ob) := {}
  for x in s.said ++ s.saidMeta.extract base.s.saidMeta.size s.saidMeta.size do
    said := said.insert x.f (texts x.args :: (said[x.f]?).getD [])
  for (f, xs) in said.toList do out := out.push (s.facts[f]!.key, l [t "facts", factName s f, l xs.reverse])
  for (sn, why) in s.unread.extract base.s.unread.size s.unread.size do out := out.push (sn.text, l [t "unread", t sn.file, n sn.line, t why])
  for c in st.chapters do out := out.push (c, l [t "chapter"])
  return out

def escaped (s : String) : String :=
  ((((s.swap "\\" "\\\\").swap "\"" "\\\"").swap "\n" "\\n").swap "\r" "\\r").swap "\t" "\\t"

/-- A numeral that every language has a number for, which `N` says. -/
def isNumeral (s : String) : Bool :=
  let cs := Text.codes s
  0 < cs.size && cs.size < 10 && (cs.size == 1 || cs[0]! != 48) && cs.all fun c => 48 ≤ c && c ≤ 57

mutual
/-- An object in the words of the shared file, the last word first. -/
partial def written (x : Ob) (out : List String) : List String :=
  if x.isNil then "PHI()" :: out
  else if x.atom && isNumeral x.toText then ")" :: x.toText :: "N(" :: out
  else if x.atom then "\")" :: escaped x.toText :: "A(\"" :: out
  else match x.items with
    | [c, y] => if c.atom && c.toText == "CONST" then ")" :: written y ("K(" :: out) else ")" :: members [c, y] ("S(" :: out)
    | xs => ")" :: members xs ("S(" :: out)
partial def members (xs : List Ob) (out : List String) : List String := match xs with
  | [] => out
  | [x] => written x out
  | x :: xs => members xs ("," :: written x out)
end

def toText (x : Ob) : String := String.join (written x []).reverse

/-! ### Read -/

structure Names where
  types : HashMap String Nat
  facts : HashMap String Nat
  isA : Array Nat

def cmps : List Cmp := [.lt, .le, .gt, .ge, .eq, .ne]
def aggs : List Agg := [.count, .sum, .max, .min, .avg]

def Names.type (m : Names) (x : Ob) : Nat := if x.isNil then noType else (m.types[x.toText]?).getD noType
def Names.fact (m : Names) (x : Ob) : Nat := match m.facts[x.toText]? with
  | some f => f
  | none => match m.types[x.toText]? with | some i => m.isA[i]! | none => 0

def part (x : Ob) (i : Nat) : Ob := (x.items[i]?).getD (l [])
def textOf (x : Ob) (i : Nat) : String := (part x i).toText
def isT (x : Ob) : Bool := x.toText == "T"
def textsOf (x : Ob) : Array String := (x.items.map Ob.toText).seq
def placesOf (x : Ob) : List Nat := x.items.map fun y => y.toNat - 1
def termOf (x : Ob) : Term := if x.atom then .var (x.toNat - 1) else .lit (textOf x 1)

mutual
partial def clauseOf (m : Names) (x : Ob) : Clause :=
  match x.items with
  | [_, f, xs] =>
    let args := (xs.items.drop 1).map termOf
    if (textOf x 0) == "is" then
      let y := termOf f
      match xs.items with
      | f :: over :: keys :: cs => match if f.toText == "COMP" then none else aggs.find? (aggName · == f.toText) with
        | some op => .agg op (termOf over) (placesOf keys) (cs.map (clauseOf m)) y
        | none => .calc over.toText ((keys.items.drop 1).map termOf) (some y)
      | _ => .calc "" [] none
    else if textOf x 0 == "none" then .no (placesOf f) [clauseOf m xs]
    else if !f.atom then
      let g := m.fact (part f 1)
      if textOf f 0 == "old" then .old g args else .row g args
    else
      let name := f.toText
      match cmps.find? (cmpName · == name), args with
      | some op, [a, b] => .cmp op a b
      | _, _ => if m.facts.contains name || m.types.contains name then .fact (m.fact f) args else .calc name args none
  | _ :: ls :: cs => .no (placesOf ls) (cs.map (clauseOf m))
  | _ => .calc "" [] none
end

def pathOf (m : Names) (x : Ob) : Path :=
  { vars := ((part x 0).items.map m.type).seq, clauses := (x.items.drop 1).map (clauseOf m) }

def rangeOf (x : Ob) : Range :=
  let one := fun (e : Ob) => match e.items with | [v, c] => some (v.toText, isT c) | _ => none
  { low := one (part x 0), high := one (part x 1) }

def mostOf (x : Ob) : Option Nat := if x.isNil then none else some x.toNat

def shapeOf (m : Names) (x : Ob) : Shape :=
  let f := m.fact (part x 1)
  let at' := fun (i : Nat) => (part x i).toNat
  match textOf x 0 with
  | "unique" => .unique f (placesOf (part x 2))
  | "mandatory" => .mandatory f (at' 2 - 1)
  | "values" => .values (m.type (part x 1)) ((part x 2).items.map rangeOf)
  | "values-of" => .valuesOf f (at' 2 - 1) ((part x 3).items.map rangeOf)
  | "ring" => .ring f (textOf x 2)
  | "subset" => .subset
  | "exclusion" => .exclusion
  | "external" => .external ((x.items.drop 1).map fun p => (m.fact (part p 0), (part p 1).toNat - 1))
  | "frequency" => .frequency f (placesOf (part x 2)) (at' 3) (mostOf (part x 4))
  | "cardinality" => .cardinality f (at' 2) (mostOf (part x 3))
  | "subtype" => .subtype (m.type (part x 1))
  | _ => .other

/-- What the definitions of an app say, beside the ones that speak of readings. -/
def installed (base : St) (ds : Array (String × Ob)) : St := Id.run do
  -- the names first, for a definition may speak of one that comes after it
  let mut s := base.s
  let mut v := base.v
  let mut facts : HashMap String Nat := base.v.keys
  for (name, x) in ds do
    match textOf x 0 with
    | "type" =>
      if v.names[name]?.isNone then
        let i := s.types.size
        v := v.addType name i
        s := { s with types := s.types.push { name }, isA := s.isA.push s.facts.size
                      facts := s.facts.push { key := camel name, readings := #[{ words := #["", ""], adjs := #[""], order := #[0] }], players := #[i], kind := .isA i } }
    | "fact-type" =>
      if !facts.contains name then
        facts := facts.insert name s.facts.size
        s := { s with facts := s.facts.push { key := name, readings := #[], players := #[] } }
    | _ => pure ()
  let m : Names := { types := v.names, facts, isA := s.isA }
  let mut chapters := base.chapters
  for (name, x) in ds do
    match textOf x 0 with
    | "type" =>
      let i := m.type (t name)
      let o : OType := {
        name, isValue := textOf x 1 == "value", ref := textsOf (part x 2), dtype := textOf x 4
        objectifies := if (part x 5).isNil then none else some (m.fact (part x 5)), declared := isT (part x 7), isMeta := isT (part x 8) }
      s := { s with types := s.types.modify i fun was => { o with supers := was.supers, subs := was.subs }
                    facts := s.facts.modify s.isA[i]! fun f => { f with mark := .ofString (textOf x 6), isMeta := o.isMeta } }
      s := (part x 3).items.foldl (fun s u => s.under i (m.type u)) s
    | "fact-type" =>
      let f := (facts[name]?).getD 0
      let k := part x 4
      let kind := match textOf k 0 with
        | "part" => FactKind.part (m.type (part k 1)) ((part k 2).toNat - 1)
        | "status" => .status (m.type (part k 1))
        | _ => .said
      let readings := ((part x 2).items.map fun r => ({ words := textsOf (part r 0), adjs := textsOf (part r 1), order := (placesOf (part r 2)).seq } : Reading)).seq
      s := { s with facts := s.facts.set! f { key := name, readings, players := ((part x 1).items.map m.type).seq, mark := .ofString (textOf x 3), kind, isMeta := isT (part x 5) } }
      if f ≥ base.s.facts.size then v := v.addFact f name s.facts[f]!.players readings
    | "rule" => s := { s with rules := s.rules.push { text := name, head := m.fact (part x 1), args := (part x 2).items.map termOf, body := pathOf m (part x 3) } }
    | "constraint" =>
      s := { s with constraints := s.constraints.push { text := name, deontic := textOf x 1 == "obligatory", shape := shapeOf m (part x 2), denials := (x.items.drop 3).map (pathOf m) } }
    | "facts" =>
      let f := m.fact (part x 1)
      let new : Array Fact := ((part x 2).items.map fun xs => ({ f, args := xs.items.map Ob.toText } : Fact)).seq
      s := if s.facts[f]!.isMeta then { s with saidMeta := s.saidMeta ++ new } else { s with said := s.said ++ new }
    | "unread" =>
      if let some sn := (Scan.sentences (textOf x 1) name)[0]? then
        s := { s with unread := s.unread.push ({ sn with line := (part x 2).toNat }, textOf x 3) }
    | "chapter" => chapters := chapters ++ [name]
    | _ => pure ()
  return { base with s, v, chapters }

end Def
end Arest
