import Ast.Compile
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
/-- The terms in the order in which the first reading names their roles. -/
def sayTerms (w : World) (ns : List String) (f : Ob) (s : Spoken) (terms : List Ob) : String × Spoken :=
  let order := match w.schema.rows "Reading" [(2, f)] with | r :: _ => (r.part 3).items | [] => [1]
  let (out, s) := fold (fun (out, s) r =>
    let (x, s) := sayTerm ns (typeOf (w.typesOf f) r) s ((drop (r.number - 1) terms).headD .nil)
    ((r, x) :: out, s)) (([] : List (Ob × Phrase)), s) order
  (sayFact w.schema f ((order.headD .nil).number) (each (fun r => match find? (fun x => x.1 == r) out with | some x => x.2 | none => ("", "")) (upTo terms.length)), s)

abbrev Teller := Spoken → List Ob → Spoken
/-- What a thing is that is called by its type, its name says. -/
def factTold (_o : Ob) (_again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  let v := leg.part 2
  if w.schema.isType (leg.part 1) && v.atomic && Text.same (subscript ((drop (v.number - 1) ns).headD "")).1 (leg.part 1).shown then s else
  let (x, s) := sayTerms w ns (leg.part 1) s leg.items.tail
  { s with text := s.text ++ [x] }
/-- That things occur together goes without saying where something is counted for them. -/
def ruleTold (_o : Ob) (_again : Teller) (_w : World) (_ns : List String) (s : Spoken) (_leg : Ob) : Spoken := s
def noneTold (_o : Ob) (again : Teller) (_w : World) (_ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  let inner := again { s with text := [] } (leg.part 2).items
  { s with text := s.text ++ [(let x := Text.join " and " inner.text; "it is not true " ++ (if Text.starts x "that " then x else "that " ++ x))] }
/-- A number of its own is called by its kind, which no type is called. -/
def unnamed (ns : List String) (v : Ob) : Bool := v.atomic && Text.same (subscript ((drop (v.number - 1) ns).headD "")).1 "count"
def precedesTold (_o : Ob) (_again : Teller) (_w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken :=
  let say := fun (t : Ob) => if t.atomic then "that " ++ (drop (t.number - 1) ns).headD "" else quoted (written (t.part 2))
  let a := leg.part 2
  let b := leg.part 3
  if unnamed ns a || unnamed ns b then s
  else { s with text := s.text ++ [if a.atomic then say a ++ " is less than " ++ say b else say b ++ " is more than " ++ say a] }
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
    let inner := again { s with text := [], first := each (fun v => (v, rangeSaid range)) over ++ s.first } (leg.part 4).items
    let subject := "that " ++ Text.join " " (each named over) ++ " "
    let rest := each (fun x => if Text.starts x subject then Text.rest x (Text.size subject) else x) (drop 1 inner.text)
    { inner with text := s.text ++ [inner.text.headD "" ++ (if rest.isEmpty then "" else " that " ++ Text.join " and " rest)], first := s.first }
  else
  let inner := again { s with text := [], known := over ++ s.known } (leg.part 4).items
  let x := named (leg.part 2) ++ " is the count of " ++ Text.join " and " (each named over) ++ " where " ++ Text.join " and " inner.text
  { s with text := s.text ++ [x], known := leg.part 2 :: s.known }
/-- What a leg says behind what was said before it. -/
ability tolds (o : Ob) (again : Teller) (w : World) (ns : List String) (s : Spoken) (leg : Ob) : Spoken := factTold o again w ns s leg where
  "none" => noneTold, "count" => countTold, "precedes" => precedesTold, "rule" => ruleTold
def sayPath (w : World) (ns : List String) : Nat → Teller
  | 0, s, _ => s
  | k + 1, s, legs => { fold (fun s leg => tolds (w.look (leg.part 1)) (sayPath w ns k) w ns s leg) { s with range := rangesIn ns legs } legs with range := s.range }
def pathSaid (w : World) (ns : List String) (s : Spoken) (legs : List Ob) : String := Text.join " and " (sayPath w ns 20 s legs).text

def putAll (xs : List (Ob × Ob)) (out : List Ob) : List Ob := fold (fun out (v, x) => put v.number x out) out xs
/-- The type of each variable of a path, by the first role that it fills. -/
def typesIn (w : World) : Nat → List Ob → List Ob → List Ob
  | 0, out, _ => out
  | k + 1, out, legs => fold (fun out leg =>
    let ts := if (leg.part 1).is "precedes" then [] else leg.items.tail
    let out := typesIn w k out (gather Ob.items (keep (fun t => !t.atomic && !(t.part 1).atomic) ts))
    fold (fun out (t, u) => if t.atomic && t.number != 0 && (typeOf out t).isNil then put t.number u out else out) out (zip ts (w.typesOf (leg.part 1)))) out legs

/-! ### Sentences. `f` is the fact type that a rule gives. -/

/-- What a constraint is about, as legs: with the variable of each role, and the type of each variable. -/
def opened (w : World) (p : Ob) : List Ob × List Ob × List Ob :=
  if p.atomic then let ts := w.typesOf p; ([.ofList (p :: upTo ts.length)], upTo ts.length, ts)
  else ((p.part 3).items, (p.part 2).items, typesIn w 20 (putAll (zip (p.part 2).items (p.part 5).items) []) (p.part 3).items)
def rolesAt (heads : List Ob) (rs : List Ob) : List Ob := each (fun r => typeOf heads r) rs
def leads (w : World) (p r : Ob) : Bool := p.atomic && any (fun x => (x.part 3).part 1 == r) (w.schema.rows "Reading" [(2, p)])
def forEachSaid (ns : List String) : String := "For each " ++ Text.join " and " ns ++ ", "

/-- That there are so many for each of these roles. -/
def boundTell (w : World) (o range : Ob) : String :=
  let p := o.part 2
  let keys := (o.part 3).items
  let (legs, heads, ts) := opened w p
  let ns := callAll ts
  match keep (fun v => !member v (rolesAt heads keys)) heads with
  | [other] => match keys with
    | [k] => if leads w p k then sayFact w.schema p k.number (each (fun (i, t) => (if i == k.number then "Each" else rangeSaid range, t.shown)) (numbered ts)) else upon ns legs heads keys other
    | _ => upon ns legs heads keys other
  | _ => "Each " ++ Text.join ", " (each (fun v => (drop (v.number - 1) ns).headD "") (rolesAt heads keys)) ++ " combination occurs " ++ (if range.part 2 == 1 then "at most once" else rangeSaid range ++ " times")
      ++ " in the population of " ++ sayFact w.schema p 1 (each (fun n => ("", n)) ns)
where upon (ns : List String) (legs heads keys : List Ob) (other : Ob) : String :=
  let ks := rolesAt heads keys
  forEachSaid (each (fun v => (drop (v.number - 1) ns).headD "") ks) ++ pathSaid w ns { known := ks, first := [(other, rangeSaid range)] } legs
def uniquenessTell (o : Ob) (w : World) (_f : Ob) : String := boundTell w o (.ofList [0, 1])
def oneTell (o : Ob) (w : World) (_f : Ob) : String := boundTell w o (.ofList [1, 1])

/-- One of the things that hold for things of these types: ⟨fact type, role⟩, or ⟨fact type, ⟨role, …⟩⟩. -/
def altSaid (w : World) (types : List Ob) (a : Ob) : String :=
  let (legs, heads, ts) := opened w (a.part 1)
  let vs := rolesAt heads (rolesIn a)
  pathSaid w (callRest (putAll (zip vs types) ts) (zip vs (callAll types)) types) { known := vs } legs
def altsTell (w : World) (type : Ob) (alts : List Ob) (how : String) : String :=
  let a := alts.headD .nil
  let types := if type.isNil then rolesAt (w.typesOf (a.part 1)) (rolesIn a) else [type]
  forEachSaid (callAll types) ++ (match alts with
    | [a] => altSaid w types a
    | _ => how ++ " of the following " ++ (if Text.starts how "all" then "hold" else "holds") ++ ": " ++ Text.join "; " (each (altSaid w types) alts))
def mandatoryTell (o : Ob) (w : World) (_f : Ob) : String := match drop 2 o.items with
  | [a] =>
    let r := (rolesIn a).headD .nil
    if leads w (a.part 1) r then
      sayFact w.schema (a.part 1) r.number (each (fun (i, t) => if i == r.number then ("Each", (o.part 2).shown) else ("some", t.shown)) (numbered (w.typesOf (a.part 1))))
    else altsTell w (o.part 2) (drop 2 o.items) ""
  | alts => altsTell w (o.part 2) alts "at least one"
def exclusionTell (o : Ob) (w : World) (_f : Ob) : String := altsTell w (o.part 2) (drop 2 o.items) "at most one"
def eitherTell (o : Ob) (w : World) (_f : Ob) : String := altsTell w (o.part 2) (drop 2 o.items) "exactly one"
def amongTell (o : Ob) (_w : World) (_f : Ob) : String :=
  "The possible values of " ++ (o.part 2).shown ++ " are " ++ Text.join ", " (each (fun v => quoted (written v)) (drop 2 o.items))
def irreflexiveTell (o : Ob) (w : World) (_f : Ob) : String :=
  sayFact w.schema (o.part 2) 1 [("No", ((w.typesOf (o.part 2)).headD .nil).shown), ("", "itself")]
def neverTell (o : Ob) (w : World) (_f : Ob) : String :=
  let (legs, _, ts) := opened w (o.part 2)
  pathSaid w (callAll ts) { first := [((legs.headD .nil).part 2, "No")] } legs

/-- 'Each Teacher is an Academic that …': what a type is defined as, said of itself. -/
def definitionTell (o : Ob) (w : World) (t : Ob) : String :=
  let legs := (o.part 3).items
  let ts := typesIn w 20 [t] legs
  let ns := callRest ts [(1, t.shown)] [t]
  let isType := fun (leg : Ob) => (w.schema.rows "Reading" [(2, leg.part 1)]).isEmpty
  let subject := "that " ++ t.shown ++ " "
  let said := each (fun x => if Text.starts x subject then Text.rest x (Text.size subject) else x) (sayPath w ns 20 { known := [1], some' := [1] } legs).text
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
  let said := each (fun (t, u) => ("", if t.atomic then (drop (t.number - 1) ns).headD "" else u.shown ++ " " ++ quoted (written (t.part 2)))) (zip heads (w.typesOf f))
  let lead := match w.schema.rows "Reading" [(2, f)] with | r :: _ => ((r.part 3).part 1).number | [] => 1
  sayFact w.schema f lead said ++ how ++ pathSaid w ns { known := heads } legs
def equalityTell (o : Ob) (w : World) (f : Ob) : String := if f.isNil then altsTell w .nil o.items.tail "all or none" else pathTell w (supplies o) " iff "
def subsetTell (o : Ob) (w : World) (f : Ob) : String :=
  if !f.isNil then pathTell w (supplies o) " if " else
  let (legs, heads, ts) := opened w ((o.part 2).part 1)
  let ns := callAll ts
  let vs := rolesAt heads (rolesIn (o.part 2))
  let (legs', heads', ts') := opened w ((o.part 3).part 1)
  let us := rolesAt heads' (rolesIn (o.part 3))
  let ns' := callRest ts' (each (fun (u, v) => (u, (drop (v.number - 1) ns).headD "")) (zip us vs)) ts
  "If " ++ pathSaid w ns {} legs ++ " then " ++ pathSaid w ns' { known := us, some' := us } legs'

/-- The sentence of a constraint, where `f` is the fact type that it supplies, or φ. -/
ability tells (o : Ob) (w : World) (f : Ob) : String := "" where
  "uniqueness" => uniquenessTell, "mandatory" => mandatoryTell, "one" => oneTell, "irreflexive" => irreflexiveTell, "never" => neverTell,
  "subset" => subsetTell, "equality" => equalityTell, "exclusion" => exclusionTell, "either" => eitherTell, "among" => amongTell

def marked (mark : Ob) (s : String) : String := if mark.isNil then s else mark.shown ++ " " ++ s
/-- The sentence of a constraint, from its object and the fact type that it supplies. What defines a type has the mark that the type has nowhere
else. -/
def saying (w : World) (o f : Ob) : String :=
  let mark := match w.schema.rows "Fact Type" [(1, f)] with | r :: _ => r.part 2 | [] => if f.isNil then .nil else "*"
  marked mark (tells o w f) ++ "."
def sentence (w : World) (name : Ob) : String := saying w (w.look name) (match w.schema.rows "Rule" [(1, name)] with | r :: _ => r.part 2 | [] => .nil)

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
    ++ each (fun r => (r.part 1).shown ++ " is a subtype of " ++ (r.part 2).shown ++ ".") (schema.rows "Subtype" [])
    ++ each (sayFactType w) (own "Fact Type") ++ each (fun a => (a.part 3).shown) as
    ++ each (sentence w) (distinct (each (·.part 3) (keep (fun r => !any (fun a => a.part 3 == r.part 3) as) (own "Constraint"))))

/-- The sentences of an app that say something else when they are said again from its objects, and read again. -/
def misread (w again : World) : List String :=
  let sames := fun (t : String) => pick (fun (r, s) => if w.look (r.part 1) == again.look (s.part 1) then none else some ((r.part 1).shown ++ "\nis said as\n" ++ (s.part 1).shown))
    (zip (w.schema.rows t []) (again.schema.rows t []))
  pick (fun t => if Ob.ofList (w.schema.rows t []) == .ofList (again.schema.rows t []) then none else some (t ++ " has other rows")) ["Object Type", "Subtype", "Objectifies", "Role", "Reading", "Column"]
    ++ pick (fun t => if (w.schema.rows t []).length == (again.schema.rows t []).length then none else some (t ++ " has more or fewer rows")) ["Constraint", "Rule"]
    ++ sames "Constraint"

end Ast
