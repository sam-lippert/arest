import Ast.Compile
/-! What an object says, as the sentence that it was read from: the same relations of the metamodel, the other way around. A
variable is called by its type, and by a number too where the sentence speaks of more than one of the type. -/
namespace Ast
open Sq

/-! ### Names -/

/-- What variable `v` is called, where these are the types of the variables. -/
def nameOf (ts : List Ob) (v : Ob) : String :=
  let t := (drop (v.number - 1) ts).headD .nil
  if (keep (· == t) ts).length < 2 then t.shown
  else t.shown ++ (Ob.ofNat (keep (· == t) (take v.number ts)).length).shown

/-- A fact type with something in place of each role, by the reading that starts with role `r` where there is one. -/
def sayFact (schema : Store) (f : Ob) (r : Nat) (said : List String) : String :=
  let rows := schema.rows "Reading" [(2, f)]
  let row := (keep (fun x => ((x.part 3).part 1).number == r) rows ++ rows).headD .nil
  (fold (fun (s : List String × List Ob) w =>
    if Text.same w "_" then (s.1 ++ [(drop (((s.2.headD .nil).number) - 1) said).headD ""], drop 1 s.2) else (s.1 ++ [w], s.2))
    ([], (row.part 3).items) (Text.split (row.part 1).shown " ")).1 |> Text.join " "

/-! ### Paths. What is called by a quantifier when it first comes up is 'that' from then on. -/

structure Spoken where
  text : List String := []
  /-- the variables that came up, those of them that a quantifier brought in -/
  known : List Ob := []
  some' : List Ob := []

def sayTerm (ts : List Ob) (type : Ob) (s : Spoken) (t : Ob) : String × Spoken :=
  if !t.atomic then (type.shown ++ " " ++ quoted (written (t.part 2)), s)
  else if member t s.some' then ("that " ++ nameOf ts t, s)
  else if member t s.known then (nameOf ts t, s)
  else ("some " ++ nameOf ts t, { s with known := t :: s.known, some' := t :: s.some' })
/-- The terms in the order in which the first reading names their roles. -/
def sayTerms (schema : Store) (ts : List Ob) (f : Ob) (s : Spoken) (terms : List Ob) : String × Spoken :=
  let order := (((schema.rows "Reading" [(2, f)]).headD .nil).part 3).items
  let (out, s) := fold (fun (out, s) r =>
    let (x, s) := sayTerm ts ((drop (r.number - 1) (schema.rolesOf f)).headD .nil) s ((drop (r.number - 1) terms).headD .nil)
    (put r.number (Ob.ofText x) out, s)) (([] : List Ob), s) order
  (sayFact schema f ((order.headD .nil).number) (each Ob.shown out), s)

abbrev Teller := Spoken → List Ob → Spoken
def factTold (_o : Ob) (_again : Teller) (w : World) (ts : List Ob) (s : Spoken) (leg : Ob) : Spoken :=
  let (x, s) := sayTerms w.schema ts (leg.part 1) s leg.items.tail
  { s with text := s.text ++ [x] }
def noneTold (_o : Ob) (again : Teller) (_w : World) (_ts : List Ob) (s : Spoken) (leg : Ob) : Spoken :=
  let inner := again { s with text := [] } (leg.part 2).items
  { s with text := s.text ++ ["it is not true that " ++ Text.join " and " inner.text] }
def countTold (_o : Ob) (again : Teller) (_w : World) (ts : List Ob) (s : Spoken) (leg : Ob) : Spoken :=
  let over := (leg.part 3).items
  let inner := again { s with text := [], known := over ++ s.known } (leg.part 4).items
  let x := nameOf ts (leg.part 2) ++ " is the count of " ++ Text.join " and " (each (nameOf ts) over) ++ " where " ++ Text.join " and " inner.text
  { s with text := s.text ++ [x], known := leg.part 2 :: s.known }
/-- What a leg says behind what was said before it. -/
ability tolds (o : Ob) (again : Teller) (w : World) (ts : List Ob) (s : Spoken) (leg : Ob) : Spoken := factTold o again w ts s leg where
  "none" => noneTold, "count" => countTold
def sayPath (w : World) (ts : List Ob) : Nat → Teller
  | 0, s, _ => s
  | k + 1, s, legs => fold (fun s leg => tolds (w.look (leg.part 1)) (sayPath w ts k) w ts s leg) s legs

/-- The type of each variable of a path, by the first role that it fills. -/
def typesIn (w : World) : Nat → List Ob → List Ob → List Ob
  | 0, out, _ => out
  | k + 1, out, legs => fold (fun out leg =>
    let ts := leg.items.tail
    let out := typesIn w k out (gather Ob.items (keep (fun t => !t.atomic && !(t.part 1).atomic) ts))
    fold (fun out (t, u) => if t.atomic && ((drop (t.number - 1) out).headD .nil).isNil then put t.number u out else out) out (zip ts (w.schema.rolesOf (leg.part 1)))) out legs

/-! ### Sentences. `f` is the fact type that a rule gives. -/

def ruleTell (o : Ob) (w : World) (f : Ob) : String :=
  let heads := (o.part 2).items
  let ts := typesIn w 20 [] (.ofList (f :: heads) :: (o.part 3).items)
  let start : Spoken := { known := heads }
  (sayTerms w.schema ts f start heads).1 ++ " iff " ++ Text.join " and " (sayPath w ts 20 start (o.part 3).items).text
/-- A fact type of two roles with something before one of its names and something else before the other. -/
def sayEach (w : World) (f : Ob) (r : Nat) (one other : String) : String :=
  let ts := w.schema.rolesOf f
  sayFact w.schema f r (each (fun (i, t) => (if i == r then one else other) ++ t.shown) (numbered ts))
def uniquenessTell (o : Ob) (w : World) (_f : Ob) : String := sayEach w (o.part 2) ((o.part 3).part 1).number "Each " "at most one "
def mandatoryTell (o : Ob) (w : World) (_f : Ob) : String := sayEach w ((o.part 3).part 1) ((o.part 3).part 2).number "Each " "some "
def oneTell (o : Ob) (w : World) (_f : Ob) : String := sayEach w (o.part 2) ((o.part 3).part 1).number "Each " "exactly one "
def irreflexiveTell (o : Ob) (w : World) (_f : Ob) : String :=
  sayFact w.schema (o.part 2) 1 ["No " ++ ((w.schema.rolesOf (o.part 2)).headD .nil).shown, "itself"]
ability tells (o : Ob) (w : World) (f : Ob) : String := "" where
  "rule" => ruleTell, "uniqueness" => uniquenessTell, "mandatory" => mandatoryTell, "one" => oneTell, "irreflexive" => irreflexiveTell

def marked (mark : Ob) (s : String) : String := if mark.isNil then s else mark.shown ++ " " ++ s
/-- The sentence of a rule or a constraint, from its object. -/
def sentence (w : World) (name : Ob) : String :=
  let f := match w.schema.rows "Rule" [(1, name)] with | r :: _ => r.part 2 | [] => .nil
  let mark := match w.schema.rows "Fact Type" [(1, f)] with | r :: _ => r.part 2 | [] => .nil
  marked mark (tells (w.look name) w f) ++ "."

def sayType (row : Ob) : String :=
  let ps := (row.part 5).items
  (row.part 1).shown ++ (if ps.isEmpty then "" else "(" ++ Text.join ", " (each (fun p => "." ++ p.shown) ps) ++ ")")
    ++ " is " ++ (if (row.part 2).is "entity" then "an entity" else "a value") ++ " type."
def sayFactType (w : World) (row : Ob) : String :=
  let f := row.part 1
  let types := each Ob.shown (w.schema.rolesOf f)
  Text.join " / " (each (fun r => sayFact w.schema f ((r.part 3).part 1).number types) (w.schema.rows "Reading" [(2, f)])) ++ "."
    ++ (if (row.part 2).isNil then "" else " " ++ (row.part 2).shown)
def sayFactOf (w : World) (f : Ob) (vs : List Ob) : String := (sayTerms w.schema [] f {} (each (fun v => .ofList ["CONST", v]) vs)).1 ++ "."

/-- The readings of an app, said again from what it holds of them: its types, its fact types, and its rules and constraints. -/
def readings (w : World) : List String :=
  let schema := w.schema
  let own := keep (fun r => (schema.rows "Library" [(1, r.part 1)]).isEmpty) (schema.rows "Fact Type" [])
  each sayType (schema.rows "Object Type" []) ++ each (sayFactType w) own
    ++ each (fun r => sentence w (r.part 1)) (schema.rows "Constraint" [] ++ schema.rows "Rule" [])

end Ast
