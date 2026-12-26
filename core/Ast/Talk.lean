import Ast.Compile
/-! What is said to an app, and what it answers. A line is an input x: the entity it speaks of, and what is asked of it. -/
namespace Ast
open Sq

/-! ### In order -/

/-- Two sequences in order as one, which is made from its end. -/
def merge (before : Ob → Ob → Bool) : Nat → List Ob → List Ob → List Ob → List Ob
  | 0, _, _, out => out.reverse
  | _, [], ys, out => out.reverse ++ ys
  | _, xs, [], out => out.reverse ++ xs
  | k + 1, x :: xs, y :: ys, out => if before y x then merge before k (x :: xs) ys (y :: out) else merge before k xs (y :: ys) (x :: out)
def pairs (before : Ob → Ob → Bool) : Nat → List (List Ob) → List (List Ob) → List (List Ob)
  | k + 1, a :: b :: rest, out => pairs before k rest (merge before (a.length + b.length + 1) a b [] :: out)
  | _, xs, out => out.reverse ++ xs
def mergeAll (before : Ob → Ob → Bool) : Nat → List (List Ob) → List Ob
  | 0, xs => flat xs
  | _, [] => []
  | _, [x] => x
  | k + 1, xs => mergeAll before k (pairs before xs.length xs [])
def sortedBy (before : Ob → Ob → Bool) (xs : List Ob) : List Ob := mergeAll before 64 (each (fun x => [x]) xs)
def sorted : List Ob → List Ob := sortedBy before

/-! ### The verbs. An input is ⟨verb, what it is about⟩. -/

abbrev Answer := List String × Store

def schemaOf (d : Store) : Store := (d.at' "SCHEMA").asStore

def rejected (why : String) : String := "rejected: " ++ why
def noReading (us : List Ob) : String := "no fact type reads “" ++ Text.join " " (each (fun u =>
  if isMention u then (u.part 2).shown ++ (u.part 3).shown ++ (if (u.part 4).isNil then "" else " " ++ quoted (u.part 4).shown) else sayToken u) us) ++ "”"

/-- ⟨step, change, …⟩ -/
def doStep (x : Ob) (d : Store) : Answer :=
  let o := step d x.items.tail
  if o.accepted then ("accepted" :: each ("warning: " ++ ·) o.lines, d.store "FILE" (.ofStore o.file)) else (each rejected o.lines, d)

/-- ⟨ask, ⟨leg, …⟩, how many variables, ⟨⟨type, variable⟩, …⟩⟩: whether there is one, or what stands for these variables. What is asked of
one is a list, and of several a line for each. -/
def doAsk (x : Ob) (d : Store) : Answer :=
  let ways := (world d).ask (x.part 2).items (blank (x.part 3).number)
  match (x.part 4).items with
  | [] => ([if ways.isEmpty then "no" else "yes"], d)
  | v :: vs => match project (each (·.part 2) (v :: vs)) ways with
    | [] => (["No " ++ (v.part 1).shown], d)
    | xs => (if vs.isEmpty then [Text.join ", " (each written (sorted (each (·.part 1) xs)))]
      else each (fun row => Text.join ", " (each written row.items)) (sortedBy (fun a b => beforeAll (gather atoms a.items) (gather atoms b.items)) xs), d)

/-- ⟨values of, type⟩: those that the readings say are possible. -/
def doValues (x : Ob) (d : Store) : Answer :=
  let w := world d
  let line := w.schema.lineOf (x.part 2)
  match gather (fun r => let vs := allows (w.look (r.part 1)); if member ((vs.part 1).part 1) line then [vs.items.tail] else []) (w.schema.rows "Constraint" []) with
  | vs :: _ => ([Text.join ", " (each written vs)], d)
  | [] => (["No values of " ++ (x.part 2).shown ++ " are given"], d)

def camel (s : String) : String := Text.join "" (each (fun w => Text.upper (Text.upto w 1) ++ Text.rest w 1) (Text.split s " "))
/-- Where the roles of a uniqueness constraint are, ⟨relation, ⟨column, …⟩⟩, if one relation has them: those of a fact type kept in it, or of
a path whose facts are all of one thing. -/
def keyIn (w : World) (u : Ob) : Ob :=
  let p := u.part 1
  let legs := if p.atomic then [Ob.ofList (p :: upTo (w.schema.rolesOf p).length)] else (p.part 3).items
  let vars := each (fun k => if p.atomic then k else (drop (k.number - 1) (p.part 2).items).headD .nil) (u.part 2).items
  let homes := each (fun leg => home (w.look (leg.part 1))) legs
  let at' := fun (v : Ob) => (pick (fun (leg, o) => match keep (fun (t, _) => t == v) (zip leg.items.tail (o.part 3).items) with
    | (_, c) :: _ => some c | [] => none) (zip legs homes)).headD .nil
  -- the variable that is the key of the relation, in each leg
  let hosts := distinct (each (fun (leg, o) => (pick (fun (t, c) => if any (fun x => member x (o.part 4).items) (if c.atomic then [c] else c.items) then none else some t)
    (zip leg.items.tail (o.part 3).items)).headD .nil) (zip legs homes))
  let cols := gather (fun v => let c := at' v; if c.atomic then [c] else c.items) vars
  if (distinct (each (·.part 2) homes)).length == 1 && (homes.length == 1 || hosts.length == 1) && !member .nil cols then .ofList [(homes.headD .nil).part 2, .ofList cols] else .nil

/-- The relations of the app with their columns, a star at each of the key and brackets around what may be empty, and its other keys. -/
def doTables (_x : Ob) (d : Store) : Answer :=
  let schema := schemaOf d
  let own := keep (fun r => (schema.rows "Library" [(1, r.part 1)]).isEmpty) (schema.rows "Fact Type" [])
  let w := world d
  let ts := distinct (gather (fun r => let o := home (w.look (r.part 1)); if o.isNil then [] else [o.part 2]) (own ++ schema.rows "Independent" [(2, .nil)]))
  let uniques := schema.rows "Unique" []
  let keys := distinct (each (keyIn w) (keep (fun u => (u.part 1).atomic) uniques ++ keep (fun u => !(u.part 1).atomic) uniques))
  let tables := each (fun t => camel t.shown ++ "(" ++ Text.join ", " (each (fun c =>
    let n := (c.part 3).shown
    if (c.part 4).is "T" then "*" ++ n else if (c.part 5).is "T" then "[" ++ n ++ "]" else n) (schema.rows "Column" [(1, t)])) ++ ")" ++ Text.join "" (pick (fun k =>
      let cs := each (fun c => (schema.rows "Column" [(1, t), (2, c)]).headD .nil) (k.part 2).items
      if k.part 1 == t && !all (fun c => (c.part 4).is "T") cs then some (" unique (" ++ Text.join ", " (each (fun c => (c.part 3).shown) cs) ++ ")") else none) keys)) ts
  let views := pick (fun r => if !(schema.rows "Rule" [(2, r.part 1)]).isEmpty && (repeats (r.part 1)).isNil then
    some ("view " ++ camel (r.part 1).shown ++ "(" ++ Text.join ", " (each Ob.shown (numberedNames [] (schema.rolesOf (r.part 1)))) ++ ")") else none) own
  (tables ++ views, d)

def doNothing (x : Ob) (d : Store) : Answer := (each Ob.shown x.items.tail, d)

/-- `(ρ⟨verb, …⟩):D` -/
ability run (x : Ob) (d : Store) : Answer := (["rejected: nothing is asked"], d) where
  "step" => doStep, "ask" => doAsk, "values of" => doValues, "tables" => doTables, "say" => doNothing

/-! ### From a line to an input -/

def tokensOf (line : String) : List Ob := keep (fun t => !t.is "\n") (lex [line])
def withoutEnd (ts : List Ob) : List Ob := match last? ts with | some e => if e.is "." || e.is "?" then init ts else ts | none => ts
def unitsOf (d : Store) (line : String) : List Ob :=
  units 1000 .nil (mentions (schemaOf d) 1000 (withoutEnd (tokensOf line)))

def stated (d : Store) (sign line : String) : Ob :=
  let us := unitsOf d line
  match factOf (schemaOf d) us with
  | some (f, vs) => change sign f vs
  | none => .ofList ["say", rejected (noReading us)]

/-- The readings that say something of these things in the words of the question, which puts them together in another way. -/
def meant (schema : Store) (us : List Ob) : List String :=
  let rows := schema.rows "Reading" []
  let words := gather (fun r => each Ob.ofText (Text.split (r.part 1).shown " ")) rows
  let ts := each (·.part 2) (names us)
  if !all (fun u => isMention u || member u words) us then [] else
    each (fun (r : Ob) => (r.part 2).shown) (keep (fun r => let us := (r.part 4).items; us.length == ts.length && (fewer us ts).isEmpty && (fewer ts us).isEmpty) rows)

def question (d : Store) (line : String) : Ob :=
  let us := unitsOf d line
  let w := world d
  match pathOf w 20 false [] us with
  | some (s, legs) =>
    let legs := rooted w s [] [] legs
    let what := pick (fun (i, x) => if (x.part 3).is "what" then some (Ob.ofList [x.part 1, .ofNat i]) else none) (numbered s)
    .ofList ["ask", .ofList legs, .ofNat s.length, .ofList what]
  | none => match us with
    | [m, v] => if isMention m && v.is "values" then .ofList ["values of", m.part 2] else .ofList ["say", rejected (noReading us)]
    | _ => match meant w.schema us with
      | [] => .ofList ["say", rejected (noReading us)]
      | rs => .ofList ["say", "the reading is: " ++ Text.join "; " rs]

/-- A line as an input, with the changes that a step which is not yet closed holds. -/
def inputOf (d : Store) (line : String) : Ob :=
  if Text.starts line "add: " then stated d "+" (Text.rest line 5)
  else if Text.starts line "del: " then stated d "-" (Text.rest line 5)
  else if Text.ends line "?" then question d line
  else .ofList [line]

/-- The answer to a line and the next state. Between `begin` and `end` the changes wait in the cell HELD as ⟨changes⟩, the last one first, and
are one step. -/
def talk (d : Store) (line : String) : Answer :=
  let x := inputOf d line
  let held := d.at' "HELD"
  if (x.part 1).is "begin" then ([], d.store "HELD" (.ofList [.nil]))
  else if (x.part 1).is "end" then run (.ofList ("step" :: (held.part 1).items.reverse)) (d.store "HELD" .nil)
  else if (x.part 1).is "+" || (x.part 1).is "-" then
    if held.isNil then run (.ofList ["step", x]) d else ([], d.store "HELD" (.ofList [.ofList (x :: (held.part 1).items)]))
  else run x d

end Ast
