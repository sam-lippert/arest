import Ast.Say
/-! What is said to an app, and what it answers. A line is an input x: the entity it speaks of, and what is asked of it. -/
namespace Ast
open Sq

/-! ### In order: numbers before texts, and by their size -/

def isNumber (x : Ob) : Bool := x.atomic && Text.allDigits x.shown
def before (a b : Ob) : Bool :=
  if isNumber a && isNumber b then a.number < b.number || (a.number == b.number && Text.less a.shown b.shown)
  else if isNumber a then true else if isNumber b then false else Text.less (written a) (written b)
/-- Two sequences in order as one, which is made from its end. -/
def merge : Nat → List Ob → List Ob → List Ob → List Ob
  | 0, _, _, out => out.reverse
  | _, [], ys, out => out.reverse ++ ys
  | _, xs, [], out => out.reverse ++ xs
  | k + 1, x :: xs, y :: ys, out => if before y x then merge k (x :: xs) ys (y :: out) else merge k xs (y :: ys) (x :: out)
def pairs : Nat → List (List Ob) → List (List Ob) → List (List Ob)
  | k + 1, a :: b :: rest, out => pairs k rest (merge (a.length + b.length + 1) a b [] :: out)
  | _, xs, out => out.reverse ++ xs
def mergeAll : Nat → List (List Ob) → List Ob
  | 0, xs => flat xs
  | _, [] => []
  | _, [x] => x
  | k + 1, xs => mergeAll k (pairs xs.length xs [])
def sorted (xs : List Ob) : List Ob := mergeAll 64 (each (fun x => [x]) xs)

/-! ### The verbs. An input is ⟨verb, what it is about⟩. -/

abbrev Answer := List String × Store

def world (d : Store) : World := let file := (d.at' "FILE").asStore; { d, file, old := file }

def rejected (why : String) : String := "rejected: " ++ why
def noReading (us : List Ob) : String := "no fact type reads “" ++ Text.join " " (each (fun u =>
  if isMention u then (u.part 2).shown ++ (u.part 3).shown ++ (if (u.part 4).isNil then "" else " " ++ quoted (u.part 4).shown) else sayToken u) us) ++ "”"

/-- ⟨step, change, …⟩ -/
def doStep (x : Ob) (d : Store) : Answer :=
  let o := step d (d.at' "FILE").asStore x.items.tail
  if o.accepted then ("accepted" :: each ("warning: " ++ ·) o.lines, d.store "FILE" (.ofStore o.file)) else (each rejected o.lines, d)

/-- ⟨ask, ⟨leg, …⟩, how many variables, ⟨type, variable⟩ or φ⟩ -/
def doAsk (x : Ob) (d : Store) : Answer :=
  let ways := (world d).ask (x.part 2).items (blank (x.part 3).number)
  let v := x.part 4
  if v.isNil then ([if ways.isEmpty then "no" else "yes"], d)
  else match project [v.part 2] ways with
    | [] => (["No " ++ (v.part 1).shown], d)
    | xs => ([Text.join ", " (each written (sorted (each (·.part 1) xs)))], d)

def camel (s : String) : String := Text.join "" (each (fun w => Text.upper (Text.upto w 1) ++ Text.rest w 1) (Text.split s " "))
/-- Where the roles of a uniqueness constraint are, ⟨relation, ⟨column, …⟩⟩, if one relation has them: those of a fact type kept in it, or of
a path whose facts are all of one thing. -/
def keyIn (w : World) (u : Ob) : Ob :=
  let p := u.part 1
  let legs := if p.atomic then [Ob.ofList (p :: upTo (w.file.rolesOf p).length)] else (p.part 3).items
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
  let file := (d.at' "FILE").asStore
  let own := keep (fun r => (file.rows "Library" [(1, r.part 1)]).isEmpty) (file.rows "Fact Type" [])
  let w := world d
  let ts := distinct (gather (fun r => let o := home (w.look (r.part 1)); if o.isNil then [] else [o.part 2]) own)
  let uniques := file.rows "Unique" []
  let keys := distinct (each (keyIn w) (keep (fun u => (u.part 1).atomic) uniques ++ keep (fun u => !(u.part 1).atomic) uniques))
  let tables := each (fun t => camel t.shown ++ "(" ++ Text.join ", " (each (fun c =>
    let n := (c.part 3).shown
    if (c.part 4).is "T" then "*" ++ n else if (c.part 5).is "T" then "[" ++ n ++ "]" else n) (file.rows "Column" [(1, t)])) ++ ")" ++ Text.join "" (pick (fun k =>
      let cs := each (fun c => (file.rows "Column" [(1, t), (2, c)]).headD .nil) (k.part 2).items
      if k.part 1 == t && !all (fun c => (c.part 4).is "T") cs then some (" unique (" ++ Text.join ", " (each (fun c => (c.part 3).shown) cs) ++ ")") else none) keys)) ts
  let views := pick (fun r => if (home (w.look (r.part 1))).isNil then
    some ("view " ++ camel (r.part 1).shown ++ "(" ++ Text.join ", " (each Ob.shown (numberedNames (file.rolesOf (r.part 1)))) ++ ")") else none) own
  (tables ++ views, d)

def doNothing (x : Ob) (d : Store) : Answer := (each Ob.shown x.items.tail, d)

/-- `(ρ⟨verb, …⟩):D` -/
ability run (x : Ob) (d : Store) : Answer := (["rejected: nothing is asked"], d) where
  "step" => doStep, "ask" => doAsk, "tables" => doTables, "say" => doNothing

/-! ### From a line to an input -/

def tokensOf (line : String) : List Ob := keep (fun t => !t.is "\n") (lex [line])
def withoutEnd (ts : List Ob) : List Ob := match last? ts with | some e => if e.is "." || e.is "?" then init ts else ts | none => ts
def unitsOf (d : Store) (line : String) : List Ob :=
  units 1000 .nil (mentions (d.at' "FILE").asStore 1000 (withoutEnd (tokensOf line)))

def stated (d : Store) (sign line : String) : Ob :=
  let us := unitsOf d line
  match factOf (d.at' "FILE").asStore us with
  | some (f, vs) => change sign f vs
  | none => .ofList ["say", rejected (noReading us)]

def question (d : Store) (line : String) : Ob :=
  let us := unitsOf d line
  let w := world d
  match pathOf w.file w 20 [] us with
  | none => .ofList ["say", rejected (noReading us)]
  | some (s, legs) =>
    let what := pick (fun (i, x) => if (x.part 3).is "what" then some (Ob.ofList [x.part 1, .ofNat i]) else none) (numbered s)
    .ofList ["ask", .ofList legs, .ofNat s.length, what.headD .nil]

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
