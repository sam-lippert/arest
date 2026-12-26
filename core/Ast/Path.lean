import Ast.Figures
/-! A path is a formula of Codd's calculus: its legs joined by "and", with what is known of its variables. A leg is an object,
⟨fact type, term, …⟩ or one of the kinds below, and a term is a number, the variable of that number, or ⟨CONST, x⟩.

What runs is his algebra. The ways in which a path holds are a relation with a column for each variable, φ where nothing is
known of it, and a leg is an operation on that relation: a fact type a natural join with the relation it is kept in, a
derived one a natural join with the projection of its own path, "other" a restriction, and "none" the rows that no row of
its path agrees with (Codd 1970, section 2; 1972). `Ast.Says` has the meaning of a path, and that the ways are just those in
which all its legs hold. -/
namespace Ast

/-- The state D (14.3) as a step finds it: the definitions of the app, each in a cell under its name; the relations of the metamodel, which say
what its schema is; the relations of FILE; and those of FILE as it was before the step. -/
structure World where
  d : Store
  schema : Store
  file : Store
  old : Store
  deriving Inhabited

/-- The object that a name stands for: the app's own, or else the kind of that name. Any other object stands for itself. -/
def World.look (w : World) (k : Ob) : Ob := if k.atomic then w.d.fetch (.ofList [k]) k else k

/-- The ways in which a path holds in a state that agree with one. -/
abbrev Ask := World → List Ob → Ob → List Ob

/-! ### Terms and ways -/

/-- A term of a way: `(ρt):e`. -/
@[noinline] def value (t e : Ob) : Ob := if t.atomic then e.part t.number else t.part 2
def values (ts : List Ob) (e : Ob) : List Ob := Sq.each (fun t => value t e) ts

/-- A way in which a term has a value, if it can have it. Of φ nothing is asked. -/
def bind (e : Option Ob) (t v : Ob) : Option Ob := match e with
  | none => none
  | some e =>
    let x := value t e
    if v.isNil || x == v then some e
    else if x.isNil && t.atomic then some (.ofList (put t.number v e.items))
    else none
def unify : Option Ob → List Ob → List Ob → Option Ob
  | e, t :: ts, v :: vs => unify (bind e t v) ts vs
  | e, _, _ => e

/-- The projection of ways on terms, each row once. -/
def project (ts : List Ob) (ways : List Ob) : List Ob := distinct (Sq.each (fun e => .ofList (values ts e)) ways)

/-- A way of `n` variables in which nothing is known. -/
def blank (n : Nat) : Ob := .ofList (Sq.fill n .nil)
/-- What a way says of these variables, and nothing of the others. -/
def only (vs : List Ob) (e : Ob) : Ob := .ofList (Sq.each (fun (i, x) => if Sq.any (fun v => v.number == i) vs then x else .nil) (Sq.numbered e.items))
/-- A way with these variables known, whatever their values are. -/
def mark (ts : List Ob) (e : Ob) : Ob := Sq.fold (fun e t => if t.atomic then .ofList (put t.number "T" e.items) else e) e ts
def isKnown (e t : Ob) : Bool := !(value t e).isNil

/-! ### Order: numbers before texts, and by their size -/

/-- The number that an atom writes: whether it is below zero, its whole part, and the digits behind the point without the zeros they end with. -/
def numeral (x : Ob) : Option (Bool × Nat × String) :=
  if !x.atomic then none else
  let s := x.shown
  if Text.allDigits s then some (false, Text.toNat s, "") else
  let less := Text.starts s "-"
  match Text.split (if less then Text.rest s 1 else s) "." with
  | [a] => if Text.allDigits a then some (less, Text.toNat a, "") else none
  | [a, b] => if Text.allDigits a && Text.allDigits b then some (less, Text.toNat a, Text.ofCodes (zeros (Text.codes b).reverse).reverse) else none
  | _ => none
where zeros : List Nat → List Nat
  | c :: cs => if c == 48 then zeros cs else c :: cs
  | [] => []
def smaller (a b : Nat × String) : Bool := a.1 < b.1 || (a.1 == b.1 && Text.less a.2 b.2)
def beforeAtom (a b : Ob) : Bool := match numeral a, numeral b with
  | some (n, x), some (m, y) => if n && m then smaller y x else if n || m then n && !(x.1 == 0 && x.2 == "" && y.1 == 0 && y.2 == "") else smaller x y
  | some _, none => true
  | none, some _ => false
  | none, none => Text.less a.shown b.shown
/-- The first members that differ decide, or that there are fewer. -/
def beforeAll (xs ys : List Ob) : Bool := match Sq.find? (fun (x, y) => !(x == y)) (Sq.zip xs ys) with
  | some (x, y) => beforeAtom x y
  | none => xs.length < ys.length
def atoms (x : Ob) : List Ob := if x.atomic then [x] else x.items
def before (a b : Ob) : Bool := beforeAll (atoms a) (atoms b)

/-! ### Relations. The columns of a role are one, or a sequence where its type is identified by several parts. -/

/-- What a row has in the columns of a role. Where one of several is empty there is nothing. -/
def column (row c : Ob) : Ob := if c.atomic then row.part c.number else
  let vs := Sq.each (fun c => row.part c.number) c.items
  if Sq.any Ob.isNil vs then .nil else .ofList vs

/-- The columns whose values are known, each with its value. -/
def known (cs vs : List Ob) : List (Ob × Ob) :=
  Sq.gather (fun (c, v) => if v.isNil then [] else if c.atomic then [(c, v)] else Sq.zip c.items v.items) (Sq.zip cs vs)
/-- The rows of a relation, each in its cell, that have the known ones of these values in these columns. -/
def rowsOf (file : Store) (t : Ob) (cs vs : List Ob) : List Ob :=
  let kv := known cs vs
  (file.at' t).asStore.restrict (Sq.each (·.1) kv) (Sq.each (·.2) kv)

/-! ### The kinds of legs. Each is asked with the leg and with a way, and gives the ways that agree with it in which the leg
holds too. -/

/-- Whether a row is one of those that say something in this column: it is not empty there, or has the value that says so. -/
def full (own flag row : Ob) : Bool := !own.atomic || (if flag.isNil then !(row.part own.number).isNil else row.part own.number == flag)
/-- The first of a fact type's own columns, where it has one. -/
def ownColumn (o : Ob) : Ob := (o.part 4).items.headD .nil
/-- ⟨fact, relation, ⟨column of each role, …⟩, ⟨its own column, …⟩, name, flag⟩: the projection of a relation on the roles of a fact type. A
row that is empty in one of them has no fact of it, and neither has one that says nothing in the fact type's own column. With a name it is
where the facts of that name are stated. -/
def factOf' (o row : Ob) : List Ob :=
  if !full (ownColumn o) (o.part 6) row then [] else
    let vs := Sq.each (column row) (o.part 3).items
    if Sq.any Ob.isNil vs then [] else [.ofList vs]
def factJoin (o : Ob) (_ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob :=
  let ts := leg.items.tail
  Sq.pick (fun vs => unify (some e) ts vs.items)
    (Sq.gather (fun c => factOf' o (c.part 3)) (rowsOf w.file (o.part 2) (o.part 3).items (values ts e)))

/-- ⟨rule, ⟨term of each role, …⟩, path, how many variables⟩: the projection of the ways of a path. One without a name, ⟨rule, ⟨1, …⟩,
path, how many, ⟨type, …⟩⟩, is a path as a fact type of its own. -/
def ruleJoin (o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob :=
  let hs := (o.part 2).items
  let ts := leg.items.tail
  match unify (some (blank (o.part 4).number)) hs (values ts e) with
  | none => []
  | some s => Sq.pick (fun vs => unify (some e) ts vs.items) (project hs (ask w (o.part 3).items s))

/-- ⟨any, name or object, …⟩: the union of what several say. -/
def anyJoin (o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob :=
  distinct (Sq.gather (fun x => ask w [.ofList (x :: leg.items.tail)] e) o.items.tail)

/-- ⟨type, ⟨relation, column, own column, flag⟩, …⟩: whatever plays a role of the type, which is the union of the projections on those columns,
of the rows that say something in the own one. -/
def ownIs (p row : Ob) : Bool := full (p.part 3) (p.part 4) row
def typeJoin (o : Ob) (_ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob :=
  let t := leg.part 2
  let v := value t e
  let found := Sq.gather (fun p => Sq.each (fun c => column (c.part 3) (p.part 2)) (Sq.keep (fun c => ownIs p (c.part 3)) (rowsOf w.file (p.part 1) [p.part 2] [v]))) o.items.tail
  if v.isNil then Sq.pick (fun x => bind (some e) t x) (distinct (Sq.keep (fun x => !x.isNil) found))
  else if member v found then [e] else []

/-- ⟨none, path, ⟨variable, …⟩⟩: the path does not hold with these of its variables as they are. -/
def noneJoin (_o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob :=
  if (ask w (leg.part 2).items (only (leg.part 3).items e)).isEmpty then [e] else []

/-- ⟨other, ⟨term, …⟩, ⟨term, …⟩⟩: these are not all the same. -/
def otherJoin (_o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  if Ob.ofList (values (leg.part 2).items e) == Ob.ofList (values (leg.part 3).items e) then [] else [e]

/-- ⟨precedes, term, term⟩: the one comes before the other. -/
def lessJoin (_o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob := match values leg.items.tail e with
  | [a, b] => if before a b then [e] else []
  | _ => []

/-- The rows of what is counted or added: the values of its variables in each way that its path has with those that the rest speaks of too, as they are. -/
def rowsFor (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := project (leg.part 3).items (ask w (leg.part 4).items (only (leg.part 5).items e))
/-- The ways in which the result is one of these. -/
def resulting (leg e : Ob) (vs : List Ob) : List Ob := Sq.pick (fun v => bind (some e) (leg.part 2) v) vs
/-- ⟨count, result, ⟨variable, …⟩, path, ⟨variable, …⟩, what the result is called⟩: how many different values the first have on the path with the last, which
the rest speaks of too, as they are. Where the path has none that is 0. -/
def countJoin (_o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := resulting leg e [.ofNat (rowsFor ask leg w e).length]
/-- ⟨sum, …⟩, and so min and max: of what the first variable is in each of these rows. Where there is none there is no result. -/
def sumJoin (_o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := resulting leg e (sumOf (Sq.each (fun row => (row.part 1).shown) (rowsFor ask leg w e)))
/-- Those that none of the others comes before: one, or several that are only written in different ways. One is found first, which leaves few to look at. -/
def firsts (before : Ob → Ob → Bool) : List Ob → List Ob
  | [] => []
  | x :: xs =>
    let best := Sq.fold (fun a b => if before b a then b else a) x xs
    Sq.keep (fun a => !Sq.any (fun b => before b a) (x :: xs)) (Sq.keep (fun a => !before best a) (x :: xs))
def minJoin (_o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := resulting leg e (firsts before (Sq.each (·.part 1) (rowsFor ask leg w e)))
def maxJoin (_o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := resulting leg e (firsts (fun a b => before b a) (Sq.each (·.part 1) (rowsFor ask leg w e)))

/-- ⟨function, name⟩: what a function makes of what fills the other roles fills the first one, and what passes a test does. -/
def inputs (o leg : Ob) : List Ob := if tests (.ofList o.items.tail) then leg.items.tail else leg.items.tail.tail
def functionJoin (o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob := match figure (.ofList o.items.tail) (Sq.each Ob.shown (values (inputs o leg) e)) with
  | none => []
  | some v => if tests (.ofList o.items.tail) then [e] else resulting leg e [v]

/-! ### What a leg speaks of -/

def variables (ts : List Ob) : List Ob := distinct (Sq.keep Ob.atomic ts)
def anySources (o : Ob) : List Ob := o.items.tail
def leastSources (o : Ob) : List Ob := Sq.drop 3 o.items
/-- The objects that give the facts of a name together. -/
ability sources (o : Ob) : List Ob := [o] where "any" => anySources, "least" => leastSources
def factWidth (o : Ob) : Nat := (o.part 3).items.length
def ruleWidth (o : Ob) : Nat := (o.part 2).items.length
/-- How many roles the facts have that an object gives. -/
ability width (o : Ob) : Nat := 1 where "fact" => factWidth, "rule" => ruleWidth
def ownVars (_o leg : Ob) : List Ob := variables leg.items.tail
def noneVars (_o leg : Ob) : List Ob := variables (leg.part 3).items
def otherVars (_o leg : Ob) : List Ob := variables ((leg.part 2).items ++ (leg.part 3).items)
def countVars (_o leg : Ob) : List Ob := variables (leg.part 2 :: (leg.part 5).items)
/-- The variables that a leg shares with the path it is in. They are known in the ways that it gives. -/
ability speaks (o : Ob) (leg : Ob) : List Ob := ownVars o leg where
  "none" => noneVars, "other" => otherVars, "count" => countVars, "sum" => countVars, "min" => countVars, "max" => countVars
def bringsNone (_o _leg : Ob) : List Ob := []
def countBrings (_o leg : Ob) : List Ob := variables [leg.part 2]
def functionBrings (o leg : Ob) : List Ob := if tests (.ofList o.items.tail) then [] else countBrings o leg
/-- Those of them that the leg finds values for. It asks for the others as they are. -/
ability brings (o : Ob) (leg : Ob) : List Ob := ownVars o leg where
  "none" => bringsNone, "other" => bringsNone, "precedes" => bringsNone, "function" => functionBrings, "count" => countBrings, "sum" => countBrings, "min" => countBrings,
  "max" => countBrings
def finds' (o : Ob) (_inside : Ob → List Ob) (leg : Ob) : List Ob := brings o leg
def calculated (_o : Ob) (_inside : Ob → List Ob) (_leg : Ob) : List Ob := []
def ruleKeeps (o : Ob) (inside : Ob → List Ob) (leg : Ob) : List Ob :=
  let vs := inside (o.part 3)
  Sq.pick (fun (h, t) => if t.atomic && (!h.atomic || member h vs) then some t else none) (Sq.zip (o.part 2).items leg.items.tail)
def anyKeeps (o : Ob) (inside : Ob → List Ob) (leg : Ob) : List Ob :=
  if (leg.part 1).atomic then ownVars o leg else
    Sq.keep (fun t => Sq.all (fun x => member t (inside (.ofList [.ofList (x :: leg.items.tail)]))) o.items.tail) (ownVars o leg)
/-- Those that a leg finds a value for among what is stated, and doesn't calculate: `inside` tells them for a path in it. -/
ability keeps (o : Ob) (inside : Ob → List Ob) (leg : Ob) : List Ob := finds' o inside leg where "function" => calculated, "rule" => ruleKeeps, "any" => anyKeeps
def notOfValues (_o : Ob) (_again : Ob → Bool) (_leg : Ob) : Bool := false
def ofTwoValues (_o : Ob) (_again : Ob → Bool) (_leg : Ob) : Bool := true
def noneOfValues (_o : Ob) (again : Ob → Bool) (leg : Ob) : Bool := Sq.all again (leg.part 2).items
/-- Whether a leg says something of values alone. -/
ability compares' (o : Ob) (again : Ob → Bool) (leg : Ob) : Bool := notOfValues o again leg where
  "none" => noneOfValues, "other" => ofTwoValues, "precedes" => ofTwoValues
def ofValues (w : World) : Nat → Ob → Bool
  | 0, _ => false
  | deep + 1, leg => compares' (w.look (leg.part 1)) (ofValues w deep) leg
def aloneIs (_o _leg : Ob) : Ob := .nil
def countOf (_o leg : Ob) : Ob := if (leg.part 5).items.length < 2 then .nil else .ofList [leg.part 5, leg.part 4]
/-- The several things that a leg speaks of together, with the path on which they occur: ⟨⟨variable, …⟩, path⟩. -/
ability together (o : Ob) (leg : Ob) : Ob := aloneIs o leg where "count" => countOf

/-- The facts that a leg depends on by a path of its own, each as a leg: with the terms that stand in the leg for these variables of the
path, and φ for what only the path knows. -/
def withinOf (reads : Ob → List Ob) (path : Ob) (vs ts : List Ob) : List Ob :=
  let known := Sq.zip vs ts
  Sq.each (fun leg => .ofList (leg.part 1 :: Sq.each (fun t =>
    if t.atomic then (match Sq.keep (fun (v, _) => v == t) known with | (_, u) :: _ => u | [] => .nil) else t) leg.items.tail)) (Sq.gather reads path.items)
def ownReads (_o : Ob) (_reads : Ob → List Ob) (leg : Ob) : List Ob := [leg]
def ruleReads (o : Ob) (reads : Ob → List Ob) (leg : Ob) : List Ob := withinOf reads (o.part 3) (o.part 2).items leg.items.tail
/-- What has a name is what others depend on by that name. -/
def anyReads (o : Ob) (reads : Ob → List Ob) (leg : Ob) : List Ob :=
  if (leg.part 1).atomic then [leg] else Sq.gather (fun x => reads (.ofList (x :: leg.items.tail))) o.items.tail
def noneReads (_o : Ob) (reads : Ob → List Ob) (leg : Ob) : List Ob := let vs := (leg.part 3).items; withinOf reads (leg.part 2) vs vs
def otherReads (_o : Ob) (_reads : Ob → List Ob) (_leg : Ob) : List Ob := []
def countReads (_o : Ob) (reads : Ob → List Ob) (leg : Ob) : List Ob := let vs := (leg.part 5).items; withinOf reads (leg.part 4) vs vs
ability reads (o : Ob) (again : Ob → List Ob) (leg : Ob) : List Ob := ownReads o again leg where
  "rule" => ruleReads, "any" => anyReads, "none" => noneReads, "other" => otherReads, "precedes" => otherReads, "function" => otherReads, "count" => countReads,
  "sum" => countReads, "min" => countReads, "max" => countReads
/-- What a leg depends on. A leg that goes deeper than this depends on a name that nothing has, and `Compile` refuses that. -/
def readsOf (w : World) : Nat → Ob → List Ob
  | 0, _ => [.ofList [.nil]]
  | deep + 1, leg => reads (w.look (leg.part 1)) (readsOf w deep) leg

def deniesNone (_o : Ob) (_reads _again : Ob → List Ob) (_leg : Ob) : List Ob := []
def deniesAll (_o : Ob) (reads _again : Ob → List Ob) (leg : Ob) : List Ob := Sq.each (fun x => x.part 1) (reads leg)
def ruleDenies (o : Ob) (_reads again : Ob → List Ob) (_leg : Ob) : List Ob := Sq.gather again (o.part 3).items
def anyDenies (o : Ob) (_reads again : Ob → List Ob) (leg : Ob) : List Ob :=
  if (leg.part 1).atomic then [] else Sq.gather (fun x => again (.ofList (x :: leg.items.tail))) o.items.tail
/-- The names that a leg depends on by what they don't have, or by how much they have. -/
ability denies (o : Ob) (reads : Ob → List Ob) (again : Ob → List Ob) (leg : Ob) : List Ob := deniesNone o reads again leg where
  "none" => deniesAll, "count" => deniesAll, "sum" => deniesAll, "min" => deniesAll, "max" => deniesAll, "rule" => ruleDenies, "any" => anyDenies
def deniesOf (w : World) : Nat → Ob → List Ob
  | 0, _ => []
  | deep + 1, leg => denies (w.look (leg.part 1)) (readsOf w deep) (deniesOf w deep) leg

/-! ### The order of the legs. Natural join gives the same in any order. The leg that leads to the fewest rows comes first, and one
that only restricts comes when what it speaks of is known. -/

def allKnown (ts : List Ob) (e : Ob) : Bool := Sq.all (isKnown e) ts
def noneReady (_o leg e : Ob) : Bool := allKnown (leg.part 3).items e
def otherReady (_o leg e : Ob) : Bool := allKnown (leg.part 2).items e && allKnown (leg.part 3).items e
def lessReady (_o leg e : Ob) : Bool := allKnown leg.items.tail e
def countReady (_o leg e : Ob) : Bool := allKnown (leg.part 5).items e
def functionReady (o leg e : Ob) : Bool := allKnown (inputs o leg) e
ability ready (o : Ob) (leg : Ob) (e : Ob) : Bool := true where
  "none" => noneReady, "other" => otherReady, "precedes" => lessReady, "function" => functionReady, "count" => countReady, "sum" => countReady, "min" => countReady,
  "max" => countReady

def openIn (ts : List Ob) (e : Ob) : Nat := (Sq.keep (fun t => !isKnown e t) ts).length
def readCost (_o leg e : Ob) : Nat :=
  let ts := leg.items.tail
  let k := openIn ts e
  if k == 0 then 1 else if k == ts.length then 5000 else 10 + k
def ruleCost (o leg e : Ob) : Nat := 4 * readCost o leg e
def noneCost (_o _leg _e : Ob) : Nat := 20
def countCost (_o _leg _e : Ob) : Nat := 40
/-- How much there is to read for a leg in a way like this one. -/
ability cost (o : Ob) (leg : Ob) (e : Ob) : Nat := 0 where
  "fact" => readCost, "rule" => ruleCost, "any" => ruleCost, "least" => ruleCost, "asked" => readCost, "type" => readCost, "none" => noneCost, "count" => countCost,
  "sum" => countCost, "min" => countCost, "max" => countCost

/-- The leg to take first in ways like this one, with its cost before it and the other legs after it. -/
def pickLeg (w : World) (e : Ob) : List Ob → Option (Nat × Ob × List Ob)
  | [] => none
  | leg :: legs =>
    let o := w.look (leg.part 1)
    let c := cost o leg e
    match pickLeg w e legs with
    | none => if ready o leg e then some (c, leg, legs) else none
    | some (d, best, rest) => if ready o leg e && c ≤ d then some (c, leg, legs) else some (d, best, leg :: rest)

/-- The legs in the order in which they are taken. -/
def plan (w : World) : Nat → List Ob → Ob → List Ob
  | 0, path, _ => path
  | k + 1, path, e => if path.tail.isEmpty then path else match pickLeg w e path with
    | none => path
    | some (_, leg, rest) => leg :: plan w k rest (mark (speaks (w.look (leg.part 1)) leg) e)

/-! ### What depends on itself. A fact type whose rules lead back to it has the least facts that agree with them. A question to it is worked out
with a table, which has a row for each question that comes up on the way: ⟨question, ⟨fact, …⟩, ⟨place of one that asks it, …⟩, ⟨question that it
asks, …⟩, T where it is to ask again⟩, and a question is ⟨name, ⟨value, …⟩⟩. In that state the names stand for what the table has. -/

/-- ⟨asked, table⟩: the facts that a table has for the question. -/
def askedJoin (o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  let ts := leg.items.tail
  Sq.pick (fun vs => unify (some e) ts vs.items)
    (Sq.gather (fun c => ((c.part 3).part 2).items) ((o.part 2).asStore.restrict [1] [.ofList [leg.part 1, .ofList (values ts e)]]))
def World.asking (w : World) (names : List Ob) (table : Store) : World :=
  { w with d := Sq.fold (fun (d : Store) n => d.store n (.ofList ["asked", .ofStore table])) w.d names }

def nothingSought (_o : Ob) (_again : List Ob → Ob → List Ob) (_leg _e : Ob) : List Ob := []
def askedSought (_o : Ob) (_again : List Ob → Ob → List Ob) (leg e : Ob) : List Ob := [.ofList [leg.part 1, .ofList (values leg.items.tail e)]]
def ruleSought (o : Ob) (again : List Ob → Ob → List Ob) (leg e : Ob) : List Ob :=
  match unify (some (blank (o.part 4).number)) (o.part 2).items (values leg.items.tail e) with
  | none => []
  | some s => again (o.part 3).items s
/-- What has a name of its own doesn't lead back. -/
def anySought (o : Ob) (again : List Ob → Ob → List Ob) (leg e : Ob) : List Ob :=
  if (leg.part 1).atomic then [] else Sq.gather (fun x => again [.ofList (x :: leg.items.tail)] e) o.items.tail
/-- The questions that a leg puts to the table. -/
ability seeks (o : Ob) (again : List Ob → Ob → List Ob) (leg : Ob) (e : Ob) : List Ob := nothingSought o again leg e where
  "asked" => askedSought, "rule" => ruleSought, "any" => anySought
/-- Those of a path, on the way through its legs. -/
def seek (ask : Ask) (w : World) : Nat → List Ob → Ob → List Ob
  | 0, _, _ => []
  | k + 1, path, e =>
    (Sq.fold (fun (s : List Ob × List Ob) leg =>
      (Sq.gather (fun e => ask w [leg] e) s.1, s.2 ++ Sq.gather (fun e => seeks (w.look (leg.part 1)) (seek ask w k) leg e) s.1)) ([e], []) (plan w path.length path e)).2

/-- What the sources of a name say to a question, and what they ask for that. -/
def answered (ask : Ask) (w : World) (o q : Ob) : List Ob × List Ob :=
  let vs := q.part 2
  let ts := Sq.each (fun (i, _) => Ob.ofNat i) (Sq.numbered vs.items)
  let path := fun (x : Ob) => [Ob.ofList (x :: ts)]
  (project ts (Sq.gather (fun x => ask w (path x) vs) (sources o)), distinct (Sq.gather (fun x => seek ask w 50 (path x) vs) (sources o)))
/-- The roles that are to identify a fact of this name, where a function may find new ones each time. -/
def keyOf (o n : Ob) : List Ob := match Sq.find? (fun (m, _) => m == n) (Sq.zip (o.part 2).items (o.part 3).items) with | some (_, key) => key.items | none => []
/-- Those of these facts that a table takes beside the ones it has. Of a key two are enough: that there are two is already against it, and so what
is calculated in a circle comes to an end. -/
def taking (key has facts : List Ob) : List Ob :=
  if key.isEmpty then facts else
    let put := fun (s : Store) (x : Ob) => s.store (.ofNat (s.size + 1)) x
    (Sq.fold (fun (s : Store × List Ob) x => if 1 < (s.1.restrict key (Sq.each (fun k => x.part k.number) key)).length then s else (put s.1 x, x :: s.2))
      (Sq.fold put Cells.empty has, []) facts).2.reverse
/-- The question at a place asked: the table with what is found, the places of the questions that it is the first to ask, and of those that it was
asked by, which have to ask again where there is more to find now. -/
def askAt (ask : Ask) (w : World) (o : Ob) (table : Store) (p : Ob) : Store × List Ob × List Ob :=
  let row := table.at' p
  let (facts, qs) := answered ask (w.asking (o.part 2).items table) (w.look ((row.part 1).part 1)) (row.part 1)
  let more := taking (keyOf o ((row.part 1).part 1)) (row.part 2).items (fewer (row.part 2).items facts)
  let asks := fewer (row.part 4).items qs
  let table := table.store p (.ofList [row.part 1, .ofList ((row.part 2).items ++ more), row.part 3, .ofList ((row.part 4).items ++ asks), .nil])
  let (table, new) := Sq.fold (fun (s : Store × List Ob) q => match s.1.restrict [1] [q] with
    | c :: _ => (s.1.store (c.part 2) (.ofList (put 3 (.ofList (p :: ((c.part 3).part 3).items)) (c.part 3).items)), s.2)
    | [] => let n := Ob.ofNat (s.1.size + 1); (s.1.store n (.ofList [q, .nil, .ofList [p], .nil, .nil]), n :: s.2)) (table, []) asks
  let again := if more.isEmpty then [] else Sq.keep (fun r => ((table.at' r).part 5).isNil) ((table.at' p).part 3).items
  (Sq.fold (fun (table : Store) r => table.store r (.ofList (put 5 "T" (table.at' r).items))) table again, new, again)
/-- The table when no question finds more than it has: new questions come first, and those that ask again when there are none. -/
def settled (ask : Ask) (w : World) (o : Ob) : Nat → Store → List Ob → List Ob → Store
  | 0, table, _, _ => table
  | k + 1, table, p :: todo, later =>
    let (table, new, again) := askAt ask w o table p
    settled ask w o k table (new ++ todo) (again.reverse ++ later)
  | k + 1, table, [], later => match later.reverse with
    | [] => table
    | p :: todo => settled ask w o k table (p :: todo) []
/-- ⟨least, ⟨name, …⟩, ⟨key of each, …⟩, source, …⟩: the facts of one of these names, which depend on each other. -/
def leastJoin (o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob :=
  let ts := leg.items.tail
  let q := Ob.ofList [leg.part 1, .ofList (values ts e)]
  let table := settled ask w o 1000000 (Cells.empty.store (1 : Ob) (.ofList [q, .nil, .nil, .nil, .nil])) [1] []
  Sq.pick (fun vs => unify (some e) ts vs.items) ((table.at' 1).part 2).items

/-- `(ρ leg):⟨way, D⟩`, by the object that the leg names first. -/
ability join (o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := [] where
  "fact" => factJoin, "rule" => ruleJoin, "any" => anyJoin, "least" => leastJoin, "asked" => askedJoin, "type" => typeJoin,
  "none" => noneJoin, "other" => otherJoin, "precedes" => lessJoin, "function" => functionJoin, "count" => countJoin, "sum" => sumJoin, "min" => minJoin, "max" => maxJoin

/-- One leg joined with one way. -/
def joinLeg (w : World) (ask : Ask) (leg e : Ob) : List Ob := join (w.look (leg.part 1)) ask leg w e

/-- The ways in which all legs of a path hold that agree with this one. `deep` bounds how deep one question leads to another. -/
def solve : Nat → Ask
  | 0, _, _, _ => []
  | deep + 1, w, path, e =>
    Sq.fold (fun ways leg => Sq.gather (joinLeg w (solve deep) leg) ways) [e] (plan w path.length path e)

/-- What a path gives of the FILE. -/
def World.ask (w : World) : List Ob → Ob → List Ob := solve 1000000000 w

/-- The facts under a name that agree with these values, φ for any. -/
def World.facts (w : World) (f : Ob) (vs : List Ob) : List Ob :=
  let ts := Sq.each (fun (i, _) => Ob.ofNat i) (Sq.numbered vs)
  project ts (w.ask [.ofList (f :: ts)] (.ofList vs))

/-! ### Which paths can be worked out: those in which every leg has something to begin with. What is known after a path is told from
what is known before it, whatever the facts are. -/

/-- What is known after a path, if it can be worked out where so much is known before it. -/
abbrev Able := World → List Ob → Ob → Option Ob
def goodTerm (t : Ob) : Bool := if t.atomic then t.number != 0 else (t.part 1).is "CONST" && !(t.part 2).isNil
def goodTerms (ts : List Ob) : Bool := Sq.all goodTerm ts
def isVariable (t : Ob) : Bool := t.atomic && t.number != 0

def factFits (o : Ob) (_w : World) (_able : Able) (leg _e : Ob) : Bool := goodTerms leg.items.tail && leg.items.tail.length == (o.part 3).items.length
def typeFits (_o : Ob) (_w : World) (_able : Able) (leg _e : Ob) : Bool := goodTerms leg.items.tail && leg.items.tail.length == 1
/-- What is known of the variables of a rule where it is asked with these terms. -/
def begun (hs ts : List Ob) (e s : Ob) : Ob := mark (Sq.gather (fun (h, t) => if isKnown e t then [h] else []) (Sq.zip hs ts)) s
def ruleFits (o : Ob) (w : World) (able : Able) (leg e : Ob) : Bool :=
  let hs := (o.part 2).items
  let ts := leg.items.tail
  goodTerms ts && goodTerms hs && ts.length == hs.length && (match able w (o.part 3).items (begun hs ts e (blank (o.part 4).number)) with
    | some e => allKnown hs e
    | none => false)
def anyFits (o : Ob) (w : World) (able : Able) (leg e : Ob) : Bool :=
  goodTerms leg.items.tail && Sq.all (fun x => (able w [.ofList (x :: leg.items.tail)] e).isSome) o.items.tail
/-- Where the table answers each question that comes up, every source of each name can be asked for all of its facts. -/
def leastFits (o : Ob) (w : World) (able : Able) (leg _e : Ob) : Bool :=
  let asking := w.asking (o.part 2).items .empty
  (leg.part 1).atomic && goodTerms leg.items.tail && Sq.all (fun x =>
    let vs := Sq.each (fun (i, _) => Ob.ofNat i) (Sq.numbered (Sq.fill (width x) Ob.nil))
    (able asking [.ofList (x :: vs)] (blank vs.length)).isSome) (Sq.gather (fun n => sources (w.look n)) (o.part 2).items)
def askedFits (_o : Ob) (_w : World) (_able : Able) (leg _e : Ob) : Bool := (leg.part 1).atomic && goodTerms leg.items.tail
def noneFits (_o : Ob) (w : World) (able : Able) (leg e : Ob) : Bool :=
  let shared := (leg.part 3).items
  leg.items.length == 3 && !(leg.part 2).atomic && !(leg.part 3).atomic && Sq.all isVariable shared && allKnown shared e
    && (able w (leg.part 2).items (only shared e)).isSome
def otherFits (_o : Ob) (_w : World) (_able : Able) (leg e : Ob) : Bool :=
  leg.items.length == 3 && !(leg.part 2).atomic && !(leg.part 3).atomic && goodTerms (leg.part 2).items && goodTerms (leg.part 3).items && otherReady _o leg e
def lessFits (_o : Ob) (_w : World) (_able : Able) (leg e : Ob) : Bool := goodTerms leg.items.tail && leg.items.tail.length == 2 && lessReady _o leg e
def countFits (_o : Ob) (w : World) (able : Able) (leg e : Ob) : Bool :=
  let shared := (leg.part 5).items
  leg.items.length == 6 && !(leg.part 3).atomic && !(leg.part 4).atomic && !(leg.part 5).atomic && goodTerm (leg.part 2) && Sq.all isVariable shared
    && Sq.all isVariable (leg.part 3).items && allKnown shared e && (match able w (leg.part 4).items (only shared e) with
    | some e => allKnown (leg.part 3).items e
    | none => false)
/-- Of one variable at least. -/
def sumFits (o : Ob) (w : World) (able : Able) (leg e : Ob) : Bool := !(leg.part 3).items.isEmpty && countFits o w able leg e
def functionFits (o : Ob) (_w : World) (_able : Able) (leg e : Ob) : Bool :=
  goodTerms leg.items.tail && leg.items.tail.length == arity (.ofList o.items.tail) && functionReady o leg e
ability fits (o : Ob) (w : World) (able : Able) (leg : Ob) (e : Ob) : Bool := false where
  "fact" => factFits, "rule" => ruleFits, "any" => anyFits, "least" => leastFits, "asked" => askedFits, "type" => typeFits, "none" => noneFits, "other" => otherFits,
  "precedes" => lessFits, "function" => functionFits, "count" => countFits, "sum" => sumFits, "min" => sumFits, "max" => sumFits

def ableTo : Nat → Able
  | 0, _, _, _ => none
  | deep + 1, w, path, e =>
    Sq.fold (fun (e : Option Ob) leg => match e with
      | none => none
      | some e =>
        let o := w.look (leg.part 1)
        if fits o w (ableTo deep) leg e then some (mark (speaks o leg) e) else none) (some e) (plan w path.length path e)
def World.able (w : World) : List Ob → Ob → Option Ob := ableTo 100 w

end Ast
