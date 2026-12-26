import Ast.Base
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

/-- The ways in which a path holds that agree with one. -/
abbrev Ask := List Ob → Ob → List Ob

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
def ruleJoin (o : Ob) (ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  let hs := (o.part 2).items
  let ts := leg.items.tail
  match unify (some (blank (o.part 4).number)) hs (values ts e) with
  | none => []
  | some s => Sq.pick (fun vs => unify (some e) ts vs.items) (project hs (ask (o.part 3).items s))

/-- ⟨any, name or object, …⟩: the union of what several say. -/
def anyJoin (o : Ob) (ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  distinct (Sq.gather (fun x => ask [.ofList (x :: leg.items.tail)] e) o.items.tail)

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
def noneJoin (_o : Ob) (ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  if (ask (leg.part 2).items (only (leg.part 3).items e)).isEmpty then [e] else []

/-- ⟨other, ⟨term, …⟩, ⟨term, …⟩⟩: these are not all the same. -/
def otherJoin (_o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  if Ob.ofList (values (leg.part 2).items e) == Ob.ofList (values (leg.part 3).items e) then [] else [e]

/-- ⟨precedes, term, term⟩: the one comes before the other. -/
def lessJoin (_o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob := match values leg.items.tail e with
  | [a, b] => if before a b then [e] else []
  | _ => []

/-- ⟨count, result, ⟨variable, …⟩, path, ⟨variable, …⟩⟩: how many different values the first have on the path with the last, which the rest speaks
of too, as they are. Where the path has none that is 0. -/
def countJoin (_o : Ob) (ask : Ask) (leg : Ob) (_w : World) (e : Ob) : List Ob :=
  match bind (some e) (leg.part 2) (.ofNat (project (leg.part 3).items (ask (leg.part 4).items (only (leg.part 5).items e))).length) with
  | some e => [e]
  | none => []

/-- `(ρ leg):⟨way, D⟩`, by the object that the leg names first. -/
ability join (o : Ob) (ask : Ask) (leg : Ob) (w : World) (e : Ob) : List Ob := [] where
  "fact" => factJoin, "rule" => ruleJoin, "any" => anyJoin, "type" => typeJoin,
  "none" => noneJoin, "other" => otherJoin, "precedes" => lessJoin, "count" => countJoin

/-! ### What a leg speaks of -/

def variables (ts : List Ob) : List Ob := distinct (Sq.keep Ob.atomic ts)
def ownVars (_o leg : Ob) : List Ob := variables leg.items.tail
def noneVars (_o leg : Ob) : List Ob := variables (leg.part 3).items
def otherVars (_o leg : Ob) : List Ob := variables ((leg.part 2).items ++ (leg.part 3).items)
def countVars (_o leg : Ob) : List Ob := variables (leg.part 2 :: (leg.part 5).items)
/-- The variables that a leg shares with the path it is in. They are known in the ways that it gives. -/
ability speaks (o : Ob) (leg : Ob) : List Ob := ownVars o leg where
  "none" => noneVars, "other" => otherVars, "count" => countVars
def bringsNone (_o _leg : Ob) : List Ob := []
def countBrings (_o leg : Ob) : List Ob := variables [leg.part 2]
/-- Those of them that the leg finds values for. It asks for the others as they are. -/
ability brings (o : Ob) (leg : Ob) : List Ob := ownVars o leg where
  "none" => bringsNone, "other" => bringsNone, "precedes" => bringsNone, "count" => countBrings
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
  "rule" => ruleReads, "any" => anyReads, "none" => noneReads, "other" => otherReads, "precedes" => otherReads, "count" => countReads
/-- What a leg depends on. A leg that goes deeper than this depends on a name that nothing has, and `Compile` refuses that. -/
def readsOf (w : World) : Nat → Ob → List Ob
  | 0, _ => [.ofList [.nil]]
  | deep + 1, leg => reads (w.look (leg.part 1)) (readsOf w deep) leg

/-! ### The order of the legs. Natural join gives the same in any order. The leg that leads to the fewest rows comes first, and one
that only restricts comes when what it speaks of is known. -/

def allKnown (ts : List Ob) (e : Ob) : Bool := Sq.all (isKnown e) ts
def noneReady (_o leg e : Ob) : Bool := allKnown (leg.part 3).items e
def otherReady (_o leg e : Ob) : Bool := allKnown (leg.part 2).items e && allKnown (leg.part 3).items e
def lessReady (_o leg e : Ob) : Bool := allKnown leg.items.tail e
def countReady (_o leg e : Ob) : Bool := allKnown (leg.part 5).items e
ability ready (o : Ob) (leg : Ob) (e : Ob) : Bool := true where
  "none" => noneReady, "other" => otherReady, "precedes" => lessReady, "count" => countReady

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
  "fact" => readCost, "rule" => ruleCost, "any" => ruleCost, "type" => readCost, "none" => noneCost, "count" => countCost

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

/-- One leg joined with one way. -/
def joinLeg (w : World) (ask : Ask) (leg e : Ob) : List Ob := join (w.look (leg.part 1)) ask leg w e

/-- The ways in which all legs of a path hold that agree with this one. `deep` bounds how deep one question leads to another. -/
def solve (w : World) : Nat → Ask
  | 0, _, _ => []
  | deep + 1, path, e =>
    Sq.fold (fun ways leg => Sq.gather (joinLeg w (solve w deep) leg) ways) [e] (plan w path.length path e)

/-- What a path gives of the FILE. -/
def World.ask (w : World) : Ask := solve w 1000

/-- The facts under a name that agree with these values, φ for any. -/
def World.facts (w : World) (f : Ob) (vs : List Ob) : List Ob :=
  let ts := Sq.each (fun (i, _) => Ob.ofNat i) (Sq.numbered vs)
  project ts (w.ask [.ofList (f :: ts)] (.ofList vs))

/-! ### Which paths can be worked out: those in which every leg has something to begin with. What is known after a path is told from
what is known before it, whatever the facts are. -/

/-- What is known after a path, if it can be worked out where so much is known before it. -/
abbrev Able := List Ob → Ob → Option Ob
def goodTerm (t : Ob) : Bool := if t.atomic then t.number != 0 else (t.part 1).is "CONST" && !(t.part 2).isNil
def goodTerms (ts : List Ob) : Bool := Sq.all goodTerm ts
def isVariable (t : Ob) : Bool := t.atomic && t.number != 0

def factFits (o : Ob) (_able : Able) (leg _e : Ob) : Bool := goodTerms leg.items.tail && leg.items.tail.length == (o.part 3).items.length
def typeFits (_o : Ob) (_able : Able) (leg _e : Ob) : Bool := goodTerms leg.items.tail && leg.items.tail.length == 1
/-- What is known of the variables of a rule where it is asked with these terms. -/
def begun (hs ts : List Ob) (e s : Ob) : Ob := mark (Sq.gather (fun (h, t) => if isKnown e t then [h] else []) (Sq.zip hs ts)) s
def ruleFits (o : Ob) (able : Able) (leg e : Ob) : Bool :=
  let hs := (o.part 2).items
  let ts := leg.items.tail
  goodTerms ts && goodTerms hs && ts.length == hs.length && (match able (o.part 3).items (begun hs ts e (blank (o.part 4).number)) with
    | some e => allKnown hs e
    | none => false)
def anyFits (o : Ob) (able : Able) (leg e : Ob) : Bool :=
  goodTerms leg.items.tail && Sq.all (fun x => (able [.ofList (x :: leg.items.tail)] e).isSome) o.items.tail
def noneFits (_o : Ob) (able : Able) (leg e : Ob) : Bool :=
  let shared := (leg.part 3).items
  leg.items.length == 3 && !(leg.part 2).atomic && !(leg.part 3).atomic && Sq.all isVariable shared && allKnown shared e
    && (able (leg.part 2).items (only shared e)).isSome
def otherFits (_o : Ob) (_able : Able) (leg e : Ob) : Bool :=
  leg.items.length == 3 && !(leg.part 2).atomic && !(leg.part 3).atomic && goodTerms (leg.part 2).items && goodTerms (leg.part 3).items && otherReady _o leg e
def lessFits (_o : Ob) (_able : Able) (leg e : Ob) : Bool := goodTerms leg.items.tail && leg.items.tail.length == 2 && lessReady _o leg e
def countFits (_o : Ob) (able : Able) (leg e : Ob) : Bool :=
  let shared := (leg.part 5).items
  leg.items.length == 5 && !(leg.part 3).atomic && !(leg.part 4).atomic && !(leg.part 5).atomic && goodTerm (leg.part 2) && Sq.all isVariable shared
    && Sq.all isVariable (leg.part 3).items && allKnown shared e && (match able (leg.part 4).items (only shared e) with
    | some e => allKnown (leg.part 3).items e
    | none => false)
ability fits (o : Ob) (able : Able) (leg : Ob) (e : Ob) : Bool := false where
  "fact" => factFits, "rule" => ruleFits, "any" => anyFits, "type" => typeFits, "none" => noneFits, "other" => otherFits, "precedes" => lessFits, "count" => countFits

def ableTo (w : World) : Nat → Able
  | 0, _, _ => none
  | deep + 1, path, e =>
    Sq.fold (fun (e : Option Ob) leg => match e with
      | none => none
      | some e =>
        let o := w.look (leg.part 1)
        if fits o (ableTo w deep) leg e then some (mark (speaks o leg) e) else none) (some e) (plan w path.length path e)
def World.able (w : World) : Able := ableTo w 1000

end Ast
