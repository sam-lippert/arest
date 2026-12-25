import Ast.Base
/-! A path is a sequence of legs, and means their natural join (Codd 1970, 2.1.3). A leg is an object: ⟨fact type, term, …⟩
or one of the kinds below. A term is a number, the variable in that place, or ⟨CONST, x⟩. What a path is asked with and
what it gives are ways: relations with a column for each variable, φ where nothing is said of it. -/
namespace Ast

/-- The state D (14.3) as a step finds it: the cells that define the app, the relations of FILE, and those of FILE as it
was before the step. -/
structure World where
  d : Store
  file : Store
  old : Store
  deriving Inhabited

/-- The object that a name stands for: the app's own, or else the kind of that name. Any other object stands for itself. -/
def World.look (w : World) (k : Ob) : Ob := if k.atomic then w.d.fetch (.ofList [k]) k else k

/-- What a path gives, asked with these ways. -/
abbrev Ask := List Ob → List Ob → List Ob

/-! ### Terms -/

/-- A term of a way: `(ρt):e`. -/
@[noinline] def value (t e : Ob) : Ob := if t.atomic then e.part t.number else t.part 2
/-- The values of terms, φ for a term that is φ. -/
def values (ts : List Ob) (e : Ob) : List Ob := Sq.each (fun t => if t.isNil then .nil else value t e) ts

/-- A way in which a term has a value, if it can have it. -/
def bind (e : Option Ob) (t v : Ob) : Option Ob := match e with
  | none => none
  | some e =>
    let x := value t e
    if x == v then some e
    else if x.isNil then some (.ofList (put t.number v e.items))
    else none
def unify (e : Ob) (ts vs : List Ob) : Option Ob := Sq.fold (fun e (t, v) => bind e t v) (some e) (Sq.zip ts vs)

/-- The projection of ways on terms, each row once. -/
def project (ts : List Ob) (ways : List Ob) : List Ob := distinct (Sq.each (fun e => .ofList (values ts e)) ways)

/-- A way of `n` variables in which nothing is known. -/
def blank (n : Nat) : Ob := .ofList (Sq.fill n .nil)

/-! ### Relations. The columns of a role are one, or a sequence where its type is identified by several parts. -/

def column (row c : Ob) : Ob := if c.atomic then row.part c.number else .ofList (Sq.each (fun c => row.part c.number) c.items)

/-- The columns whose values are known, each with its value. -/
def known (cs vs : List Ob) : List (Ob × Ob) :=
  Sq.gather (fun (c, v) => if v.isNil then [] else if c.atomic then [(c, v)] else Sq.zip c.items v.items) (Sq.zip cs vs)

/-- The rows that have these values in these columns: the restriction of a relation (2.1.5). -/
def restrict (r : Store) (kv : List (Ob × Ob)) : List Ob :=
  if kv.isEmpty then Sq.keep (fun x => !x.isNil) r.values
  else Sq.each (fun k => r.at' k) (r.places' (Sq.each (·.1) kv) (Sq.each (·.2) kv))

/-! ### The kinds of legs. Each is asked with the leg and with ways, and gives those ways in which the leg holds too. -/

/-- ⟨fact, table, ⟨column of each role, …⟩, its own columns⟩: the projection of a table on the roles of a fact type, of the rows
that have something in its own column. Where it has none of its own, a row is a fact. -/
def factJoin (o : Ob) (_ask : Ask) (leg : Ob) (w : World) (ways : List Ob) : List Ob :=
  let r := (w.file.at' (o.part 2)).asStore
  let cs := (o.part 3).items
  let own := (o.part 4).part 1
  let ts := leg.items.tail
  Sq.gather (fun e =>
    Sq.pick (fun row => if own.atomic && (row.part own.number).isNil then none else unify e ts (Sq.each (column row) cs))
      (restrict r (known cs (values ts e)))) ways

/-- ⟨rule, ⟨term of each role, …⟩, path, how many variables⟩: the projection of a path. -/
def ruleJoin (o : Ob) (ask : Ask) (leg : Ob) (_w : World) (ways : List Ob) : List Ob :=
  let hs := (o.part 2).items
  let ts := leg.items.tail
  Sq.gather (fun e => match unify (blank (o.part 4).number) hs (values ts e) with
    | none => []
    | some s => Sq.pick (fun v => unify e ts v.items) (project hs (ask (o.part 3).items [s]))) ways

/-- ⟨any, name or object, …⟩: the union of what several say. -/
def anyJoin (o : Ob) (ask : Ask) (leg : Ob) (_w : World) (ways : List Ob) : List Ob :=
  Sq.gather (fun x => ask [.ofList (x :: leg.items.tail)] ways) o.items.tail

/-- ⟨type, ⟨table, column⟩, …⟩: whatever plays a role of the type, which is the union of the projections on those columns. -/
def typeJoin (o : Ob) (_ask : Ask) (leg : Ob) (w : World) (ways : List Ob) : List Ob :=
  let t := leg.part 2
  let rows := fun (p v : Ob) => restrict (w.file.at' (p.part 1)).asStore (known [p.part 2] [v])
  Sq.gather (fun e =>
    let v := value t e
    if v.isNil then
      Sq.pick (fun x => if x.isNil then none else bind (some e) t x)
        (distinct (Sq.gather (fun p => Sq.each (fun row => column row (p.part 2)) (rows p .nil)) o.items.tail))
    else if Sq.any (fun p => !(rows p v).isEmpty) o.items.tail then [e] else []) ways

/-- ⟨not, path, ⟨variable, …⟩⟩: no way in which the path holds has these of its variables as they are. -/
def noneJoin (_o : Ob) (ask : Ask) (leg : Ob) (_w : World) (ways : List Ob) : List Ob :=
  Sq.keep (fun e => (ask (leg.part 2).items [e]).isEmpty) ways

/-- ⟨other, ⟨term, …⟩, ⟨term, …⟩⟩: these are not all the same. -/
def otherJoin (_o : Ob) (_ask : Ask) (leg : Ob) (_w : World) (ways : List Ob) : List Ob :=
  Sq.keep (fun e => !(Ob.ofList (values (leg.part 2).items e) == Ob.ofList (values (leg.part 3).items e))) ways

/-- ⟨count, result, ⟨variable, …⟩, path, ⟨variable, …⟩⟩: how many different values the first have on the path, for each of the
values that the others, which the rest speaks of too, have there. -/
def countJoin (_o : Ob) (ask : Ask) (leg : Ob) (_w : World) (ways : List Ob) : List Ob :=
  let over := (leg.part 3).items
  let shared := (leg.part 5).items
  Sq.gather (fun e =>
    let found := ask (leg.part 4).items [e]
    Sq.pick (fun g =>
      let these := Sq.keep (fun x => Ob.ofList (values shared x) == g) found
      match unify e shared g.items with
      | none => none
      | some e => bind (some e) (leg.part 2) (.ofNat (project over these).length)) (project shared found)) ways

/-- `(ρ leg):⟨ways, D⟩`, by the object that the leg names first. -/
ability join (o : Ob) (ask : Ask) (leg : Ob) (w : World) (ways : List Ob) : List Ob := [] where
  "fact" => factJoin, "rule" => ruleJoin, "any" => anyJoin, "type" => typeJoin,
  "none" => noneJoin, "other" => otherJoin, "count" => countJoin

/-! ### What a leg speaks of -/

def variables (ts : List Ob) : List Ob := distinct (Sq.keep Ob.atomic ts)
def ownVars (_o leg : Ob) : List Ob := variables leg.items.tail
def noneVars (_o leg : Ob) : List Ob := (leg.part 3).items
def otherVars (_o leg : Ob) : List Ob := variables ((leg.part 2).items ++ (leg.part 3).items)
def countVars (_o leg : Ob) : List Ob := variables (leg.part 2 :: (leg.part 5).items)
/-- The variables that a leg shares with the path it is in. -/
ability speaks (o : Ob) (leg : Ob) : List Ob := ownVars o leg where
  "none" => noneVars, "other" => otherVars, "count" => countVars

/-- The facts that a leg depends on, each as a leg with φ for what only the inside of the leg knows. -/
def withinOf (reads : Ob → List Ob) (path : Ob) (shared : List Ob) : List Ob :=
  Sq.each (fun leg => .ofList (leg.part 1 :: Sq.each (fun t => if !t.atomic || member t shared then t else .nil) leg.items.tail)) (Sq.gather reads path.items)
def ownReads (_o : Ob) (_reads : Ob → List Ob) (leg : Ob) : List Ob := [leg]
def noneReads (_o : Ob) (reads : Ob → List Ob) (leg : Ob) : List Ob := withinOf reads (leg.part 2) (leg.part 3).items
def otherReads (_o : Ob) (_reads : Ob → List Ob) (_leg : Ob) : List Ob := []
def countReads (_o : Ob) (reads : Ob → List Ob) (leg : Ob) : List Ob := withinOf reads (leg.part 4) (leg.part 5).items
ability reads (o : Ob) (again : Ob → List Ob) (leg : Ob) : List Ob := ownReads o again leg where
  "none" => noneReads, "other" => otherReads, "count" => countReads
def readsOf (w : World) : Nat → Ob → List Ob
  | 0, _ => []
  | deep + 1, leg => reads (w.look (leg.part 1)) (readsOf w deep) leg

/-! ### The order of the legs. Natural join gives the same in any order, and the one that leads to the fewest rows comes first. -/

def openIn (ts : List Ob) (e : Ob) : Nat := (Sq.keep (fun t => t.isNil || (value t e).isNil) ts).length
def readCost (_o leg e : Ob) : Nat :=
  let ts := leg.items.tail
  let k := openIn ts e
  if k == 0 then 1 else if k == ts.length then 5000 else 10 + k
def ruleCost (o leg e : Ob) : Nat := 4 * readCost o leg e
def noneCost (_o leg e : Ob) : Nat := if openIn (leg.part 3).items e == 0 then 20 else 1000000
def otherCost (_o leg e : Ob) : Nat := if openIn ((leg.part 2).items ++ (leg.part 3).items) e == 0 then 0 else 1000000
def countCost (_o leg e : Ob) : Nat := if openIn (leg.part 5).items e == 0 then 40 else 100000
/-- How much there is to read for a leg in ways like this one. -/
ability cost (o : Ob) (leg : Ob) (e : Ob) : Nat := 0 where
  "fact" => readCost, "rule" => ruleCost, "any" => ruleCost, "type" => readCost,
  "none" => noneCost, "other" => otherCost, "count" => countCost

/-- The place of the leg to take first, counted from 0. -/
def next (w : World) (path : List Ob) (e : Ob) : Nat :=
  (Sq.fold (fun (best : Nat × Nat) (i, leg) =>
    let c := cost (w.look (leg.part 1)) leg e
    if c < best.2 then (i - 1, c) else best) (0, 1000000000) (Sq.numbered path)).1

/-- The ways in which all legs of a path hold that agree with these. `deep` bounds how deep one question leads to another. -/
def solve (w : World) : Nat → Ask
  | 0, _, _ => []
  | deep + 1, path, ways => match path, ways with
    | [], _ => ways
    | _, [] => []
    | path, e :: _ =>
      let i := next w path e
      let leg := (path.drop i).headD .nil
      solve w deep (Sq.without i path) (join (w.look (leg.part 1)) (solve w deep) leg w ways)

/-- What a path gives of the FILE, asked with ways. -/
def World.ask (w : World) : Ask := solve w 1000

/-- The facts under a name that agree with these values, φ for any. -/
def World.facts (w : World) (f : Ob) (vs : List Ob) : List Ob :=
  let ts := Sq.each (fun (i, _) => Ob.ofNat i) (Sq.numbered vs)
  project ts (w.ask [.ofList (f :: ts)] [.ofList vs])

end Ast
