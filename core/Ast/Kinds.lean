import Ast.Read
/-! What each kind of constraint asks of every state. A constraint names its kind first and what it constrains after:
⟨uniqueness, fact type, ⟨role, …⟩⟩. Its kind's definition gives the paths that no way may satisfy, as denials
⟨how many variables, ⟨leg, …⟩, ⟨⟨type, variable⟩, …⟩, ⟨⟨type, variable⟩, …⟩⟩: the third says what offends, and the fourth of what
there is too much. Where a constraint speaks of a path in place of a fact type, it has ⟨⟨leg, …⟩, how many variables⟩. -/
namespace Ast
open Sq

def upTo (n : Nat) : List Ob := each (fun (i, _) => Ob.ofNat i) (numbered (fill n Ob.nil))

/-- The legs of what is constrained, and the type of each variable in them. -/
def legsOf (w : World) (p : Ob) : List Ob × List Ob :=
  if p.atomic then
    let ts := w.file.rolesOf p
    ([.ofList (p :: upTo ts.length)], ts)
  else
    let legs := (p.part 1).items
    (legs, each (fun v => (gather (fun leg => pick (fun (t, u) => if t == v then some u else none) (zip leg.items.tail (w.file.rolesOf (leg.part 1)))) legs).headD .nil)
      (upTo (p.part 2).number))

def denial (n : Nat) (legs keys each' : List Ob) : Ob := .ofList [n, .ofList legs, .ofList keys, .ofList each']
def typed (ts vs : List Ob) : List Ob := each (fun v => .ofList [(drop (v.number - 1) ts).headD .nil, v]) vs

/-- Two facts that agree on the roles of the key are the same: `R * R` on the key has no pair that differs. -/
def uniquenessAsks (o : Ob) (w : World) : List Ob :=
  let (legs, ts) := legsOf w (o.part 2)
  let n := ts.length
  let keys := (o.part 3).items
  let others := keep (fun v => !member v keys) (upTo n)
  let moved := fun (v : Ob) => if v.atomic && !member v keys then Ob.ofNat (v.number + n) else v
  let again := each (fun leg => Ob.ofList (leg.part 1 :: each moved leg.items.tail)) legs
  [denial (2 * n) (legs ++ again ++ [.ofList ["other", .ofList others, .ofList (each moved others)]]) (typed ts keys) (typed ts others)]

/-- The leg that something, variable 1, fills a role: the other roles have variables of their own. -/
def filling (w : World) (alternative : Ob) : List Ob × Nat :=
  let p := alternative.part 1
  let r := (alternative.part 2).number
  if p.atomic then
    let k := (w.file.rolesOf p).length
    ([.ofList (p :: each (fun v => if v.number == r then 1 else .ofNat (v.number + 1)) (upTo k))], k + 1)
  else ((p.part 1).items, (p.part 2).number)

/-- Everything of the type fills one of the roles. -/
def mandatoryAsks (o : Ob) (w : World) : List Ob :=
  let t := o.part 2
  let alts := each (filling w) (drop 2 o.items)
  [denial (fold (fun n (_, k) => if n < k then k else n) 1 alts)
    (.ofList [t, 1] :: each (fun (legs, _) => .ofList ["none", .ofList legs, .ofList [1]]) alts) [.ofList [t, 1]] []]

def oneAsks (o : Ob) (w : World) : List Ob :=
  let ts := (legsOf w (o.part 2)).2
  match (o.part 3).items with
  | [k] => mandatoryAsks (.ofList ["mandatory", (drop (k.number - 1) ts).headD .nil, .ofList [o.part 2, k]]) w ++ uniquenessAsks o w
  | _ => uniquenessAsks o w

/-- Nothing is so related to itself. -/
def irreflexiveAsks (o : Ob) (w : World) : List Ob :=
  [denial 1 [.ofList [o.part 2, 1, 1]] [.ofList [(w.file.rolesOf (o.part 2)).headD .nil, 1]] []]

/-- ⟨never, ⟨leg, …⟩, how many variables⟩ -/
def neverAsks (o : Ob) (w : World) : List Ob :=
  let (legs, ts) := legsOf w (.ofList o.items.tail)
  [denial ts.length legs (typed ts (upTo ts.length)) []]

/-- What must not be, for each kind. -/
ability asks (o : Ob) (w : World) : List Ob := [] where
  "uniqueness" => uniquenessAsks, "mandatory" => mandatoryAsks, "one" => oneAsks, "irreflexive" => irreflexiveAsks, "never" => neverAsks

/-! ### What the mapping has to know of a constraint, as rows of the metamodel: ⟨relation, row⟩ -/

def uniquenessGives (o : Ob) : List Ob := if (o.part 2).atomic then [.ofList ["Unique", .ofList [o.part 2, o.part 3]]] else []
def mandatoryGives (o : Ob) : List Ob := match drop 2 o.items with
  | [a] => if (a.part 1).atomic then [.ofList ["Mandatory", a]] else []
  | _ => []
def oneGives (o : Ob) : List Ob := uniquenessGives o ++ (match (o.part 3).items with
  | [k] => mandatoryGives (.ofList ["mandatory", .nil, .ofList [o.part 2, k]])
  | _ => [])
ability gives (o : Ob) : List Ob := [] where
  "uniqueness" => uniquenessGives, "mandatory" => mandatoryGives, "one" => oneGives

/-! ### Which fact types and types lead to what -/

/-- The object where the facts that are stated of a fact type go, φ where they follow from others. -/
def factHome (o : Ob) : Ob := o
def anyHome (o : Ob) : Ob := (keep (fun x => !x.atomic) o.items.tail).headD .nil
ability home (o : Ob) : Ob := .nil where "fact" => factHome, "any" => anyHome

end Ast
