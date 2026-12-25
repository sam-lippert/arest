import Ast.Read
/-! What each kind of constraint asks of every state. A constraint names its kind first and then what it constrains, which is a fact
type: ⟨uniqueness, fact type, ⟨role, …⟩⟩. Where the sentence speaks of a path, the fact type is that path as a rule without a name.
The definition of the kind gives the paths that no way may satisfy, as denials ⟨how many variables, ⟨leg, …⟩, ⟨⟨type, variable⟩, …⟩,
⟨⟨type, variable⟩, …⟩⟩: the third says what offends, and the fourth of what there is too much. `Ast.Says.Kinds` has the statement of
each kind, and that its denials give nothing just where the statement holds. -/
namespace Ast
open Sq

def upTo (n : Nat) : List Ob := each (fun (i, _) => Ob.ofNat i) (numbered (fill n Ob.nil))
/-- The type of each role of a fact type. -/
def World.typesOf (w : World) (p : Ob) : List Ob := if p.atomic then w.file.rolesOf p else (p.part 5).items

def denial (n : Nat) (legs keys each' : List Ob) : Ob := .ofList [n, .ofList legs, .ofList keys, .ofList each']
def typed (ts vs : List Ob) : List Ob := each (fun v => .ofList [(drop (v.number - 1) ts).headD .nil, v]) vs

/-- Two facts that agree on the roles of the key are the same: `R * R` on the key has no pair that differs. -/
def uniquenessAsks (o : Ob) (w : World) : List Ob :=
  let p := o.part 2
  let ts := w.typesOf p
  let n := ts.length
  let vs := upTo n
  let keys := (o.part 3).items
  let again := each (fun v => if member v keys then v else Ob.ofNat (v.number + n)) vs
  [denial (2 * n) [.ofList (p :: vs), .ofList (p :: again), .ofList ["other", .ofList vs, .ofList again]]
    (typed ts keys) (typed ts (keep (fun v => !member v keys) vs))]

/-- The leg that something, variable 1, fills a role: the other roles have variables of their own. An alternative is ⟨fact type, role⟩. -/
def filling (w : World) (a : Ob) : Ob :=
  .ofList (a.part 1 :: each (fun v => if v == a.part 2 then Ob.ofNat 1 else .ofNat (v.number + 1)) (upTo (w.typesOf (a.part 1)).length))

/-- Everything of the type fills one of the roles. -/
def mandatoryAsks (o : Ob) (w : World) : List Ob :=
  let t := o.part 2
  [denial 1 (.ofList [t, 1] :: each (fun a => .ofList ["none", .ofList [filling w a], .ofList [1]]) (drop 2 o.items)) [.ofList [t, 1]] []]

def oneAsks (o : Ob) (w : World) : List Ob :=
  match (o.part 3).items with
  | [k] => mandatoryAsks (.ofList ["mandatory", (drop (k.number - 1) (w.typesOf (o.part 2))).headD .nil, .ofList [o.part 2, k]]) w ++ uniquenessAsks o w
  | _ => uniquenessAsks o w

/-- Nothing is so related to itself. -/
def irreflexiveAsks (o : Ob) (w : World) : List Ob :=
  [denial 1 [.ofList [o.part 2, 1, 1]] [.ofList [(w.typesOf (o.part 2)).headD .nil, 1]] []]

/-- ⟨never, fact type⟩ -/
def neverAsks (o : Ob) (w : World) : List Ob :=
  let ts := w.typesOf (o.part 2)
  let vs := upTo ts.length
  [denial ts.length [.ofList (o.part 2 :: vs)] (typed ts vs) []]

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
