import Ast.Read
/-! What each kind of constraint asks of every state. A constraint names its kind first and then what it constrains, which is a fact
type: ⟨uniqueness, fact type, ⟨role, …⟩⟩. Where the sentence speaks of a path, the fact type is that path as a rule without a name.
The definition of the kind gives the paths that no way may satisfy, as denials ⟨how many variables, ⟨leg, …⟩, ⟨⟨type, variable⟩, …⟩,
⟨⟨type, variable⟩, …⟩⟩: the third says what offends, and the fourth of what there is too much. `Ast.Says.Kinds` has the statement of
each kind, and that its denials give nothing just where the statement holds. -/
namespace Ast
open Sq

def World.typesOf (w : World) (p : Ob) : List Ob := w.schema.typesOf p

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

/-- One or more roles of a fact type: ⟨fact type, role⟩ or ⟨fact type, ⟨role, …⟩⟩. -/
def rolesIn (a : Ob) : List Ob := if (a.part 2).atomic then [a.part 2] else (a.part 2).items
/-- What stands in role `v`: the one of `ks` in the place that it has among `js`, or a variable of its own behind the `n` that there are. -/
def filler (n : Nat) (v : Ob) : List Ob → List Ob → Ob
  | j :: js, k :: ks => if v == j then k else filler n v js ks
  | _, _ => .ofNat (v.number + n)
/-- The leg that these fill the roles of `a`. -/
def filling (w : World) (n : Nat) (ks : List Ob) (a : Ob) : Ob :=
  .ofList (a.part 1 :: each (fun v => filler n v (rolesIn a) ks) (upTo (w.typesOf (a.part 1)).length))

/-- What is in the roles `ks` of a fact of `p` is in the roles of one of the others too. -/
def subsetOf (w : World) (p : Ob) (ts ks others : List Ob) : List Ob :=
  let n := ts.length
  let vs := upTo n
  [denial n (.ofList (p :: vs) :: each (fun a => .ofList ["none", .ofList [filling w n ks a], .ofList ks]) others) (typed ts vs) []]
/-- That what ⟨fact type, ⟨role, …⟩⟩ has in its roles, one of the others has. -/
def within (w : World) (a : Ob) (others : List Ob) : List Ob := subsetOf w (a.part 1) (w.typesOf (a.part 1)) (rolesIn a) others
/-- ⟨subset, ⟨fact type, ⟨role, …⟩⟩, ⟨fact type, ⟨role, …⟩⟩⟩ -/
def subsetAsks (o : Ob) (w : World) : List Ob := within w (o.part 2) (drop 2 o.items)
/-- ⟨equality, ⟨fact type, ⟨role, …⟩⟩, …⟩: the first and each of the others have the same in their roles. -/
def equalityAsks (o : Ob) (w : World) : List Ob := gather (fun b => within w (o.part 2) [b] ++ within w b [o.part 2]) (drop 2 o.items)
/-- ⟨mandatory, type, ⟨fact type, role⟩, …⟩: everything of the type fills one of the roles. -/
def mandatoryAsks (o : Ob) (w : World) : List Ob :=
  let t := o.part 2
  subsetOf w t (w.typesOf t) [1] (drop 2 o.items)

/-- No two of these have the same in their roles. -/
def apart (w : World) : List Ob → List Ob
  | [] => []
  | a :: rest =>
    let ts := w.typesOf (a.part 1)
    each (fun b => denial (ts.length + (w.typesOf (b.part 1)).length) [.ofList (a.part 1 :: upTo ts.length), filling w ts.length (rolesIn a) b]
      (typed ts (rolesIn a)) []) rest ++ apart w rest
/-- ⟨exclusion, type, ⟨fact type, role⟩, …⟩: nothing fills two of the roles. -/
def exclusionAsks (o : Ob) (w : World) : List Ob := apart w (drop 2 o.items)
/-- ⟨either, type, ⟨fact type, role⟩, …⟩: everything of the type fills just one of the roles. -/
def eitherAsks (o : Ob) (w : World) : List Ob := mandatoryAsks o w ++ exclusionAsks o w

/-- ⟨among, type, value, …⟩: everything of the type is one of these -/
def amongAsks (o : Ob) (w : World) : List Ob :=
  let t := o.part 2
  [denial 1 (.ofList [t, 1] :: each (fun v => .ofList ["other", .ofList [1], .ofList [.ofList ["CONST", v]]]) (drop 2 o.items)) (typed (w.typesOf t) [1]) []]

/-- That there is one: ⟨one, fact type, ⟨role⟩⟩ as ⟨mandatory, type of the role, ⟨fact type, role⟩⟩. -/
def someOf (o : Ob) (w : World) : Ob :=
  let k := (o.part 3).part 1
  .ofList ["mandatory", (drop (k.number - 1) (w.typesOf (o.part 2))).headD .nil, .ofList [o.part 2, k]]
def oneAsks (o : Ob) (w : World) : List Ob := mandatoryAsks (someOf o w) w ++ uniquenessAsks o w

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
  "uniqueness" => uniquenessAsks, "mandatory" => mandatoryAsks, "one" => oneAsks, "irreflexive" => irreflexiveAsks, "never" => neverAsks,
  "subset" => subsetAsks, "equality" => equalityAsks, "exclusion" => exclusionAsks, "either" => eitherAsks, "among" => amongAsks

/-! ### What an object of each kind has to be. Compile refuses a sentence whose object is not, and one of a kind that has no definition. -/

/-- Different roles of the `n` that there are. -/
def rolesGood (n : Nat) : List Ob → Bool
  | [] => true
  | v :: vs => v == .ofNat v.number && v.number != 0 && v.number ≤ n && !member v vs && rolesGood n vs
/-- The kinds of a leg that is about other legs or about values, and gives no facts. -/
def aboutLegs : List String := ["none", "other", "precedes", "count"]
/-- Whether this has facts, of `n` roles at least. -/
def hasFacts (w : World) (n : Nat) (p : Ob) : Bool := all (fun k => !Text.same (w.look p).kind k) aboutLegs && n ≤ (w.typesOf p).length
def allGood (w : World) (k : Nat) (as : List Ob) : Bool :=
  all (fun a => hasFacts w k (a.part 1) && rolesGood (w.typesOf (a.part 1)).length (rolesIn a) && (rolesIn a).length == k) as
def uniquenessFormed (o : Ob) (w : World) : Bool := hasFacts w 1 (o.part 2) && rolesGood (w.typesOf (o.part 2)).length (o.part 3).items
def subsetFormed (o : Ob) (w : World) : Bool := 2 < o.items.length && allGood w (rolesIn (o.part 2)).length o.items.tail
def mandatoryFormed (o : Ob) (w : World) : Bool :=
  hasFacts w 1 (o.part 2) && (w.typesOf (o.part 2)).length == 1 && allGood w 1 (drop 2 o.items)
def oneFormed (o : Ob) (w : World) : Bool := (o.part 3).items.length == 1 && uniquenessFormed o w && mandatoryFormed (someOf o w) w
def exclusionFormed (o : Ob) (w : World) : Bool := allGood w (rolesIn (o.part 3)).length (drop 2 o.items)
def irreflexiveFormed (o : Ob) (w : World) : Bool := hasFacts w 2 (o.part 2)
def neverFormed (o : Ob) (w : World) : Bool := hasFacts w 1 (o.part 2)
def amongFormed (o : Ob) (w : World) : Bool := hasFacts w 1 (o.part 2)
ability formed (o : Ob) (w : World) : Bool := false where
  "uniqueness" => uniquenessFormed, "mandatory" => mandatoryFormed, "one" => oneFormed, "irreflexive" => irreflexiveFormed, "never" => neverFormed,
  "subset" => subsetFormed, "equality" => subsetFormed, "exclusion" => exclusionFormed, "either" => mandatoryFormed, "among" => amongFormed

/-! ### The completing mode. A rule is no kind of its own: it is an equality or a subset, which supplies the facts that it asks for where the fact type
that should have them is a derived one, and refuses what breaks it where that is not (`metamodel/core.md`, "Derivations provided by constraints"). -/

/-- ⟨fact type, path⟩, where one side is a fact type and the other a path that says each of its roles; or the one side is a path of just one fact, with
values in it, and then the path has these too. -/
def suppliedBy (a b : Ob) : Ob :=
  let q := a.part 1
  let p := b.part 1
  if p.atomic || !(a.part 2 == b.part 2) then .nil
  else if q.atomic then (if (b.part 2).items.length == (p.part 2).items.length then .ofList [q, p] else .nil)
  else match (q.part 3).items with
    | [leg] => if (leg.part 1).atomic && q.part 2 == p.part 2 then .ofList [leg.part 1, .ofList ["rule", .ofList leg.items.tail, p.part 3, p.part 4, .nil]] else .nil
    | _ => .nil
def equalitySupplies (o : Ob) : Ob := suppliedBy (o.part 2) (o.part 3)
def subsetSupplies (o : Ob) : Ob := suppliedBy (o.part 3) (o.part 2)
/-- What it says a fact type has the facts of. -/
ability supplies (o : Ob) : Ob := .nil where "equality" => equalitySupplies, "subset" => subsetSupplies

/-- Whether a denial finds nothing, whatever the facts are: it asks for what the one has and the other has not, and the one is given by the other. -/
def byDefinition (w : World) (dn : Ob) : Bool := match (dn.part 2).items with
  | [a, n] =>
    let b := (n.part 2).part 1
    let given := fun (f p : Ob) => Text.same (w.look f).kind "any" && Text.same p.kind "rule" && member p (w.look f).items.tail
    (n.part 1).is "none" && (n.part 2).items.length == 1 && Ob.ofList a.items.tail == Ob.ofList b.items.tail
      && (given (b.part 1) (a.part 1) || (given (a.part 1) (b.part 1) && (w.look (a.part 1)).items.length == 2))
  | _ => false

/-! ### What the mapping has to know of a constraint, as rows of the metamodel: ⟨relation, row⟩ -/

def uniquenessGives (o : Ob) : List Ob := [.ofList ["Unique", .ofList [o.part 2, o.part 3]]]
def mandatoryGives (o : Ob) : List Ob := match drop 2 o.items with
  | [a] => if (a.part 1).atomic then [.ofList ["Mandatory", a]] else []
  | _ => []
def oneGives (o : Ob) : List Ob := uniquenessGives o ++ (match (o.part 3).items with
  | [k] => mandatoryGives (.ofList ["mandatory", .nil, .ofList [o.part 2, k]])
  | _ => [])
def eitherGives (o : Ob) : List Ob := gather (fun a => if (a.part 1).atomic then [Ob.ofList ["Decided", .ofList [a.part 1]]] else []) (drop 2 o.items)
ability gives (o : Ob) : List Ob := [] where
  "uniqueness" => uniquenessGives, "mandatory" => mandatoryGives, "one" => oneGives, "either" => eitherGives

/-- The object where the facts that are stated of a fact type go, φ where they follow from others. -/
def factHome (o : Ob) : Ob := if (o.part 5).isNil then .nil else o
def anyHome (o : Ob) : Ob := (keep (fun x => Text.same x.kind "fact" && !(x.part 5).isNil) o.items.tail).headD .nil
ability home (o : Ob) : Ob := .nil where "fact" => factHome, "any" => anyHome

end Ast
