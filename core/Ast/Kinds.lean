import Ast.Read
/-! What each kind of constraint of ORM asks of every state. A constraint names its kind first and then what it constrains, ⟨fact type, ⟨role, …⟩⟩, and
where its sentence speaks of a path, the fact type is that path as a rule without a name. NORMA's toolbox in these kinds:

    uniqueness    internal uniqueness, of a fact type, and external uniqueness, of a path
    mandatory     a mandatory role, and inclusive or, of several
    exclusion     exclusion; with mandatory it is exclusive or, which 'denotes an orthogonal combination of two constraints' (Halpin 2001, section 6.4)
    subset        subset, also of a fact type in itself turned, a ring; and value comparison, where what compares the values is the greater side
    equality      equality
    frequency     frequency; of no role it is the cardinality of a population
    possible      the values that a type or a role may have
    impossible    that a path has no fact, as of a fact type with the same thing in both roles, which is an irreflexive ring
    independent   that things are there by themselves

A sentence says one of them, or two of the same roles: 'exactly one' is mandatory and unique. The definition of the kind gives the paths that no
way may satisfy, as denials ⟨how many variables, ⟨leg, …⟩, ⟨⟨type, variable⟩, …⟩, ⟨⟨type, variable⟩, …⟩⟩: the third says what offends, and the fourth of
what there is too much. `Ast.Says.Kinds` has the statement of each kind, and that its denials give nothing just where the statement holds. -/
namespace Ast
open Sq

def World.typesOf (w : World) (p : Ob) : List Ob := w.schema.typesOf p

def denial (n : Nat) (legs keys each' : List Ob) : Ob := .ofList [n, .ofList legs, .ofList keys, .ofList each']
def typed (ts vs : List Ob) : List Ob := each (fun v => .ofList [(drop (v.number - 1) ts).headD .nil, v]) vs

/-- ⟨uniqueness, fact type, ⟨role, …⟩⟩: two facts that agree on the roles of the key are the same: `R * R` on the key has no pair that differs. -/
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
/-- ⟨exclusion, ⟨fact type, ⟨role, …⟩⟩, …⟩ -/
def exclusionAsks (o : Ob) (w : World) : List Ob := apart w o.items.tail

/-- ⟨frequency, fact type, ⟨role, …⟩, ⟨least, most⟩⟩: what is there in these roles, is there in at least and at most so many facts, with φ for no
limit. The facts are counted once for each that is there. -/
def frequencyAsks (o : Ob) (w : World) : List Ob :=
  let p := o.part 2
  let ts := w.typesOf p
  let vs := upTo ts.length
  let keys := (o.part 3).items
  let facts := Ob.ofList [.ofList (p :: vs)]
  let n := Ob.ofNat (ts.length + 1)
  let there := Ob.ofList (.ofList ["rule", .ofList keys, facts, .ofNat ts.length, .ofList (each (·.part 1) (typed ts keys))] :: keys)
  let one := fun (a b : Ob) => denial (ts.length + 1) [there, .ofList ["count", n, .ofList vs, facts, .ofList keys, .nil], .ofList ["precedes", a, b]]
    (typed ts keys) [.ofList [.nil, n]]
  let least := (o.part 4).part 1
  let most := (o.part 4).part 2
  (if least.number < 2 then [] else [one n (.ofList ["CONST", least])]) ++ (if most.isNil then [] else [one (.ofList ["CONST", most]) n])

/-- ⟨possible, ⟨fact type, role⟩, value, …⟩: what fills the role is one of these. One is ⟨CONST, x⟩, or the legs that bound it as variable 1. -/
def possibleAsks (o : Ob) (w : World) : List Ob :=
  let a := o.part 2
  let ts := w.typesOf (a.part 1)
  [denial (1 + ts.length) (filling w 1 [1] a :: each (fun x =>
      if (x.part 1).is "CONST" then .ofList ["other", .ofList [1], .ofList [x]] else .ofList ["none", x, .ofList [1]]) (drop 2 o.items))
    [.ofList [(drop ((a.part 2).number - 1) ts).headD .nil, 1]] []]

/-- ⟨impossible, fact type⟩ -/
def impossibleAsks (o : Ob) (w : World) : List Ob :=
  let ts := w.typesOf (o.part 2)
  let vs := upTo ts.length
  [denial ts.length [.ofList (o.part 2 :: vs)] (typed ts vs) []]

/-- ⟨independent, type, ⟨fact type, role⟩, …⟩: what fills one of the roles is there by itself too. -/
def independentAsks (o : Ob) (w : World) : List Ob := gather (fun a => within w a [.ofList [o.part 2, 1]]) (drop 2 o.items)

/-- What must not be, for each kind. -/
ability asks (o : Ob) (w : World) : List Ob := [] where
  "uniqueness" => uniquenessAsks, "mandatory" => mandatoryAsks, "subset" => subsetAsks, "equality" => equalityAsks, "exclusion" => exclusionAsks,
  "frequency" => frequencyAsks, "possible" => possibleAsks, "impossible" => impossibleAsks, "independent" => independentAsks

/-! ### What an object of each kind has to be. Compile refuses a sentence whose object is not, and one of a kind that has no definition. -/

/-- Different roles of the `n` that there are. -/
def rolesGood (n : Nat) : List Ob → Bool
  | [] => true
  | v :: vs => v == .ofNat v.number && v.number != 0 && v.number ≤ n && !member v vs && rolesGood n vs
/-- The kinds of a leg that is about other legs or about values, and gives no facts. -/
def aboutLegs : List String := ["none", "other", "precedes", "count", "sum", "min", "max"]
/-- Whether this has facts, of `n` roles at least. -/
def hasFacts (w : World) (n : Nat) (p : Ob) : Bool := all (fun k => !Text.same (w.look p).kind k) aboutLegs && n ≤ (w.typesOf p).length
def allGood (w : World) (k : Nat) (as : List Ob) : Bool :=
  all (fun a => hasFacts w k (a.part 1) && rolesGood (w.typesOf (a.part 1)).length (rolesIn a) && (rolesIn a).length == k) as
def uniquenessFormed (o : Ob) (w : World) : Bool := hasFacts w 1 (o.part 2) && rolesGood (w.typesOf (o.part 2)).length (o.part 3).items
/-- Two or more that say as many roles each. -/
def sidesFormed (o : Ob) (w : World) : Bool := 2 < o.items.length && allGood w (rolesIn (o.part 2)).length o.items.tail
def mandatoryFormed (o : Ob) (w : World) : Bool :=
  hasFacts w 1 (o.part 2) && (w.typesOf (o.part 2)).length == 1 && allGood w 1 (drop 2 o.items)
/-- At least so many, which is more than what goes without saying, or at most so many, or both. -/
def rangeGood (r : Ob) : Bool :=
  let least := r.part 1
  let most := r.part 2
  least == .ofNat least.number && (if most.isNil then 1 < least.number else most == .ofNat most.number && least.number ≤ most.number && 0 < most.number)
/-- Of what can be counted all facts can be asked for. -/
def frequencyFormed (o : Ob) (w : World) : Bool :=
  let n := (w.typesOf (o.part 2)).length
  uniquenessFormed o w && rangeGood (o.part 4) && (w.able [.ofList (o.part 2 :: upTo n)] (blank n)).isSome
def possibleFormed (o : Ob) (w : World) : Bool := allGood w 1 [o.part 2] && all (fun x => !x.atomic) (drop 2 o.items)
/-- Of the facts of a path, or of one fact, which has no roles left. -/
def impossibleFormed (o : Ob) (w : World) : Bool := hasFacts w 0 (o.part 2)
/-- Something of a subtype is there as one of the type above it. -/
def independentFormed (o : Ob) (w : World) : Bool :=
  (w.schema.above (o.part 2)).isEmpty && (w.typesOf (o.part 2)).length == 1 && allGood w 1 (.ofList [o.part 2, 1] :: drop 2 o.items)
ability formed (o : Ob) (w : World) : Bool := false where
  "uniqueness" => uniquenessFormed, "mandatory" => mandatoryFormed, "subset" => sidesFormed, "equality" => sidesFormed, "exclusion" => sidesFormed,
  "frequency" => frequencyFormed, "possible" => possibleFormed, "impossible" => impossibleFormed, "independent" => independentFormed

/-! ### The completing mode. A rule is no kind of its own: a constraint that asks for facts of a derived fact type supplies them, and refuses what
breaks it where the fact type is not derived (`metamodel/core.md`, "Derivations provided by constraints"). -/

/-- A path as its heads, its legs and how many variables it has. A fact type is the path that is each of its facts. -/
def asPath (w : World) (p : Ob) : List Ob × List Ob × Nat :=
  if p.atomic then let vs := upTo (w.typesOf p).length; (vs, [.ofList (p :: vs)], vs.length) else ((p.part 2).items, (p.part 3).items, (p.part 4).number)
/-- Whether these are variables, each another one. -/
def different : List Ob → Bool
  | [] => true
  | v :: vs => isVariable v && !any (fun u => u.number == v.number) vs && different vs
/-- What stands where a term stands, in pairs of what the one and the other has in the same place: φ where none does, or several do. -/
def standing (there : List (Ob × Ob)) (t : Ob) : Ob := if t.atomic then (match keep (fun p => p.1 == t) there with | [p] => p.2 | _ => .nil) else t
/-- A leg of a path of just one fact as that fact, φ for what the leg doesn't say. -/
def oneFact (leg : Ob) : Ob := match ((leg.part 1).part 3).items with
  | [x] => if !Text.same (leg.part 1).kind "rule" || !different ((leg.part 1).part 2).items then leg
    else .ofList (x.part 1 :: each (standing (zip ((leg.part 1).part 2).items leg.items.tail)) x.items.tail)
  | _ => leg
/-- The path by which the fact of one leg follows from what another leg says: ⟨fact type, path⟩, or φ where that doesn't say all of the fact. -/
def follows (w : World) (x y : Ob) : Ob :=
  let x := oneFact x
  let (hs, legs, n) := asPath w (y.part 1)
  let ts := each (standing (zip y.items.tail hs)) x.items.tail
  if (x.part 1).atomic && ((y.part 1).atomic || Text.same (y.part 1).kind "rule") && y.items.tail.length == hs.length && !ts.isEmpty && all (fun t => !t.isNil) ts
  then .ofList [x.part 1, .ofList ["rule", .ofList ts, .ofList legs, n, .nil]] else .nil
/-- What the side `a` has by the side `b`, which has the same in its roles. -/
def suppliedBy (w : World) (a b : Ob) : List Ob :=
  let ks := upTo (rolesIn a).length
  let y := filling w ks.length ks b
  keep (fun x => !x.isNil) [follows w (filling w (ks.length + y.items.length) ks a) y]
def subsetSupplies (o : Ob) (w : World) : List Ob := match drop 2 o.items with | [b] => suppliedBy w b (o.part 2) | _ => []
def equalitySupplies (o : Ob) (w : World) : List Ob := gather (fun b => suppliedBy w (o.part 2) b ++ suppliedBy w b (o.part 2)) (drop 2 o.items)
def mandatorySupplies (o : Ob) (w : World) : List Ob := match drop 2 o.items with | [b] => suppliedBy w b (.ofList [o.part 2, 1]) | _ => []
/-- What a constraint may say that a fact type has the facts of, each as ⟨fact type, path⟩. -/
ability supplies (o : Ob) (w : World) : List Ob := [] where "equality" => equalitySupplies, "subset" => subsetSupplies, "mandatory" => mandatorySupplies

/-- Whether a leg asks for other values than the heads of a path have, so that the path gives none of its facts. -/
def clash (ts hs : List Ob) : Bool := any (fun (t, h) => !t.atomic && !h.atomic && !(t.part 2 == h.part 2)) (zip ts hs)
/-- Whether a denial finds nothing, whatever the facts are: it asks for what the one has and the other has not, and the one is given by the other. The
other is one of the paths that give the one's facts, or the one is the only path that gives the other's, of those which don't ask for other values. -/
def byDefinition (w : World) (dn : Ob) : Bool := match (dn.part 2).items with
  | [a, n] =>
    let b := (n.part 2).part 1
    let has := follows w b a
    let only := follows w a b
    let from' := fun (x : Ob) => if x.isNil then [] else sources (w.look (x.part 1))
    let ts := (oneFact a).items.tail
    (n.part 1).is "none" && (n.part 2).items.length == 1
      && (member (has.part 2) (from' has)
        || (member (only.part 2) (from' only) && different b.items.tail
          && all (fun v => !any (fun t => t.number == v.number) b.items.tail || member v ts) (n.part 3).items
          && all (fun x => x == only.part 2 || (Text.same x.kind "rule" && clash ts (x.part 2).items)) (from' only)))
  | _ => false

/-! ### What the mapping has to know of a constraint, as rows of the metamodel: ⟨relation, row⟩, where `all'` are those of its sentence -/

/-- The type of which a constraint asks something of each thing, φ where it asks nothing of a thing by itself. -/
def mandatoryNeeds (o : Ob) : Ob := o.part 2
ability needs (o : Ob) : Ob := .nil where "mandatory" => mandatoryNeeds

def uniquenessGives (o : Ob) (_all' : List Ob) : List Ob := [.ofList ["Unique", .ofList [o.part 2, o.part 3]]]
def mandatoryGives (o : Ob) (_all' : List Ob) : List Ob := match drop 2 o.items with
  | [a] => if (a.part 1).atomic then [.ofList ["Mandatory", a]] else []
  | _ => []
/-- Where just one of several fact types holds of each thing, it is always told of each whether it does. -/
def exclusionGives (o : Ob) (all' : List Ob) : List Ob :=
  if all (fun x => (needs x).isNil) all' then [] else gather (fun a => if (a.part 1).atomic then [Ob.ofList ["Decided", .ofList [a.part 1]]] else []) o.items.tail
/-- The type, and with it each role of it. -/
def independentGives (o : Ob) (_all' : List Ob) : List Ob := each (fun a => .ofList ["Independent", .ofList [o.part 2, a.part 1, a.part 2]]) (Ob.nil :: drop 2 o.items)
ability gives (o : Ob) (all' : List Ob) : List Ob := [] where
  "uniqueness" => uniquenessGives, "mandatory" => mandatoryGives, "exclusion" => exclusionGives, "independent" => independentGives

/-- The values that something may have, as ⟨⟨type or fact type, role⟩, value, …⟩ where they are given one by one. -/
def possibleAllows (o : Ob) : Ob := if all (fun x => (x.part 1).is "CONST") (drop 2 o.items) then .ofList (o.part 2 :: each (·.part 2) (drop 2 o.items)) else .nil
ability allows (o : Ob) : Ob := .nil where "possible" => possibleAllows

/-- The object where the facts that are stated of a fact type go, φ where they follow from others. -/
def factHome (o : Ob) : Ob := if (o.part 5).isNil then .nil else o
def anyHome (o : Ob) : Ob := (keep (fun x => Text.same x.kind "fact" && !(x.part 5).isNil) (sources o)).headD .nil
ability home (o : Ob) : Ob := .nil where "fact" => factHome, "any" => anyHome, "least" => anyHome

end Ast
