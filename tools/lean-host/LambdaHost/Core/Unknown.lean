import LambdaHost.Core.Readings
/-
WHAT A CONSTRAINT STILL SAYS OF THINGS THAT ANOTHER SYSTEM HOLDS. The facts of an object type that a federation backs, or
that is declared open-world, enter under the open world (the paper, Host extension; metamodel/core.md, World Assumption):
one the store lacks is unknown and not false. So a mandatory role of such a type is no check over the store. A thing whose
fact was not fetched breaks nothing (lack_refutes_nothing). What the same sentence says of the facts that are there, that
there is at most one, a further fact only breaks the more (two_refute), and stays.
-/
namespace Core.Unknown
open Verbalization

/-- The upper bound of a quantifier, where it has one. -/
def upper : Quant → Option Quant
  | .exactlyOne => some .atMostOne
  | .between _ m => some (.atMost m)
  | .atLeastOne | .some | .atLeast _ => none
  | q => some q

/-- What a sentence still requires where the things of these types may have facts that the store lacks. -/
def left (opened : Words → Bool) (o : Verbalization.Obj) : Option Verbalization.Obj :=
  match o with
  | .quantified q a p adj b t => if opened a then (upper q).map fun q => .quantified q a p adj b t else some o
  | .forEach xs x a => match spanOf a with
    | some (i, b) =>
      if !opened (nounAt a.r i) || !mandB b then some o else
        match b with
        | .quant q => (upper q).map fun q =>
            .forEach xs x { a with ts := a.ts.mapIdx fun j t => if j == i then t else { t with q := .quant q } }
        | _ => none
    | none => some o
  | .disj _ x _ => if opened x then none else some o
  | .choice h x cs => if opened x && inclH h then (if exclH h then some (.choice .atMostOne x cs) else none) else some o
  | .choiceOf h [] x as =>
    if opened x && inclH h then (if exclH h then some (.choiceOf .atMostOne [] x as) else none) else some o
  | _ => some o

theorem upper_mandatory {q q' : Quant} (h : upper q = some q') : mandQ q' = false := by
  cases q <;> simp only [upper, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The upper bound says a uniqueness where the quantifier does. -/
theorem upper_unique {q : Quant} (h : uniqQ q = true) : ∃ q', upper q = some q' ∧ uniqQ q' = true := by
  rcases uniqQ_iff.mp h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

/-- What is left of an Each sentence about an open type gives no mandatory role. -/
theorem left_not_mandatory {opened : Words → Bool} {res : BReading → Option (String × Option (List Nat × List Nat))}
    {pl : Words → List (String × Nat)} {q : Quant} {a p adj b t : Words} {o : Verbalization.Obj} (ha : opened a = true)
    (h : left opened (.quantified q a p adj b t) = some o) : mcOfIn res pl o = [] := by
  simp only [left, ha, ite_true, Option.map_eq_some_iff] at h
  obtain ⟨q', hq, rfl⟩ := h
  simp [mcOfIn, upper_mandatory hq]

/-- A sentence about types that are all closed says what it said. -/
theorem left_closed (o : Verbalization.Obj) : left (fun _ => false) o = some o := by
  cases o with
  | forEach xs x a => simp only [left]; split <;> simp
  | choiceOf h xs x as => cases xs <;> simp [left]
  | _ => simp [left]

/-- That a thing has no value in the store does not show that it has none: the truth may hold one more fact. -/
theorem lack_refutes_nothing : ∃ (P W : List (String × String)), (∀ f ∈ P, f ∈ W) ∧
    (¬ ∃ y, ("a", y) ∈ P) ∧ ∃ y, ("a", y) ∈ W :=
  ⟨[], [("a", "b")], by simp, by simp, "b", by simp⟩

/-- Two values in the store are two in every truth that holds what the store holds. -/
theorem two_refute {P W : List (String × String)} (h : ∀ f ∈ P, f ∈ W) {x y z : String} (hy : (x, y) ∈ P)
    (hz : (x, z) ∈ P) (n : y ≠ z) : ∃ y z, (x, y) ∈ W ∧ (x, z) ∈ W ∧ y ≠ z :=
  ⟨y, z, h _ hy, h _ hz, n⟩

/-- The fact type that says whether the store may lack facts of an object type, which is so where its value is open. -/
def assumption := "ObjectTypeHasWorldAssumption"

/-- The object types whose facts the store may lack: those declared so or said to be under the open world, and those a
federation backs whose facts no compiled fetcher gives, as the metamodel's rules for the World Assumption have it. -/
def openTypes (facts : List (String × List String)) : List Words :=
  let of (k : String) := facts.filterMap fun f => if f.1 == k then some f.2 else none
  let firsts (rs : List (List String)) (ys : List String) := rs.filterMap fun
    | [x, y] => if ys.contains y then some x else none
    | _ => none
  let fetchers := firsts (of "FunctionHasDefinitionOrigin" ++ of "FetcherHasDefinitionOrigin") ["compiled"]
  let connectors := firsts (of "ConnectorFetchesWithFetcher") fetchers
  let own := (of "FunctionIsBackedByFederation" ++ of "ConnectorIsBackedByFederation").filterMap fun
    | [c, f] => if connectors.contains c then some f else none
    | _ => none
  let backed := (of "ObjectTypeIsBackedByFederation").filterMap fun
    | [t, f] => if own.contains f then none else some t
    | _ => none
  ((backed ++ (of "ObjectTypeIsDeclaredOpenWorld").filterMap List.head? ++ firsts (of assumption) ["open"]).eraseDups).map
    (·.splitOn " ")

/-- The readings of the facts that say so, and the names of their fact types. -/
def sayOpen : List (String × String) :=
  [("Object Type is declared open-world", "ObjectTypeIsDeclaredOpenWorld"),
   ("Object Type has World Assumption", assumption),
   ("Object Type is backed by Federation", "ObjectTypeIsBackedByFederation"),
   ("Function is backed by Federation", "FunctionIsBackedByFederation"),
   ("Connector is backed by Federation", "ConnectorIsBackedByFederation"),
   ("Connector fetches with Fetcher", "ConnectorFetchesWithFetcher"),
   ("Function has Definition Origin", "FunctionHasDefinitionOrigin"),
   ("Fetcher has Definition Origin", "FetcherHasDefinitionOrigin")]

/-- The object types whose facts the store may lack, by the sentences. -/
def openSaid (objs : List Verbalization.Obj) : List Words :=
  openTypes (objs.filterMap fun
    | .fact r vs =>
      if r.mids.length ≤ 1 && [["Object", "Type"], ["Function"], ["Connector"], ["Fetcher"]].contains r.head then
        (sayOpen.lookup ((" ".intercalate r.words).replace " - " "-")).map fun k => (k, vs)
      else none
    | _ => none)

end Core.Unknown
