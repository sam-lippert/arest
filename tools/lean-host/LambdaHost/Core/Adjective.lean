import LambdaHost.Core.Bounds
/-!
A BOUND ADJECTIVE AFTER A QUANTIFIER. `Patient has systolic- Pressure` binds systolic to its second role (Halpin's
hyphen), and a sentence says that role's player as `some systolic Pressure`. The parser reads a quantifier before a noun,
so the adjective is moved before the quantifier, `has systolic some Pressure`, where it is the predicate's text that the
declared reading binds (moved). Two roles that one object type plays under two adjectives are told apart by a number:
`some systolic Pressure` and `some diastolic Pressure` are `some Pressure1` and `some Pressure2`. So a comparison says
which it means by the adjective alone, which is no part of any predicate there: `that systolic Pressure exceeds that
diastolic Pressure` is `that Pressure1 exceeds that Pressure2`.
-/
namespace Core.Adjective
open Core.Wording (Item)
open Verbalization (Words)

/-- The phrases that say which instances a clause is about, the longer before those they start with. -/
def quantifiers : List Words :=
  [["at", "most", "one"], ["at", "least", "one"], ["more", "than", "one"], ["exactly", "one"], ["the", "same"], ["some"],
    ["that"], ["each"], ["any"], ["no"], ["an"], ["a"], ["what"]]

/-- The words that open items, their case aside, and what follows them. -/
def opens (ws : Words) (is : List Item) : Option (List Item) := Counts.after ws is

/-- An adjective that opens items, said with its hyphen or without, and what follows it. -/
def adjective (adj : Words) (is : List Item) : Option (List Item) :=
  (Wording.after (adj.map .w) is).orElse fun _ => match adj with
    | w :: ws => Wording.after (((w ++ "-") :: ws).map .w) is
    | [] => none

/-- An object type's noun that opens items, the number after it, and what follows. -/
def noun (n : Words) (is : List Item) : Option (String × List Item) :=
  let words := (is.take n.length).filterMap fun | .w s => some s | _ => none
  if n.isEmpty || words.length != n.length then none else
    let (stem, k) := Wording.unnumbered (words.getLastD "")
    if words == n then some ("", is.drop n.length)
    else if words.dropLast ++ [stem] == n then some (k, is.drop n.length)
    else none

/-- A mention of a role that binds an adjective: its quantifier, the adjective, the noun and the number after it. -/
structure Mention where
  quantifier : Words
  adjective : Words
  noun : Words
  number : String
deriving DecidableEq, Repr

/-- The mention that opens items, where one does, and what follows it. -/
def mention (bound : List (Words × Words)) (is : List Item) : Option (Mention × List Item) :=
  (quantifiers ++ [[]]).findSome? fun (q : Words) => do
    let rest ← if q.isEmpty then some is else opens q is
    bound.findSome? fun ((a, n) : Words × Words) => do
      let rest ← adjective a rest
      let (k, rest) ← noun n rest
      some (⟨q, a, n, k⟩, rest)

/-- Items as the mentions among them and the items between. -/
def parts (bound : List (Words × Words)) : Nat → List Item → List (Item ⊕ Mention)
  | 0, is => is.map .inl
  | _, [] => []
  | n + 1, i :: is => match mention bound (i :: is) with
    | some (m, rest) => .inr m :: parts bound n rest
    | none => .inl i :: parts bound n is

/-- Whether nothing stands before a clause's subject: a clause opens, or a comparison was said. -/
def alone (before : List Item) : Bool :=
  match before.getLast? with
  | none => true
  | some (.w s) => ["and", "or", "if", "iff", "then", "that", "where"].contains s.toLower ||
      (List.range 8).any fun k => k != 0 && k ≤ before.length &&
        (Join.cmpVerb ((before.drop (before.length - k)).filterMap fun | .w s => some s | _ => none)).isSome
  | some (.p _) => true
  | _ => false

/-- The number that a mention is said with: its own, or where its object type is mentioned under more than one adjective,
the place of its adjective among them. -/
def numberOf (ms : List Mention) (m : Mention) : String :=
  let adjs := ((ms.filter (·.noun == m.noun)).map (·.adjective)).eraseDups
  if m.number != "" || adjs.length < 2 then m.number else toString (adjs.idxOf m.adjective + 1)

/-- Parts as items, each mention with its adjective before its quantifier, or none where it opens a clause. -/
def said (ms : List Mention) (before : List Item) : List (Item ⊕ Mention) → List Item
  | [] => before
  | .inl i :: ps => said ms (before ++ [i]) ps
  | .inr m :: ps =>
    let it := m.quantifier ++ m.noun.dropLast ++ [m.noun.getLastD "" ++ numberOf ms m]
    said ms (before ++ ((if alone before then it else m.adjective ++ it).map .w)) ps

/-- A sentence with its bound adjectives before their quantifiers, where it mentions one so. -/
def moved (bound : List (Words × Words)) (is : List Item) : Option (List Item) :=
  if bound.isEmpty then none else
    let ps := parts bound is.length is
    let out := said (ps.filterMap fun | .inr m => some m | _ => none) [] ps
    if out == is then none else some out

section
private def items (s : String) : List Item := (s.splitOn " ").map .w
private def pressures : List (Words × Words) := [(["systolic"], ["Pressure"]), (["diastolic"], ["Pressure"])]

#guard moved pressures (items "each Patient has some systolic Pressure") ==
  some (items "each Patient has systolic some Pressure")
#guard moved pressures (items "If some Patient has some systolic Pressure then that Patient has some diastolic- Pressure")
  == some (items "If some Patient has systolic some Pressure1 then that Patient has diastolic some Pressure2")
#guard moved pressures (items ("It is impossible that some Patient has some systolic Pressure and that Patient has some " ++
    "diastolic Pressure and that systolic Pressure is less than that diastolic Pressure")) ==
  some (items ("It is impossible that some Patient has systolic some Pressure1 and that Patient has diastolic some " ++
    "Pressure2 and that Pressure1 is less than that Pressure2"))
#guard (moved pressures (items "some Patient has some Pressure")).isNone
#guard (moved pressures (items "Patient has systolic Pressure")).isNone
#guard (moved [] (items "some Patient has some systolic Pressure")).isNone
end

end Core.Adjective
