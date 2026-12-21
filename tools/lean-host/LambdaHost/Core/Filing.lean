import LambdaHost.Core.Serve

namespace Core.Serve
open Verbalization

/-- The player itself, followed by its supertypes in breadth-first order.
Shared ancestors are visited once, including in a cyclic declaration. -/
def ancestors (sps : List (Words × Words)) (n : Words) : List Words := Id.run do
  let mut out : List Words := [n]
  let mut frontier : List Words := [n]
  for _ in [0:sps.length + 1] do
    let next := (frontier.flatMap fun x => sps.filterMap fun p => if p.1 == x then some p.2 else none).eraseDups
      |>.filter (!out.contains ·)
    if next.isEmpty then break
    out := out ++ next
    frontier := next
  return out

/-- File mapped roles under their declared players and supertypes when the
store holds the binary instance-of relation. Only independent value types
have identifiers of their own. Role positions are counted from one. -/
def filing (ik : Option String) (fts : List (String × List Words)) (P : List (String × Nat))
    (sps : List (Words × Words)) (valueTypes independent : List Words) : Filing :=
  match ik with
  | some ikk =>
    if P.contains (ikk, 2) then
      fts.filterMap fun x =>
        if x.1 == ikk || !P.any (·.1 == x.1) then none
        else
          let rs := (x.2.mapIdx fun i n => (i, n)).filterMap fun (i, n) =>
            if valueTypes.contains n && !independent.contains n then none
            else some (i + 1, (ancestors sps n).map (" ".intercalate ·))
          if rs.isEmpty then none else some (x.1, rs)
    else []
  | none => []

end Core.Serve
