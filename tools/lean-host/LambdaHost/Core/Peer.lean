import LambdaHost.Core.Readings
/-!
An app that reads another AREST app (federation.md, REST Dialect 'arest'). The two share their readings, and an app
serves a thing's facts by the names of their fact types, so where a fact stands in the page follows from its reading and
no sentence has to say it. What is read is what the readings mark as given elsewhere: a fact type marked * or +, or
either with its fact kept, that no rule here gives.
-/
namespace Core.Peer
open Verbalization (BReading)

/-- The dialect of an app's own pages. -/
def dialect : String := "arest"

/-- The object types that another AREST app holds. -/
def types (objs : List Verbalization.Obj) : List String :=
  let said (k : String) := objs.filterMap fun
    | .fact r vs => if " ".intercalate r.words == k then some vs else none
    | _ => none
  let peers := (said "Federation speaks REST Dialect").filterMap fun
    | [f, d] => if d == dialect then some f else none
    | _ => none
  if peers.isEmpty then [] else (said "Object Type is backed by Federation").filterMap fun
    | [t, f] => if peers.contains f then some t else none
    | _ => none

/-- The sentences left to the reader's understanding: for each fact type of such an object type that is marked, that no
rule gives (ruled) and that no sentence places, the field it is federated at, which is its name (key). A page states a
thing's own facts, so those are fact types of one or two roles whose first the thing plays. -/
def fields (objs : List Verbalization.Obj) (key : BReading → Option String) (ruled : List BReading) : List Verbalization.Obj :=
  let ts := types objs
  if ts.isEmpty then [] else
    let placed := objs.filterMap fun
      | .fact r (t :: _) => if r == federatedReading then some t else none
      | _ => none
    let marked := (objs.filterMap fun
      | .factType r true | .readings r _ true => some r
      | _ => none).eraseDups
    (marked.filter fun r => r.mids.length ≤ 1 && ts.contains (" ".intercalate r.head) && !ruled.contains r &&
        !placed.contains (quoted r)).filterMap fun r =>
      (key r).map fun k => Verbalization.Obj.fact federatedReading [quoted r, k]

/-- Without an object type that another app holds, nothing is added. -/
theorem fields_none {objs : List Verbalization.Obj} (h : types objs = []) (key : BReading → Option String) (ruled : List BReading) :
    fields objs key ruled = [] := by
  simp [fields, h]

end Core.Peer
