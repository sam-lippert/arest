import Arest.Native
import Ast.Base
/-! What the functions of objects and relations are that a host has of its own, over those of atoms and sequences. -/
namespace Ast.Native
open Arest.Native (Cell)

def names : List (Cell Ob) → List Arest.Atom
  | [] => []
  | c :: s => c.name :: names s
/-- Whether a row has these values in these columns. -/
def agrees : List Nat → List Ob → Ob → Bool
  | c :: cs, v :: vs, x => if Ob.same (x.part c) v then agrees cs vs x else false
  | _, _, _ => true
/-- The names of the cells whose contents agree. -/
def places (cs : List Nat) (vs : List Ob) : List (Cell Ob) → List Arest.Atom
  | [] => []
  | c :: s => if agrees cs vs c.contents then c.name :: places cs vs s else places cs vs s
def distl (y : Ob) : List Ob → List Ob
  | [] => []
  | x :: xs => Ob.ofList [y, x] :: distl y xs

end Ast.Native
