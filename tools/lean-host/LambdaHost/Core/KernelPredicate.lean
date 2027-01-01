import LambdaHost.Core.JoinCore
import LambdaHost.Syntax

/-!
Compile a comparison as a restriction of the assignments produced by
the positive legs of a join. A quoted argument stays a constant function
on those assignments. No extra column or value enters the output.
-/
namespace Core.KernelPredicate
open Join

private def operand (cols : List Arg) : Arg → Except String V
  | .val s => pure (.q #[.s "CONST",.s s])
  | .var i =>
    if cols.contains (.var i) then pure (.n (cols.idxOf (.var i) + 1 : Nat))
    else throw s!"unbound comparison variable {i}"

/-- Use the kernel's strict and inclusive value ordering on text rows.
Swapping operands handles both directions without copying the source. Equal is
at most in both directions, and not equal the rows equal leaves out. -/
def restrict (q : V) (cols : List Arg) (cmps : List Comp) : Except String V := do
  let mut src := q
  for c in cmps do
    let a ← operand cols c.a
    let b ← operand cols c.b
    let byValue (x y : V) (tag : String) := V.q #[.s "cmp",src,x,y,.s tag]
    let equal := V.q #[.s "cmp",byValue a b "value-le",b,a,.s "value-le"]
    if c.op == .typed || c.op == .untyped then throw "no restriction of rows asks a value's data type"
    src := match c.op with
      | .lt => byValue a b "value"
      | .gt => byValue b a "value"
      | .le => byValue a b "value-le"
      | .ge => byValue b a "value-le"
      | .eq | .same => equal
      | .ne | .other => .q #[.s "minus",src,equal]
      | .typed | .untyped => src
  return src

end Core.KernelPredicate
