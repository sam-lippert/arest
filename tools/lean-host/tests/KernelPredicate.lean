import KernelTable
import LambdaHost.Core.KernelPredicate
import LambdaHost.Core.Tables
import LambdaHost.Mu

/-! Run with lake env lean --run tests/KernelPredicate.lean after building
kernel-query. Compare actual rule dispatch against the join specification. -/
namespace PredicateTest
open Core Core.Join

private def pairs : List (String × String) :=
  let scalar := String.singleton (Char.ofNat 0x10000)
  let xs := [
    ("2","10"), ("-10.0","-9.5"), ("-0.0","0"), ("-0.00000000000000001","0"),
    ("01","1"), ("999999999999999999","999999999999999998"),
    ("-999999999999999999","-999999999999999998"),
    ("0.00000000000000001","999999999999999999"),
    ("0.12345678901234567","0.12345678901234568"),
    ("1234567890123456789","2"), ("0000000000000000009","2"),
    ("-9223372036854775808","-99"), ("+2","1"), ("0.5",".6"), ("3.","10"),
    ("a\uE000","a" ++ scalar), ("\uFFFF",scalar), ("abc","abcd"), ("","x")]
  xs ++ xs.map Prod.swap

private def check (cmps : List Comp) : IO Unit := do
  let args := [Arg.var 5, .var 3]
  let r : JRule := ⟨"Kept",args,[⟨"Seen",args,false⟩],cmps⟩
  let p := pairs.map fun (a,b) => ("Seen",[a,b])
  let expected := (Join.derive p r).map fun (_,vs) => V.q (vs.toArray.map V.s)
  let path ← IO.ofExcept (KernelPredicate.restrict (.s "Seen") args cmps)
  let rows := p.toArray.map fun (_,vs) => V.q (vs.toArray.map V.s)
  let carrier := V.q #[
    .q #[.s "CELL",.s "state:fts",.q #[.q #[.s "Seen",.q #[],.q #[],.q #[],.q rows]]],
    .q #[.s "CELL",.s "state:rpaths",.q #[.q #[.s r.head,.q #[path]]]]]
  let d ← IO.ofExcept (Mu.evPure KernelTable.defs givenFuel (.s "k:boot") carrier)
  let arg := V.q #[.q #[.s r.head],.q #[.s "rows",d]]
  let .q actual ← IO.ofExcept (Mu.evPure KernelTable.defs givenFuel (.s "k:rho") arg)
    | throw (IO.userError "missing comparison result")
  unless !expected.isEmpty && actual.toList.isPerm expected do
    throw (IO.userError s!"{repr cmps} expected {Mu.showV (.q expected.toArray)}, got {Mu.showV (.q actual)}")

def run : IO Unit := do
  for op in [Op.lt,.le,.gt,.ge,.eq,.ne] do check [⟨op,.var 5,.var 3⟩]
  check [⟨.le,.val "-9.5",.var 5⟩,⟨.gt,.val "2.0",.var 5⟩]
  if let .ok _ := KernelPredicate.restrict (.s "Seen") [.var 1] [⟨.lt,.var 1,.var 2⟩] then
    throw (IO.userError "unbound variable passed comparison")
  IO.println s!"All four orders and a constant range agree with Join.derive on {pairs.length} pairs."

end PredicateTest

def main : IO Unit := PredicateTest.run
