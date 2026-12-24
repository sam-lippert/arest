import KernelTable
import LambdaHost.Core.KernelRecipes

/-! Run with lake env lean --run tests/KernelCompilerPaths.lean after
building kernel-query. Compare answers, since equivalent joins need not
enumerate their pairs in the same order. -/
namespace KernelCompilerPaths
open Core Core.Join Core.KernelRecipes
open KernelTable (defs)

-- Independent reference kept out of the deployed compilation path.
private def positions (n : Nat) := V.q ((List.range n).map (fun i => V.n (i+1 : Nat))).toArray
private def pair (a b : Nat) := V.q #[.n (a+1 : Nat), .n (b+1 : Nat)]

/-- A repeated variable within a row compares two of its roles. Equating
all columns with a second copy of that row prevents different rows from
supplying different occurrences of the variable. -/
private def source (l : Leg) : V := Id.run do
  let mut q := V.s l.ft
  let mut repeats := #[]
  for (arg,i) in l.args.zipIdx do
    match arg with
    | .val s => q := .q #[.s "sel", q, .n (i+1 : Nat), .s s]
    | .var _ =>
      let j := l.args.idxOf arg
      if j < i then repeats := repeats.push (pair j i)
  if repeats.isEmpty then return q
  let same := (List.range l.args.length).map fun i => pair i i
  return .q #[.s "joinon", q, q, .q (same.toArray ++ repeats), positions l.args.length]

/-- Each leg joins on variables shared with earlier positive legs. A
negative leg subtracts only the earlier rows for which a witness exists.
Variables introduced by a negative leg cannot escape to the consequent. -/
def recipe (r : JRule) (ground : Option String := none) : Except String V := do
  let first :: rest := r.legs | throw "a source population is required"
  if first.neg then throw "the leading leg must supply a population"
  let alias := r.head ++ "#base"
  if r.legs.any (fun l => l.ft == alias || l.args.contains (.val alias)) || r.out.contains (.val alias) ||
      r.cmps.any (fun c => c.a == .val alias || c.b == .val alias) then
    throw "collision with the kernel's recursive head alias"
  let mut cols := first.args
  let mut q := source first
  for l in rest do
    let mut pairs := #[]
    for (arg,j) in l.args.zipIdx do
      if let .var _ := arg then
        if cols.contains arg then pairs := pairs.push (pair (cols.idxOf arg) j)
    if l.neg then
      let matched := V.q #[.s "joinon", q, source l, .q pairs, positions cols.length]
      q := .q #[.s "minus", q, matched]
    else
      cols := cols ++ l.args
      q := .q #[.s "joinon", q, source l, .q pairs, positions cols.length]
  q ← KernelPredicate.restrict q cols r.cmps
  let mut out := #[]
  for arg in r.out do
    unless cols.contains arg do
      match arg with
      | .var i => throw s!"unbound consequent variable {i}"
      | .val s =>
        cols := cols ++ [arg]
        if let some sourceName := ground then
          -- A recursive path may only project existing values. The
          -- lexical value of its declared step is already in the input.
          let values := V.q #[.s "sel", .s sourceName, .n 2, .s s]
          let singleton := V.q #[.s "proj", values, .q #[.n 2]]
          q := .q #[.s "joinon", q, singleton, .q #[], positions cols.length]
        else
          q := .q #[.s "pairwith", q, .s s]
    out := out.push (V.n (cols.idxOf arg + 1 : Nat))
  return .q #[.s "proj", q, .q out]

/-- Count the distinct *bindings* retained by the join. The fold returns
the numeral as text, as Agg.countF does. A constant group key for a global
count preserves the absence of a group on empty input, also in SQL. -/
def aggregate (a : Agg.ARule) : Except String V := do
  if a.op != .count then throw "a sum or a calculation needs matching typed arithmetic"
  unless a.nkey < a.jr.out.length && a.pos ≤ a.nkey do throw "invalid aggregate output"
  let src ← recipe a.jr
  let keys := (List.range a.nkey).map fun i => V.n (i+1 : Nat)
  let (rows,key) := match a.nkey with
    | 0 => (V.q #[.s "pairwith",src,.s ""], V.n (a.jr.out.length + 1 : Nat))
    | 1 => (src, V.n 1)
    | _ => (src, V.q (#[.s "CONS"] ++ keys.toArray))
  let count := V.q #[.s "count",rows,key,.s "text"]
  let folded := if a.nkey > 1 then V.q #[.s "flat",count] else count
  let result := V.n (max 1 a.nkey + 1 : Nat)
  let out := keys.take a.pos ++ result :: keys.drop a.pos
  return .q #[.s "proj",folded,.q out.toArray]

private def compareRows (head : String) (p want : List Fact) (old new : Except String V) : IO Unit := do
  let expected := want.eraseDups.map fun (_,vs) => V.q (vs.toArray.map V.s)
  for (name,path) in [("reference",old), ("kernel",new)] do
    let recipe ← IO.ofExcept path
    let cells := V.q #[.q #[.s "CELL",.s "state:fts",descriptors p],
      .q #[.s "CELL",.s "state:rpaths",.q #[.q #[.s head, .q #[recipe]]]]]
    let d ← IO.ofExcept (Mu.evPure defs givenFuel (.s "k:boot") cells)
    let arg := V.q #[.q #[.s head], .q #[.s "rows",d]]
    let .q rows ← IO.ofExcept (Mu.evPure defs givenFuel (.s "k:rho") arg)
      | throw (IO.userError s!"{name} produced no result for {head}")
    unless rows.toList.isPerm expected do
      throw (IO.userError s!"{name} {head} expected {repr want}, got {Mu.showV (.q rows)}")

private def check (r : JRule) (p : List Fact) (ground : Option String := none) : IO Unit :=
  compareRows r.head p (Join.derive p r) (recipe r ground) (compileRecipe defs r ground)

private def joins : IO Unit := do
  let r : JRule := ⟨"Visible", [.var 9,.var 5,.var 9,.val "ready"],
    [⟨"Seen",[.var 5,.var 2,.var 5,.val "1"],false⟩,
     ⟨"Bridge",[.var 2,.var 5,.var 9],false⟩,
     ⟨"Closed",[.var 9,.var 6,.var 6],true⟩],[]⟩
  let p : List Fact := [
    ("Seen",["a","b","a","1"]),("Seen",["a","d","x","1"]),("Seen",["c","b","c","0"]),
    ("Bridge",["b","a","ok"]),("Bridge",["b","a","no"]),("Bridge",["d","a","wrong"]),
    ("Bridge",["b","c","wrong"]),("Closed",["ok","x","y"]),("Closed",["no","x","x"])]
  check r p
  check r ((Bootstrap.lexical,["bound","ready"]) :: p.reverse) (some Bootstrap.lexical)
  let disjoint := { r with legs := r.legs ++ [⟨"Pause",[.var 7],true⟩] }
  check disjoint p
  check disjoint (("Pause",["any"]) :: p)
  for bad in [{r with out := [.var 6]}, {r with cmps := [⟨.lt,.var 6,.val "3"⟩]}] do
    for result in [recipe bad, compileRecipe defs bad] do
      if let .ok _ := result then throw (IO.userError "negative variable escaped")

private def comparisons : IO Unit := do
  let r : JRule := ⟨"Within", [.var 3],
    [⟨"Value",[.var 3,.var 0],false⟩],
    [⟨.le,.val "2",.var 3⟩,⟨.gt,.var 3,.var 0⟩,
     ⟨.ge,.val "123456789012345678",.var 3⟩,⟨.lt,.var 0,.val "10"⟩]⟩
  check r [("Value",["123456789012345678","9"]),("Value",["1234567890123456789","9"]),
    ("Value",["2","1"]),("Value",["2","2"]),("Value",["12","10"]),("Value",["1","0"])]

private def counts : IO Unit := do
  let args := [Arg.var 5,.var 0,.var 9]
  let r : JRule := ⟨"Count",args,[⟨"Seen",args,false⟩],[]⟩
  let p : List Fact := [("Seen",["01","a","x"]),("Seen",["01","a","x"]),
    ("Seen",["01","a","y"]),("Seen",["1","b","x"]),("Seen",["1","c","y"])]
  for n in [:3] do
    for pos in [:(n+1)] do
      let a : Agg.ARule := ⟨r.head,r,n,pos,.count⟩
      for input in [p,[]] do
        compareRows a.head input (a.derive input) (aggregate a) (compileAggregate defs a)

def run : IO Unit := do
  joins
  comparisons
  counts
  IO.println "Both compilers agree with the specification on joins, denials, literals, comparisons and counts."

end KernelCompilerPaths

def main : IO Unit := KernelCompilerPaths.run
