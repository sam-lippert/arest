/-
What the proofs rest on, asked of Lean. Every constant LambdaHost's modules declare (theorems, definitions, instances,
private and auxiliary ones too) is checked for the axioms it uses (Lean.collectAxioms, as `#print axioms` reports
them). It may rest on Lean's three standard axioms, propext, Quot.sound and Classical.choice; anything else is a hole:
sorryAx, which a `sorry` or an elaboration error leaves, or an axiom a module declares itself. The runner read the
sources for the words sorry and admit, which a name containing them tripped and a hole spelled otherwise passed; this
asks the environment the proofs were checked in. An `example` is checked and then dropped, so it is not in the
environment; the runner keeps a source scan for `sorry` beside this, which covers it.

The theorems counted are those written in the source, the ones with a declaration range: the equation and constructor
lemmas Lean generates are checked for holes but not counted, so the count is what the paper's statements number.

  lake exe proof-axioms        prints `theorems <n> holes <k>`, then each constant with a hole and what it rests on;
                               exits 1 where there is a hole
-/
import Lean
open Lean

/-- The axioms a proof may rest on. -/
def standard : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Whether a declaration is one of LambdaHost's: declared in a module under it. -/
def ofHost (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`LambdaHost).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => false

/-- Whether a theorem was written in the source: it has a declaration range, which generated lemmas do not. -/
def written (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? env n).isSome

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LambdaHost }] {} (trustLevel := 1024)
  let host := env.constants.fold (init := #[]) fun acc n _ => if ofHost env n then acc.push n else acc
  let theorems := host.filter fun n =>
    match env.find? n with
    | some (.thmInfo _) => written env n
    | _ => false
  let ctx : Core.Context := { fileName := "<proof-axioms>", fileMap := default }
  let st : Core.State := { env }
  let mut holes : Array (Name × Array Name) := #[]
  for n in host do
    let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx st
    let bad := ax.filter (fun a => !standard.contains a)
    if !bad.isEmpty then holes := holes.push (n, bad)
  IO.println s!"theorems {theorems.size} holes {holes.size}"
  for (n, bad) in holes do
    IO.println s!"{n}: {bad.toList}"
  return (if holes.isEmpty then 0 else 1)
