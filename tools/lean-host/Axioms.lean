/-
What the proofs rest on, asked of Lean. Every constant LambdaHost's modules declare (theorems, definitions, instances,
private and auxiliary ones too) is checked for the axioms it uses (Lean.collectAxioms, as `#print axioms` reports
them). It may rest on Lean's three standard axioms, propext, Quot.sound and Classical.choice; anything else is a hole:
sorryAx, which a `sorry` or an elaboration error leaves, or an axiom a module declares itself. It asks the
environment the proofs were checked in rather than the sources' words, which a name containing sorry would trip and a
hole spelled otherwise would pass. An `example` is checked and then dropped, so it is not in the
environment; the runner keeps a source scan for `sorry` beside this, which covers it.

The theorems counted are those written in the source, the ones with a declaration range: the equation and constructor
lemmas Lean generates are checked for holes but not counted, so the count is what the paper's statements number.

  lake exe proof-axioms        prints `theorems <n> holes <k>`, then each constant with a hole and what it rests on;
                               exits 1 where there is a hole
  lake exe proof-axioms <theorem>...  for each name given (dotted, with no «» escapes), `held <name>` where it is a
                               theorem written in LambdaHost's source resting on the standard axioms alone, else
                               `not held <name>: <why>`; exits 1 unless every one is held.
                               This is the check a Task's Proof of kind 'lean-theorem' is recorded by.
  lake exe proof-axioms --root <theorem>...  the theorems the named roots rest on, followed through every constant
                               their statements and proofs use: per module of LambdaHost, how many of its written
                               theorems a root uses and how many it does not, then each theorem no root uses. A
                               theorem outside every root's closure proves nothing the roots claim; this is the list a
                               consolidation works down. Of those, each that no constant uses at all is listed again
                               as a `top`: the theorems the unused ones hang from, each one a root's statement can take
                               as a conjunct, which brings what it uses into the closure with it. A theorem a tool
                               applies without naming it in a term, a `csimp` lemma the compiler applies or a `simp`
                               lemma proved by `rfl` that `simp` applies by unfolding, is listed as a `tool` instead
                               where its module is one the roots' modules import: no term names it, and it is no
                               root's to state. One outside those modules serves only theorems no root uses, and is
                               listed as unused alone.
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

/-- The constants a constant's statement and value name. -/
def uses (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++
    (match ci with
     | .thmInfo t => t.value.getUsedConstants
     | .defnInfo d => d.value.getUsedConstants
     | .opaqueInfo o => o.value.getUsedConstants
     | _ => #[])

/-- The constants of LambdaHost a constant's statement and value use, followed to every constant they use in turn. -/
def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut work := roots
  while !work.isEmpty do
    match work with
    | [] => break
    | n :: rest =>
      work := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        for u in uses ci do
          if ofHost env u && !seen.contains u then work := u :: work
        -- an inductive's constructors are used through it (a structure's projections are constants of their own,
        -- in the closure where a statement or proof names them)
        match ci with
        | .inductInfo i => for c in i.ctors do if !seen.contains c then work := c :: work
        | _ => pure ()
      | none => pure ()
  return seen

/-- The module a constant is declared in. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The modules the given modules import, followed through every import in turn, with themselves. -/
def importClosure (env : Environment) (ms : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut work := ms
  while !work.isEmpty do
    match work with
    | [] => break
    | m :: rest =>
      work := rest
      if seen.contains m then continue
      seen := seen.insert m
      match env.getModuleIdx? m with
      | some i => for imp in env.header.moduleData[i.toNat]!.imports do work := imp.module :: work
      | none => pure ()
  return seen

/-- Whether a theorem is one a tool applies without naming it in a term: a `csimp` lemma, or a `simp` lemma proved by
`rfl`. -/
def tool (n : Name) : CoreM Bool := do
  if (Compiler.CSimp.ext.getState (← getEnv)).thmNames.contains n then return true
  if !(← Meta.isRflTheorem n) then return false
  return (← Meta.getSimpTheorems).isLemma (.decl n)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- the extensions' imported state, which says which theorems are simp and csimp lemmas; LambdaHost's initializers
  -- only make references and its DEF table
  enableInitializersExecution
  let env ← importModules #[{ module := `LambdaHost }] {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<proof-axioms>", fileMap := default }
  let st : Core.State := { env }
  if args.head? == some "--root" then
    let roots := args.tail.map String.toName
    for r in roots do
      if (env.find? r).isNone then IO.println s!"no such constant {r}"; return 1
    let used := closure env roots
    let host := env.constants.fold (init := #[]) fun acc n _ => if ofHost env n then acc.push n else acc
    let theorems := host.filter fun n =>
      match env.find? n with
      | some (.thmInfo _) => written env n
      | _ => false
    let mods := (theorems.map (moduleOf env)).toList.eraseDups.toArray.qsort (·.toString < ·.toString)
    let inside := theorems.filter used.contains
    IO.println s!"roots {roots} use {inside.size} of {theorems.size} theorems"
    for m in mods do
      let ts := theorems.filter (moduleOf env · == m)
      let u := ts.filter used.contains
      IO.println s!"  {m}: {u.size} used, {ts.size - u.size} not"
    for m in mods do
      let outside := (theorems.filter fun n => moduleOf env n == m && !used.contains n).qsort (·.toString < ·.toString)
      for n in outside do IO.println s!"unused {m} {n}"
    -- what any constant of LambdaHost names, other than itself
    let named : NameSet := host.foldl (init := {}) fun acc n =>
      match env.find? n with
      | some ci => (uses ci).foldl (init := acc) fun a u => if u == n then a else a.insert u
      | none => acc
    let unnamed := theorems.filter fun n => !used.contains n && !named.contains n
    let reach := importClosure env (roots.map (moduleOf env))
    let mut tops := #[]
    let mut tools := #[]
    for n in unnamed do
      let (t, _) ← (tool n).toIO ctx st
      if !t then tops := tops.push n
      else if reach.contains (moduleOf env n) then tools := tools.push n
    IO.println s!"tops {tops.size}"
    for m in mods do
      for n in (tops.filter (moduleOf env · == m)).qsort (·.toString < ·.toString) do IO.println s!"top {m} {n}"
    IO.println s!"tools {tools.size}"
    for m in mods do
      for n in (tools.filter (moduleOf env · == m)).qsort (·.toString < ·.toString) do IO.println s!"tool {m} {n}"
    return 0
  if !args.isEmpty then
    let mut all := true
    for s in args do
      let n := s.toName
      match env.find? n with
      | some (.thmInfo _) =>
        if !ofHost env n then
          IO.println s!"not held {s}: not a theorem of LambdaHost"; all := false
        else if !written env n then
          IO.println s!"not held {s}: a lemma Lean generated, not a theorem written in the source"; all := false
        else
          let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx st
          let bad := ax.filter (fun a => !standard.contains a)
          if bad.isEmpty then IO.println s!"held {s}"
          else IO.println s!"not held {s}: rests on {bad.toList}"; all := false
      | some _ => IO.println s!"not held {s}: not a theorem"; all := false
      | none => IO.println s!"not held {s}: no such constant"; all := false
    return (if all then 0 else 1)
  let host := env.constants.fold (init := #[]) fun acc n _ => if ofHost env n then acc.push n else acc
  let theorems := host.filter fun n =>
    match env.find? n with
    | some (.thmInfo _) => written env n
    | _ => false
  let mut holes : Array (Name × Array Name) := #[]
  for n in host do
    let (ax, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx st
    let bad := ax.filter (fun a => !standard.contains a)
    if !bad.isEmpty then holes := holes.push (n, bad)
  IO.println s!"theorems {theorems.size} holes {holes.size}"
  for (n, bad) in holes do
    IO.println s!"{n}: {bad.toList}"
  return (if holes.isEmpty then 0 else 1)
