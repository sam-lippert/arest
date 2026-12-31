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
                               their statements and proofs use, and through each theorem no term names that the
                               source of a used declaration of its own module names: a mutual block's theorems call
                               one another through the recursor, and `simp` applies a lemma proved by `rfl` by
                               unfolding it, so neither use is in the term. Per module of LambdaHost, how many of its
                               written theorems a root uses and how many it does not, then each theorem no root uses. A
                               theorem outside every root's closure proves nothing the roots claim; this is the list a
                               consolidation works down. Of those, each that no constant uses at all is listed again
                               as a `top`: the theorems the unused ones hang from, each one a root's statement can take
                               as a conjunct, which brings what it uses into the closure with it. A theorem a tool
                               applies without naming it in a term, a `csimp` lemma the compiler applies or a `simp`
                               lemma proved by `rfl` that `simp` applies by unfolding, is listed as a `tool` instead
                               where its module is one the roots' modules import: no term names it, and it is no
                               root's to state. One outside those modules serves only theorems no root uses, and is
                               listed as unused alone.
  lake exe proof-axioms --inspect-readings Core.app_from_facts
                               JSON Lines inventory of the written statements in the same closure as --root.
                               The elaborated types retain the arguments of named constants. This is a syntax
                               inventory. Whether an expression matches a verbalization pattern depends on the
                               structure of the expression and its roles, not a count of constant names.
  lake exe proof-axioms --late the definitions that readings-census runs in their plain form though a `csimp` lemma of
                               LambdaHost's or of the census's gives a faster one, proved equal: the lemma stands after
                               the use, where the compiler does not know it yet. Each with who uses it and the lemma;
                               exits 1 where there is one. What is run is read of the compiled code (Lean.IR), so a
                               definition that only a statement names is none of them. It reads the census's modules, so
                               `lake build readings-census` comes first.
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

/-- Whether a character is one an identifier is spelled with, its dots included. -/
def idChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '!' || c == '?'

/-- The identifiers a source names, its comments and string literals left out. -/
def idents (s : String) : Array String := Id.run do
  let a := s.toList.toArray
  let mut out : Array String := #[]
  let mut cur : List Char := []
  let mut depth := 0
  let mut line := false
  let mut str := false
  let mut i := 0
  while i < a.size do
    let c := a[i]!
    let d := a.getD (i + 1) ' '
    let mut skip := 1
    let mut keep := false
    if line then
      line := c != '\n'
    else if depth > 0 then
      if c == '/' && d == '-' then
        depth := depth + 1
        skip := 2
      else if c == '-' && d == '/' then
        depth := depth - 1
        skip := 2
    else if str then
      if c == '\\' then
        skip := 2
      else if c == '"' then
        str := false
    else if c == '-' && d == '-' then
      line := true
      skip := 2
    else if c == '/' && d == '-' then
      depth := 1
      skip := 2
    else if c == '"' then
      str := true
    else
      keep := idChar c
    if keep then
      cur := c :: cur
    else if !cur.isEmpty then
      out := out.push (String.ofList cur.reverse)
      cur := []
    i := i + skip
  if !cur.isEmpty then out := out.push (String.ofList cur.reverse)
  return out

/-- A dotted identifier's prefixes at its dots, and the whole: `a.b.c` gives `a`, `a.b` and `a.b.c`. -/
def dotPrefixes (t : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur : List Char := []
  for c in t.toList do
    if c == '.' then out := out.push (String.ofList cur.reverse)
    cur := c :: cur
  return out.push t

/-- The roots' closure, with each theorem no term names that the source of a used declaration of its own module
names (read from the module's file under the directory the report runs in), and what that theorem uses in turn, to a
fixed point: a mutual block's theorems call one another through the recursor, and `simp` applies a lemma proved by
`rfl` by unfolding it, so neither use is in the term. A name counts by any dotted suffix of it, as `open` and
`namespace` let a source spell it. -/
def closureBySource (env : Environment) (roots : List Name) (host theorems : Array Name) : IO NameSet := do
  let mut found := roots
  let mut used := closure env found
  let mut scanned : NameSet := {}
  let mut files : Std.HashMap Name (Array String) := {}
  repeat
    let mut byTok : Std.HashMap String (Array Name) := {}
    for c in theorems do
      if !used.contains c then
        let cs := c.components.map (·.toString)
        for k in List.range cs.length do
          let s := String.intercalate "." (cs.drop k)
          byTok := byTok.insert s ((byTok.getD s #[]).push c)
    let mut more : Array Name := #[]
    for n in host do
      if !used.contains n || scanned.contains n then continue
      scanned := scanned.insert n
      let some r := declRangeExt.find? env n | continue
      let m := moduleOf env n
      let ls ← match files[m]? with
        | some ls => pure ls
        | none => do
          let p := modToFilePath "." m "lean"
          let ls ← if (← p.pathExists) then IO.FS.lines p else pure #[]
          files := files.insert m ls
          pure ls
      let text := String.intercalate "\n" (ls.extract (r.range.pos.line - 1) r.range.endPos.line).toList
      for t in idents text do
        for s in dotPrefixes t do
          for c in byTok.getD s #[] do
            if c != n && moduleOf env c == m && !more.contains c then more := more.push c
    if more.isEmpty then break
    found := found ++ more.toList
    used := closure env found
  return used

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

namespace Late

open Lean.IR in
/-- The functions that a compiled body calls or hands on. -/
partial def calls (body : FnBody) (acc : NameSet) : NameSet :=
  match body with
  | .vdecl _ _ (.fap f _) b | .vdecl _ _ (.pap f _) b => calls b (acc.insert f)
  | .jdecl _ _ v b => calls b (calls v acc)
  | .case _ _ _ alts => alts.foldl (fun acc alt => calls alt.body acc) acc
  | b => if b.isTerminal then acc else calls b.body acc

/-- The definition that a compiled function is of: itself, or the one that the compiler made it from. -/
def origin (n : Name) : Name :=
  let own := n.components.takeWhile fun c => !(c.toString.startsWith "_") || c == `_private
  own.foldl (·.append ·) .anonymous

/-- The definition whose code a compiled function belongs to: the one it is of, or, for one that the compiler wrote for
the arguments of a use, the definition with the use. -/
def user (n : Name) : Name :=
  let rec last : List Name → List Name → List Name
    | kept, [] => kept
    | kept, c :: cs => last (if c == `_at_ then cs else kept) cs
  let cs := n.components
  origin ((last cs cs).takeWhile (fun c => !c.toString.startsWith "spec_") |>.foldl (·.append ·) .anonymous)

/-- Whether a lemma stands where a definition could use it: before it in its module, or in a module that its module
imports. -/
def known (env : Environment) (lemma_ user : Name) : Bool :=
  let (m, u) := (moduleOf env lemma_, moduleOf env user)
  if m != u then (importClosure env [u]).contains m else
    match declRangeExt.find? env lemma_, declRangeExt.find? env user with
    | some a, some b => a.range.pos.line < b.range.pos.line
    | _, _ => true

/-- What the program under a root runs in its plain form though a lemma of these modules gives a faster one: the user,
the definition and the lemma. A faster form can use the plain one where it does no better, and stands in its user's code
where the compiler puts it there: neither is such a case, so a lemma that its user knows is left out. -/
def uses (env : Environment) (root : Name) (ours : Name → Bool) : Array (Name × Name × Name) := Id.run do
  let faster := (Compiler.CSimp.ext.getState env).map.fold (init := ({} : NameMap (Name × Name))) fun acc f e =>
    if ours e.thmName then acc.insert f (e.toDeclName, e.thmName) else acc
  let mut seen : NameSet := NameSet.empty.insert root
  let mut work := #[root]
  let mut found := #[]
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    let some (.fdecl (body := body) ..) := IR.findEnvDecl env n | continue
    for f in calls body {} do
      if let some (fast, lemma_) := faster.find? (origin f) then
        if user n == fast then continue
        if user n != origin f && !known env lemma_ (user n) then found := found.push (user n, origin f, lemma_)
      if !seen.contains f then
        seen := seen.insert f
        work := work.push f
  return found.toList.eraseDups.toArray

end Late

namespace ReadingInspection

/-- Recognize logical structure only. Even membership and arithmetic have implicit parameters
and instances that a faithful interpretation must account for. -/
def logical (n : Name) : Bool :=
  [``And, ``Or, ``Iff, ``Not, ``Exists, ``Eq, ``HEq, ``Ne, ``True, ``False].contains n

/-- The head after the outer binders. The full type below retains all the premises. -/
partial def conclusion (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .forallE _ _ b _ | .letE _ _ _ b _ => conclusion b
  | .const n _ => n.toString
  | .bvar i => s!"bound[{i}]"
  | .proj n i _ => s!"{n}.{i}"
  | _ => "expression"

/-- Compact prefix trees. Bound indices count outwards from zero. An application contains
its head followed by its argument array in order, including type arguments and instances.
A projection and an application through a variable or lambda need interpretations too.
Only elaborator metadata is discarded. Definitions in a statement stay named. -/
partial def tree : Expr → Json
  | .mdata _ e => tree e
  | .forallE n d b bi => .arr #["forall", toJson n, toJson (reprStr bi), tree d, tree b]
  | .lam n d b bi => .arr #["lambda", toJson n, toJson (reprStr bi), tree d, tree b]
  | .letE n d v b _ => .arr #["let", toJson n, tree d, tree v, tree b]
  | .sort u => .arr #["sort", toJson (toString u)]
  | .lit (.natVal n) => .arr #["nat", toJson n]
  | .lit (.strVal s) => .arr #["string", toJson s]
  | .bvar i => .arr #["bound", toJson i]
  | .fvar v => .arr #["free", toJson v.name]
  | .mvar v => .arr #["meta", toJson v.name]
  | .const n us => .arr #[if logical n then "logic" else "constant", toJson n, toJson (us.map toString)]
  | .proj n i e => .arr #["projection", toJson n, toJson i, tree e]
  | e@(.app ..) =>
    let f := e.getAppFn.consumeMData
    .arr #[if f.isConst then "apply" else "higherOrder", tree f, .arr (e.getAppArgs.map tree)]

def report (env : Environment) (roots : List Name) (inside : Array Name) : IO Unit := do
  let mut frequency : Std.HashMap Name Nat := {}
  for n in inside.qsort (·.toString < ·.toString) do
    let some (.thmInfo t) := env.find? n | throw <| IO.userError s!"missing theorem {n}"
    let heads := (t.type.getUsedConstants.filter fun s => !logical s).qsort (·.toString < ·.toString)
    for s in heads do frequency := frequency.insert s (frequency.getD s 0 + 1)
    let line := (declRangeExt.find? env n).map (·.range.pos.line)
    IO.println (Json.mkObj [("kind", "claim"), ("name", toJson n), ("module", toJson (moduleOf env n)),
      ("line", toJson line), ("head", toJson (conclusion t.type)), ("constants", toJson heads),
      ("type", tree t.type)]).compress
  let counts := frequency.toList.map fun (n, count) => (n.toString, toJson count)
  IO.println (Json.mkObj [("kind", "summary"), ("roots", toJson roots), ("claims", toJson inside.size),
    ("claimsPerConstant", Json.mkObj counts)]).compress

end ReadingInspection

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- the extensions' imported state, which says which theorems are simp and csimp lemmas; LambdaHost's initializers
  -- only make references and its DEF table
  enableInitializersExecution
  let late := args == ["--late"]
  let env ← importModules (if late then #[{ module := `LambdaHost }, { module := `Census }] else #[{ module := `LambdaHost }]) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "<proof-axioms>", fileMap := default }
  let st : Core.State := { env }
  if late then
    let ours := fun n => ofHost env n || moduleOf env n == `Census
    let found := (Late.uses env `main ours).qsort (fun a b => s!"{a.1} {a.2.1}" < s!"{b.1} {b.2.1}")
    IO.println s!"faster forms that stand too late {found.size}"
    for (user, f, lemma_) in found do IO.println s!"{user} runs {f}, where {lemma_} gives a faster form"
    return (if found.isEmpty then 0 else 1)
  let inspect := args.head? == some "--inspect-readings"
  if inspect || args.head? == some "--root" then
    let roots := args.tail.map String.toName
    if inspect && roots.isEmpty then
      IO.eprintln "usage: proof-axioms --inspect-readings <theorem>..."
      return 1
    for r in roots do
      if (env.find? r).isNone then IO.println s!"no such constant {r}"; return 1
    let host := env.constants.fold (init := #[]) fun acc n _ => if ofHost env n then acc.push n else acc
    let theorems := host.filter fun n =>
      match env.find? n with
      | some (.thmInfo _) => written env n
      | _ => false
    let used ← closureBySource env roots host theorems
    let inside := theorems.filter used.contains
    if inspect then
      ReadingInspection.report env roots inside
      return 0
    let mods := (theorems.map (moduleOf env)).toList.eraseDups.toArray.qsort (·.toString < ·.toString)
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
