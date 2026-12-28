import Lean
import ProofNames
import LambdaHost.Core.KernelReadings
import StatementReading

/-!
Verbalize complete kernel declarations as elementary FORML facts. A document
has a vocabulary, an ordered argument vector per fact and explicit expression
identities shared by both roots. Rebuilding uses only those words. The
environment is consulted *after* reconstruction for an exact comparison.
-/
namespace ProofFacts
open Lean Core.TheoremReadings
open ProofNames (name names levels readName readNames readLevels)

abbrev Result := Except String

private def binder : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict implicit"
  | .instImplicit => "instance"

private def readBinder : String → Result BinderInfo
  | "explicit" => pure .default
  | "implicit" => pure .implicit
  | "strict implicit" => pure .strictImplicit
  | "instance" => pure .instImplicit
  | _ => throw "unknown binder style"

structure Graph where
  scope : String
  ids : ExprStructMap String := {}
  rows : Array Entry := #[]

abbrev Build := StateT Graph Result

/-- Assign numbers in postorder. Sharing is by structural equality,
including binder names and annotations. Logic has direct readings.
An arbitrary application uses its curried function and argument roles. -/
partial def emit (e : Expr) : Build String := do
  if let some id := (← get).ids[ExprStructEq.mk e]? then return id
  let (form, xs) ← parts e
  let id := (← get).scope ++ toString (← get).rows.size
  modify fun g => {g with ids := g.ids.insert ⟨e⟩ id, rows := g.rows.push ⟨form,id,xs⟩}
  return id
where
  parts (e : Expr) : Build (Form × List String) := do
    match e with
    | .app (.app (.const ``And []) a) b => return (.conjunction, [← emit a, ← emit b])
    | .app (.app (.const ``Or []) a) b => return (.disjunction, [← emit a, ← emit b])
    | .app (.app (.const ``Iff []) a) b => return (.equivalence, [← emit a, ← emit b])
    | .app (.const ``Not []) a => return (.negation, [← emit a])
    | .app (.app (.app (.const ``Eq us) t) a) b => return (.equality, [← emit a, ← emit b, ← emit t, levels us])
    | .app (.app (.app (.const ``Ne us) t) a) b => return (.inequality, [← emit a, ← emit b, ← emit t, levels us])
    | .app (.app (.const ``Exists us) t) p => return (.existential, [← emit t, ← emit p, levels us])
    | .app f x => return (.application, [← emit f, ← emit x])
    | .const n us => return (.constant, [name n, levels us])
    | .sort u => return (.sort, [levels [u]])
    | .bvar i => return (.bound, [toString i])
    | .mvar id => return (.mvar, [name id.name])
    | .fvar id => return (.free, [name id.name])
    | .lit (.natVal n) => return (.natural, [toString n])
    | .lit (.strVal s) => return (.string, [s])
    | .forallE n t b bi => return (.forallE, [name n, ← emit t, ← emit b, binder bi])
    | .lam n t b bi => return (.lambda, [name n, ← emit t, ← emit b, binder bi])
    | .letE n t v b nd => return (.letE, [name n, ← emit t, ← emit v, ← emit b, toString nd])
    | .proj n i a => return (.projection, [toString i, name n, ← emit a])
    | .mdata md a => return (.annotation, [← emit a, ← liftM (ProofNames.metadata md)])

def encode (t : TheoremVal) (standalone : Bool := false) : Result (Array Entry) := do
  let start : Graph := {scope := name t.name ++ ":"}
  let (ty,g) ← if standalone then pure (start.scope ++ "statement", start) else (emit t.type).run start
  let (pr,g) ← (emit t.value).run g
  return g.rows.push ⟨.theoremBody, name t.name, [ty, pr, names t.levelParams, names t.all]⟩

private def number (s : String) : Result Nat := do
  let some i := s.toNat? | throw s!"expected a number, found {s}"
  if toString i != s then throw s!"noncanonical number {s}"
  return i

private def indexOfKey (scope s : String) : Result Nat := do
  if !s.startsWith scope then throw s!"expression {s} belongs to another theorem"
  number (s.drop scope.length).toString

private def expression (scope : String) (es : Array Expr) (s : String) : Result Expr := do
  let some e := es[← indexOfKey scope s]? | throw s!"missing or forward reference {s}"
  return e

open Core.KernelReadings (Value assemble)

/-- Use the declared noun at each position to interpret its value. Only
an Expression role can refer to an earlier expression. -/
private def argument (get : String → Result Expr) (noun : Verbalization.Words) (s : String) :
    Result Value := do
  match noun with
  | ["Expression"] => return .term (← get s)
  | ["Constant"] | ["Identifier"] | ["Parameter"] | ["Structure","Name"] =>
    return .literal (.name (← readName s))
  | ["Universe","List"] => return .literal (.levels (← readLevels s))
  | ["Name","List"] => return .literal (.names (← readNames s))
  | ["Numeral"] | ["Binder","Distance"] | ["Field","Index"] => return .literal (.number (← number s))
  | ["Text","Value"] => return .literal (.text s)
  | ["Binder","Style"] => return .literal (.style (← readBinder s))
  | ["Truth","Value"] =>
    if s != "true" && s != "false" then throw "invalid independence flag"
    return .literal (.flag (s == "true"))
  | ["Metadata"] => return .literal (.metadata (← ProofNames.readMetadata s))
  | _ => throw s!"uninterpreted role {repr noun}"

def interpretFields (get : String → Result Expr) (r : Entry) : Result (List Value) := do
  let roles := (phrase r.form).mids
  if roles.length != r.fields.length then throw s!"wrong arity at {r.key}"
  (roles.zip r.fields).mapM fun (role,x) => argument get role.2.2 x

def decodeOne (scope : String) (es : Array Expr) (r : Entry) : Result Expr := do
  let args ← interpretFields (expression scope es) r
  let .term e := assemble r.form args | throw s!"ill-typed roles at {r.key}"
  return e

/-- Place by key, never by file order. Reject duplicate keys, missing
expressions, cycles, and references outside the expression population. -/
def resolve (rows : Array Entry) : Result (Entry × Array Expr) := do
  let mut slots := Array.replicate (rows.size - 1) (none : Option Entry)
  let some theoremRow := rows.find? (·.form == .theoremBody) | throw "no theorem declaration"
  let scope := theoremRow.key ++ ":"
  let mut seen := false
  for r in rows do
    if r.form == .theoremBody then
      if seen then throw "multiple theorem declarations"
      seen := true
    else
      let i ← indexOfKey scope r.key
      if h : i < slots.size then
        if slots[i].isSome then throw s!"duplicate expression {i}"
        slots := slots.set i (some r)
      else throw s!"unexpected expression {i}"
  let mut es := Array.emptyWithCapacity slots.size
  for slot in slots do
    let some r := slot | throw "missing expression"
    es := es.push (← decodeOne scope es r)
  return (theoremRow, es)

/-- In the standalone English format only the theorem row refers to
the independently translated statement. Proof rows can never use it. -/
def rebuild (rows : Array Entry) (statement : Option Expr := none) : Result TheoremVal := do
  let (root, es) ← resolve rows
  let scope := root.key ++ ":"
  let [ty, pr, us, group] := root.fields | throw "malformed theorem declaration"
  let claim ← match statement with
    | none => expression scope es ty
    | some e => do
      if ty != scope ++ "statement" then throw "expected the independent statement"
      pure e
  let args := [Value.literal (.name (← readName root.key)), .term claim, .term (← expression scope es pr),
               .literal (.names (← readNames us)), .literal (.names (← readNames group))]
  let .theoremValue t := assemble root.form args | throw "malformed declaration"
  return t

/-- Canonical literals use FORML's doubled apostrophe. Keep each fact on
one line even when a Lean string itself contains a line ending. -/
def quoteText (s : String) : String :=
  "'" ++ (((((s.replace "\\" "\\\\").replace "'" "''").replace "\n" "\\n").replace "\r" "\\r").replace "\t" "\\t") ++ "'"

def printEntry (e : Entry) : Result String := do
  if e.fields.length != (phrase e.form).mids.length then throw s!"wrong arity at {e.key}"
  let words ← (say e).mapM fun t => match t with
    | .word w => pure w
    | .lit v => pure (quoteText v)
    | _ => throw "unexpected formal item in a fact"
  return " ".intercalate words ++ "."

private def quoted (acc : String) : List Char → Result (String × List Char)
  | [] => throw "unterminated text"
  | '\'' :: '\'' :: rest => quoted (acc.push '\'') rest
  | '\'' :: rest => pure (acc,rest)
  | '\\' :: c :: rest => do
    let ch ← match c with
      | 'n' => pure '\n'
      | 'r' => pure '\r'
      | 't' => pure '\t'
      | '\\' => pure '\\'
      | _ => throw "invalid escape"
    quoted (acc.push ch) rest
  | c :: rest => quoted (acc.push c) rest

/-- The exported elementary facts contain only words and literal values.
Parsing the resulting tokens uses the proved FORML grammar. -/
partial def lex (acc : List Verbalization.Tok) : List Char → Result (List Verbalization.Tok)
  | [] => pure acc.reverse
  | ' ' :: rest => lex acc rest
  | '\'' :: rest => do
    let (s,rest) ← quoted "" rest
    if !rest.isEmpty && rest.head? != some ' ' then throw "expected a space after a value"
    lex (.lit s :: acc) rest
  | c :: rest =>
    let (w,tail) := rest.span (· != ' ')
    lex (.word (String.ofList (c::w)) :: acc) tail

def parseEntry (s : String) : Result Entry := do
  if !s.endsWith "." then throw "expected a final period"
  let ts ← lex [] (s.dropEnd 1).toString.toList
  let some e := read ts | throw s!"unrecognized fact {s}"
  return e

def declarations : List String :=
  (nouns.map fun ws => " ".intercalate ws ++ " is a value type.") ++
  forms.map fun f => " ".intercalate (phrase f).words ++ "."

def document (rows : Array Entry) : Result String := do
  let sentences ← rows.mapM printEntry
  return String.intercalate "\n" (declarations ++ [""] ++ sentences.toList) ++ "\n"

def readDocument (s : String) : Result (Array Entry) := do
  let mut remaining := declarations
  let mut rows := #[]
  for line in s.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    if remaining.contains line then remaining := remaining.erase line
    else rows := rows.push (← parseEntry line)
  if !remaining.isEmpty then throw s!"missing declaration {remaining.head!}"
  return rows

/-- A statement as its sentence, for a message; where it has none, why not. -/
def spoken (e : Expr) : String :=
  match StatementReading.render e with
  | .ok s => s
  | .error why => s!"(a statement with no sentence: {why})"

/-- Lean's usual Expr BEq ignores binder annotations. Demand structural
equality of both roots and every other field of the declaration. `t` is the
theorem and `r` what the facts rebuild; where their statements differ, the
message says both. -/
def compareTheorem (t r : TheoremVal) : Result Unit := do
  if t.name != r.name || t.levelParams != r.levelParams || t.all != r.all then
    throw "declaration differs"
  if !Expr.equal t.type r.type then
    throw s!"statement differs. The facts say: {spoken r.type} The theorem says: {spoken t.type}"
  if !Expr.equal t.value r.value then throw "proof differs"

def englishDocument (statement proof : String) : String :=
  "## Statement\n\n" ++ statement ++ "\n\n## Proof\n\n" ++ proof

/-- There are two independent statement readers. Rebuild the quantified
sentence without the graph, then compare it and the typed reading to the
open terms of the original theorem. -/
def translate (t : TheoremVal) : Result (String × Expr) := do
  let s ← StatementReading.render t.type
  let claim ← StatementReading.parse s
  if !Expr.equal t.type claim then throw "independent English statement differs"
  let .term interpreted := Core.KernelReadings.interpret (Core.KernelReadings.express claim)
    | throw "the typed reading has no interpretation"
  if !Expr.equal t.type interpreted then throw "typed interpretation differs"
  return (s, claim)

def roundTrip (t : TheoremVal) (save : Bool) (standalone : Bool := false) :
    Result (Nat × String × TheoremVal) := do
  let (s,claim) ← translate t
  let rows ← encode t standalone
  let mut recovered := Array.emptyWithCapacity rows.size
  let mut lines := #[]
  for r in rows do
    let line ← printEntry r
    if save then lines := lines.push line
    let back ← parseEntry line
    if back != r then throw s!"changed roles on {r.key}"
    recovered := recovered.push back
  let t' ← rebuild recovered.reverse (if standalone then some claim else none)
  compareTheorem t t'
  let doc := if save then String.intercalate "\n" (declarations ++ [""] ++ lines.toList) ++ "\n" else ""
  return (rows.size, if save && standalone then englishDocument s doc else doc, t')

/-- Why the kernel refuses, where a sentence can say it: a name that no module read declares, an application whose
argument is of another type than its function takes, or the kernel's own words. -/
def kernelReason : Kernel.Exception → String
  | .unknownConstant _ c => s!": it names '{name c}', which no module read declares"
  | .appTypeMismatch _ _ _ funType argType =>
    let term (e : Expr) := (StatementReading.renderTerm e).toOption.getD "a term with no reading"
    s!": an argument is of another type than its function takes. The function is of type {term funType}, " ++
      s!"the argument of type {term argType}"
  | .other msg => ": " ++ msg
  | _ => ""

/-- Infer from the proof alone. The expected statement is deliberately
absent from the arguments of this function. -/
def inferProof (env : Environment) (n : Name) (p : Expr) : Result Expr := do
  if p.getUsedConstants.contains n then throw "a theorem may not cite itself"
  match Kernel.check env {} p with
  | .ok ty => return ty
  | .error why => throw s!"kernel rejected the reconstructed proof of {n}{kernelReason why}"

/-- Ask the kernel to check a fresh declaration in a disposable environment.
The old theorem is never used as the new proof. -/
def synthesize (env : Environment) (t : TheoremVal) : Result Unit := do
  let inferred ← inferProof env t.name t.value
  if t.type.getUsedConstants.contains t.name then throw "a theorem may not cite itself"
  if !Kernel.isDefEqGuarded env {} inferred t.type then
    throw (s!"kernel rejected statement of {t.name}: the proof implies a different type. " ++
      s!"The proof proves: {spoken inferred} The statement says: {spoken t.type}")
  let fresh := Name.str t.name "_fromReadings"
  let decl := Declaration.thmDecl { t with name := fresh, all := [fresh] }
  match env.addDeclCore 0 0 decl none with
  | .ok _ => return ()
  | .error why => throw s!"kernel rejected the reconstructed proof of {t.name}{kernelReason why}"

/-- A declaration of the modules read: this project's `LambdaHost`, or the modules a caller names. -/
def hostDeclaration (env : Environment) (n : Name) : Bool := ProofNames.declaredInRead env n

def lookupTheorem (env : Environment) (n : Name) : Result TheoremVal := do
  let some (.thmInfo t) := env.find? n | throw s!"unknown theorem {n}"
  if !hostDeclaration env n then throw s!"not declared in the modules read {n}"
  return t

/-- Accept the reversible spelling in index.tsv as well as ordinary
Lean names typed at the command line. -/
def requested (env : Environment) (s : String) : Result TheoremVal :=
  match ProofNames.readName s with
  | .ok n => lookupTheorem env n
  | .error _ => lookupTheorem env s.toName

/-- Check every statement, including generated helpers, independently
of proof serialization. Inventory the remaining explicit constant
applications, keeping a theorem to inspect for each name. -/
def auditStatements (env : Environment) (out : Option System.FilePath) : IO UInt32 := do
  let ns := env.constants.fold (init := #[]) fun acc n ci =>
    if ci matches .thmInfo _ then
      if hostDeclaration env n then acc.push n else acc
    else acc
  let mut failed := 0
  let mut generic := 0
  let mut uses : Std.HashMap String (Nat × String) := {}
  for n in ns.qsort (·.toString < ·.toString) do
    let result := do
      let (s,_) ← translate (← lookupTheorem env n)
      StatementReading.explicitHeads s
    match result with
    | .error msg =>
      IO.eprintln s!"{n} failed statement recovery. {msg}"
      failed := failed + 1
    | .ok heads =>
      if !heads.isEmpty then generic := generic + 1
      for head in heads do
        let (count,witnessName) := uses.getD head (0,name n)
        uses := uses.insert head (count+1,witnessName)
  if let some path := out then
    let rows := uses.toList.toArray.qsort fun a b =>
      a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.1 < b.1)
    IO.FS.writeFile path (Lean.Json.arr (rows.map fun (head,count,witnessName) =>
      Lean.Json.mkObj [("constant", .str head), ("occurrences", Lean.toJson count),
        ("example", .str witnessName)])).pretty
  IO.println s!"{ns.size - failed} of {ns.size} statements recovered exactly, {failed} failures"
  IO.println s!"{generic} statements use explicit application for {uses.size} distinct constant names"
  return if failed == 0 && ns.size > 0 then 0 else 1

def audit (env : Environment) (out : Option System.FilePath) (standalone : Bool := false)
    (written : Option Bool := some true) (onlyNames : List Name := []) : IO UInt32 := do
  if let some dir := out then
    if ← dir.pathExists then throw (IO.userError "choose a fresh output directory")
    IO.FS.createDirAll dir
  let ns := env.constants.fold (init := #[]) fun acc n ci =>
    if ci matches .thmInfo _ then
      if hostDeclaration env n && written.all (· == (declRangeExt.find? env n).isSome) &&
          (onlyNames.isEmpty || onlyNames.contains n) then acc.push n else acc
    else acc
  if !onlyNames.isEmpty && ns.size != onlyNames.eraseDups.length then
    throw (IO.userError "Selection contains a declaration outside the requested theorem index")
  let mut count := 0
  let mut facts := 0
  let mut bad := 0
  let mut index := #["File\tTheorem\tFacts"]
  let mut references := #["File\tRole\tConstant"]
  for n in ns.qsort (·.toString < ·.toString) do
    let result := do
      let (m, doc, t) ← roundTrip (← lookupTheorem env n) out.isSome standalone
      synthesize env t
      pure (m, doc, t)
    match result with
    | .ok (m, doc, t) =>
      count := count + 1
      facts := facts + m
      if let some dir := out then
        let file := s!"theorem-{count}.md"
        IO.FS.writeFile (dir / file) doc
        index := index.push s!"{file}\t{name n}\t{m}"
        for (role,root) in [("statement",t.type),("proof",t.value)] do
          for ref in root.getUsedConstants do
            references := references.push s!"{file}\t{role}\t{name ref}"
      if count % 250 == 0 then IO.eprintln s!"{count} theorems, {facts} facts"
    | .error msg =>
      bad := bad + 1
      IO.eprintln s!"UNSPOKEN\t{n}\t{msg}"
  if let some dir := out then
    IO.FS.writeFile (dir / "index.tsv") (String.intercalate "\n" index.toList ++ "\n")
    IO.FS.writeFile (dir / "references.tsv") (String.intercalate "\n" references.toList ++ "\n")
  IO.println s!"{count} of {ns.size} theorems, {facts} facts, {bad} failures"
  IO.println s!"{count} independent English statements and proof-only kernel inferences checked"
  return if bad == 0 && count > 0 then 0 else 1

/-- A proof-only document is meaningful even with its entire statement
section removed. The kernel may choose different binder names and unfold
definitions, so print its inferred statement separately. -/
def splitDocument (s : String) : Result (Option String × String) := do
  let s := s.replace "\r\n" "\n"
  if !s.startsWith "## Statement\n\n" then return (none,s)
  let [claim,proof] := (s.drop "## Statement\n\n".length).toString.splitOn "\n\n## Proof\n\n"
    | throw "expected one proof section"
  return (some claim, proof)

def decodeDocument (s : String) : Result (TheoremVal × Array Entry × Bool) := do
  let (sentence, proof) ← splitDocument s
  let rows ← readDocument proof
  let claim ← sentence.mapM StatementReading.parse
  return (← rebuild rows claim, rows, sentence.isSome)

def inferDocument (env : Environment) (s : String) : Result String := do
  let (_,proof) ← splitDocument s
  let (root, es) ← resolve (← readDocument proof)
  let [_, k, _, _] := root.fields | throw "malformed theorem declaration"
  let p ← expression (root.key ++ ":") es k
  StatementReading.render (← inferProof env (← readName root.key) p)

def checkDocument (env : Environment) (s : String) : Result String := do
  let (decl,rows,standalone) ← decodeDocument s
  synthesize env decl
  let original ← lookupTheorem env decl.name
  compareTheorem original decl
  -- No disconnected or substituted nodes, even if both roots agree.
  let canonical ← encode decl standalone
  if canonical.size != rows.size then throw "unexpected extra or missing facts"
  for r in rows do
    let i ← if r.form == .theoremBody then pure (canonical.size - 1)
      else indexOfKey (name decl.name ++ ":") r.key
    if canonical[i]? != some r then throw s!"unexpected fact for {r.key}"
  return s!"{decl.name} recovered exactly from {rows.size} facts"

end ProofFacts

open ProofFacts in
unsafe def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let (modules, args) := ProofNames.modulesNamed args
  let modules := if modules.isEmpty then [`LambdaHost] else modules
  let env ← Lean.importModules (modules.map fun m => ({module := m} : Lean.Import)).toArray {} (loadExts := false)
  match args with
  | ["--audit-statements"] => auditStatements env none
  | ["--audit-statements", path] => auditStatements env (some path)
  | ["--audit"] => audit env none false none
  | ["--audit-written"] => audit env none
  | ["--archive", dir] => audit env (some dir)
  | ["--archive-english", dir] => audit env (some dir) true
  | "--archive-english" :: dir :: selection => do
    let ts ← IO.ofExcept (selection.mapM (requested env))
    audit env (some dir) true (some true) (ts.map (·.name))
  | ["--archive-generated", dir] => audit env (some dir) true (some false)
  | ["--infer", path] =>
    IO.println (← IO.ofExcept (inferDocument env (← IO.FS.readFile path)))
    return 0
  | ["--synthesize", path] =>
    let (t,_,_) ← IO.ofExcept (decodeDocument (← IO.FS.readFile path))
    IO.ofExcept (synthesize env t)
    IO.println s!"Kernel checked {t.name} from the supplied facts"
    return 0
  | [mode, n, path] => do
    unless mode == "--export" || mode == "--english" do
      throw (IO.userError s!"unknown export option {mode}")
    let t ← IO.ofExcept (requested env n)
    let (_,doc,_) ← IO.ofExcept (roundTrip t true (mode == "--english"))
    let report ← IO.ofExcept (checkDocument env doc)
    IO.FS.writeFile path doc
    IO.println report
    return 0
  | ["--check", path] =>
    IO.println (← IO.ofExcept (checkDocument env (← IO.FS.readFile path)))
    return 0
  | ["--test", n] =>
    let t ← IO.ofExcept (requested env n)
    let (m,_,r) ← IO.ofExcept (roundTrip t false)
    IO.ofExcept (synthesize env r)
    IO.println s!"{n} recovered from {m} facts"
    return 0
  | _ =>
    IO.eprintln "proof-readings [--module MODULE]... --audit-statements [FILE] | --audit | --audit-written | --archive DIR | --archive-english DIR [THEOREM ...] | --archive-generated DIR | --export THEOREM FILE | --english THEOREM FILE | --infer FILE | --check FILE | --synthesize FILE | --test THEOREM"
    return 1
