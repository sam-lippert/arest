/-
The lambda vocabulary as Lean syntax. A lambda file is read by Lean's own parser, as written: DEF("name", body);
defines, DOC("text"); defines nothing, PART("path"); reads the statements of that file where it stands (a part names no
parts), and a body is written in A, N, K, PHI and S of any length. Each DEF becomes a Lean definition of a value and is
recorded, in load order, so `lambda_table` can name every definition in one table for the evaluator.
-/
import Lean
open Lean Elab Command

/-- A value: an atom of text, a number, or a sequence. -/
inductive V where
  | s : String → V
  | n : Int → V
  | q : Array V → V
deriving Repr, Inhabited, BEq

declare_syntax_cat lam
syntax (name := lamA) "A(" str ")" : lam
syntax (name := lamN) "N(" num ")" : lam
syntax (name := lamNeg) "N(" "-" num ")" : lam
syntax (name := lamK) "K(" lam ")" : lam
syntax (name := lamPhi) "PHI(" ")" : lam
syntax (name := lamS) "S(" lam,* ")" : lam

/-- A lambda text as data, as carrier:cells and lambda-parse read one while the host runs: one parenthesized literal of
texts and DEFs, or one statement each; a PART is read only in an entry (a part names no parts, nor does a carrier). -/
declare_syntax_cat lamItem
syntax (name := lamItemText) str : lamItem
syntax (name := lamItemDef) "DEF(" str ", " lam ")" : lamItem
declare_syntax_cat lamStmt
syntax (name := lamStmtDef) "DEF(" str ", " lam ")" ";" : lamStmt
syntax (name := lamStmtDoc) "DOC(" str ")" ";" : lamStmt
syntax (name := lamStmtPart) "PART(" str ")" ";" : lamStmt
declare_syntax_cat lamFile
syntax (name := lamTuple) "(" lamItem,*,? ")" : lamFile
syntax (name := lamStmts) lamStmt* : lamFile

syntax "lam%" lam : term
macro_rules
  | `(lam% A($s)) => `(V.s $s)
  | `(lam% N($n)) => `(V.n $n)
  | `(lam% N(- $n)) => `(V.n (-$n))
  | `(lam% K($x)) => `(V.q #[V.s "CONST", lam% $x])
  | `(lam% PHI()) => `(V.q #[])
  | `(lam% S($xs,*)) => do
      let ts ← xs.getElems.mapM fun x => `(lam% $x)
      `(V.q #[$ts,*])

/-- The definitions read so far, in load order: lambda's name and the Lean constant holding its body. -/
initialize lambdaDefs : SimplePersistentEnvExtension (String × Name) (Array (String × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- Whether the statements being read are a part's, so a part naming a part is refused. -/
initialize inPart : IO.Ref Bool ← IO.mkRef false

syntax (name := lamDef) "DEF(" str ", " lam ")" ";" : command
syntax (name := lamDoc) "DOC(" str ")" ";" : command
syntax (name := lamPart) "PART(" str ")" ";" : command

@[command_elab lamDef] def elabDef : CommandElab := fun stx => do
  match stx with
  | `(command| DEF($n:str, $b:lam);) =>
    let c := Name.mkStr `L n.getString
    elabCommand (← `(def $(mkIdent c) : V := lam% $b))
    modifyEnv (lambdaDefs.addEntry · (n.getString, c))
  | _ => throwUnsupportedSyntax

@[command_elab lamDoc] def elabDoc : CommandElab := fun _ => pure ()

/-- Read the statements of a file, each parsed by Lean's parser with this syntax and elaborated in turn. -/
def readStatements (path : System.FilePath) : CommandElabM Unit := do
  let input ← IO.FS.readFile path
  let ictx := Parser.mkInputContext input path.toString
  let env ← getEnv
  let pmctx : Parser.ParserModuleContext := { env, options := {}, currNamespace := .anonymous, openDecls := [] }
  let mut ps : Parser.ModuleParserState := {}
  let mut msgs : MessageLog := {}
  repeat
    let (cmd, ps', msgs') := Parser.parseCommand ictx pmctx ps msgs
    ps := ps'
    msgs := msgs'
    if Parser.isTerminalCommand cmd then break
    elabCommand cmd
  for m in msgs.toList do
    if m.severity == .error then throwError "lambda reader: {path}: {← m.data.toString}"

@[command_elab lamPart] def elabPart : CommandElab := fun stx => do
  match stx with
  | `(command| PART($p:str);) =>
    if ← inPart.get then throwError "lambda reader: PART(\"{p.getString}\") in a part: a part names no parts"
    let here := System.FilePath.mk (← getFileName)
    let path := (here.parent.getD ".") / p.getString
    inPart.set true
    try readStatements path finally inPart.set false
  | _ => throwUnsupportedSyntax

/-- `lambda_table t` defines t as every definition read so far, in load order, as <name, body> pairs. -/
syntax (name := lamTable) "lambda_table " ident : command
@[command_elab lamTable] def elabTable : CommandElab := fun stx => do
  let entries := lambdaDefs.getState (← getEnv)
  -- in chunks, so no one array literal is deep enough to strain the elaborator
  let chunk := 256
  let mut parts : Array Ident := #[]
  let mut i := 0
  while i < entries.size do
    let items ← (entries.extract i (i + chunk)).mapM fun (n, c) => `(($(quote n), $(mkIdent c)))
    let id := mkIdent (Name.mkStr stx[1].getId s!"part{i / chunk}")
    elabCommand (← `(def $id : Array (String × V) := #[$items,*]))
    parts := parts.push id
    i := i + chunk
  let whole ← parts.foldlM (fun acc p => `($acc ++ $p)) (← `((#[] : Array (String × V))))
  elabCommand (← `(def $(⟨stx[1]⟩) : Array (String × V) := $whole))
