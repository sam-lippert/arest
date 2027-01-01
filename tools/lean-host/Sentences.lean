import Lean
/-!
Readings as commands of Lean. "Readings are statements" (AREST, section 1), so a Lean file can say them where it proves
something of them:

    forml Tax where
    State(.State code) is an entity type.
    ...
    end forml

The sentences are read by the program that reads a package (readings-census), and what it writes of them as a Lean
module (Core.ToLean) stands in their place: a structure for each entity type, a predicate for each fact type and a
constructor for each rule. So they mean here what they mean in an app.

AREST_CENSUS names the program where it isn't the one that `lake build` makes, and CENSUS_METAMODEL the metamodel.
-/
namespace Core.Sentences
open Lean Elab Command Parser

/-- The line that the sentences end at. -/
def last : String := "end forml"

/-- The text up to the line that ends it. -/
partial def upTo (c : ParserContext) (i : String.Pos.Raw) (starts : Bool) : Option String.Pos.Raw :=
  if starts && (c.substring i ⟨i.byteIdx + last.utf8ByteSize⟩).toString == last then some i
  else if c.atEnd i then none
  else upTo c (c.next i) (c.get i == '\n')

def sentencesFn : ParserFn := rawFn fun c s =>
  match upTo c s.pos true with
  | some i => s.setPos i
  | none => s.mkUnexpectedError s!"the sentences end at a line that says {last}"

def sentences : Parser := { fn := sentencesFn }
@[combinator_parenthesizer sentences] def sentences.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter sentences] def sentences.formatter := PrettyPrinter.Formatter.visitAtom Name.anonymous

@[command_parser] def said := leading_parser "forml " >> ident >> " where" >> sentences >> "end " >> "forml"

/-- The program that reads, and the metamodel it reads by. -/
def reader : IO (System.FilePath × System.FilePath) := do
  let bin := (System.FilePath.mk ".lake" / "build" / "bin" / "readings-census").addExtension System.FilePath.exeExtension
  let here ← IO.currentDir
  let folders := here :: (List.range here.components.length).map fun n => (List.range (n + 1)).foldl (fun p _ => p.parent.getD p) here
  let made ← (folders.flatMap fun f => [f / bin, f / "tools" / "lean-host" / bin]).filterM (·.pathExists)
  let exe ← match ← IO.getEnv "AREST_CENSUS", made with
    | some e, _ => pure (System.FilePath.mk e)
    | none, e :: _ => pure e
    | none, [] => throw (IO.userError "no readings-census is built here: run lake build readings-census, or name it in AREST_CENSUS")
  let root := (List.range 6).foldl (fun p _ => p.parent.getD p) exe
  return (exe, ((← IO.getEnv "CENSUS_METAMODEL").map System.FilePath.mk).getD (root / "metamodel"))

/-- What the program writes of these sentences, and how many of them it leaves out. -/
def written (name text : String) : IO (String × String) := do
  let (exe, metamodel) ← reader
  let folder ← IO.FS.createTempDir
  try
    let package := folder / name
    IO.FS.createDir package
    IO.FS.writeFile (package / "package.json") "{}"
    IO.FS.writeFile (package / "sentences.md") text
    let out := folder / s!"{name}.lean"
    let ran ← IO.Process.output { cmd := exe.toString, args := #[package.toString]
                                  env := #[("CENSUS_METAMODEL", some metamodel.toString), ("CENSUS_LEAN", some out.toString)] }
    unless ran.exitCode == 0 && (← out.pathExists) do
      throw (IO.userError s!"the sentences are not read: {ran.stderr}{ran.stdout}")
    let made ← IO.FS.readFile out
    return (made, ((((made.splitOn "### Left out").drop 1).headD "").splitOn "-/").headD "")
  finally IO.FS.removeDirAll folder

/-- Each command of a text, in turn. -/
partial def eachCommand (input : InputContext) (at_ : ModuleParserState) : CommandElabM Unit := do
  let scope := (← get).scopes.head!
  let (command, next, said) := parseCommand input
    { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls } at_ {}
  for m in said.toList do throwError m.data
  if isTerminalCommand command then return
  elabCommand command
  eachCommand input next

@[command_elab said] def elabSaid : CommandElab := fun stx => do
  let name := stx[1].getId.toString
  let (made, left) ← written name stx[3].getAtomVal
  withEnableInfoTree false (eachCommand (mkInputContext made s!"{name}.lean") {})
  unless left.isEmpty do logWarningAt stx[1] m!"Left out:{left.trimAsciiEnd.copy}"

end Core.Sentences
