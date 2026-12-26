import Ast.Laws
/-! What a host is asked for, and the tests: a dialogue has lines that are said to an app, each followed by what is due as answer. -/
namespace Ast
open Sq

abbrev Act := BaseIO
namespace Host
/-- The text of a file, of a folder the names in it, each on a line, or nothing where there is none. -/
@[noinline] def fileText (path : String) : Act (Option String) := do
  if ← System.FilePath.isDir path then
    match ← (System.FilePath.readDir path).toBaseIO with
    | .ok es => return some ("\n".intercalate ((es.map (·.fileName)).qsort (· < ·)).toList)
    | .error _ => return none
  match ← (IO.FS.readFile path).toBaseIO with | .ok t => return some t | .error _ => return none
end Host

@[noinline] def libraryText : String := include_str "../library/core.md"

def folderOf (path : String) : String := match init (Text.split (Text.swap path "\\" "/") "/") with
  | [] => ""
  | ps => Text.join "/" ps ++ "/"

/-! ### Packages. The readings of an app are in a file, or in a package: a folder with its readings, also in a folder of that name, and a package.json
that says which others on this machine it builds on. Their readings come first, each once. -/

/-- A path without the steps back. -/
def plainPath (path : String) : String :=
  Text.join "/" (fold (fun (out : List String) x =>
    if Text.same x "." then out else if Text.same x ".." && !out.isEmpty && !Text.same (out.getLast?.getD "") ".." then init out else out ++ [x]) [] (Text.split (Text.swap path "\\" "/") "/"))
/-- The packages that one builds on: `file:` and where that is. -/
def buildsOn (folder json : String) : List String :=
  each (fun x => plainPath (folder ++ "/" ++ (Text.split x "\"").headD "")) (drop 1 (Text.split json "\"file:"))
/-- The readings in a folder. -/
def readFiles : List String → List String → Act (List String)
  | [], out => return out
  | path :: more, out => do
    let t ← Host.fileText path
    readFiles more (match t with | some t => t :: out | none => out)
def isReadings (name : String) : Bool := Text.ends name ".md" && !Text.same name "README.md" && !Text.same name "CLAUDE.md"
def readFolder (folder : String) (out : List String) : Act (List String) := do
  let ns ← Host.fileText folder
  readFiles (each (fun n => folder ++ "/" ++ n) (keep isReadings (Text.split (ns.getD "") "\n"))) out
/-- The texts of the packages that are to be read, the last one first: a package is opened, and read when those are that it builds on. -/
def readPackages : Nat → List (Bool × String) → List String → List String → Act (List String)
  | 0, _, _, out => return out
  | _, [], _, out => return out
  | k + 1, (opened, folder) :: more, seen, out => do
    if opened then
      let out ← readFolder folder out
      let out ← readFolder (folder ++ "/readings") out
      readPackages k more seen out
    else if any (Text.same folder) seen then readPackages k more seen out
    else
      let json ← Host.fileText (folder ++ "/package.json")
      readPackages k (each (fun p => (false, p)) (buildsOn folder (json.getD "")) ++ (true, folder) :: more) (folder :: seen) out
/-- The readings at a path, if there are any. -/
def readingsAt (path : String) : Act (Option String) := do
  if Text.ends path ".md" then Host.fileText path
  else
    let ts ← readPackages 1000 [(false, plainPath path)] [] []
    return if ts.isEmpty then none else some (Text.join "\n\n" ts.reverse)

structure Test where
  d : Store := .empty
  /-- the line that was said, what came, what is due, the last one first -/
  line : String := ""
  got : List String := []
  due : List String := []
  all : Nat := 0
  good : Nat := 0
  out : List String := []

def settle (t : Test) : Test :=
  let due := t.due.reverse
  if t.line == "" || (due.isEmpty && (Text.starts t.line "app: ") && Ob.ofList (each Ob.ofText t.got) == .ofList ["accepted"]) || (due.isEmpty && t.got.isEmpty) then { t with line := "", due := [] }
  else
    let ok := Ob.ofList (each Ob.ofText t.got) == .ofList (each Ob.ofText due)
    let n := if due.isEmpty then 1 else due.length
    let wrong := t.line ++ "\n" ++ Text.join "\n" (each ("= " ++ ·) t.got) ++ "\ndue\n" ++ Text.join "\n" (each ("= " ++ ·) due)
    { t with line := "", due := [], all := t.all + n, good := t.good + (if ok then n else 0), out := if ok then t.out else wrong :: t.out }

def sayLine (folder : String) (t : Test) (line : String) : Act Test := do
  if line == "" || Text.starts line "#" then return t
  if Text.starts line "= " then return { t with due := Text.rest line 2 :: t.due }
  let t := settle t
  if Text.starts line "app: " then
    match ← readingsAt (folder ++ Text.rest line 5) with
    | none => return { t with line, got := ["rejected: There is no file."] }
    | some text =>
      let (o, d) := compile libraryText text
      return { t with d, line, got := if o.accepted then "accepted" :: each ("warning: " ++ ·) o.lines else each rejected o.lines }
  let (got, d) := talk t.d line
  return { t with d, line, got }

def sayLines (folder : String) : List String → Test → Act Test
  | [], t => return settle t
  | l :: ls, t => do sayLines folder ls (← sayLine folder t (Text.strip l))

def test (path : String) : Act String := do
  match ← Host.fileText path with
  | none => return path ++ ": there is no such file"
  | some text =>
    let t ← sayLines (folderOf path) (Text.split text "\n") {}
    return Text.join "\n" (t.out.reverse ++ [path ++ ": " ++ (Ob.ofNat t.good).shown ++ " of " ++ (Ob.ofNat t.all).shown ++ " answers as due"])

def system (x : List String) : Act String := match x with
  | ["test", path] => test path
  | ["laws"] => return Text.join "\n" Laws.said
  | ["unread", path] => do match ← readingsAt path with
    | none => return path ++ ": there is no such file"
    | some text =>
      let x := taken libraryText text
      return Text.join "\n" (x.unread.reverse ++ [(Ob.ofNat x.unread.length).shown ++ " of " ++ (Ob.ofNat (sentences text).length).shown ++ " sentences are not read"])
  | ["object", path] => do match ← readingsAt path with
    | none => return path ++ ": there is no such file"
    | some text => let (o, d) := compile libraryText text; return if o.accepted then source (.ofStore d) else Text.join "\n" (each rejected o.lines)
  | ["readings", path] => do match ← readingsAt path with
    | none => return path ++ ": there is no such file"
    | some text =>
      let (o, d) := compile libraryText text
      if !o.accepted then return Text.join "\n" (each rejected o.lines)
      let ss := readings (world d)
      let (o, again) := compile libraryText (Text.join "\n" ss)
      return Text.join "\n" (ss ++ if o.accepted then misread (world d) (world again) else each rejected o.lines)
  | _ => return "test <dialogue>, laws, object <readings>, readings <readings> or unread <readings>"

end Ast
