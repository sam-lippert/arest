import Ast.Laws
/-! What a host is asked for, and the tests: a dialogue has lines that are said to an app, each followed by what is due as answer. -/
namespace Ast
open Sq

abbrev Act := BaseIO
namespace Host
/-- The text of a file, or nothing where there is none. -/
@[noinline] def fileText (path : String) : Act (Option String) := do
  match ← (IO.FS.readFile path).toBaseIO with | .ok t => return some t | .error _ => return none
end Host

def libraryText : String := include_str "../library/core.md"

def folderOf (path : String) : String := match init (Text.split (Text.swap path "\\" "/") "/") with
  | [] => ""
  | ps => Text.join "/" ps ++ "/"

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
    match ← Host.fileText (folder ++ Text.rest line 5) with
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
  | ["object", path] => do match ← Host.fileText path with
    | none => return path ++ ": there is no such file"
    | some text => let (o, d) := compile libraryText text; return if o.accepted then source (.ofStore d) else Text.join "\n" (each rejected o.lines)
  | ["readings", path] => do match ← Host.fileText path with
    | none => return path ++ ": there is no such file"
    | some text =>
      let (o, d) := compile libraryText text
      if !o.accepted then return Text.join "\n" (each rejected o.lines)
      let ss := readings (world d)
      let (o, again) := compile libraryText (Text.join "\n" ss)
      return Text.join "\n" (ss ++ if o.accepted then misread (world d) (world again) else each rejected o.lines)
  | _ => return "test <dialogue>, laws, object <readings> or readings <readings>"

end Ast
