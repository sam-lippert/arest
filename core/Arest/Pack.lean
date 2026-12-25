import Arest.Text
import Arest.Json
import Arest.Host
/-! The sentences of a package: those of the packages it depends on first, then its own. A file of readings is a
package of itself. -/
namespace Arest

/-- A path with its `..` taken out. -/
def plainPath (p : String) : String := Id.run do
  let mut out : List String := []
  for x in ((p.swap "\\" "/").parts "/") do
    match x, out with
    | ".", _ => pure ()
    | "..", h :: t => if h == ".." then out := x :: out else out := t
    | x, _ => out := x :: out
  return "/".between out.reverse

/-- What stands in a folder, in the order of the names. -/
def listing (path : String) : Act (List (String × Bool)) := do
  return ((← Host.folder path).getD #[]).toList.mergeSort fun a b => !(Text.less b.1 a.1)

partial def readingFiles (dir : String) : Act (List String) := do
  let mut out := []
  for (n, sub) in ← listing dir do
    if sub then out := out ++ (← readingFiles (dir ++ "/" ++ n))
    else if n.ends ".md" then out := out ++ [dir ++ "/" ++ n]
  return out

partial def packageFiles (path : String) (seen : List String) : Act (List String × List String) := do
  let path := plainPath path
  if seen.contains path then return (seen, [])
  let mut seen := seen ++ [path]
  if (← Host.folder path).isNone then return (seen, [path])
  let mut out := []
  if let some t := ← Host.fileText (path ++ "/package.json") then
    if let .ok j := Json.parse t then
      for (_, v) in (j.get "dependencies").fields do
        if let .str d := v then
          if d.starts "file:" then
            let (s, fs) ← packageFiles (path ++ "/" ++ d.rest 5) seen
            seen := s; out := out ++ fs
  -- a page in capitals, as README is, is for people
  for (n, sub) in ← listing path do
    let c := n.first
    if !sub && n.ends ".md" && (isDigit c || (97 ≤ c && c ≤ 122)) then out := out ++ [path ++ "/" ++ n]
  return (seen, out ++ (← readingFiles (path ++ "/readings")))

/-- The readings of a package, each file's name with its text. -/
def packageTexts (path : String) : Act (Array (String × String)) := do
  let base := plainPath path
  let (_, fs) ← packageFiles base []
  let mut out := #[]
  for f in fs do
    match ← Host.fileText f with
    | some t => out := out.push (f.swap (base ++ "/") "", t)
    | none => Host.fail s!"there is no {f}"
  return out

def sentencesOf (ts : Array (String × String)) : Array Sentence := ts.foldl (fun acc (n, t) => acc ++ Scan.sentences n t) #[]

end Arest
