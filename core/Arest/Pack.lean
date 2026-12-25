import Arest.Text
import Arest.Json
/-! The sentences of a package: those of the packages it depends on first, then its own. A file of readings is a
package of itself. -/
namespace Arest
open System

/-- A path with its `..` taken out. -/
def plainPath (p : String) : String := Id.run do
  let mut out : List String := []
  for x in ((p.replace "\\" "/").splitOn "/") do
    match x, out with
    | ".", _ => pure ()
    | "..", h :: t => if h == ".." then out := x :: out else out := t
    | x, _ => out := x :: out
  return "/".intercalate out.reverse

partial def readingFiles (dir : FilePath) : IO (Array FilePath) := do
  let mut out := #[]
  for e in (← dir.readDir).qsort fun a b => a.fileName < b.fileName do
    if ← e.path.isDir then out := out ++ (← readingFiles e.path)
    else if e.path.extension == some "md" then out := out.push e.path
  return out

partial def packageFiles (path : String) (seen : Array String) : IO (Array String × Array FilePath) := do
  let path := plainPath path
  if seen.contains path then return (seen, #[])
  let mut seen := seen.push path
  if !(← FilePath.isDir path) then return (seen, #[path])
  let mut out := #[]
  let pkg : FilePath := path / "package.json"
  if ← pkg.pathExists then
    if let .ok j := Json.parse (← IO.FS.readFile pkg) then
      for (_, v) in (j.get "dependencies").fields do
        if let .str d := v then
          if d.startsWith "file:" then
            let (s, fs) ← packageFiles (path ++ "/" ++ (d.drop 5).toString) seen
            seen := s; out := out ++ fs
  -- a page in capitals, as README is, is for people
  for e in (← FilePath.readDir path).qsort fun a b => a.fileName < b.fileName do
    if e.path.extension == some "md" && (e.fileName.front.isLower || e.fileName.front.isDigit) then out := out.push e.path
  let r : FilePath := path / "readings"
  if ← r.isDir then out := out ++ (← readingFiles r)
  return (seen, out)

/-- The readings of a package, each file's name with its text. -/
def packageTexts (path : String) : IO (Array (String × String)) := do
  if !(← FilePath.pathExists path) then throw (IO.userError s!"there is no {path}")
  let base := plainPath path
  let (_, fs) ← packageFiles base #[]
  fs.mapM fun f => return ((plainPath f.toString).replace (base ++ "/") "", ← IO.FS.readFile f)

def sentencesOf (ts : Array (String × String)) : Array Sentence := ts.foldl (fun acc (n, t) => acc ++ Scan.sentences n t) #[]

end Arest
