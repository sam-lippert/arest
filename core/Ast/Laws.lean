import Ast.Talk
import Ast.Source
/-! The laws a host is held to: each function it has of its own gives what the definition gives that says what it is. They
are asked where the file runs. That is a test on samples, not a proof: a host's own code is outside what Lean sees. Lean runs its own
functions and no file, so there they are not asked; of its `restrict`, `Ast.Says.Cells` proves what the definition says. -/
namespace Ast
open Sq

namespace Host
/-- `apply`: a function of the file, by its name, of an object. Lean's own run has no names for its functions, and gives φ. -/
@[noinline] def applied (f x : Ob) : Ob := if f.isNil then x else .nil
end Host

namespace Laws

def times2 (xs ys : List Ob) : List Ob := gather (fun x => each (fun y => Ob.ofList [x, y]) ys) xs
def times3 (xs ys zs : List Ob) : List Ob := gather (fun x => gather (fun y => each (fun z => Ob.ofList [x, y, z]) zs) ys) xs
def cell (k x : Ob) : Ob := .ofList ["CELL", k, x]

def numbers : List Ob := [0, 1, 2, 7, 9, 10, 11, 99, 100, 101, 255, 4096, 1000000, 99999999]
def texts : List Ob := ["", " ", "a", "A", "ab", "b", "ba", "Zürich", "€", "🙂", "🙂a", "～", "a b c", "-1", "T", "F", "banana", "aa", ", ", "a, b"]
def dozen : List Ob := upTo 12
def seqs : List Ob := [.nil, .ofList [1], .ofList [1, "b"], .ofList ["b", "a", .ofList ["c", 1], .nil], .ofList [.ofList [.nil]], .ofList dozen]
def rows : List Ob := [
  .nil, .ofList [cell 1 (.ofList ["a", 1])],
  .ofList [cell 1 (.ofList ["a", 1]), cell 2 .nil, cell 3 (.ofList ["a", 2, "x"]), cell 5 (.ofList ["b", "1"]), cell 7 (.ofList ["a", 1, .ofList ["b"]])]]
def stores : List Ob := [
  .nil, .ofList [cell "b" 1], .ofList [cell "b" 1, cell 2 .nil, cell "a" "x"], .ofList (each (fun i => cell i (.ofNat (i.number * i.number))) dozen)] ++ rows
def namesOf : List Ob := ["a", "b", 2, "2", 11, "z"]
def functions : List Ob := ["id", "length", 1, .ofList ["CONS", "id", "id"], .ofList ["COMP", "null", 1], .ofList ["CONST", "x"]]

def samples : List (String × List Ob) :=
  let few : List Ob := [0, 1, 3, 11, 20]
  let small : List Ob := [0, 1, 2, 9, 10, 37, 4096]
  let lists := drop 1 seqs
  [("length", seqs ++ stores), ("not", ["T", "F"]), ("atomic", texts ++ seqs), ("reverse", seqs), ("size", texts), ("codes", texts),
   ("ofcodes", [.nil, .ofList [97], .ofList [8364, 32, 128578]]), ("values", stores), ("names", stores),
   ("+", times2 numbers numbers), ("monus", times2 numbers numbers), ("*", times2 (take 11 numbers) (take 11 numbers)),
   ("/", times2 numbers small), ("mod", times2 numbers small), ("lt", times2 numbers numbers), ("less", times2 texts texts),
   ("apndr", times2 seqs [1, .nil, .ofList ["x"]]), ("cat", times2 seqs seqs), ("at", times3 ["none", .nil] seqs few), ("distl", times2 ["y", .nil] seqs),
   ("implode", times2 ["", ", ", "1"] [.nil, .ofList ["a"], .ofList ["a", 12, "🙂"]]), ("sub", times3 texts [0, 1, 3] few),
   ("split", times2 texts ["a", ", ", "an", "🙂"]), ("fetch", times3 ["none"] stores namesOf), ("has", times2 stores namesOf),
   ("store", times3 stores namesOf ["new", .ofList ["a", 1]]),
   ("distinct", seqs ++ [.ofList (seqs ++ stores ++ numbers ++ texts ++ namesOf ++ seqs)]),
   ("restrict", times3 [.nil, .ofList [1], .ofList [2]] [.ofList ["a"], .ofList [1], .ofList ["1"], .ofList [.nil]] rows
     ++ times3 [.ofList [1, 2], .ofList [2, 1], .ofList [3, 1]] [.ofList ["a", 1], .ofList [1, "a"], .ofList [.nil, "b"], .ofList ["a"], .nil] rows),
   ("apply", [.ofList [.ofList ["pap", "+", 2], .ofList [3]], .ofList [.ofList ["pap", "cat", .ofList [1]], .ofList [.ofList ["x"]]],
     .ofList [.ofList ["let", .ofList ["COMP", "length", 1], .ofList ["CONS", 1, 2]], .ofList [.ofList [5, 6]]],
     .ofList [.ofList ["let", 1, .ofList ["CONS", 1, 2]], .ofList ["a", "b"]]]
     ++ gather (fun f => each (fun xs => Ob.ofList [.ofList ["ALPHA", f], .ofList [xs, xs, .ofList [xs]]]) lists) functions
     ++ each (fun xs => Ob.ofList [.ofList ["INSERT", .ofList ["CONS", 1, 2]], xs]) lists
     ++ each (fun xs => Ob.ofList [.ofList ["INSERT", 2], xs]) lists)]

/-- What a sample is under a form's definition: the form's name is the first of the function. -/
def formOf (x : Ob) : Ob := .ofList [.ofList (.ofText ("= " ++ ((x.part 1).part 1).shown) :: (x.part 1).items.tail), x.part 2]

/-- How many laws there are, and those that don't hold. -/
def check : List String :=
  let all := gather (fun (f, xs) => each (fun x => (f, x)) xs) samples
  let bad := pick (fun (f, x) =>
    let y := Host.applied (.ofText f) x
    let z := if f == "apply" then Host.applied "apply" (formOf x) else Host.applied (.ofText ("= " ++ f)) x
    if y == z then none else some (f ++ " of " ++ source x ++ " is " ++ source y ++ ", and by its definition " ++ source z)) all
  bad ++ [(Ob.ofNat (all.length - bad.length)).shown ++ " of " ++ (Ob.ofNat all.length).shown ++ " laws hold"]

/-- Where the file runs, `id` gives what it is given. Anywhere else there is nothing to ask. -/
def said : List String := if (Host.applied "id" "T").is "T" then check else ["no file runs here, so the laws are not asked"]

end Laws
end Ast
