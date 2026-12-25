import Arest.Defs
import Arest.Native
import Arest.Host
/-! The laws a host is held to: each function it has of its own gives what the definition gives that says what it is. -/
namespace Arest.Laws
open Def (t n l)

def times2 (xs ys : List Ob) : List Ob := xs.flatMap fun x => ys.map fun y => l [x, y]
def times3 (xs ys zs : List Ob) : List Ob := xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => l [x, y, z]
def cell (k x : Ob) : Ob := l [t "CELL", k, x]

def numbers : List Ob := [0, 1, 2, 7, 9, 10, 11, 99, 100, 101, 255, 4096, 1000000, 99999999, 123456789012].map n
def texts : List Ob := ["", " ", "a", "A", "ab", "b", "ba", "Zürich", "€", "🙂", "🙂a", "～", "a b c", "-1", "T", "F", "banana", "aa", ", ", "a, b"].map t
def seqs : List Ob :=
  [l [], l [n 1], l [n 1, t "b"], l [t "b", t "a", l [t "c", n 1], l []], l [l [l []]], l ((List.range 12).map n)]
def stores : List Ob :=
  [l [], l [cell (t "b") (n 1)], l [cell (t "b") (n 1), cell (n 2) (l []), cell (t "a") (t "x")], l ((List.range 12).map fun i => cell (n i) (n (i * i)))]
def names : List Ob := [t "a", t "b", n 2, t "2", n 11, t "z"]

def samples : List (String × List Ob) :=
  let few := [n 0, n 1, n 3, n 11, n 20]
  let small := [n 0, n 1, n 2, n 9, n 10, n 37, n 4096]
  [("length", seqs ++ stores), ("not", [t "T", t "F"]), ("reverse", seqs), ("size", texts), ("codes", texts),
   ("ofcodes", [l [], l [n 97], l [n 8364, n 32, n 128578]]), ("values", stores),
   ("+", times2 numbers numbers), ("monus", times2 numbers numbers), ("*", times2 (numbers.take 11) (numbers.take 11)),
   ("/", times2 numbers small), ("mod", times2 numbers small), ("lt", times2 numbers numbers), ("less", times2 texts texts),
   ("apndr", times2 seqs [n 1, l [], l [t "x"]]), ("cat", times2 seqs seqs), ("at", times3 [t "none", l []] seqs few),
   ("extract", times3 seqs few few), ("set", times3 seqs few [t "new"]),
   ("implode", times2 [t "", t ", ", t "1"] [l [], l [t "a"], l [t "a", n 12, t "🙂"]]), ("sub", times3 texts [n 0, n 1, n 3] few),
   ("split", times2 texts [t "a", t ", ", t "an", t "🙂"]), ("fetch", times3 [t "none"] stores names), ("has", times2 stores names),
   ("store", times3 stores names [t "new"]),
   ("apply", [l [l [t "pap", t "+", n 2], l [n 3]], l [l [t "pap", t "cat", l [n 1]], l [l [t "x"]]],
     l [l [t "let", l [t "COMP", t "length", n 1], l [t "CONS", n 1, n 2]], l [l [n 5, n 6]]], l [l [t "let", n 1, l [t "CONS", n 1, n 2]], l [t "a", t "b"]]])]

/-- What a sample is under a form's definition: the form's name is the first of the function. -/
def formOf (x : Ob) : Ob := match x.items with
  | [f, y] => l [l (t ("= " ++ (Def.textOf f 0)) :: f.items.drop 1), y]
  | _ => x

def check : String × Nat := Id.run do
  let mut out : List String := []
  let mut all := 0
  for (f, xs) in samples do
    for x in xs do
      all := all + 1
      let y := Host.applied f x
      let z := if f == "apply" then Host.applied f (formOf x) else Host.applied ("= " ++ f) x
      if !Ob.same y z then
        out := out ++ [s!"{f} of {Def.toText x} is {Def.toText y}, and by its definition {Def.toText z}"]
  return ("\n".between (out ++ [s!"{all - out.length} of {all} laws hold"]), if out.isEmpty then 0 else 1)

end Arest.Laws
