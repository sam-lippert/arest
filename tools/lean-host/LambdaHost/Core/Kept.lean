import LambdaHost.Core.Share

/-! # What a program keeps of the one before

A compile writes beside its program where each definition stands in it, which forms each calls, and for some definitions
that are formed together one number of all that they are formed from (Change.Item). The next compile writes those whose
number is the same as they stand, with the forms they call, and forms the others alone. -/
namespace Core.Kept
open Mu Algebra

/-- A definition's place in a program: its name, the first byte of its line, how many there are, and the rows of the forms
that it calls. -/
structure Row where
  name : String
  start : Nat
  length : Nat
  calls : Array Nat
deriving BEq, Repr

/-- The definitions of a program that stand in it to be kept, and under each number those formed together from what it is
of. -/
structure Index where
  mark : String := ""
  rows : Array Row := #[]
  items : List (Nat × Array Nat) := []
deriving BEq, Repr

/-- The names that a value calls, but for those in what it says as a constant. -/
partial def calls (v : V) (out : Array String := #[]) : Array String :=
  match v with
  | .s x => if x.startsWith "app:f" then out.push x else out
  | .n _ => out
  | .q xs => match xs[0]? with
    | some (V.s "CONST") => out
    | _ => xs.foldl (fun out x => calls x out) out

/-- Whether a name can stand in a line of an index. -/
def plain (name : String) : Bool := !name.any fun c => c == '\t' || c == '\n'

private def numbers (xs : Array Nat) : String := " ".intercalate (xs.toList.map toString)

def Row.line (r : Row) : String := s!"{r.name}\t{r.start}\t{r.length}\t{numbers r.calls}\n"

/-- An index as text: its mark, a line for each definition, an empty line, and a line for each number. -/
def Index.text (x : Index) : List String :=
  (x.mark ++ "\n") :: x.rows.toList.map Row.line ++ ["\n"] ++ x.items.map fun (k, rs) => s!"{k} {numbers rs}\n"

/-- The numbers that stand from a byte on, a space between each two, and the byte after them. -/
private def numbersAt (b : ByteArray) (i : Nat) : Array Nat × Nat := Id.run do
  let mut out := #[]
  let mut n := 0
  let mut some' := false
  for j in [i:b.size] do
    let c := b.get! j
    if 48 ≤ c && c ≤ 57 then
      n := n * 10 + (c.toNat - 48)
      some' := true
    else
      if some' then out := out.push n
      n := 0
      some' := false
      if c != 32 then return (out, j)
  if some' then out := out.push n
  return (out, b.size)

/-- The text up to a byte that is c, and the byte after it. -/
private def upTo (b : ByteArray) (c : UInt8) (i : Nat) : String × Nat := Id.run do
  for j in [i:b.size] do
    if b.get! j == c then return ((String.fromUTF8? (b.extract i j)).getD "", j + 1)
  return ((String.fromUTF8? (b.extract i b.size)).getD "", b.size)

/-- An index read from its text. -/
def Index.read (b : ByteArray) : Index := Id.run do
  let (mark, i) := upTo b 10 0
  let mut i := i
  let mut rows := #[]
  let mut items := #[]
  for _ in [0:b.size] do
    if b.size ≤ i || b.get! i == 10 then break
    let (name, j) := upTo b 9 i
    let (at', j) := numbersAt b j
    let (length, j) := numbersAt b (j + 1)
    let (calls, j) := numbersAt b (j + 1)
    rows := rows.push ⟨name, at'.getD 0 0, length.getD 0 0, calls⟩
    i := j + 1
  i := i + 1
  for _ in [0:b.size] do
    if b.size ≤ i then break
    let (ns, j) := numbersAt b i
    items := items.push (ns.getD 0 0, ns.extract 1 ns.size)
    i := j + 1
  return { mark, rows, items := items.toList }

#guard
  let x : Index := { mark := "m 1", rows := #[⟨"from a b", 0, 12, #[1, 2]⟩, ⟨"app:f1", 12, 3, #[]⟩, ⟨"app:f2", 15, 40, #[1]⟩]
                     items := [(77, #[0]), (18446744073709551615, #[])] }
  Index.read (String.join x.text).toUTF8 == x

/-- The rows that some rows call, and those that these call, and so on, themselves among them. -/
def reached (rows : Array Row) (start : Array Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut todo := start
  -- a row is put on the list by each that calls it
  for _ in [0:rows.foldl (fun n r => n + r.calls.size) start.size] do
    let some i := todo.back? | break
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    if let some r := rows[i]? then todo := todo ++ r.calls
  return seen

#guard
  let rows : Array Row := #[⟨"a", 0, 1, #[2, 1]⟩, ⟨"b", 1, 1, #[3]⟩, ⟨"c", 2, 1, #[3]⟩, ⟨"d", 3, 1, #[]⟩, ⟨"e", 4, 1, #[0]⟩]
  let r := reached rows #[0]
  [0, 1, 2, 3].all r.contains && r.size == 4
end Core.Kept
