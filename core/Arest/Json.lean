import Arest.Text
/-! JSON, read and written. -/
namespace Arest

inductive Json where
  | null | bool (b : Bool) | num (s : String) | str (s : String) | arr (xs : Array Json) | obj (xs : Array (String × Json))
  deriving Inhabited

namespace Json

def hex (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

def quote (s : String) : String := Id.run do
  let mut out : Array Nat := #[34]
  for c in Text.codes s do
    if c == 34 || c == 92 then out := (out.push 92).push c
    else if c == 10 then out := (out.push 92).push 110
    else if c == 13 then out := (out.push 92).push 114
    else if c == 9 then out := (out.push 92).push 116
    else if c < 32 then out := out ++ #[92, 117, 48, 48, hex (c / 16), hex (c % 16)]
    else out := out.push c
  return Text.ofCodes (out.push 34)

partial def text : Json → String
  | null => "null" | bool b => if b then "true" else "false" | num s => s | str s => quote s
  | arr xs => "[" ++ Text.join "," (xs.map text) ++ "]"
  | obj xs => "{" ++ Text.join "," (xs.map fun (k, v) => quote k ++ ":" ++ text v) ++ "}"

def get (j : Json) (k : String) : Json := match j with
  | obj xs => ((xs.find? (·.1 == k)).map (·.2)).getD null
  | _ => null

def str? : Json → Option String
  | str s => some s | num s => some s | bool b => some (if b then "true" else "false") | _ => none

def elems : Json → Array Json
  | arr xs => xs | _ => #[]

def fields : Json → Array (String × Json)
  | obj xs => xs | _ => #[]

partial def ws (cs : Array Nat) (i : Nat) : Nat := if i < cs.size && String.blank cs[i]! then ws cs (i + 1) else i

def hexVal (c : Nat) : Nat := if isDigit c then c - 48 else if 97 ≤ c then c - 87 else c - 55
def hex4 (cs : Array Nat) (i : Nat) : Nat := ((hexVal cs[i]! * 16 + hexVal cs[i+1]!) * 16 + hexVal cs[i+2]!) * 16 + hexVal cs[i+3]!

partial def string (cs : Array Nat) (i : Nat) (out : Array Nat) : Except String (String × Nat) :=
  if cs.size ≤ i then .error "a string without an end"
  else
    let c := cs[i]!
    if c == 34 then .ok (Text.ofCodes out, i + 1)
    else if c != 92 then string cs (i + 1) (out.push c)
    else
      let e := cs[i+1]!
      if e == 117 then
        let n := hex4 cs (i + 2)
        if 0xD800 ≤ n && n < 0xDC00 && cs[i+6]! == 92 && cs[i+7]! == 117 then
          string cs (i + 12) (out.push (0x10000 + (n - 0xD800) * 1024 + (hex4 cs (i + 8) - 0xDC00)))
        else string cs (i + 6) (out.push n)
      else
        let c := if e == 110 then 10 else if e == 116 then 9 else if e == 114 then 13 else if e == 98 then 8 else if e == 102 then 12 else e
        string cs (i + 2) (out.push c)

def word? (cs : Array Nat) (i : Nat) (w : String) : Bool := Text.same (Text.ofCodes (cs.extract i (i + w.length))) w

partial def numeral (cs : Array Nat) (i : Nat) : Nat :=
  let c := cs[i]!
  if i < cs.size && (isDigit c || c == 45 || c == 43 || c == 46 || c == 101 || c == 69) then numeral cs (i + 1) else i

mutual
partial def value (cs : Array Nat) (i : Nat) : Except String (Json × Nat) := do
  let i := ws cs i
  let c := cs[i]!
  if c == 34 then let (s, j) ← string cs (i + 1) #[]; return (.str s, j)
  if c == 123 then
    let j := ws cs (i + 1)
    if cs[j]! == 125 then return (.obj #[], j + 1)
    return ← members cs j #[]
  if c == 91 then
    let j := ws cs (i + 1)
    if cs[j]! == 93 then return (.arr #[], j + 1)
    return ← elements cs j #[]
  if word? cs i "true" then return (.bool true, i + 4)
  if word? cs i "false" then return (.bool false, i + 5)
  if word? cs i "null" then return (.null, i + 4)
  let j := numeral cs i
  if j == i then throw "not JSON"
  return (.num (Text.ofCodes (cs.extract i j)), j)
partial def members (cs : Array Nat) (i : Nat) (out : Array (String × Json)) : Except String (Json × Nat) := do
  let i := ws cs i
  if cs[i]! != 34 then throw "an object without a name"
  let (k, j) ← string cs (i + 1) #[]
  let j := ws cs j
  if cs[j]! != 58 then throw "a name without a value"
  let (v, j) ← value cs (j + 1)
  let j := ws cs j
  if cs[j]! == 44 then members cs (j + 1) (out.push (k, v))
  else if cs[j]! == 125 then return (.obj (out.push (k, v)), j + 1)
  else throw "an object without an end"
partial def elements (cs : Array Nat) (i : Nat) (out : Array Json) : Except String (Json × Nat) := do
  let (v, j) ← value cs i
  let j := ws cs j
  if cs[j]! == 44 then elements cs (j + 1) (out.push v)
  else if cs[j]! == 93 then return (.arr (out.push v), j + 1)
  else throw "a list without an end"
end

def parse (s : String) : Except String Json := do
  let cs := Text.codes s
  let (v, i) ← value cs 0
  if ws cs i < cs.size then throw "words after the JSON"
  return v

end Json
end Arest
