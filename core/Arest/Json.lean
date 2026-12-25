/-! JSON, read and written. -/
namespace Arest

inductive Json where
  | null | bool (b : Bool) | num (s : String) | str (s : String) | arr (xs : Array Json) | obj (xs : Array (String × Json))
  deriving Inhabited, Repr

namespace Json

def hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def quote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\"" | '\\' => out ++ "\\\\" | '\n' => out ++ "\\n" | '\r' => out ++ "\\r" | '\t' => out ++ "\\t"
      | c => if c.toNat < 32 then (out ++ "\\u00").push (hex (c.toNat / 16)) |>.push (hex (c.toNat % 16)) else out.push c
  return out.push '"'

partial def text : Json → String
  | null => "null" | bool b => toString b | num s => s | str s => quote s
  | arr xs => "[" ++ ",".intercalate (xs.toList.map text) ++ "]"
  | obj xs => "{" ++ ",".intercalate (xs.toList.map fun (k, v) => quote k ++ ":" ++ text v) ++ "}"

def get (j : Json) (k : String) : Json := match j with
  | obj xs => ((xs.find? (·.1 == k)).map (·.2)).getD null
  | _ => null

def str? : Json → Option String
  | str s => some s | num s => some s | bool b => some (toString b) | _ => none

def items : Json → Array Json
  | arr xs => xs | _ => #[]

def fields : Json → Array (String × Json)
  | obj xs => xs | _ => #[]

private def ws : List Char → List Char
  | c :: cs => if c.isWhitespace then ws cs else c :: cs
  | [] => []

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 55

private partial def string (cs : List Char) (acc : String) : Except String (String × List Char) :=
  match cs with
  | '"' :: r => .ok (acc, r)
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    let n := ((hexVal a * 16 + hexVal b) * 16 + hexVal c) * 16 + hexVal d
    match r with
    | '\\' :: 'u' :: e :: f :: g :: h :: r' =>
      if n ≥ 0xD800 && n < 0xDC00 then
        let m := ((hexVal e * 16 + hexVal f) * 16 + hexVal g) * 16 + hexVal h
        string r' (acc.push (Char.ofNat (0x10000 + (n - 0xD800) * 1024 + (m - 0xDC00))))
      else string r (acc.push (Char.ofNat n))
    | _ => string r (acc.push (Char.ofNat n))
  | '\\' :: c :: r => string r (acc.push (match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | 'b' => '\x08' | 'f' => '\x0c' | c => c))
  | c :: r => string r (acc.push c)
  | [] => .error "a string without an end"

mutual
private partial def value (cs : List Char) : Except String (Json × List Char) :=
  match ws cs with
  | '"' :: r => do let (s, r) ← string r ""; return (.str s, r)
  | '{' :: r => match ws r with
    | '}' :: r => .ok (.obj #[], r)
    | r => members r #[]
  | '[' :: r => match ws r with
    | ']' :: r => .ok (.arr #[], r)
    | r => elements r #[]
  | 't' :: 'r' :: 'u' :: 'e' :: r => .ok (.bool true, r)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => .ok (.bool false, r)
  | 'n' :: 'u' :: 'l' :: 'l' :: r => .ok (.null, r)
  | cs =>
    let n := cs.takeWhile fun c => c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'
    if n.isEmpty then .error "not JSON" else .ok (.num (String.ofList n), cs.drop n.length)
private partial def members (cs : List Char) (acc : Array (String × Json)) : Except String (Json × List Char) :=
  match ws cs with
  | '"' :: r => do
    let (k, r) ← string r ""
    match ws r with
    | ':' :: r =>
      let (v, r) ← value r
      match ws r with
      | ',' :: r => members r (acc.push (k, v))
      | '}' :: r => return (.obj (acc.push (k, v)), r)
      | _ => throw "an object without an end"
    | _ => throw "a name without a value"
  | _ => .error "an object without a name"
private partial def elements (cs : List Char) (acc : Array Json) : Except String (Json × List Char) := do
  let (v, r) ← value cs
  match ws r with
  | ',' :: r => elements r (acc.push v)
  | ']' :: r => return (.arr (acc.push v), r)
  | _ => throw "a list without an end"
end

def parse (s : String) : Except String Json := do
  let (v, r) ← value s.toList
  if (ws r).isEmpty then return v else throw "words after the JSON"

end Json
end Arest
