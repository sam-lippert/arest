import Arest.Base
/-! What the functions are that a host has of its own. Given are only id, the selectors, tl, apndl, null, atom, eq and
apply, and of atoms the characters, the atom that characters make, the number of a character and the character of a
number. Every other function of `Base` is defined here over these. The shared file has each definition as `= name`, and `laws`
compares it on every host, Lean among them, with what the host has under the name. -/
namespace Arest.Native

/-! ### Given of atoms. A numeral and its number are one atom. -/

@[noinline] def chars (s : String) : List String := s.toList.map String.singleton
@[noinline] def text (cs : List String) : String := String.join cs
@[noinline] def code (c : String) : Nat := match c.toList with | c :: _ => c.toNat | [] => 0
@[noinline] def char (n : Nat) : String := String.singleton (Char.ofNat n)
@[noinline] def shown (n : Nat) : String := toString n
@[noinline] def value (s : String) : Nat := s.toNat!
@[noinline] def same (a b : String) : Bool := a == b

/-! ### Sequences -/

variable {α β : Type}

def onto : List α → List α → List α
  | [], out => out
  | x :: xs, out => onto xs (x :: out)
def reverse (xs : List α) : List α := onto xs []
def cat : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: cat xs ys
def apndr (xs : List α) (y : α) : List α := cat xs [y]

/-! ### Numbers: the digits of a numeral, the last one first and no zero at the end, each as many units as it says -/

abbrev Digit := List Unit
@[noinline] def sameDigit (a b : Digit) : Bool := a == b
def one : Digit := [()]
def ten : Digit := [(), (), (), (), (), (), (), (), (), ()]
def table : List (String × Digit) :=
  [("0", []), ("1", [()]), ("2", [(), ()]), ("3", [(), (), ()]), ("4", [(), (), (), ()]), ("5", [(), (), (), (), ()]),
   ("6", [(), (), (), (), (), ()]), ("7", [(), (), (), (), (), (), ()]), ("8", [(), (), (), (), (), (), (), ()]),
   ("9", [(), (), (), (), (), (), (), (), ()])]
def digitOf (c : String) : List (String × Digit) → Digit
  | [] => []
  | (d, u) :: t => if same d c then u else digitOf c t
def charOf (u : Digit) : List (String × Digit) → String
  | [] => "0"
  | (d, v) :: t => if sameDigit v u then d else charOf u t
def digitsOf : List String → List Digit
  | [] => []
  | c :: cs => digitOf c table :: digitsOf cs
def charsOf : List Digit → List String
  | [] => []
  | u :: n => charOf u table :: charsOf n
/-- A digit before others, where it is not the only one and nothing. -/
def before (u : Digit) (n : List Digit) : List Digit := match u, n with
  | [], [] => []
  | u, n => u :: n
def trimmed : List Digit → List Digit
  | [] => []
  | u :: n => before u (trimmed n)
def digits (n : Nat) : List Digit := trimmed (reverse (digitsOf (chars (shown n))))
def number (n : List Digit) : Nat := match n with
  | [] => 0
  | n => value (text (charsOf (reverse n)))

/-- A digit without the units of another, if it has them. -/
def without : Digit → Digit → Option Digit
  | u, [] => some u
  | [], _ :: _ => none
  | _ :: u, _ :: v => without u v
def low : List Digit → Digit | [] => [] | u :: _ => u
def high : List Digit → List Digit | [] => [] | _ :: n => n

/-- a + b + c, where c is what is carried. -/
def plus : List Digit → List Digit → Digit → List Digit
  | [], [], c => before c []
  | x :: a, b, c =>
    let u := cat c (cat x (low b))
    match without u ten with
    | none => u :: plus a (high b) []
    | some v => v :: plus a (high b) one
  | [], y :: b, c =>
    let u := cat c y
    match without u ten with
    | none => u :: plus [] b []
    | some v => v :: plus [] b one
/-- a - b - c, where that is not less than nothing. -/
def minus : List Digit → List Digit → Digit → List Digit
  | [], _, _ => []
  | x :: a, b, c => match without (cat ten x) (cat c (low b)) with
    | none => []
    | some u => match without u ten with
      | none => before u (minus a (high b) one)
      | some v => before v (minus a (high b) [])
inductive Order where
  | less | same | more
/-- How two numbers stand: as what stands behind the first digits does, or else as these do. -/
def order : List Digit → List Digit → Order
  | [], [] => .same
  | _ :: _, [] => .more
  | [], _ :: _ => .less
  | x :: a, y :: b => match order a b with
    | .same => match without x y with
      | none => .less
      | some [] => .same
      | some _ => .more
    | o => o
def under (a b : List Digit) : Bool := match order a b with | .less => true | _ => false
def asOften (a : List Digit) : Digit → List Digit
  | [] => []
  | _ :: u => plus a (asOften a u) []
def product (a : List Digit) : List Digit → List Digit
  | [] => []
  | y :: b => plus (asOften a y) (before [] (product a b)) []
/-- How often b goes into r, ten times at most, and what is left. -/
def often (b : List Digit) : Digit → Digit → List Digit → Digit × List Digit
  | [], u, r => (u, r)
  | _ :: more, u, r => if under r b then (u, r) else often b more (() :: u) (minus r b [])
def parted (b : List Digit) : List Digit → List Digit × List Digit
  | [] => ([], [])
  | x :: a =>
    let (q, r) := parted b a
    let (u, r) := often b ten [] (before x r)
    (before u q, r)

def add (a b : Nat) : Nat := number (plus (digits a) (digits b) [])
def monus (a b : Nat) : Nat := let a := digits a; let b := digits b; if under a b then 0 else number (minus a b [])
def times (a b : Nat) : Nat := number (product (digits a) (digits b))
def over (a b : Nat) : Nat := match digits b with | [] => 0 | b => number (parted b (digits a)).1
def rest (a b : Nat) : Nat := match digits b with | [] => a | b => number (parted b (digits a)).2
def lt (a b : Nat) : Bool := under (digits a) (digits b)

/-! ### Places -/

@[noinline] def sameNat (a b : Nat) : Bool := a == b
def length : List α → Nat
  | [] => 0
  | _ :: xs => add (length xs) 1
def at' (none : α) : List α → Nat → α
  | [], _ => none
  | x :: xs, i => if sameNat i 0 then x else at' none xs (monus i 1)
def drop : List α → Nat → List α
  | [], _ => []
  | x :: xs, i => if sameNat i 0 then x :: xs else drop xs (monus i 1)
def take : List α → Nat → List α
  | [], _ => []
  | x :: xs, i => if sameNat i 0 then [] else x :: take xs (monus i 1)
def extract (xs : List α) (i j : Nat) : List α := drop (take xs j) i
def set : List α → Nat → α → List α
  | [], _, _ => []
  | x :: xs, i, y => if sameNat i 0 then y :: xs else x :: set xs (monus i 1) y

/-! ### Texts -/

def size (s : String) : Nat := length (chars s)
def codesOf : List String → List Nat
  | [] => []
  | c :: cs => code c :: codesOf cs
def codes (s : String) : List Nat := codesOf (chars s)
def charsAt : List Nat → List String
  | [] => []
  | n :: ns => char n :: charsAt ns
def ofCodes (ns : List Nat) : String := text (charsAt ns)
def sub (s : String) (i j : Nat) : String := text (extract (chars s) i j)
def parts (sep : String) : List String → List String
  | [] => []
  | [x] => [x]
  | x :: xs => x :: sep :: parts sep xs
def join (sep : String) (xs : List String) : String := text (parts sep xs)
/-- What comes after one text in another that starts with it. -/
def after : List String → List String → Option (List String)
  | cs, [] => some cs
  | [], _ :: _ => none
  | c :: cs, d :: ds => if same c d then after cs ds else none
/-- The parts of a text; what of it is still to go over a separator that was found is passed by. -/
def pieces (sep : List String) : List String → List String → List String → List String
  | [], _, out => [text (reverse out)]
  | _ :: cs, _ :: skip, out => pieces sep cs skip out
  | c :: cs, [], out => match after (c :: cs) sep with
    | none => pieces sep cs [] (c :: out)
    | some _ => text (reverse out) :: pieces sep cs (high' sep) []
where high' : List String → List String | [] => [] | _ :: s => s
def split (s sep : String) : List String := pieces (chars sep) (chars s) [] []
def first : List String → List String → Bool
  | _, [] => false
  | [], _ :: _ => true
  | c :: cs, d :: ds => if same c d then first cs ds else lt (code c) (code d)
def less (a b : String) : Bool := first (chars a) (chars b)

/-! ### Stores: sequences of cells ⟨CELL, name, contents⟩ -/

structure Cell (β : Type) where
  tag : String
  name : Atom
  contents : β
@[noinline] def sameName (a b : Atom) : Bool := a == b
def fetch (none : β) : List (Cell β) → Atom → β
  | [], _ => none
  | c :: s, k => if sameName c.name k then c.contents else fetch none s k
def has : List (Cell β) → Atom → Bool
  | [], _ => false
  | c :: s, k => if sameName c.name k then true else has s k
def store : List (Cell β) → Atom → β → List (Cell β)
  | [], k, x => [⟨"CELL", k, x⟩]
  | c :: s, k, x => if sameName c.name k then ⟨"CELL", k, x⟩ :: s else c :: store s k x
def values : List (Cell β) → List β
  | [] => []
  | c :: s => c.contents :: values s

end Arest.Native
