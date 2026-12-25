import Std.Data.TreeSet
import Std.Data.TreeMap
import Std.Data.TreeMap.Raw
/-! The objects of Backus's FFP (13.2) and the functions of them that a host has: an atom, a sequence, and a store of
cells, which is a sequence whose members are found by their names. Every other function of the program is written over
these, with his forms composition, construction, condition, constant, apply to all and insert. -/
namespace Ast

/-- What names a cell. A numeral and its number are one atom. -/
inductive Atom where
  | num (n : Nat)
  | text (s : String)
  deriving BEq, Hashable, Inhabited, DecidableEq, Ord

/-- For a column and what its value hashes to, the places of the rows. -/
abbrev Index := Std.TreeMap (Nat × UInt64) (Std.TreeSet Nat) (compareLex (compareOn (·.1)) (compareOn (·.2)))
/-- Cells in the order they were first stored, and the place of each name. A state and the one before it share what is the
same in both, so a change costs the same however many cells there are.

`index` serves restriction: for a column and what its value hashes to, the places of the rows. `plain` says whether every
cell is a row, a sequence under a number, so that the index has them all. -/
structure Cells (β : Type) where
  cells : Std.TreeMap.Raw Nat (Atom × β) := {}
  places : Std.TreeMap Atom Nat := {}
  index : Index := {}
  plain : Bool := true

instance : Inhabited (Cells β) := ⟨{}⟩

/-- An object. -/
inductive Ob where
  | num (n : Nat)
  | text (s : String)
  | list (xs : List Ob)
  | cells (s : Cells Ob)
  deriving Inhabited

abbrev Store := Cells Ob

namespace Ob

@[noinline] def ofNat (n : Nat) : Ob := .num n
@[noinline] def ofText (s : String) : Ob := .text s
@[noinline] def ofList (xs : List Ob) : Ob := .list xs
@[noinline] def ofStore (s : Store) : Ob := .cells s
instance : Coe String Ob := ⟨ofText⟩
instance : Coe Nat Ob := ⟨ofNat⟩
instance (n : Nat) : OfNat Ob n := ⟨ofNat n⟩
/-- φ, the empty sequence: what stands where nothing is known. -/
def nil : Ob := ofList []

/-- The members of a sequence. -/
@[noinline] def items : Ob → List Ob
  | .list xs => xs
  | .cells s => s.cells.values.map fun (k, x) => .list [.text "CELL", match k with | .num n => .num n | .text s => .text s, x]
  | _ => []
@[noinline] def isNil : Ob → Bool
  | .list xs => xs.isEmpty
  | .cells s => s.cells.isEmpty
  | _ => false
/-- An atom that is not φ. -/
@[noinline] def atomic : Ob → Bool | .num _ | .text _ => true | _ => false
/-- The characters of an atom. -/
@[noinline] def shown : Ob → String | .text s => s | .num n => toString n | _ => ""
@[noinline] def number : Ob → Nat | .num n => n | .text s => s.toNat?.getD 0 | _ => 0
/-- The selector `i`, counted from 1; φ where there is no such member. -/
@[noinline] def part (x : Ob) (i : Nat) : Ob := if i == 0 then nil else x.items.getD (i - 1) nil

partial def eq (x y : Ob) : Bool :=
  if x.atomic || y.atomic then x.atomic && y.atomic && x.shown == y.shown
  else x.items.length == y.items.length && (x.items.zip y.items).all fun (a, b) => eq a b
@[noinline] def same (x y : Ob) : Bool := eq x y
instance : BEq Ob := ⟨same⟩
/-- Whether it is this atom. -/
@[inline] def is (x : Ob) (s : String) : Bool := same x (ofText s)

def isNumeral (s : String) : Bool :=
  s == "0" || (s.length < 16 && s.all Char.isDigit && s != "" && !s.startsWith "0")
def key : Ob → Atom
  | .num n => .num n
  | .text s => if isNumeral s then .num s.toNat! else .text s
  | _ => .text ""
end Ob

/-- The same for objects that are the same. -/
partial def Ob.hash (x : Ob) : UInt64 := if x.atomic then Hashable.hash x.shown else x.items.foldl (fun h y => mixHash h y.hash) 7

/-! ### Stores (13.3.4) -/

namespace Cells
@[noinline] def empty : Store := {}
/-- `↑k`, or what stands for none. -/
@[noinline] def fetch (none : Ob) (s : Store) (k : Ob) : Ob :=
  match (s.places[k.key]?).bind (s.cells[·]?) with | some c => c.2 | .none => none
@[noinline] def has (s : Store) (k : Ob) : Bool := s.places.contains k.key

/-- The row at a place, put into the index or taken out of it, where it differs from another. -/
def noted (put : Bool) (i : Nat) : Nat → List Ob → List Ob → Index → Index
  | _, [], _, m => m
  | c, x :: xs, ys, m =>
    let m := if (ys.head?.any (Ob.same x ·)) then m else
      let k := (c, x.hash)
      let at' := m[k]?.getD {}
      if put then m.insert k (at'.insert i) else let left := at'.erase i; if left.isEmpty then m.erase k else m.insert k left
    noted put i (c + 1) xs ys.tail m
def isRow : Ob → Bool | .list _ => true | _ => false

/-- `↓k`: the cell of the name replaced, or put behind the others. -/
@[noinline] def store (s : Store) (k : Ob) (x : Ob) : Store :=
  let plain := s.plain && isRow x && (match k.key with | .num _ => true | _ => false)
  let to := fun (i : Nat) (was : Option (Atom × Ob)) => if !plain then {} else
    let was := was.elim [] (·.2.items)
    noted true i 1 x.items was (noted false i 1 was x.items s.index)
  match s.places[k.key]? with
  | some i => { s with cells := s.cells.insert i (k.key, x), plain, index := to i s.cells[i]? }
  | none => { cells := s.cells.insert s.cells.size (k.key, x), places := s.places.insert k.key s.cells.size, plain, index := to s.cells.size none }
/-- What the cells hold, in the order they were first stored. -/
@[noinline] def values (s : Store) : List Ob := s.cells.values.map (·.2)
def nameOf : Atom → Ob | .num n => .num n | .text s => .text s
@[noinline] def names (s : Store) : List Ob := s.cells.values.map fun (k, _) => nameOf k
@[noinline] def size (s : Store) : Nat := s.cells.size
end Cells

/-- An object that is a store. -/
@[noinline] def Ob.asStore : Ob → Store
  | .cells s => s
  | .list xs => xs.foldl (fun s c => if s.has (c.part 2) then s else s.store (c.part 2) (c.part 3)) {}
  | _ => {}

namespace Cells
/-- The cell of the name, φ where there is none. -/
@[inline] def at' (s : Store) (k : Ob) : Ob := s.fetch .nil k
/-- The names of the cells whose contents have these values at these places, in their order: what restriction (Codd 1970,
2.1.5) asks of a relation. -/
@[noinline] def places' (cs vs : List Ob) (s : Store) : List Ob :=
  let want := cs.zip vs
  let good := fun (x : Ob) => want.all fun (c, v) => x.part c.number == v
  -- of the columns that the index has, the one with the fewest rows
  let sets := if !s.plain then [] else (want.filter fun (c, v) => c.number != 0 && !v.isNil).map fun (c, v) => s.index[(c.number, v.hash)]?.getD {}
  match sets with
  | [] => (s.cells.values.filter fun (_, x) => good x).map fun (k, _) => nameOf k
  | t :: ts => ((ts.foldl (fun a b => if b.size < a.size then b else a) t).toList.filterMap fun i => s.cells[i]?).filterMap fun (k, x) =>
    if good x then some (nameOf k) else none
end Cells

/-! ### Backus's forms over sequences: apply to all, and insert -/

namespace Sq
variable {α β γ : Type}

/-- `αf` -/
@[noinline] def each (f : α → β) (xs : List α) : List β := xs.map f
/-- `/f∘apndr`: f of each member and of what comes after it. -/
@[noinline] def insert (f : α → β → β) (xs : List α) (b : β) : β := xs.foldr f b
@[inline] def fold (f : β → α → β) (b : β) (xs : List α) : β := insert (fun x b => f b x) xs.reverse b
@[inline] def keep (p : α → Bool) (xs : List α) : List α := insert (fun x ys => if p x then x :: ys else ys) xs []
@[inline] def pick (f : α → Option β) (xs : List α) : List β := insert (fun x ys => match f x with | some y => y :: ys | none => ys) xs []
/-- The sequences one after the other. -/
@[noinline] def flat (xs : List (List α)) : List α := xs.flatten
@[inline] def gather (f : α → List β) (xs : List α) : List β := flat (each f xs)
@[inline] def any (p : α → Bool) (xs : List α) : Bool := !(keep p xs).isEmpty
@[inline] def all (p : α → Bool) (xs : List α) : Bool := (keep (fun x => !p x) xs).isEmpty
@[inline] def find? (p : α → Bool) (xs : List α) : Option α := match keep p xs with | x :: _ => some x | [] => none
def zip : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zip xs ys
  | _, _ => []
def countFrom : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: countFrom (i + 1) xs
/-- Each member with its place, counted from 1. -/
def numbered (xs : List α) : List (Nat × α) := countFrom 1 xs
def without : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: without i xs
def fill : Nat → α → List α
  | 0, _ => []
  | k + 1, x => x :: fill k x
def last? : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: xs => last? xs
def init : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: init xs
def take : Nat → List α → List α
  | k + 1, x :: xs => x :: take k xs
  | _, _ => []
def drop : Nat → List α → List α
  | k + 1, _ :: xs => drop k xs
  | _, xs => xs
end Sq

/-- Whether an object is a member. -/
def member (x : Ob) (xs : List Ob) : Bool := Sq.any (fun y => x == y) xs
/-- A member put in place `i`, counted from 1; φ stands in the places before it that there were not. -/
def put : Nat → Ob → List Ob → List Ob
  | 0, _, xs => xs
  | 1, v, xs => v :: (match xs with | [] => [] | _ :: xs => xs)
  | i + 1, v, xs => (match xs with | [] => .nil | x :: _ => x) :: put i v (match xs with | [] => [] | _ :: xs => xs)

/-! ### Texts -/

namespace Text
@[noinline] def cat (a b : String) : String := a ++ b
@[noinline] def size (s : String) : Nat := s.length
/-- The characters, each the number that Unicode gives it. -/
@[noinline] def codes (s : String) : List Nat := s.toList.map (·.toNat)
@[noinline] def ofCodes (cs : List Nat) : String := String.ofList (cs.map Char.ofNat)
/-- The characters from one place to before another. -/
@[noinline] def sub (s : String) (i j : Nat) : String := String.ofList ((s.toList.take j).drop i)
/-- The parts between the places where a text stands; the text is not empty. -/
@[noinline] def split (s sep : String) : List String := s.splitOn sep
@[noinline] def join (sep : String) (xs : List String) : String := sep.intercalate xs
@[noinline] def same (a b : String) : Bool := a == b
/-- In the order of their characters. -/
@[noinline] def less (a b : String) : Bool := decide (a < b)

@[inline] def starts (s p : String) : Bool := same (sub s 0 (size p)) p
def ends (s p : String) : Bool := let n := size s; let k := size p; if n < k then false else same (sub s (n - k) n) p
def swap (s a b : String) : String := join b (split s a)
def rest (s : String) (n : Nat) : String := sub s n (size s)
def upto (s : String) (n : Nat) : String := sub s 0 n
def butLast (s : String) (n : Nat) : String := sub s 0 (size s - n)
/-- The letters from A to Z small, and the other way round. No other letter is changed, so every host does the same. -/
def lower (s : String) : String := ofCodes (Sq.each (fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c) (codes s))
def upper (s : String) : String := ofCodes (Sq.each (fun c => if 97 ≤ c && c ≤ 122 then c - 32 else c) (codes s))
def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def allDigits (s : String) : Bool := s != "" && Sq.all digit (codes s)
def toNat (s : String) : Nat := Sq.fold (fun n c => n * 10 + (c - 48)) 0 (codes s)
def isUpper (s : String) : Bool := match codes s with | c :: _ => 65 ≤ c && c ≤ 90 | [] => false
def blank (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13
def skipBlank : List Nat → List Nat
  | c :: cs => if blank c then skipBlank cs else c :: cs
  | [] => []
def strip (s : String) : String := ofCodes (skipBlank (skipBlank (codes s)).reverse).reverse
end Text

/-- An atom that is the same for objects that are the same, and for no others. -/
def nameOf (x : Ob) : Nat → String
  | 0 => ""
  | k + 1 => if x.atomic then (Ob.ofNat (Text.size x.shown)).shown ++ ":" ++ x.shown else "(" ++ Text.join "" (Sq.each (fun y => nameOf y k) x.items) ++ ")"
def named (x : Ob) : Ob := .ofText (nameOf x 20)
/-- The members under their names, each once, where it first stands. -/
def once (xs : List Ob) : Store := Sq.fold (fun s x => let id := named x; if s.has id then s else s.store id x) .empty xs
def distinct (xs : List Ob) : List Ob := (once xs).values
/-- The members of the second that are not in the first. -/
def fewer (xs ys : List Ob) : List Ob := let s := once xs; Sq.keep (fun y => !s.has (named y)) ys

/-! ### Metacomposition (13.3.2): `(ρ⟨x₁…xₙ⟩):y = (ρx₁):⟨⟨x₁…xₙ⟩, y⟩`

An ability is what every kind of object can be asked: the kind stands first in the object, and its definition answers.
`ability join (o …) … where "fact" => Fact.join, …` is that function in Lean. The shared file has one definition for
each kind, with what it answers to each ability, and there `join` is nothing but application. -/

/-- The kind of an object: what it names first. -/
@[noinline] def Ob.kind (o : Ob) : String := (o.part 1).shown

open Lean in
syntax abilityCase := str " => " ident
open Lean in
syntax (docComment)? "ability " ident bracketedBinder* " : " term " := " term " where " abilityCase,+ : command

open Lean in
macro_rules
  | `($[$doc:docComment]? ability $n:ident $bs* : $ty := $d where $cs,*) => do
    let args ← bs.mapM fun b => match b with
      | `(bracketedBinder| ($x:ident : $_)) => pure x
      | _ => Macro.throwError "an ability has one name to a binder"
    let o := args[0]!
    let mut body ← `($(mkIdent (n.getId ++ `other)) $args*)
    let mut names ← `([])
    for c in cs.getElems.reverse do
      let `(abilityCase| $k:str => $f:ident) := c | Macro.throwError "a kind and its answer"
      body ← `(if $(mkIdent ``Text.same) ($(mkIdent ``Ob.kind) $o) $k then $f $args* else $body)
      names ← `(($k, ``$f) :: $names)
    let other := mkIdent (n.getId ++ `other)
    let d ← `(command| @[noinline] def $other $bs* : $ty := $d)
    let f ← `(command| $[$doc]? @[noinline] def $n $bs* : $ty := $body)
    let l ← `(command| def $(mkIdent (n.getId ++ `kinds)) : List (String × Lean.Name) := $names)
    return mkNullNode #[d, f, l]

end Ast
