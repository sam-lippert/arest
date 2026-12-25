import Std.Data.TreeSet
import Std.Data.TreeMap
/-! The objects of Backus's FFP (13.2) and the functions of them that a host has: an atom, a sequence, and a store of
cells, which is a sequence whose members are found by their names. Every other function of the program is written over
these, with his forms composition, construction, condition, constant, apply to all and insert. -/
namespace Ast

/-- What names a cell. A numeral and its number are one atom. -/
inductive Atom where
  | num (n : Nat)
  | text (s : String)
  deriving BEq, Hashable, Inhabited, DecidableEq
instance : Ord Atom := ⟨fun
  | .num a, .num b => compare a b
  | .num _, .text _ => .lt
  | .text _, .num _ => .gt
  | .text a, .text b => compare a b⟩

/-- Cells in the order they were first stored, as a tree whose left sides are full. A state and the one before it share what is
the same in both, so a change costs the same however many cells there are. -/
inductive Tree (β : Type) where
  | leaf
  | node (size : Nat) (left : Tree β) (name : Atom) (x : β) (right : Tree β)
  deriving Inhabited

namespace Tree
variable {β : Type}
def size : Tree β → Nat | leaf => 0 | node n .. => n
def push : Tree β → Atom → β → Tree β
  | leaf, k, x => node 1 leaf k x leaf
  | node n l j y r, k, x => if r.size < l.size then node (n + 1) l j y (push r k x) else node (n + 1) (node n l j y r) k x leaf
def get? : Tree β → Nat → Option (Atom × β)
  | leaf, _ => none
  | node _ l k x r, i => if i < l.size then get? l i else if i == l.size then some (k, x) else get? r (i - l.size - 1)
def set : Tree β → Nat → β → Tree β
  | leaf, _, _ => leaf
  | node n l k x r, i, y => if i < l.size then node n (set l i y) k x r else if i == l.size then node n l k y r else node n l k x (set r (i - l.size - 1) y)
/-- The cells in their order, and what comes after them. -/
def into : Tree β → List (Atom × β) → List (Atom × β)
  | leaf, out => out
  | node _ l k x r, out => into l ((k, x) :: into r out)
def toList (t : Tree β) : List (Atom × β) := t.into []
end Tree

/-- For a column and what its value hashes to, the places of the rows. -/
abbrev Index := Std.TreeMap (Nat × UInt64) (Std.TreeSet Nat) (compareLex (compareOn (·.1)) (compareOn (·.2)))

/-- A store of cells. `plain` says that every cell is a row: a sequence under the number of its place. Then the index has them
all, and nothing else has to know the names. -/
structure Cells (β : Type) where
  tree : Tree β := .leaf
  plain : Bool := true
  places : Std.TreeMap Atom Nat := {}
  index : Index := {}

instance {β : Type} : Inhabited (Cells β) := ⟨{}⟩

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

def ofAtom : Atom → Ob | .num n => .num n | .text s => .text s
def ofCell (c : Atom × Ob) : Ob := .list [.text "CELL", ofAtom c.1, c.2]
/-- The members of a sequence. -/
@[noinline] def items : Ob → List Ob
  | .list xs => xs
  | .cells s => s.tree.toList.map ofCell
  | _ => []
@[noinline] def isNil : Ob → Bool
  | .list xs => xs.isEmpty
  | .cells s => s.tree.toList.isEmpty
  | _ => false
/-- An atom that is not φ. -/
@[noinline] def atomic : Ob → Bool | .num _ | .text _ => true | _ => false
/-- The characters of an atom. -/
@[noinline] def shown : Ob → String | .text s => s | .num n => toString n | _ => ""
@[noinline] def number : Ob → Nat | .num n => n | .text s => s.toNat?.getD 0 | _ => 0
/-- The selector `i`, counted from 1; φ where there is no such member. -/
@[noinline] def part (x : Ob) (i : Nat) : Ob := if i == 0 then nil else x.items.getD (i - 1) nil

mutual
/-- Whether two objects are the same, whatever they are kept as. -/
def eq : Ob → Ob → Bool
  | .num n, y => (match y with | .num m => n == m | .text s => toString n == s | _ => false)
  | .text s, y => (match y with | .num m => s == toString m | .text t => s == t | _ => false)
  | .list xs, y => !y.atomic && eqs xs y.items
  | .cells ⟨t, _, _, _⟩, y => !y.atomic && (match eqTree t y.items with | some rest => rest.isEmpty | none => false)
def eqs : List Ob → List Ob → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && eqs xs ys
  | _, _ => false
/-- What is left of a sequence that starts with these cells. -/
def eqTree : Tree Ob → List Ob → Option (List Ob)
  | .leaf, ys => some ys
  | .node _ l k x r, ys => match eqTree l ys with
    | some (y :: rest) => (match y.items with
      | [c, j, z] => if c.atomic && c.shown == "CELL" && j.atomic && j.shown == (ofAtom k).shown && eq x z then eqTree r rest else none
      | _ => none)
    | _ => none
end
@[noinline] def same (x y : Ob) : Bool := eq x y
instance : BEq Ob := ⟨same⟩
/-- Whether it is this atom. -/
@[inline] def is (x : Ob) (s : String) : Bool := same x (ofText s)

mutual
/-- The same for objects that are the same. -/
def hash : Ob → UInt64
  | .num n => Hashable.hash (toString n)
  | .text s => Hashable.hash s
  | .list xs => hashes xs 7
  | .cells ⟨t, _, _, _⟩ => hashTree t 7
def hashes : List Ob → UInt64 → UInt64
  | [], h => h
  | x :: xs, h => hashes xs (mixHash h (hash x))
def hashTree : Tree Ob → UInt64 → UInt64
  | .leaf, h => h
  | .node _ l k x r, h =>
    hashTree r (mixHash (hashTree l h) (mixHash (mixHash (mixHash 7 (Hashable.hash "CELL")) (Hashable.hash (ofAtom k).shown)) (hash x)))
end

/-- The name of a cell that an atom gives. -/
def key : Ob → Atom
  | .num n => .num n
  | .text s => (match s.toNat? with | some n => if toString n == s then .num n else .text s | none => .text s)
  | _ => .text ""
end Ob

/-! ### Stores (13.3.4) -/

namespace Cells
@[noinline] def empty : Store := {}
@[noinline] def size (s : Store) : Nat := s.tree.size

/-- Where the cell of a name is. -/
def place (s : Store) (k : Atom) : Option Nat :=
  if s.plain then (match k with | .num n => if n != 0 && n ≤ s.tree.size then some (n - 1) else none | _ => none) else s.places[k]?
/-- `↑k`, or what stands for none. -/
@[noinline] def fetch (none : Ob) (s : Store) (k : Ob) : Ob :=
  match (s.place k.key).bind s.tree.get? with | some c => c.2 | .none => none
@[noinline] def has (s : Store) (k : Ob) : Bool := (s.place k.key).isSome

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
/-- The same store with its names in a map, and no index. -/
def byName (s : Store) : Store :=
  if s.plain then { tree := s.tree, plain := false, places := (s.tree.toList.zipIdx).foldl (fun m (c, i) => m.insert c.1 i) {} } else s
def storeNamed (s : Store) (k : Atom) (x : Ob) : Store := match s.places[k]? with
  | some i => { s with tree := s.tree.set i x }
  | none => { s with tree := s.tree.push k x, places := s.places.insert k s.tree.size }

/-- `↓k`: the cell of the name replaced, or put behind the others. -/
@[noinline] def store (s : Store) (k : Ob) (x : Ob) : Store :=
  match k.key with
  | .num n =>
    if s.plain && isRow x && n != 0 && n ≤ s.tree.size + 1 then
      let was := match s.tree.get? (n - 1) with | some c => c.2.items | none => []
      { tree := if n ≤ s.tree.size then s.tree.set (n - 1) x else s.tree.push (.num n) x,
        index := noted true (n - 1) 1 x.items was (noted false (n - 1) 1 was x.items s.index) }
    else storeNamed s.byName (.num n) x
  | k => storeNamed s.byName k x
/-- What the cells hold, in the order they were first stored. -/
@[noinline] def values (s : Store) : List Ob := s.tree.toList.map (·.2)
@[noinline] def names (s : Store) : List Ob := s.tree.toList.map fun c => .ofAtom c.1

/-- Whether a row has these values in these columns. -/
def agrees : List Ob → List Ob → Ob → Bool
  | c :: cs, v :: vs, x => Ob.same (x.part c.number) v && agrees cs vs x
  | _, _, _ => true
/-- The places that the index gives for each column whose value is known. -/
def noting (s : Store) : List Ob → List Ob → List (Std.TreeSet Nat)
  | c :: cs, v :: vs => if c.number == 0 || v.isNil then noting s cs vs else s.index[(c.number, v.hash)]?.getD {} :: noting s cs vs
  | _, _ => []
/-- The cells whose contents have these values in these columns, in their order: the restriction of a relation (Codd 1970,
2.1.5). The index has them, and of its columns the one with the fewest rows is read. -/
@[noinline] def restrict (cs vs : List Ob) (s : Store) : List Ob :=
  let all : List (Atom × Ob) := match if s.plain then s.noting cs vs else [] with
    | [] => s.tree.toList
    | t :: ts => (ts.foldl (fun (a b : Std.TreeSet Nat) => if b.size < a.size then b else a) t).toList.filterMap s.tree.get?
  (all.filter fun c => agrees cs vs c.2).map Ob.ofCell
end Cells

/-- An object that is a store. -/
@[noinline] def Ob.asStore : Ob → Store
  | .cells s => s
  | .list xs => xs.foldl (fun s c => if s.has (c.part 2) then s else s.store (c.part 2) (c.part 3)) {}
  | _ => {}
/-- The cell of the name, φ where there is none. -/
@[inline] def Cells.at' (s : Store) (k : Ob) : Ob := s.fetch .nil k

/-- Each member that was not one of these before, by what it hashes to. -/
def onceFrom (seen : Std.TreeMap UInt64 (List Ob)) : List Ob → List Ob
  | [] => []
  | x :: xs =>
    let these := seen[x.hash]?.getD []
    if these.any (Ob.same x) then onceFrom seen xs else x :: onceFrom (seen.insert x.hash (x :: these)) xs
/-- Each once, where it first stands. -/
@[noinline] def distinct (xs : List Ob) : List Ob := onceFrom {} xs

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

/-- The members of the second that are not in the first, each once. -/
def fewer (xs ys : List Ob) : List Ob := Sq.drop (distinct xs).length (distinct (xs ++ ys))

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
