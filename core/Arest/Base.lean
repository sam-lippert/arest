/-! What the definitions are written over: the objects of Backus's FFP and the few functions of them that a host has as
its own. A sequence, a store of cells and a text are the only structures there are. Each function here is given its
meaning in Lean; the host's own function of the same name does what is said here, and does it fast. Every other function
of the program is built from these. -/
namespace Arest

/-! ### Atoms -/

/-- What names a cell: a number or a text. -/
inductive Atom where
  | num (n : Nat)
  | text (s : String)
  deriving BEq, Inhabited, DecidableEq

/-- What can name a cell. -/
class Key (α : Type) where
  key : α → Atom

@[noinline] def Atom.ofNat (n : Nat) : Atom := .num n
@[noinline] def Atom.ofText (s : String) : Atom := .text s
instance : Key Nat := ⟨Atom.ofNat⟩
instance : Key String := ⟨Atom.ofText⟩

/-! ### Sequences -/

structure Array (α : Type) where
  of ::
  items : _root_.Array α
  deriving BEq, Hashable, Repr

namespace Array

@[noinline] def empty {α : Type} : Array α := ⟨#[]⟩
@[noinline] def size {α : Type} (xs : Array α) : Nat := xs.items.size
/-- The element at a place counted from 0, or what stands for none. -/
@[noinline] def at' {α : Type} (none : α) (xs : Array α) (i : Nat) : α := xs.items.getD i none
@[noinline] def push {α : Type} (xs : Array α) (x : α) : Array α := ⟨xs.items.push x⟩
@[noinline] def append {α : Type} (xs ys : Array α) : Array α := ⟨xs.items ++ ys.items⟩
@[noinline] def extract {α : Type} (xs : Array α) (i j : Nat) : Array α := ⟨xs.items.extract i j⟩
@[noinline] def set! {α : Type} (xs : Array α) (i : Nat) (x : α) : Array α := ⟨xs.items.setIfInBounds i x⟩

instance {α : Type} : Inhabited (Array α) := ⟨empty⟩
instance {α : Type} : EmptyCollection (Array α) := ⟨empty⟩
instance {α : Type} : Append (Array α) := ⟨append⟩

instance {α : Type} : GetElem? (Array α) Nat α (fun xs i => i < xs.size) where
  getElem xs i h := xs.items[i]'h
  getElem? xs i := if i < xs.size then
      match xs.items[i]? with | some x => some (at' x xs i) | none => none
    else none
  getElem! xs i := at' default xs i

@[inline] def get? {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : Option α := if i < xs.size then some (at' default xs i) else none

@[specialize] def foldFrom {α β : Type} [Inhabited α] (f : β → α → β) (xs : Array α) (n i : Nat) (b : β) : β :=
  if i < n then foldFrom f xs n (i + 1) (f b (at' default xs i)) else b
termination_by n - i

@[inline] def foldl {α β : Type} [Inhabited α] (f : β → α → β) (b : β) (xs : Array α) : β := foldFrom f xs xs.size 0 b

@[specialize] def loop {α β : Type} {m : Type → Type} [Monad m] [Inhabited α] (xs : Array α) (n i : Nat) (b : β) (f : α → β → m (ForInStep β)) : m β :=
  if i < n then do
    match ← f (at' default xs i) b with
    | .done b => pure b
    | .yield b => loop xs n (i + 1) b f
  else pure b
termination_by n - i

instance {α : Type} {m : Type → Type} [Monad m] [Inhabited α] : ForIn m (Array α) α where
  forIn xs b f := loop xs xs.size 0 b f

@[inline] def map {α β : Type} [Inhabited α] (f : α → β) (xs : Array α) : Array β := xs.foldl (fun ys x => ys.push (f x)) empty
@[inline] def filter {α : Type} [Inhabited α] (f : α → Bool) (xs : Array α) : Array α := xs.foldl (fun ys x => if f x then ys.push x else ys) empty
@[inline] def filterMap {α β : Type} [Inhabited α] (f : α → Option β) (xs : Array α) : Array β :=
  xs.foldl (fun ys x => match f x with | some y => ys.push y | none => ys) empty
@[inline] def flatMap {α β : Type} [Inhabited α] (f : α → Array β) (xs : Array α) : Array β := xs.foldl (fun ys x => ys ++ f x) empty
def flatten {α : Type} (xs : Array (Array α)) : Array α := xs.foldl (· ++ ·) empty

@[specialize] def findFrom {α : Type} [Inhabited α] (f : α → Bool) (xs : Array α) (n i : Nat) : Nat :=
  if i < n then if f (at' default xs i) then i else findFrom f xs n (i + 1) else n
termination_by n - i

@[inline] def findIdx? {α : Type} [Inhabited α] (f : α → Bool) (xs : Array α) : Option Nat :=
  let n := xs.size
  let i := findFrom f xs n 0
  if i < n then some i else none
@[inline] def find? {α : Type} [Inhabited α] (f : α → Bool) (xs : Array α) : Option α :=
  let n := xs.size
  let i := findFrom f xs n 0
  if i < n then some (at' default xs i) else none
@[inline] def any {α : Type} [Inhabited α] (xs : Array α) (f : α → Bool) : Bool := let n := xs.size; findFrom f xs n 0 < n
@[inline] def all {α : Type} [Inhabited α] (xs : Array α) (f : α → Bool) : Bool := let n := xs.size; findFrom (fun x => !f x) xs n 0 == n
@[inline] def contains {α : Type} [Inhabited α] [BEq α] (xs : Array α) (x : α) : Bool := xs.any (· == x)
@[inline] def isEmpty {α : Type} (xs : Array α) : Bool := xs.size == 0
@[inline] def modify {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (f : α → α) : Array α := xs.set! i (f (at' default xs i))
@[inline] def back! {α : Type} [Inhabited α] (xs : Array α) : α := at' default xs (xs.size - 1)
@[inline] def back? {α : Type} [Inhabited α] (xs : Array α) : Option α := xs.get? (xs.size - 1)
@[inline] def pop {α : Type} (xs : Array α) : Array α := xs.extract 0 (xs.size - 1)

@[inline] def take {α : Type} (xs : Array α) (n : Nat) : Array α := xs.extract 0 n
@[inline] def drop {α : Type} (xs : Array α) (n : Nat) : Array α := xs.extract n xs.size

@[specialize] def findSomeFrom {α β : Type} [Inhabited α] (f : α → Option β) (xs : Array α) (n i : Nat) : Option β :=
  if i < n then match f (at' default xs i) with
    | some y => some y
    | none => findSomeFrom f xs n (i + 1)
  else none
termination_by n - i
@[inline] def findSome? {α β : Type} [Inhabited α] (f : α → Option β) (xs : Array α) : Option β := findSomeFrom f xs xs.size 0

@[specialize] def mapMFrom {α β : Type} {m : Type → Type} [Monad m] [Inhabited α] (f : α → m β) (xs : Array α) (n i : Nat) (ys : Array β) : m (Array β) :=
  if i < n then do mapMFrom f xs n (i + 1) (ys.push (← f (at' default xs i))) else pure ys
termination_by n - i
@[inline] def mapM {α β : Type} {m : Type → Type} [Monad m] [Inhabited α] (f : α → m β) (xs : Array α) : m (Array β) := mapMFrom f xs xs.size 0 empty

def rangeFrom (n i : Nat) (ys : Array Nat) : Array Nat := if i < n then rangeFrom n (i + 1) (ys.push i) else ys
termination_by n - i
def range (n : Nat) : Array Nat := rangeFrom n 0 empty
def replicate {α : Type} (n : Nat) (x : α) : Array α := match n with
  | 0 => empty
  | n + 1 => (replicate n x).push x

def listFrom {α : Type} [Inhabited α] (xs : Array α) (i : Nat) (out : List α) : List α := match i with
  | 0 => out
  | i + 1 => listFrom xs i (at' default xs i :: out)
def toList {α : Type} [Inhabited α] (xs : Array α) : List α := listFrom xs xs.size []
def ofListOnto {α : Type} : List α → Array α → Array α
  | [], out => out
  | x :: xs, out => ofListOnto xs (out.push x)

def zipIdx {α : Type} [Inhabited α] (xs : Array α) : Array (α × Nat) := (xs.foldl (fun (ys, i) x => (ys.push (x, i), i + 1)) (empty, 0)).1
def zipFrom {α β : Type} [Inhabited α] [Inhabited β] (xs : Array α) (ys : Array β) (n i : Nat) (out : Array (α × β)) : Array (α × β) :=
  if i < n then zipFrom xs ys n (i + 1) (out.push (at' default xs i, at' default ys i)) else out
termination_by n - i
def zip {α β : Type} [Inhabited α] [Inhabited β] (xs : Array α) (ys : Array β) : Array (α × β) :=
  zipFrom xs ys (if xs.size < ys.size then xs.size else ys.size) 0 empty
def reverse {α : Type} [Inhabited α] (xs : Array α) : Array α := ofListOnto xs.toList.reverse empty

end Array

instance {α : Type} [Inhabited α] : Std.ToStream (Array α) (List α) := ⟨Array.toList⟩

/-- The order of sequences of numbers. -/
def before : List Nat → List Nat → Bool
  | _, [] => false
  | [], _ => true
  | a :: as, b :: bs => a < b || (a == b && before as bs)

/-- The sequence of a list. -/
def _root_.List.seq {α : Type} (xs : List α) : Array α := Array.ofListOnto xs Array.empty

scoped syntax (priority := high) "#[" term,* "]" : term
scoped macro_rules
  | `(#[]) => `(Array.empty)
  | `(#[ $xs,* ]) => do
    let mut out ← `(Array.empty)
    for x in xs.getElems do out ← `(Array.push $out $x)
    return out

/-! ### Stores: sequences of cells, each found by its name (Backus 13.3.3) -/

structure Store (β : Type) where
  cells : List (Atom × β)
  deriving Inhabited

namespace Store
@[noinline] def empty {β : Type} : Store β := ⟨[]⟩
/-- `↑k`, or what stands for none. -/
@[noinline] def fetch {β : Type} (none : β) (s : Store β) (k : Atom) : β := ((s.cells.find? (·.1 == k)).map (·.2)).getD none
@[noinline] def has {β : Type} (s : Store β) (k : Atom) : Bool := s.cells.any (·.1 == k)
/-- `↓k`: the cell of the name replaced, or put behind the others. -/
@[noinline] def store {β : Type} (s : Store β) (k : Atom) (x : β) : Store β :=
  ⟨if s.cells.any (·.1 == k) then s.cells.map fun c => if c.1 == k then (k, x) else c else s.cells ++ [(k, x)]⟩
@[noinline] def remove {β : Type} (s : Store β) (k : Atom) : Store β := ⟨s.cells.filter (·.1 != k)⟩
/-- What the cells hold, in the order they were first stored. -/
@[noinline] def values {β : Type} (s : Store β) : Array β := ⟨(s.cells.map (·.2)).toArray⟩
end Store

/-- A finite function: a store whose cells keep their key. -/
structure HashMap (α β : Type) where
  s : Store (α × β)

namespace HashMap
variable {α β : Type}
instance : Inhabited (HashMap α β) := ⟨{ s := .empty }⟩
instance : EmptyCollection (HashMap α β) := ⟨{ s := .empty }⟩
@[inline] def insert [Key α] (h : HashMap α β) (k : α) (x : β) : HashMap α β := ⟨h.s.store (Key.key k) (k, x)⟩
@[inline] def contains [Key α] (h : HashMap α β) (k : α) : Bool := h.s.has (Key.key k)
@[inline] def erase [Key α] (h : HashMap α β) (k : α) : HashMap α β := ⟨h.s.remove (Key.key k)⟩
@[inline] def get? [Key α] [Inhabited α] [Inhabited β] (h : HashMap α β) (k : α) : Option β :=
  if h.s.has (Key.key k) then some (h.s.fetch default (Key.key k)).2 else none
@[inline] def getD [Key α] [Inhabited α] (h : HashMap α β) (k : α) (x : β) : β := (h.s.fetch (default, x) (Key.key k)).2
@[inline] def insertIfNew [Key α] (h : HashMap α β) (k : α) (x : β) : HashMap α β := if h.contains k then h else h.insert k x
@[inline] def toList [Inhabited α] [Inhabited β] (h : HashMap α β) : List (α × β) := h.s.values.toList
@[inline] def fold {γ : Type} [Inhabited α] [Inhabited β] (f : γ → α → β → γ) (c : γ) (h : HashMap α β) : γ := h.s.values.foldl (fun c (k, x) => f c k x) c
instance [Key α] [Inhabited α] [Inhabited β] : GetElem? (HashMap α β) α β (fun h k => (h.get? k).isSome) where
  getElem h k p := (h.get? k).get p
  getElem? h k := h.get? k
end HashMap

structure HashSet (α : Type) where
  s : Store α

namespace HashSet
variable {α : Type}
instance : Inhabited (HashSet α) := ⟨{ s := .empty }⟩
instance : EmptyCollection (HashSet α) := ⟨{ s := .empty }⟩
@[inline] def insert [Key α] (h : HashSet α) (k : α) : HashSet α := ⟨h.s.store (Key.key k) k⟩
@[inline] def contains [Key α] (h : HashSet α) (k : α) : Bool := h.s.has (Key.key k)
end HashSet

/-! ### Texts -/

namespace Text
@[noinline] def cat (a b : String) : String := a ++ b
/-- How many characters. -/
@[noinline] def size (s : String) : Nat := s.length
/-- The characters, each the number that Unicode gives it. -/
@[noinline] def codes (s : String) : Array Nat := ⟨(s.toList.map (·.toNat)).toArray⟩
@[noinline] def ofCodes (cs : Array Nat) : String := String.ofList (cs.items.toList.map Char.ofNat)
/-- The characters from one place to before another. -/
@[noinline] def sub (s : String) (i j : Nat) : String := String.ofList ((s.toList.take j).drop i)
/-- The parts between the places where a text stands; the text is not empty. -/
@[noinline] def split (s sep : String) : Array String := ⟨(s.splitOn sep).toArray⟩
@[noinline] def join (sep : String) (xs : Array String) : String := sep.intercalate xs.items.toList
@[noinline] def same (a b : String) : Bool := a == b
/-- In the order of their characters. -/
@[noinline] def less (a b : String) : Bool := decide (a < b)
@[noinline] def ofNat (n : Nat) : String := toString n
/-- Its bytes in UTF-8, and the text of bytes, empty where they are none. -/
@[noinline] def bytes (s : String) : Array Nat := ⟨(s.toUTF8.toList.map (·.toNat)).toArray⟩
@[noinline] def ofBytes (bs : Array Nat) : String := (String.fromUTF8? ⟨bs.items.map (·.toUInt8)⟩).getD ""
end Text

/-! ### Objects: what the shared text writes. An atom is a text or a number, and any other object a sequence of them. -/

inductive Ob where
  | text (s : String)
  | num (n : Nat)
  | list (xs : List Ob)
  deriving Inhabited

namespace Ob
@[noinline] def ofText (s : String) : Ob := .text s
@[noinline] def ofNat (n : Nat) : Ob := .num n
@[noinline] def ofList (xs : List Ob) : Ob := .list xs
/-- An atom, or nothing: the empty sequence is both. -/
@[noinline] def atom : Ob → Bool | .list xs => xs.isEmpty | _ => true
@[noinline] def isNil : Ob → Bool | .list xs => xs.isEmpty | _ => false
/-- The text of an atom. -/
@[noinline] def shown : Ob → String | .text s => s | .num n => toString n | _ => ""
@[noinline] def isText : Ob → String → Bool | .text s, t => s == t | _, _ => false
@[noinline] def number : Ob → Nat | .num n => n | _ => 0
@[noinline] def members : Ob → List Ob | .list xs => xs | _ => []
def toText (x : Ob) : String := if x.atom && !x.isNil then x.shown else ""
/-- Whether it is a number, which its text is not. -/
def isNum (x : Ob) : Bool := x.atom && !x.isNil && !x.isText x.shown
def toNat (x : Ob) : Nat := if x.isNum then x.number else 0
def items (x : Ob) : List Ob := if x.atom then [] else x.members
end Ob

/-! What is found by several names at once is found by all of them in one text, with the character 0 between them. -/
def nameOf (xs : List String) : String := Text.join (Text.ofCodes #[0]) xs.seq
@[noinline] def numeral (n : Nat) : String := Text.ofNat n
instance : Key (Nat × Nat) := ⟨fun (a, b) => .ofText (nameOf [numeral a, numeral b])⟩
instance : Key (Nat × String) := ⟨fun (a, b) => .ofText (nameOf [numeral a, b])⟩
instance : Key (Nat × Bool) := ⟨fun (a, b) => .ofNat (a * 2 + (if b then 1 else 0))⟩
instance : Key (List Nat) := ⟨fun xs => .ofText (nameOf (xs.map numeral))⟩
instance : Key (String × List String) := ⟨fun (a, bs) => .ofText (nameOf (a :: bs))⟩

end Arest

/-- A list with each of its members once, where it first stands. -/
@[specialize] def List.uniqueOnto {α : Type} [BEq α] : List α → List α → List α
  | [], out => out
  | x :: xs, out => List.uniqueOnto xs (if out.any (· == x) then out else out ++ [x])
@[inline] def List.unique {α : Type} [BEq α] (xs : List α) : List α := List.uniqueOnto xs []

/-! Functions of texts by these. -/
namespace String
open Arest

@[inline] def starts (s p : String) : Bool := Text.same (Text.sub s 0 (Text.size p)) p
def ends (s p : String) : Bool :=
  let n := Text.size s; let k := Text.size p
  if n < k then false else Text.same (Text.sub s (n - k) n) p
def parts (s sep : String) : List String := (Text.split s sep).toList
def swap (s a b : String) : String := Text.join b (Text.split s a)
def has (s p : String) : Bool := decide (1 < (Text.split s p).size)
def rest (s : String) (n : Nat) : String := Text.sub s n (Text.size s)
def upto (s : String) (n : Nat) : String := Text.sub s 0 n
def less (s : String) (n : Nat) : String := Text.sub s 0 (Text.size s - n)
def lower (s : String) : String := Text.ofCodes ((Text.codes s).map fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c)
def upper (s : String) : String := Text.ofCodes ((Text.codes s).map fun c => if 97 ≤ c && c ≤ 122 then c - 32 else c)
def first (s : String) : Nat := (Text.codes s)[0]!
def last (s : String) : Nat := let cs := Text.codes s; cs[cs.size - 1]!
def isDigits (s : String) : Bool := let cs := Text.codes s; 0 < cs.size && cs.all fun c => 48 ≤ c && c ≤ 57
def nat? (s : String) : Option Nat := if s.isDigits then some ((Text.codes s).foldl (fun n c => n * 10 + (c - 48)) 0) else none
def blank (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13
def skipBlank (cs : Arest.Array Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | k + 1 => if i < cs.size && blank cs[i]! then skipBlank cs (i + 1) k else i
def dropBlank (cs : Arest.Array Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if blank cs[k]! then dropBlank cs k else k + 1
def strip (s : String) : String :=
  let cs := Text.codes s
  let i := skipBlank cs 0 cs.size
  let j := dropBlank cs cs.size
  if j ≤ i then "" else Text.sub s i j
def between (sep : String) (xs : List String) : String := Text.join sep xs.seq
end String
