import Ast.Base
/-! What functions calculate. A function belongs to a fact type, as `plus` to 'Value is Value plus Value', and says what fills one role where the others
are known. A number is calculated with as it is written, by its digits, so every host gives the same, to the last of them. -/
namespace Ast
open Sq

/-! ### Natural numbers as their digits, the lowest first -/
namespace Digits

def carry : Nat → List Nat → List Nat
  | c, [] => if c == 0 then [] else [c]
  | c, x :: xs => (x + c) % 10 :: carry ((x + c) / 10) xs
def add : Nat → List Nat → List Nat → List Nat
  | c, x :: xs, ys => match ys with
    | y :: ys => (x + y + c) % 10 :: add ((x + y + c) / 10) xs ys
    | [] => carry c (x :: xs)
  | c, [], ys => carry c ys
/-- What is left when the second is taken away, which is not more. -/
def sub : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | b, x :: xs, ys => let y := ys.headD 0 + b; (x + 10 - y) % 10 :: sub (if x < y then 1 else 0) xs ys.tail
def times (k : Nat) : Nat → List Nat → List Nat
  | c, [] => if c == 0 then [] else [c]
  | c, x :: xs => (x * k + c) % 10 :: times k ((x * k + c) / 10) xs
def mul (xs ys : List Nat) : List Nat := insert (fun y out => add 0 (0 :: out) (times y 0 xs)) ys []
def dropZeros : List Nat → List Nat
  | x :: xs => if x == 0 then dropZeros xs else x :: xs
  | [] => []
/-- Without the zeros before the first digit. -/
def trim (xs : List Nat) : List Nat := (dropZeros xs.reverse).reverse
def lessFrom : List Nat → List Nat → Bool
  | x :: xs, y :: ys => x < y || (x == y && lessFrom xs ys)
  | _, _ => false
def less (xs ys : List Nat) : Bool :=
  let a := dropZeros xs.reverse
  let b := dropZeros ys.reverse
  a.length < b.length || (a.length == b.length && lessFrom a b)
/-- How often the second goes into the first, at most as often as said, and what is left. -/
def often : Nat → Nat → List Nat → List Nat → Nat × List Nat
  | 0, q, r, _ => (q, r)
  | k + 1, q, r, ys => if less r ys then (q, r) else often k (q + 1) (trim (sub 0 r ys)) ys
/-- The quotient and the rest, from the highest digit on. -/
def divide (ys : List Nat) : List Nat → List Nat → List Nat → List Nat × List Nat
  | [], q, r => (q, r)
  | x :: xs, q, r => let (n, r) := often 9 0 (trim (x :: r)) ys; divide ys xs (n :: q) r

end Digits

/-! ### Numbers: whether one is below zero, its digits, the lowest first, and how many of them stand behind the point -/

abbrev Number := Bool × List Nat × Nat
def numberIn (s : String) : Option Number :=
  let less := Text.starts s "-"
  let digits := fun (s : String) => each (· - 48) (Text.codes s).reverse
  match Text.split (if less then Text.rest s 1 else s) "." with
  | [a] => if Text.allDigits a then some (less, digits a, 0) else none
  | [a, b] => if Text.allDigits a && Text.allDigits b then some (less, digits b ++ digits a, Text.size b) else none
  | _ => none
/-- Without its last digit, rounded by it, a half away from zero. -/
def shorter (ds : List Nat) : List Nat := Digits.carry (if ds.headD 0 < 5 then 0 else 1) ds.tail
def shortened : Nat → List Nat → List Nat
  | 0, ds => ds
  | 1, ds => shorter ds
  | k + 1, ds => shortened k ds.tail
/-- As it is written: at most eighteen digits behind the point, and no zeros at the end of them. -/
def writtenNumber (x : Number) : Ob :=
  let (less, ds, k) := x
  let (ds, k) := if 18 < k then (shortened (k - 18) ds, 18) else (ds, k)
  let rec cut : Nat → List Nat → List Nat × Nat
    | j + 1, d :: ds => if d == 0 then cut j ds else (d :: ds, j + 1)
    | j, ds => (ds, j)
  let (ds, k) := cut k ds
  let ds := Digits.trim ds
  let ds := ds ++ fill (k + 1 - ds.length) 0
  let text := fun (ds : List Nat) => Text.ofCodes (each (· + 48) ds.reverse)
  let s := text (drop k ds) ++ (if k == 0 then "" else "." ++ text (take k ds))
  .ofText (if less && any (· != 0) ds then "-" ++ s else s)
/-- Two numbers with as many digits behind the point. -/
def levelled (x y : Number) : List Nat × List Nat × Nat :=
  let (_, a, j) := x
  let (_, b, k) := y
  (fill (k - j) 0 ++ a, fill (j - k) 0 ++ b, if j < k then k else j)
def plusNumber (x y : Number) : Number :=
  let (a, b, k) := levelled x y
  if x.1 == y.1 then (x.1, Digits.add 0 a b, k) else if Digits.less a b then (y.1, Digits.sub 0 b a, k) else (x.1, Digits.sub 0 a b, k)
def minusNumber (x y : Number) : Number := plusNumber x (!y.1, y.2)
def timesNumber (x y : Number) : Number := (x.1 != y.1, Digits.mul x.2.1 y.2.1, x.2.2 + y.2.2)
def isZero (x : Number) : Bool := all (· == 0) x.2.1
/-- To eighteen digits behind the point, and one more to round by. -/
def dividedNumber (x y : Number) : Number :=
  let (a, b, _) := levelled x y
  let (q, _) := Digits.divide (Digits.trim b) (fill 19 0 ++ a).reverse [] []
  (x.1 != y.1, q, 19)
def roundedNumber (x : Number) (k : Nat) : Number := let (less, ds, j) := x; if k < j then (less, shortened (j - k) ds, k) else x

/-! ### Instants: the text of ISO 8601 in UTC, or a day alone. They are counted from the first of March of the year 0. -/

def two (n : Nat) : String := let s := (Ob.ofNat n).shown; if n < 10 then "0" ++ s else s
/-- The seconds from then on, and whether it is a day alone. -/
def secondsOf (s : String) : Option (Nat × Bool) :=
  let n := fun (i j : Nat) => Text.sub s i j
  if Text.size s < 10 || !Text.same (n 4 5) "-" || !Text.same (n 7 8) "-" || !all (fun (i, j) => Text.allDigits (n i j)) [(0, 4), (5, 7), (8, 10)] then none else
  let m := Text.toNat (n 5 7)
  let y := Text.toNat (n 0 4) - (if m < 3 then 1 else 0)
  let days := y * 365 + y / 4 - y / 100 + y / 400 + (153 * (if m < 3 then m + 9 else m - 3) + 2) / 5 + Text.toNat (n 8 10) - 1
  let part := fun (i : Nat) => if Text.allDigits (n i (i + 2)) then Text.toNat (n i (i + 2)) else 0
  some (days * 86400 + part 11 * 3600 + part 14 * 60 + part 17, Text.size s < 16)
def instantOf (t : Nat) (day : Bool) : Ob :=
  let z := t / 86400
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe + doe / 36524 - doe / 1460 - doe / 146096) / 365
  let doy := doe + yoe / 100 - 365 * yoe - yoe / 4
  let mp := (5 * doy + 2) / 153
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := (Ob.ofNat (era * 400 + yoe + (if m < 3 then 1 else 0))).shown
  let date := Text.sub "0000" 0 (4 - Text.size y) ++ y ++ "-" ++ two m ++ "-" ++ two (doy + 1 - (153 * mp + 2) / 5)
  let s := t % 86400
  .ofText (if day then date else date ++ "T" ++ two (s / 3600) ++ ":" ++ two (s / 60 % 60) ++ ":" ++ two (s % 60) ++ "Z")
def natOf (x : Number) : Nat := fold (fun n d => n * 10 + d) 0 (roundedNumber x 0).2.1.reverse

/-! ### The functions. Each is asked with the texts that fill the other roles of its fact type, and gives what fills the first one, if there is one. A
test has no role to fill: it gives a T for what passes it. -/

def byNumbers (f : Number → Number → Option Number) (xs : List String) : Option Ob := match xs with
  | [x, y] => (match numberIn x, numberIn y with
    | some p, some q => (match f p q with | some n => some (writtenNumber n) | none => none)
    | _, _ => none)
  | _ => none
def plusOf (x y : Number) : Option Number := some (plusNumber x y)
def minusOf (x y : Number) : Option Number := some (minusNumber x y)
def timesOf (x y : Number) : Option Number := some (timesNumber x y)
def dividedOf (x y : Number) : Option Number := if isZero y then none else some (dividedNumber x y)
def roundedOf (x y : Number) : Option Number := some (roundedNumber x (natOf y))
def plusFigure (_o : Ob) (xs : List String) : Option Ob := byNumbers plusOf xs
def minusFigure (_o : Ob) (xs : List String) : Option Ob := byNumbers minusOf xs
def timesFigure (_o : Ob) (xs : List String) : Option Ob := byNumbers timesOf xs
def dividedFigure (_o : Ob) (xs : List String) : Option Ob := byNumbers dividedOf xs
def roundedFigure (_o : Ob) (xs : List String) : Option Ob := byNumbers roundedOf xs
def followedFigure (_o : Ob) (xs : List String) : Option Ob := match xs with | [x, y] => some (.ofText (x ++ y)) | _ => none
def startingFigure (_o : Ob) (xs : List String) : Option Ob := match xs with | [x, y] => if Text.starts x y then some "T" else none | _ => none
def containingFigure (_o : Ob) (xs : List String) : Option Ob := match xs with
  | [x, y] => if Text.same y "" || 1 < (Text.split x y).length then some "T" else none
  | _ => none
/-- 'Date is Day Count days after Date', with the seconds of one and whether it goes back. -/
def shifted (unit : Nat) (back : Bool) (xs : List String) : Option Ob := match xs with
  | [n, a] => (match secondsOf a, numberIn n with
    | some (t, day), some n => let s := natOf n * unit; some (instantOf (if n.1 != back then t - s else t + s) (day && unit == 86400))
    | _, _ => none)
  | _ => none
def daysAfter (_o : Ob) (xs : List String) : Option Ob := shifted 86400 false xs
def daysBefore (_o : Ob) (xs : List String) : Option Ob := shifted 86400 true xs
def hoursAfter (_o : Ob) (xs : List String) : Option Ob := shifted 3600 false xs
def minutesAfter (_o : Ob) (xs : List String) : Option Ob := shifted 60 false xs
def secondsAfter (_o : Ob) (xs : List String) : Option Ob := shifted 1 false xs

/-- `(ρ⟨name⟩):⟨x, …⟩` -/
ability figure (o : Ob) (xs : List String) : Option Ob := none where
  "plus" => plusFigure, "minus" => minusFigure, "times" => timesFigure, "divided" => dividedFigure, "rounded" => roundedFigure, "followed" => followedFigure,
  "starting" => startingFigure, "containing" => containingFigure, "days-after" => daysAfter, "days-before" => daysBefore, "hours-after" => hoursAfter,
  "minutes-after" => minutesAfter, "seconds-after" => secondsAfter
def isTest (_o : Ob) : Bool := true
/-- Whether a function says of what fills all roles that it passes, and fills none. -/
ability tests (o : Ob) : Bool := false where "starting" => isTest, "containing" => isTest
def ofTwo (_o : Ob) : Nat := 2
def ofThree (_o : Ob) : Nat := 3
/-- How many roles the fact type of a function has, 0 for what is none. -/
ability arity (o : Ob) : Nat := 0 where
  "plus" => ofThree, "minus" => ofThree, "times" => ofThree, "divided" => ofThree, "rounded" => ofThree, "followed" => ofThree,
  "starting" => ofTwo, "containing" => ofTwo, "days-after" => ofThree, "days-before" => ofThree, "hours-after" => ofThree,
  "minutes-after" => ofThree, "seconds-after" => ofThree

/-! ### Of many numbers together -/

def manyNumbers : List String → Option (List Number)
  | [] => some []
  | x :: xs => match numberIn x, manyNumbers xs with | some n, some ns => some (n :: ns) | _, _ => none
/-- The sum, where there is something to add. -/
def sumOf (xs : List String) : List Ob := match manyNumbers xs with
  | some (n :: ns) => [writtenNumber (fold plusNumber n ns)]
  | _ => []

end Ast
