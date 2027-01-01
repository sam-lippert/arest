/-
WHAT THE VALUES OF A DATA TYPE ARE. The instances of a value type are constants of its data type (Halpin and Morgan
2008, 3.4 and 6.3), and a value is a text here, so a data type is the texts that write its constants: an integer is one
or more digits after a minus sign or none, a decimal may have a fraction and a power of ten, and a date is a year, a
month and a day that the month can have, as ISO 8601 writes them. Shape says how a text is written by what it is cut
into, says decides it, and ofType asks it for the data types the metamodel names (core.md: Conceptual Data Type). Any
text is a constant of a data type that shapeOf gives no shape: text, and what is stored as it is, as a picture is.
-/
namespace Core.DataTypes

/-- How a text is written. -/
inductive Shape where
  /-- n digits, or one or more where n is 0 -/
  | digits (n : Nat)
  /-- one of these texts -/
  | among (ts : List (List Char))
  /-- what s says, after one of these characters or none of them -/
  | signed (cs : List Char) (s : Shape)
  /-- what a says, the first of these characters, and then what b says -/
  | cut (cs : List Char) (a b : Shape)
  /-- what a says alone, or cut so -/
  | maybe (cs : List Char) (a b : Shape)
  /-- what either says -/
  | either (a b : Shape)
deriving DecidableEq, Repr

/-- A text before the first of these characters, and what follows it, where there is one. -/
def cutAt (cs : List Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: t => if cs.contains c then ([], some t) else (c :: (cutAt cs t).1, (cutAt cs t).2)

/-- A text without one of these characters before it. -/
def unsigned (cs : List Char) : List Char → List Char
  | [] => []
  | c :: t => if cs.contains c then t else c :: t

/-- Whether a text is written so. -/
def Shape.says : Shape → List Char → Bool
  | .digits n, t => !t.isEmpty && t.all Char.isDigit && (n == 0 || t.length == n)
  | .among ts, t => ts.contains t
  | .signed cs s, t => s.says (unsigned cs t)
  | .cut cs a b, t => a.says (cutAt cs t).1 && match (cutAt cs t).2 with
    | some r => b.says r
    | none => false
  | .maybe cs a b, t => a.says (cutAt cs t).1 && match (cutAt cs t).2 with
    | some r => b.says r
    | none => true
  | .either a b, t => a.says t || b.says t

/-- The numbers from m, n of them, each written with two digits. -/
def twos (m n : Nat) : Shape :=
  .among ((List.range n).map fun i => [Nat.digitChar ((m + i) / 10), Nat.digitChar ((m + i) % 10)])

/-- One or more digits after a minus sign or none. -/
def whole : Shape := .signed ['-'] (.digits 0)

/-- A whole number, a fraction after a point or none, and a power of ten after an e or none. -/
def number : Shape :=
  .maybe ['e', 'E'] (.signed ['-'] (.maybe ['.'] (.digits 0) (.digits 0))) (.signed ['+', '-'] (.digits 0))

/-- A month and a day it can have: each has 28 and February 29 in some years, all others have 30, and seven have 31. -/
def monthDay : Shape :=
  .either (.cut ['-'] (twos 1 12) (twos 1 29)) <|
    .either (.cut ['-'] (.either (twos 1 1) (twos 3 10)) (twos 30 1)) <|
      .cut ['-'] (.among [['0', '1'], ['0', '3'], ['0', '5'], ['0', '7'], ['0', '8'], ['1', '0'], ['1', '2']]) (twos 31 1)

/-- A date, as ISO 8601 writes it: 2027-01-31. -/
def day : Shape := .cut ['-'] (.digits 4) monthDay

/-- Hours and minutes, and seconds and a fraction of one where they are said. -/
def clock : Shape :=
  .cut [':'] (twos 0 24) (.maybe [':'] (twos 0 60) (.maybe ['.'] (twos 0 61) (.digits 0)))

/-- A time of day, its zone after it or none: 09:30, 09:30:15.250Z, 09:30+01:00. -/
def time : Shape :=
  .either (.cut ['Z'] clock (.among [[]])) (.maybe ['+', '-'] clock (.cut [':'] (twos 0 24) (twos 0 60)))

/-- A date, and a time of it after a T or a space, or none. -/
def moment : Shape := .maybe ['T', ' '] day time

/-- The data types whose constants have a shape (core.md, Conceptual Data Type), each with it. -/
def shapes : List (List String × Shape) :=
  [(["integer", "smallInteger", "largeInteger", "autoCounter"], whole),
    (["unsigned", "unsignedTiny", "unsignedSmall", "unsignedLarge"], .digits 0),
    (["decimal", "money", "singleFloat", "doubleFloat"], number),
    (["date"], day), (["time"], time), (["dateTime", "autoTimestamp"], moment)]

def shapeIn (t : String) : List (List String × Shape) → Option Shape
  | [] => none
  | (ts, s) :: l => if ts.contains t then some s else shapeIn t l

/-- The shape of a data type's constants, where they have one. -/
def shapeOf (t : String) : Option Shape := shapeIn t shapes

/-- Whether a value is a constant of a data type. -/
def ofType (t x : String) : Bool := match shapeOf t with
  | some s => s.says x.toList
  | none => true

/-! ### What the shapes say -/

/-- A text is cut at the first of the characters: nothing before it is one of them, and the text is what stands before
it, it, and what follows. Where none is there, the text is whole. -/
theorem cutAt_spec (cs : List Char) : ∀ t : List Char, (∀ c ∈ (cutAt cs t).1, cs.contains c = false) ∧
    match (cutAt cs t).2 with
    | some r => ∃ c, cs.contains c = true ∧ t = (cutAt cs t).1 ++ c :: r
    | none => t = (cutAt cs t).1
  | [] => by simp [cutAt]
  | c :: t => by
    have ih := cutAt_spec cs t
    unfold cutAt
    cases h : cs.contains c with
    | true => exact ⟨by simp, c, h, by simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun d hd => ?_, ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact h
        · exact ih.1 d hd
      · have i := ih.2
        revert i
        cases (cutAt cs t).2 with
        | none => intro i; simp [← i]
        | some r => rintro ⟨d, hd, e⟩; exact ⟨d, hd, by simp [← e]⟩

/-- An integer is one or more digits, a minus sign before them or none. -/
theorem integer_iff (x : String) : ofType "integer" x = true ↔
    ∃ ds : List Char, ds ≠ [] ∧ (∀ c ∈ ds, c.isDigit = true) ∧ (x.toList = ds ∨ x.toList = '-' :: ds) := by
  have e : ofType "integer" x = (!(unsigned ['-'] x.toList).isEmpty && (unsigned ['-'] x.toList).all Char.isDigit) := by
    show (!_ && _ && (_ || _)) = _
    simp
  rw [e]
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨_, h, k, ?_⟩
    cases x.toList with
    | nil => exact .inl rfl
    | cons c t =>
      by_cases m : c = '-'
      · subst m; exact .inr rfl
      · have : ['-'].contains c = false := by simpa using m
        rw [unsigned, this]
        exact .inl rfl
  · rintro ⟨ds, h, k, e | e⟩ <;> rw [e]
    · cases ds with
      | nil => exact absurd rfl h
      | cons c t =>
        have hc := k c (by simp)
        have : ['-'].contains c = false := by
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
          rintro rfl
          exact absurd hc (by decide)
        rw [unsigned, this]
        exact ⟨h, k⟩
    · exact ⟨h, k⟩

/-- A whole number written in digits is an integer, as a count is. -/
theorem integer_nat (n : Nat) : ofType "integer" (toString n) = true := by
  refine (integer_iff _).mpr ⟨Nat.toDigits 10 n, ?_, fun c hc => ?_, .inl ?_⟩
  · exact Nat.toDigits_ne_nil
  · exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
  · show (Nat.repr n).toList = _
    simp [Nat.repr]
end Core.DataTypes
