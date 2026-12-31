import LambdaHost.Mu
/-
A PROGRAM AS TEXT. An app is served as text: the census writes each definition in lambda's notation, and a host reads it
back into the value its mu runs. This file states that notation once, as the function that reads it (Text.file), and the
writer the census uses (Text.line, Text.write), and proves that what is written is read back as what was written
(read_written): each name and each text with its escapes, each number, each sequence and the definitions in their order.

  file  := stmt*  |  '(' [item (',' item)* [',']] ')'
  stmt  := 'DEF(' text ',' value ')' ';'  |  'DOC(' text ')' ';'  |  'PART(' text ')' ';'
  item  := text  |  'DEF(' text ',' value ')'
  value := 'A(' text ')'  |  'N(' ['-'] digit+ ')'  |  'K(' value ')'  |  'PHI()'  |  'S(' [value (',' value)*] ')'
  text  := '"' char* '"', each char itself but a quote, a backslash or a line break, or one of the escapes
           \n  \r  \t  \"  \\  \xHH  \uHHHH

White space (space, tab, line feed, carriage return) stands anywhere between these. N holds a number of 64 bits, as the
mu does (Mu.MIN, Mu.MAX), and a file that is not of this grammar is refused. A is an atom, N a number, S a sequence, PHI
the empty one, and K(x) the constant function of x, <CONST, x>. A DEF defines its name, a DOC nothing, and a PART stands
for the statements of the file it names.

The hosts written in other languages carry this reader in their own (Reader.java, Reader.cs, arest.js, lib.rs), and no
theorem reaches those: the conformance suite reads the same texts in each host and compares what is read.
-/
namespace Text
open Mu

/-! ## The writer -/

/-- A character as lambda writes it inside a text. -/
def esc (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r'] else if c = '\t' then ['\\', 't'] else [c]

/-- A text as lambda writes it: in quotes, a quote, a backslash, a line feed, a carriage return and a tab escaped. -/
def quoted (s : List Char) : List Char := '"' :: (s.flatMap esc ++ ['"'])

/-- A number's digits, a minus before a negative one's. -/
def digits : Int → List Char
  | .ofNat n => Nat.toDigits 10 n
  | .negSucc n => '-' :: Nat.toDigits 10 (n + 1)

mutual
/-- A value in lambda's notation. -/
def chars : V → List Char
  | .s s => 'A' :: '(' :: (quoted s.toList ++ [')'])
  | .n k => 'N' :: '(' :: (digits k ++ [')'])
  | .q ⟨[]⟩ => ['P', 'H', 'I', '(', ')']
  | .q ⟨x :: xs⟩ => 'S' :: '(' :: (chars x ++ charsL xs)
/-- The members after the first, each after a comma, and the closing parenthesis. -/
def charsL : List V → List Char
  | [] => [')']
  | x :: xs => ',' :: ' ' :: (chars x ++ charsL xs)
end

/-- A definition as the census writes it, on two lines. -/
def lineC (name : List Char) (body : V) : List Char :=
  ['D', 'E', 'F', '('] ++ (quoted name ++ ([',', '\n', ' ', ' ', ' ', ' '] ++ (chars body ++ [')', ';', '\n'])))

mutual
/-- Whether each number a value holds is one of the mu's, which N writes and every host reads. -/
def fits : V → Bool
  | .s _ => true
  | .n k => decide (MIN ≤ k) && decide (k ≤ MAX)
  | .q ⟨xs⟩ => fitsL xs
def fitsL : List V → Bool
  | [] => true
  | x :: xs => fits x && fitsL xs
end

/-! ## The reader, which is the grammar -/

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- What is left past white space. -/
def skip (t : List Char) : List Char := t.dropWhile isWs

/-- What follows a word, where the text begins with it. -/
def after : List Char → List Char → Option (List Char)
  | [], t => some t
  | c :: w, d :: t => if c = d then after w t else none
  | _ :: _, [] => none

/-- What follows a word past white space. -/
def eat (w : List Char) (t : List Char) : Option (List Char) := after w (skip t)

/-- A hexadecimal digit's value. -/
def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48) else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

/-- The number hexadecimal digits write. -/
def hexN (cs : List Char) : Option Nat := cs.foldlM (fun n c => (hex c).map fun d => 16 * n + d) 0

/-- A text from after its opening quote, to what follows its closing one; the characters read so far, last first. A pair
of \u escapes that are a surrogate pair is the one character they name. -/
def textFrom (acc : List Char) : List Char → Option (List Char × List Char)
  | '"' :: t => some (acc.reverse, t)
  | '\\' :: 'n' :: t => textFrom ('\n' :: acc) t
  | '\\' :: 'r' :: t => textFrom ('\r' :: acc) t
  | '\\' :: 't' :: t => textFrom ('\t' :: acc) t
  | '\\' :: '"' :: t => textFrom ('"' :: acc) t
  | '\\' :: '\\' :: t => textFrom ('\\' :: acc) t
  | '\\' :: 'x' :: a :: b :: t => (hexN [a, b]).bind fun n => textFrom (Char.ofNat n :: acc) t
  | '\\' :: 'u' :: a :: b :: c :: d :: t => match hexN [a, b, c, d], t with
    | some n, t' =>
      if 0xD800 ≤ n ∧ n ≤ 0xDBFF then match t' with
        | '\\' :: 'u' :: e :: f :: g :: h :: t'' => match hexN [e, f, g, h] with
          | some m => if 0xDC00 ≤ m ∧ m ≤ 0xDFFF
              then textFrom (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)) :: acc) t'' else none
          | none => none
        | _ => none
      else if 0xDC00 ≤ n ∧ n ≤ 0xDFFF then none else textFrom (Char.ofNat n :: acc) t'
    | none, _ => none
  | '\\' :: _ => none
  | '\n' :: _ => none
  | '\r' :: _ => none
  | c :: t => textFrom (c :: acc) t
  | [] => none
termination_by t => t.length

/-- A text. -/
def text (t : List Char) : Option (List Char × List Char) := (eat ['"'] t).bind (textFrom [])

/-- A number of 64 bits, its digits and what follows them. -/
def number (t : List Char) : Option (Int × List Char) :=
  let (neg, t) := match skip t with
    | '-' :: t => (true, t)
    | t => (false, t)
  let ds := t.takeWhile Char.isDigit
  let k : Int := if neg then -(Nat.ofDigitChars 10 ds 0 : Int) else Nat.ofDigitChars 10 ds 0
  if ds.isEmpty then none else if MIN ≤ k ∧ k ≤ MAX then some (k, t.dropWhile Char.isDigit) else none

mutual
/-- A value, and what follows it: n bounds how deep the text nests, and its length does. -/
def value : Nat → List Char → Option (V × List Char)
  | 0, _ => none
  | n + 1, t => match skip t with
    | 'A' :: '(' :: t => (text t).bind fun p => (eat [')'] p.2).map fun t => (.s (String.ofList p.1), t)
    | 'N' :: '(' :: t => (number t).bind fun p => (eat [')'] p.2).map fun t => (.n p.1, t)
    | 'K' :: '(' :: t => (value n t).bind fun p => (eat [')'] p.2).map fun t => (.q #[.s "CONST", p.1], t)
    | 'P' :: 'H' :: 'I' :: '(' :: t => (eat [')'] t).map fun t => (.q #[], t)
    | 'S' :: '(' :: t => match skip t with
      | ')' :: t => some (.q #[], t)
      | t => values n [] t
    | _ => none
/-- A sequence's members from the next on, to its closing parenthesis; those read so far, last first. -/
def values : Nat → List V → List Char → Option (V × List Char)
  | 0, _, _ => none
  | n + 1, acc, t => (value n t).bind fun p => match skip p.2 with
    | ',' :: t => values n (p.1 :: acc) t
    | ')' :: t => some (.q (p.1 :: acc).reverse.toArray, t)
    | _ => none
end

/-- A statement: a definition, a text for a reader, or the file whose statements stand here. -/
inductive Stmt where
  | def : String → V → Stmt
  | doc : Stmt
  | part : String → Stmt

/-- DEF's name and value, from after its opening parenthesis to past its closing one. -/
def defn (t : List Char) : Option ((String × V) × List Char) :=
  (text t).bind fun p => (eat [','] p.2).bind fun t => (value (t.length + 1) t).bind fun q =>
    (eat [')'] q.2).map fun t => ((String.ofList p.1, q.1), t)

/-- One statement and what follows it. -/
def stmt (t : List Char) : Option (Stmt × List Char) :=
  match eat ['D', 'E', 'F', '('] t with
  | some t => (defn t).bind fun p => (eat [';'] p.2).map fun t => (.def p.1.1 p.1.2, t)
  | none => match eat ['D', 'O', 'C', '('] t with
    | some t => (text t).bind fun p => (eat [')'] p.2).bind fun t => (eat [';'] t).map fun t => (.doc, t)
    | none => (eat ['P', 'A', 'R', 'T', '('] t).bind fun t => (text t).bind fun p =>
      (eat [')'] p.2).bind fun t => (eat [';'] t).map fun t => (.part (String.ofList p.1), t)

/-- The statements of a text, at most n; those read so far, last first. -/
def stmts : Nat → List Stmt → List Char → Option (List Stmt)
  | 0, _, _ => none
  | n + 1, acc, t => if (skip t).isEmpty then some acc.reverse else (stmt t).bind fun p => stmts n (p.1 :: acc) p.2

/-- The items of the one parenthesized literal a file may be, from after its opening parenthesis or a comma. -/
def items : Nat → List Stmt → List Char → Option (List Stmt)
  | 0, _, _ => none
  | n + 1, acc, t =>
    let next := fun (s : Stmt) (t : List Char) => match skip t with
      | ',' :: t => items n (s :: acc) t
      | ')' :: t => if (skip t).isEmpty then some (s :: acc).reverse else none
      | _ => none
    match skip t with
    | ')' :: t => if (skip t).isEmpty then some acc.reverse else none
    | '"' :: t => (textFrom [] t).bind fun p => next .doc p.2
    | t => (eat ['D', 'E', 'F', '('] t).bind fun t => (defn t).bind fun p => next (.def p.1.1 p.1.2) p.2

/-- A file. -/
def file (t : String) : Option (List Stmt) :=
  let cs := t.toList
  match skip cs with
  | '(' :: r => items (cs.length + 1) [] r
  | _ => stmts (cs.length + 1) [] cs

/-! ## What is written is read back -/

theorem skip_of {c : Char} {t : List Char} (h : isWs c = false) : skip (c :: t) = c :: t := by
  simp [skip, List.dropWhile_cons, h]

theorem after_append : ∀ (w t : List Char), after w (w ++ t) = some t
  | [], _ => rfl
  | c :: w, t => by simp [after, after_append w t]

theorem eat_of {c : Char} (w t : List Char) (h : isWs c = false) : eat (c :: w) (c :: (w ++ t)) = some t := by
  rw [eat, skip_of h]
  exact after_append (c :: w) t

theorem textFrom_esc (c : Char) (acc t : List Char) : textFrom acc (esc c ++ t) = textFrom (c :: acc) t := by
  unfold esc
  split
  · rename_i h; subst h; rw [List.cons_append, List.cons_append, List.nil_append, textFrom]
  split
  · rename_i h; subst h; rw [List.cons_append, List.cons_append, List.nil_append, textFrom]
  split
  · rename_i h; subst h; rw [List.cons_append, List.cons_append, List.nil_append, textFrom]
  split
  · rename_i h; subst h; rw [List.cons_append, List.cons_append, List.nil_append, textFrom]
  split
  · rename_i h; subst h; rw [List.cons_append, List.cons_append, List.nil_append, textFrom]
  · rename_i h1 h2 h3 h4 _
    rw [List.cons_append, List.nil_append, textFrom] <;> simp_all

theorem textFrom_quoted : ∀ (s acc t : List Char),
    textFrom acc (s.flatMap esc ++ ('"' :: t)) = some (acc.reverse ++ s, t)
  | [], acc, t => by rw [List.flatMap_nil, List.nil_append, textFrom, List.append_nil]
  | c :: s, acc, t => by
    rw [List.flatMap_cons, List.append_assoc, textFrom_esc, textFrom_quoted s (c :: acc) t]
    simp

/-- A text written is read, its characters as they were. -/
theorem text_quoted (s t : List Char) : text (quoted s ++ t) = some (s, t) := by
  rw [quoted, text, List.cons_append, List.append_assoc]
  have := eat_of (c := '"') [] (s.flatMap esc ++ (['"'] ++ t)) (by decide)
  rw [List.nil_append] at this
  rw [this, Option.bind_some, List.singleton_append, textFrom_quoted]
  rfl

theorem isDigit_not (c : Char) (h : c.isDigit = true) : isWs c = false ∧ c ≠ '-' := by
  constructor
  · unfold isWs
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))
  · rintro rfl; exact absurd h (by decide)

theorem digits_split (n : Nat) (c : Char) (t : List Char) (hc : c.isDigit = false) :
    (Nat.toDigits 10 n ++ (c :: t)).takeWhile Char.isDigit = Nat.toDigits 10 n ∧
      (Nat.toDigits 10 n ++ (c :: t)).dropWhile Char.isDigit = c :: t := by
  have h : ∀ d ∈ Nat.toDigits 10 n, d.isDigit = true := fun d hd =>
    Nat.isDigit_of_mem_toDigits (by decide) (by decide) hd
  constructor
  · rw [List.takeWhile_append_of_pos h, List.takeWhile_cons, hc]; simp
  · rw [List.dropWhile_append_of_pos h, List.dropWhile_cons, hc]; simp

/-- A number of 64 bits written is read. -/
theorem number_digits (k : Int) (hk : MIN ≤ k ∧ k ≤ MAX) (c : Char) (t : List Char) (hc : c.isDigit = false) :
    number (digits k ++ (c :: t)) = some (k, c :: t) := by
  cases k with
  | ofNat n =>
    obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := n) (b := 10))
    have hdig : d.isDigit = true :=
      Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) (by rw [hd]; simp)
    obtain ⟨h1, h2⟩ := isDigit_not d hdig
    obtain ⟨ht, hdr⟩ := digits_split n c t hc
    have hs : skip (Nat.toDigits 10 n ++ (c :: t)) = Nat.toDigits 10 n ++ (c :: t) := by
      rw [hd, List.cons_append, skip_of h1]
    have hm : (match Nat.toDigits 10 n ++ (c :: t) with
        | '-' :: t => (true, t)
        | t => (false, t)) = (false, Nat.toDigits 10 n ++ (c :: t)) := by
      rw [hd, List.cons_append]
      split
      · rename_i h; injection h with h _; exact absurd h h2
      · rfl
    rw [number, digits, hs, hm]
    simp only [ht, hdr, Nat.ofDigitChars_ten_toDigits, Bool.false_eq_true, ite_false, Int.ofNat_eq_natCast]
    have hne : (Nat.toDigits 10 n).isEmpty = false := by rw [hd]; rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    exact ite_eq_left hk
  | negSucc n =>
    obtain ⟨ht, hdr⟩ := digits_split (n + 1) c t hc
    have hs : skip ('-' :: (Nat.toDigits 10 (n + 1) ++ (c :: t))) = '-' :: (Nat.toDigits 10 (n + 1) ++ (c :: t)) :=
      skip_of (by decide)
    rw [number, digits, List.cons_append, hs]
    simp only [ht, hdr, Nat.ofDigitChars_ten_toDigits, ite_true]
    have hne : (Nat.toDigits 10 (n + 1)).isEmpty = false := by
      obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := n + 1) (b := 10))
      rw [hd]; rfl
    simp only [hne, Bool.false_eq_true, ite_false]
    exact ite_eq_left hk

/-- A value's text begins with a letter: white space is none of it, nor a closing parenthesis. -/
theorem chars_head (v : V) : ∃ c t, chars v = c :: t ∧ isWs c = false ∧ c ≠ ')' := by
  match v with
  | .s s => exact ⟨'A', _, by rw [chars], by decide, by decide⟩
  | .n k => exact ⟨'N', _, by rw [chars], by decide, by decide⟩
  | .q ⟨[]⟩ => exact ⟨'P', _, by rw [chars], by decide, by decide⟩
  | .q ⟨x :: xs⟩ => exact ⟨'S', _, by rw [chars], by decide, by decide⟩

mutual
/-- A value written is read, at any bound its text's length keeps to. -/
theorem value_chars : ∀ (v : V) (n : Nat) (t : List Char), fits v = true → (chars v).length ≤ n →
    value n (chars v ++ t) = some (v, t)
  | .s s, n, t, _, hn => by
    rw [chars] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [value, List.cons_append, skip_of (by decide)]
    have := eat_of (c := ')') [] t (by decide)
    rw [List.nil_append] at this
    simp only [List.cons_append, List.append_assoc, List.nil_append, text_quoted, Option.bind_some, this,
      Option.map_some, String.ofList_toList]
  | .n k, n, t, hf, hn => by
    rw [chars] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [fits, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hf
    rw [value, List.cons_append, skip_of (by decide)]
    simp only [List.cons_append, List.append_assoc, List.nil_append, number_digits k hf ')' t (by decide),
      Option.bind_some]
    have := eat_of (c := ')') [] t (by decide)
    rw [List.nil_append] at this
    rw [this]; rfl
  | .q ⟨[]⟩, n, t, _, hn => by
    rw [chars] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [value, List.cons_append, skip_of (by decide)]
    have := eat_of (c := ')') [] t (by decide)
    rw [List.nil_append] at this
    simp only [List.cons_append, List.nil_append, this]
    rfl
  | .q ⟨x :: xs⟩, n, t, hf, hn => by
    rw [chars] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [fits, fitsL, Bool.and_eq_true] at hf
    simp only [List.length_cons, List.length_append] at hn
    rw [value, List.cons_append, skip_of (by decide)]
    obtain ⟨c, r, hc, hw, hp⟩ := chars_head x
    have hs : skip (chars x ++ (charsL xs ++ t)) = chars x ++ (charsL xs ++ t) := by
      rw [hc, List.cons_append, skip_of hw]
    simp only [List.cons_append, List.append_assoc, hs]
    have h := values_chars x xs n [] t hf.1 hf.2 (by omega)
    rw [hc, List.cons_append] at h ⊢
    split
    · rename_i h'; injection h' with h' _; exact absurd h' hp
    · rw [h]; rfl
/-- The members of a sequence written are read. -/
theorem values_chars : ∀ (x : V) (xs : List V) (n : Nat) (acc : List V) (t : List Char), fits x = true →
    fitsL xs = true → (chars x).length + (charsL xs).length ≤ n →
      values n acc (chars x ++ (charsL xs ++ t)) = some (.q (acc.reverse ++ x :: xs).toArray, t)
  | x, [], n, acc, t, hx, _, hn => by
    rw [charsL] at hn ⊢
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [values, value_chars x n _ hx (by simp at hn; omega), Option.bind_some]
    simp only [List.cons_append, List.nil_append, skip_of (show isWs ')' = false by decide)]
    simp
  | x, y :: ys, n, acc, t, hx, hxs, hn => by
    rw [charsL] at hn ⊢
    rw [fitsL, Bool.and_eq_true] at hxs
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.length_cons, List.length_append] at hn
    rw [values, value_chars x n _ hx (by omega), Option.bind_some]
    simp only [List.cons_append, skip_of (show isWs ',' = false by decide), List.append_assoc]
    have hsp : ∀ (m : Nat) (acc : List V) (t : List Char), values m acc (' ' :: t) = values m acc t := by
      intro m acc t
      cases m with
      | zero => rw [values, values]
      | succ m => rw [values, values]; congr 1; cases m <;> rw [value, value]; rfl
    rw [hsp, values_chars y ys n (x :: acc) t hxs.1 hxs.2 (by omega)]
    simp
end

/-- A definition written is read, with what follows it. -/
theorem stmt_line (name : List Char) (body : V) (hf : fits body = true) (t : List Char) :
    stmt (lineC name body ++ t) = some (.def (String.ofList name) body, '\n' :: t) := by
  have hD := eat_of (c := 'D') ['E', 'F', '('] (quoted name ++ ([',', '\n', ' ', ' ', ' ', ' '] ++
    (chars body ++ ([')', ';', '\n'] ++ t)))) (by decide)
  have hsk : ∀ t, eat [','] (',' :: t) = some t := fun t => by
    have := eat_of (c := ',') [] t (by decide)
    rwa [List.nil_append] at this
  have hcl : ∀ t, eat [')'] (')' :: t) = some t := fun t => by
    have := eat_of (c := ')') [] t (by decide)
    rwa [List.nil_append] at this
  have hsc : ∀ t, eat [';'] (';' :: t) = some t := fun t => by
    have := eat_of (c := ';') [] t (by decide)
    rwa [List.nil_append] at this
  have hv : ∀ (n : Nat) (t : List Char), value n ('\n' :: ' ' :: ' ' :: ' ' :: ' ' :: t) = value n t := by
    intro n t
    cases n <;> rw [value, value]
    rfl
  rw [stmt, lineC]
  simp only [List.append_assoc] at hD ⊢
  rw [show ['D', 'E', 'F', '('] ++ (quoted name ++ ([',', '\n', ' ', ' ', ' ', ' '] ++ (chars body ++
    ([')', ';', '\n'] ++ t)))) = 'D' :: (['E', 'F', '('] ++ (quoted name ++ ([',', '\n', ' ', ' ', ' ', ' '] ++
    (chars body ++ ([')', ';', '\n'] ++ t))))) from rfl, hD]
  simp only [defn, text_quoted, Option.bind_some, List.cons_append, List.nil_append, hsk, hv]
  rw [value_chars body _ _ hf (by simp; omega)]
  simp only [Option.bind_some, hcl, hsc, Option.map_some]

theorem stmts_lines : ∀ (defs : List (String × V)) (n : Nat) (acc : List Stmt) (w : List Char), w.all isWs = true →
    (∀ d ∈ defs, fits d.2 = true) → defs.length < n →
      stmts n acc (w ++ (defs.map fun d => lineC d.1.toList d.2).flatten) =
        some (acc.reverse ++ defs.map fun d => Stmt.def d.1 d.2)
  | [], n, acc, w, hw, _, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have : skip w = [] := by
      have := List.dropWhile_append_of_pos (l₂ := []) fun c hc => List.all_eq_true.mp hw c hc
      rwa [List.append_nil] at this
    simp [stmts, this]
  | d :: defs, n, acc, w, hw, hf, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hskip : ∀ t, skip (w ++ t) = skip t := fun t => by
      rw [skip, List.dropWhile_append_of_pos fun c hc => List.all_eq_true.mp hw c hc]; rfl
    have heat : ∀ u t, eat u (w ++ t) = eat u t := fun u t => by rw [eat, hskip, eat]
    have hst : ∀ t, stmt (w ++ t) = stmt t := fun t => by simp only [stmt, heat]
    rw [stmts, List.map_cons, List.flatten_cons, hst, stmt_line _ _ (hf d (by simp)), Option.bind_some, hskip]
    have hne : (skip (lineC d.1.toList d.2 ++ (defs.map fun d => lineC d.1.toList d.2).flatten)).isEmpty = false := by
      rw [lineC, List.append_assoc, List.cons_append, skip_of (by decide)]; rfl
    rw [hne]
    have ih := stmts_lines defs n (.def d.1 d.2 :: acc) ['\n'] (by decide) (fun e he => hf e (by simp [he]))
      (by simp at hn; omega)
    simp only [List.cons_append, List.nil_append] at ih
    simp only [Bool.false_eq_true, ite_false, String.ofList_toList, ih]
    simp

theorem lines_length : ∀ defs : List (String × V),
    defs.length ≤ ((defs.map fun d => lineC d.1.toList d.2).flatten).length
  | [] => Nat.le_refl _
  | d :: defs => by
    have := lines_length defs
    have h : 1 ≤ (lineC d.1.toList d.2).length := by rw [lineC]; simp
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- THE TEXT AN APP IS SERVED AS IS READ AS THE DEFINITIONS WRITTEN: any names, and any bodies whose numbers are of 64
bits, in their order. -/
theorem read_lines (defs : List (String × V)) (hf : ∀ d ∈ defs, fits d.2 = true) :
    file (String.ofList (defs.map fun d => lineC d.1.toList d.2).flatten) =
      some (defs.map fun d => Stmt.def d.1 d.2) := by
  have hl := lines_length defs
  have h := stmts_lines defs (((defs.map fun d => lineC d.1.toList d.2).flatten).length + 1) [] [] rfl hf (by omega)
  rw [List.nil_append] at h
  rw [file]
  simp only [String.toList_ofList]
  split
  · rename_i r hr
    exfalso
    cases defs with
    | nil => simp [skip] at hr
    | cons d defs =>
      rw [List.map_cons, List.flatten_cons, lineC, List.append_assoc, List.cons_append, skip_of (by decide)] at hr
      injection hr with hr _
      exact absurd hr (by decide)
  · rw [h]; rfl

/-! ## The writer the census runs, onto one string -/

/-- A text's characters as lambda writes them, onto a string. -/
def quoteTo (out : String) (s : String) : String :=
  (s.toList.foldl (fun out c => (esc c).foldl String.push out) (out.push '"')).push '"'

mutual
/-- A value in lambda's notation, onto a string. -/
def writeTo (out : String) : V → String
  | .s s => (quoteTo (out ++ "A(") s).push ')'
  | .n k => (out ++ "N(" ++ toString k).push ')'
  | .q ⟨[]⟩ => out ++ "PHI()"
  | .q ⟨x :: xs⟩ => writeToL (writeTo (out ++ "S(") x) xs
def writeToL (out : String) : List V → String
  | [] => out.push ')'
  | x :: xs => writeToL (writeTo (out ++ ", ") x) xs
end

/-- A value in lambda's notation. -/
def write (v : V) : String := writeTo "" v

/-- A definition as the census writes it. -/
def line (name : String) (body : V) : String := writeTo (quoteTo "DEF(" name ++ ",\n    ") body ++ ");\n"

theorem foldl_push : ∀ (cs : List Char) (out : String), (cs.foldl String.push out).toList = out.toList ++ cs
  | [], out => by simp
  | c :: cs, out => by rw [List.foldl_cons, foldl_push cs]; simp

theorem quoteTo_chars (out s : String) : (quoteTo out s).toList = out.toList ++ quoted s.toList := by
  have h : ∀ (cs : List Char) (out : String),
      (cs.foldl (fun out c => (esc c).foldl String.push out) out).toList = out.toList ++ cs.flatMap esc := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih => intro out; rw [List.foldl_cons, ih, foldl_push]; simp
  simp [quoteTo, h, quoted]

/-- Whether a character stands for itself inside a text. -/
def plain (c : Char) : Bool := c != '"' && c != '\\' && c != '\n' && c != '\r' && c != '\t'
theorem esc_plain {c : Char} (h : plain c = true) : esc c = [c] := by
  simp only [plain, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [esc, h1, h2, h3, h4, h5, ite_false]
/-- Whether every byte from the i-th on stands for itself inside a text, as a character or as a part of one. -/
def plainFrom (b : ByteArray) (i : Nat) : Bool :=
  if h : i < b.size then
    let c := b[i]
    c != 34 && c != 92 && c != 10 && c != 13 && c != 9 && plainFrom b (i + 1)
  else true
termination_by b.size - i

theorem plainFrom_all (b : ByteArray) (i : Nat) (h : plainFrom b i = true) :
    ∀ j, i ≤ j → (hj : j < b.size) → b[j] ∉ ([34, 92, 10, 13, 9] : List UInt8) := by
  intro j hij hj
  rw [plainFrom, dite_eq_left (Nat.lt_of_le_of_lt hij hj)] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  by_cases e : i = j
  · subst e; simp [h1, h2, h3, h4, h5]
  · exact plainFrom_all b (i + 1) h6 j (by omega) hj
termination_by b.size - i

theorem plain_of_bytes {s : String} (h : plainFrom s.toByteArray 0 = true) : ∀ c ∈ s.toList, plain c = true := by
  intro c hc
  have all : ∀ x ∈ s.toList.flatMap String.utf8EncodeChar, x ∉ ([34, 92, 10, 13, 9] : List UInt8) := by
    intro x hx
    have e : s.toByteArray = (s.toList.flatMap String.utf8EncodeChar).toByteArray := (String.utf8Encode_toList).symm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hs : j < s.toByteArray.size := by rw [e]; simpa using hj
    have := plainFrom_all _ 0 h j (Nat.zero_le _) hs
    simpa [e] using this
  by_cases p : plain c = true
  · exact p
  exfalso
  have own : ∀ x ∈ String.utf8EncodeChar c, x ∉ ([34, 92, 10, 13, 9] : List UInt8) := fun x hx =>
    all x (List.mem_flatMap.mpr ⟨c, hc, hx⟩)
  have : c = '"' ∨ c = '\\' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' := by
    simp only [plain, Bool.and_eq_true, bne_iff_ne, ne_eq] at p
    by_cases h1 : c = '"' <;> by_cases h2 : c = '\\' <;> by_cases h3 : c = '\n' <;> by_cases h4 : c = '\r' <;>
      by_cases h5 : c = '\t' <;> simp_all
  rcases this with rfl | rfl | rfl | rfl | rfl <;> revert own <;> decide

theorem foldl_plain : ∀ (cs : List Char) (out : String), (∀ c ∈ cs, plain c = true) →
    cs.foldl (fun out c => (esc c).foldl String.push out) out = cs.foldl String.push out
  | [], _, _ => rfl
  | c :: cs, out, h => by
    rw [List.foldl_cons, esc_plain (h c (by simp)), foldl_plain cs _ fun c hc => h c (by simp [hc])]; rfl

/-- quoteTo, a text whose characters all stand for themselves put in as it is, and of another one each such character
without a list of its own. -/
def quoteToFast (out s : String) : String :=
  if plainFrom s.toByteArray 0 then (out.push '"' ++ s).push '"' else
    (s.foldl (fun out c => if plain c then out.push c else (esc c).foldl String.push out) (out.push '"')).push '"'
@[csimp] theorem quoteTo_eq_quoteToFast : @quoteTo = @quoteToFast := by
  funext out s
  rw [quoteToFast]
  split
  · rename_i h
    rw [quoteTo, foldl_plain _ _ (plain_of_bytes h)]
    apply String.toList_inj.mp
    simp [foldl_push]
  have step : (fun (out : String) (c : Char) => if plain c then out.push c else (esc c).foldl String.push out) =
      fun out c => (esc c).foldl String.push out := by
    funext out c
    split
    · rename_i h; rw [esc_plain h]; rfl
    · rfl
  rw [step, String.foldl_eq_foldl_toList]
  rfl

theorem digits_repr (k : Int) : k.repr.toList = digits k := by
  cases k with
  | ofNat n =>
    show (Nat.repr n).toList = _
    rw [Nat.toList_repr]; rfl
  | negSucc n =>
    show ("-" ++ Nat.repr (n + 1)).toList = _
    rw [String.toList_append, Nat.toList_repr]; rfl

mutual
theorem writeTo_chars : ∀ (v : V) (out : String), (writeTo out v).toList = out.toList ++ chars v
  | .s s, out => by rw [writeTo, chars]; simp [quoteTo_chars]
  | .n k, out => by rw [writeTo, chars]; simp [digits_repr]
  | .q ⟨[]⟩, out => by rw [writeTo, chars]; simp
  | .q ⟨x :: xs⟩, out => by rw [writeTo, chars, writeToL_chars xs, writeTo_chars x]; simp
theorem writeToL_chars : ∀ (xs : List V) (out : String), (writeToL out xs).toList = out.toList ++ charsL xs
  | [], out => by rw [writeToL, charsL]; simp
  | x :: xs, out => by rw [writeToL, charsL, writeToL_chars xs, writeTo_chars x]; simp
end

theorem line_chars (name : String) (body : V) : (line name body).toList = lineC name.toList body := by
  simp [line, writeTo_chars, quoteTo_chars, lineC]

theorem join_lines : ∀ defs : List (String × V), (String.join (defs.map fun d => line d.1 d.2)).toList =
    (defs.map fun d => lineC d.1.toList d.2).flatten
  | [] => rfl
  | d :: defs => by rw [List.map_cons, String.join_cons, String.toList_append, line_chars, join_lines defs]; rfl

/-! ### A long value, its parts written side by side -/

mutual
/-- What is left of n after counting each value within a value once. -/
def spare : Nat → V → Nat
  | 0, _ => 0
  | n + 1, .q ⟨xs⟩ => spareL n xs
  | n + 1, _ => n
def spareL : Nat → List V → Nat
  | n, [] => n
  | n, x :: xs => if n == 0 then 0 else spareL (spare n x) xs
end

/-- A list in k parts of n and what is left. -/
def split (n : Nat) : Nat → List V → List (List V)
  | 0, xs => [xs]
  | k + 1, xs => xs.take n :: split n k (xs.drop n)

theorem split_flatten (n : Nat) : ∀ (k : Nat) (xs : List V), (split n k xs).flatten = xs
  | 0, xs => by simp [split]
  | k + 1, xs => by rw [split, List.flatten_cons, split_flatten n k, List.take_append_drop]

/-- How many values one thread writes. -/
def enough := 20000

/-- writeTo, the members of a value that holds many written side by side, and so within them, d deep. -/
def writeBeside : Nat → String → V → String
  | d + 1, out, .q ⟨x :: xs⟩ =>
    if spareL enough (x :: xs) == 0 then
      let parts := (split (xs.length / 16 + 1) 16 xs).map fun ys => Task.spawn fun _ =>
        ys.foldl (fun out y => writeBeside d (out ++ ", ") y) ""
      let first := writeBeside d (out ++ "S(") x
      (parts.foldl (fun out t => out ++ t.get) first).push ')'
    else writeTo out (.q ⟨x :: xs⟩)
  | _, out, v => writeTo out v

theorem charsL_flatMap : ∀ xs : List V, charsL xs = xs.flatMap (fun x => ',' :: ' ' :: chars x) ++ [')']
  | [] => by simp [charsL]
  | x :: xs => by rw [charsL, charsL_flatMap xs]; simp

theorem writeBeside_chars : ∀ (d : Nat) (out : String) (v : V),
    (writeBeside d out v).toList = out.toList ++ chars v
  | 0, out, v => by rw [writeBeside, writeTo_chars]; nofun
  | d + 1, out, .s s => by rw [writeBeside, writeTo_chars]; nofun
  | d + 1, out, .n k => by rw [writeBeside, writeTo_chars]; nofun
  | d + 1, out, .q ⟨[]⟩ => by rw [writeBeside, writeTo_chars]; nofun
  | d + 1, out, .q ⟨x :: xs⟩ => by
    rw [writeBeside]
    split
    · have part : ∀ (ys : List V) (out : String), (ys.foldl (fun out y => writeBeside d (out ++ ", ") y) out).toList =
          out.toList ++ ys.flatMap fun x => ',' :: ' ' :: chars x := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ih => intro out; rw [List.foldl_cons, ih, writeBeside_chars d]; simp
      have all : ∀ (ps : List (List V)) (out : String),
          ((ps.map fun ys => Task.spawn fun _ => ys.foldl (fun out y => writeBeside d (out ++ ", ") y) "").foldl
            (fun out t => out ++ t.get) out).toList =
          out.toList ++ ps.flatten.flatMap fun x => ',' :: ' ' :: chars x := by
        intro ps
        induction ps with
        | nil => simp
        | cons p ps ih =>
          intro out
          rw [List.map_cons, List.foldl_cons, ih]
          simp [part, Task.spawn]
      simp only [String.toList_push, all, split_flatten, writeBeside_chars d, chars, charsL_flatMap]
      simp
    · rw [writeTo_chars]

/-- line, a long body's parts written side by side. -/
def lineFast (name : String) (body : V) : String :=
  writeBeside 24 (quoteTo "DEF(" name ++ ",\n    ") body ++ ");\n"

@[csimp] theorem line_eq_lineFast : @line = @lineFast := by
  funext name body
  apply String.toList_inj.mp
  rw [line_chars]
  simp [lineFast, writeBeside_chars, quoteTo_chars, lineC]

/-- THE TEXT THE CENSUS WRITES OF DEFINITIONS IS READ AS THOSE DEFINITIONS, in their order, whatever characters their
names and texts hold, where each number is of 64 bits. -/
theorem read_written (defs : List (String × V)) (hf : ∀ d ∈ defs, fits d.2 = true) :
    file (String.join (defs.map fun d => line d.1 d.2)) = some (defs.map fun d => Stmt.def d.1 d.2) := by
  rw [← read_lines defs hf, ← join_lines, String.ofList_toList]

end Text
