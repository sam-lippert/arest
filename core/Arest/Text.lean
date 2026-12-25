/-! Sentences and words. A text of readings is markdown: headings and comments are for the reader of the file, and a
sentence ends at a full stop that white space follows. -/
namespace Arest

/-- A word of a sentence, or what stands in quotes. -/
inductive Tok where
  | w (s : String)
  | q (s : String)
  deriving BEq, Repr, Inhabited

def Tok.text : Tok → String
  | .w s => s
  | .q s => "'" ++ s.replace "'" "''" ++ "'"

/-- A sentence: its words, the derivation mark that opens it and the one that follows it, and where it stands. -/
structure Sentence where
  toks : Array Tok
  lead : String := ""
  trail : String := ""
  file : String := ""
  line : Nat := 0
  deriving Inhabited

/-- Whether a word stands against the one before it. -/
def isCloser (s : String) : Bool := s == "," || s == ";" || s == ":" || s == ")"

/-- The words as they are written. -/
def sayToks (ts : Array Tok) : String := Id.run do
  let mut out := ""
  let mut glue := true
  for t in ts do
    let s := t.text
    if !glue && !(match t with | .w s => isCloser s | _ => false) then out := out.push ' '
    out := out ++ s
    glue := s == "("
  return out

def Sentence.text (s : Sentence) : String :=
  (if s.lead == "" then "" else s.lead ++ " ") ++ sayToks s.toks ++ "." ++ (if s.trail == "" then "" else " " ++ s.trail)

namespace Scan

@[inline] def at' (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0
def sub (b : ByteArray) (i j : Nat) : String := (String.fromUTF8? (b.extract i j)).getD ""
@[inline] def space (c : UInt8) : Bool := c == 32 || c == 10 || c == 13 || c == 9
@[inline] def alnum (c : UInt8) : Bool := (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c >= 128

def starts (b : ByteArray) (i : Nat) (p : String) : Bool := Id.run do
  let q := p.toUTF8
  for k in [0:q.size] do
    if at' b (i + k) != at' q k then return false
  return true

/-- A curly quote at `i`: E2 80 98 opens and E2 80 99 closes. -/
@[inline] def curly (b : ByteArray) (i : Nat) (c : UInt8) : Bool :=
  at' b i == 0xE2 && at' b (i + 1) == 0x80 && at' b (i + 2) == c

partial def skipTo (b : ByteArray) (i : Nat) (p : String) : Nat :=
  if i >= b.size then b.size else if starts b i p then i + p.utf8ByteSize else skipTo b (i + 1) p

partial def eol (b : ByteArray) (i : Nat) : Nat := if i >= b.size || at' b i == 10 then i else eol b (i + 1)

/-- The quoted text from `i`, where a doubled quote is one, and the place after it. -/
partial def quoted (b : ByteArray) (i : Nat) (close : UInt8) : String × Nat := Id.run do
  let mut out := ByteArray.empty
  let mut j := i
  while j < b.size do
    let c := at' b j
    if c == close then
      if at' b (j + 1) == close then out := out.push close; j := j + 2
      -- an apostrophe within a word closes nothing
      else if close == 39 && j > i && alnum (at' b (j-1)) && alnum (at' b (j+1)) then out := out.push c; j := j + 1
      else return ((String.fromUTF8? out).getD "", j + 1)
    else if c == 13 then j := j + 1
    else out := out.push c; j := j + 1
  return ((String.fromUTF8? out).getD "", j)

/-- A word with its punctuation taken off as words of their own. -/
def word (s : String) (out : Array Tok) : Array Tok := Id.run do
  let b := s.toUTF8
  let mut i := 0
  let mut j := b.size
  let mut out := out
  let mut tail : List Tok := []
  if at' b 0 == 40 && b.size > 1 then out := out.push (.w "("); i := 1
  while j > i + 1 && (at' b (j-1) == 44 || at' b (j-1) == 59 || at' b (j-1) == 58 || at' b (j-1) == 41) do
    tail := .w (sub b (j-1) j) :: tail
    j := j - 1
  -- Order(.Order says the name and opens its reference scheme
  let mut k := i
  while k + 1 < j && !(at' b k == 40 && at' b (k+1) == 46) do k := k + 1
  if k > i && k + 1 < j then
    out := (out.push (.w (sub b i k))).push (.w "(") |>.push (.w (sub b (k+1) j))
  else out := out.push (.w (sub b i j))
  return tail.foldl (·.push ·) out

/-- The sentences of a text. -/
partial def sentences (file text : String) : Array Sentence := Id.run do
  let b := text.toUTF8
  let n := b.size
  let mut out : Array Sentence := #[]
  let mut toks : Array Tok := #[]
  let mut i := 0
  let mut line := 1
  let mut start := 1
  let mut fresh := true     -- at the start of a line
  let mut counted := 0
  let mut depth := 0
  while i < n do
    let c := at' b i
    if c == 10 then fresh := true; i := i + 1
    else if space c then i := i + 1
    else if starts b i "<!--" then i := skipTo b i "-->"
    else if fresh && (c == 35 || starts b i "```" || starts b i "|" || starts b i "---") then i := eol b i
    else
      if toks.isEmpty then
        for k in [counted:i] do if at' b k == 10 then line := line + 1
        counted := i; start := line
      if fresh && toks.isEmpty && starts b i "- " then i := i + 2; fresh := false
      else
      fresh := false
      if c == 39 then
        let (s, j) := quoted b (i + 1) 39
        toks := toks.push (.q s); i := j
      else if c == 34 then
        let (s, j) := quoted b (i + 1) 34
        toks := toks.push (.q s); i := j
      else if curly b i 0x98 then
        let mut j := i + 3
        while j < n && !curly b j 0x99 do j := j + 1
        toks := toks.push (.q (sub b (i + 3) j)); i := j + 3
      else if c == 46 && (i + 1 >= n || space (at' b (i+1)) || at' b (i+1) == 60) then
        i := i + 1
      else
        let mut j := i + 1
        while j < n && !space (at' b j) && at' b j != 39 && !curly b j 0x98
            && !(at' b j == 46 && (j + 1 >= n || space (at' b (j+1)) || at' b (j+1) == 60)) do j := j + 1
        -- an apostrophe within a word is part of it
        while at' b j == 39 && alnum (at' b (j-1)) && alnum (at' b (j+1)) do
          j := j + 1
          while j < n && !space (at' b j) && at' b j != 39
              && !(at' b j == 46 && (j + 1 >= n || space (at' b (j+1)))) do j := j + 1
        let before := toks.size
        toks := word (sub b i j) toks
        for t in toks.extract before toks.size do
          if t == .w "(" then depth := depth + 1 else if t == .w ")" then depth := depth - 1
        i := j
        if at' b i != 46 || !(i + 1 >= n || space (at' b (i+1)) || at' b (i+1) == 60) then continue
        i := i + 1
      -- after a quote the full stop may follow at once
      if (c == 39 || c == 34 || curly b (i - 3) 0x99) then
        if at' b i == 46 && (i + 1 >= n || space (at' b (i+1)) || at' b (i+1) == 60) then i := i + 1
        else continue
      -- the end of a sentence, and a mark behind it on its line
      let mut j := i
      while at' b j == 32 || at' b j == 9 do j := j + 1
      let mut m := ""
      let mut k := j
      while at' b k == 42 || at' b k == 43 || at' b k == 32 do
        if at' b k != 32 then m := m.push (Char.ofNat (at' b k).toNat)
        k := k + 1
      let mut trail := ""
      if m != "" && (k >= n || at' b k == 10 || at' b k == 13 || at' b k == 60) then trail := m; i := k
      -- the mark that opens it
      let mut lead := ""
      let mut at0 := 0
      while at0 < toks.size do
        match toks[at0]! with
        | .w s =>
          if s.all (fun ch => ch == '*' || ch == '+') then lead := lead ++ s; at0 := at0 + 1
          else if s.front == '*' || s.front == '+' then
            let r := (s.dropWhile (fun ch => ch == '*' || ch == '+')).toString
            lead := lead ++ (s.take (s.length - r.length)).toString
            toks := toks.set! at0 (.w r)
            break
          else break
        | _ => break
      let ts := toks.extract at0 toks.size
      if ts.size > 0 then out := out.push { toks := ts, lead, trail, file, line := start }
      toks := #[]; depth := 0
  if toks.size > 0 then out := out.push { toks, file, line := start, trail := "?" }
  return out

end Scan

/-- A word with its first letter a capital. -/
def cap (s : String) : String := s.capitalize

/-- The name a reading or a type is stored under: each of its words with a capital, and nothing between them. -/
def camel (s : String) : String := Id.run do
  let mut out := ""
  let mut up := true
  for c in s.toList do
    if c.isAlphanum || c.toNat > 127 then
      out := out.push (if up then c.toUpper else c); up := false
    else up := true
  return out

def words (s : String) : List String := (s.splitOn " ").filter (· != "")

/-- Whether a text is a numeral. -/
def isNumeral (s : String) : Bool := Id.run do
  let cs := s.toList
  let cs := match cs with | '-' :: r => r | _ => cs
  let mut dots := 0
  let mut digits := 0
  for c in cs do
    if c.isDigit then digits := digits + 1 else if c == '.' then dots := dots + 1 else return false
  return digits > 0 && dots <= 1

/-! An identifier of several parts is one text, its parts joined by a dot. A dot or a stroke within a part stands behind
a stroke, so the parts can always be told apart. -/

def joinId (parts : Array String) : String :=
  if parts.size == 1 then parts[0]! else
  ".".intercalate (parts.toList.map fun p => (p.replace "\\" "\\\\").replace "." "\\.")

def splitId (n : Nat) (s : String) : Array String := Id.run do
  if n <= 1 then return #[s]
  let mut out := #[]
  let mut cur := ""
  let mut esc := false
  for c in s.toList do
    if esc then cur := cur.push c; esc := false
    else if c == '\\' then esc := true
    else if c == '.' then out := out.push cur; cur := ""
    else cur := cur.push c
  return out.push cur

end Arest
