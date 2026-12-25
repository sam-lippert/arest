import Arest.Base
/-! Sentences and words. A text of readings is markdown: headings and comments are for the reader of the file, and a
sentence ends at a full stop that white space follows. -/
namespace Arest

/-- A word of a sentence, or what stands in quotes. -/
inductive Tok where
  | w (s : String)
  | q (s : String)
  /-- in double quotes -/
  | qq (s : String)
  deriving BEq, Repr, Inhabited

def Tok.text : Tok → String
  | .w s => s
  | .q s => "'" ++ s.swap "'" "''" ++ "'"
  | .qq s => "\"" ++ s.swap "\"" "\"\"" ++ "\""

/-- A sentence: its words, the derivation mark that opens it and the one that follows it, and where it stands. -/
structure Sentence where
  toks : Array Tok
  lead : String := ""
  trail : String := ""
  file : String := ""
  line : Nat := 0
  deriving Inhabited

/-- Whether a word stands against the one before it. -/
def isCloser (s : String) : Bool := s == "," || s == ";" || s == ":" || s == ")" || s == "."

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

def alnum (c : Nat) : Bool := (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c >= 128
/-- The number of a text's first character and of its last, 0 where it has none. -/
def firstOf (s : String) : Nat := Array.at' 0 (Text.codes (s.upto 1)) 0
def lastOf (s : String) : Nat := let n := Text.size s; if n == 0 then 0 else Array.at' 0 (Text.codes (Text.sub s (n - 1) n)) 0

/-- A text without its notes, `<!-- … -->`, whose lines stay. -/
def noted (s : String) : String :=
  match s.parts "<!--" with
  | [] => ""
  | p :: ps => String.join (p :: ps.map fun n =>
    let (note, rest) := match n.parts "-->" with | [x] => (x, "") | x :: r => (x, "-->".between r) | [] => ("", "")
    String.join ((List.replicate ((note.parts "\n").length - 1) "\n") ++ [rest]))

/-- A word with its punctuation taken off as words of their own. -/
def word (s : String) (out : Array Tok) : Array Tok := Id.run do
  let open' := s.starts "(" && 1 < Text.size s
  let mut s := if open' then s.rest 1 else s
  let mut out := if open' then out.push (.w "(") else out
  let mut tail : List Tok := []
  for _ in [0:Text.size s] do
    let c := lastOf s
    if 1 < Text.size s && (c == 44 || c == 59 || c == 58 || c == 41) then
      tail := .w (s.rest (Text.size s - 1)) :: tail
      s := s.less 1
    else break
  -- Order(.Order says the name and opens its reference scheme
  match s.parts "(." with
  | a :: b :: r => if a == "" then out := out.push (.w s) else
      out := ((out.push (.w a)).push (.w "(")).push (.w ("." ++ "(.".between (b :: r)))
  | _ => out := out.push (.w s)
  return tail.foldl (·.push ·) out

structure Now where
  out : Array Sentence := #[]
  toks : Array Tok := #[]
  /-- the line the sentence began on -/
  start : Nat := 0
  deriving Inhabited

def isMark (c : Nat) : Bool := c == 42 || c == 43
def allMarks (s : String) : Bool := s != "" && (Text.codes s).all isMark

/-- Ends a sentence, with the mark that stands behind it on its line. -/
def Now.ended (now : Now) (file trail : String) : Now := Id.run do
  let mut toks := now.toks
  -- the mark that opens it
  let mut lead := ""
  let mut at0 := 0
  for t in now.toks do
    match t with
    | .w s =>
      if !isMark (firstOf s) then break
      let cs := Text.codes s
      let n := (cs.findIdx? fun c => !isMark c).getD cs.size
      lead := lead ++ s.upto n
      if n == cs.size then at0 := at0 + 1 else
        toks := toks.set! at0 (.w (s.rest n))
        break
    | _ => break
  let ts := toks.extract at0 toks.size
  return { out := if ts.size > 0 then now.out.push { toks := ts, lead, trail, file, line := now.start } else now.out }

/-- The words of a run of text outside of quotes; `last` says that its line ends with it. -/
def run (file : String) (line : Nat) (last : Bool) : List String → Now → Now
  | [], now => now
  | "" :: ws, now => run file line last ws now
  | w :: ws, now =>
    let now := if now.toks.isEmpty then { now with start := line } else now
    if w.ends "." && (last || !ws.isEmpty) then
      let now := if Text.size w == 1 then now else { now with toks := word (w.less 1) now.toks }
      let rest := ws.filter (· != "")
      if last && !rest.isEmpty && rest.all allMarks then now.ended file (String.join rest)
      else run file line last ws (now.ended file "")
    else run file line last ws { now with toks := word w now.toks }

/-- What closes a quote. -/
def closer (q : String) : String := if q == "‘" then "’" else q

/-- The sentences of a text. In a line that has quotes the character 2 is put before each, and so the line comes in
pieces that open or close one. A quoted text may go on over several lines. -/
def sentences (file text : String) : Array Sentence := Id.run do
  let mark := Text.ofCodes #[2]
  let mut now : Now := {}
  let mut quote := ""     -- what opened the quote that is open
  let mut said := ""      -- what stands in it so far
  let mut line := 0
  for l in ((noted text).swap "\r" "").parts "\n" do
    line := line + 1
    if quote == "" then
      let bare := l.strip
      if bare == "" || bare.starts "#" || bare.starts "|" || bare.starts "```" || bare.starts "---" then continue
    let l := if quote == "" && now.toks.isEmpty && l.strip.starts "- " then l.strip.rest 2 else l
    let l := l.swap "\t" " "
    let marked := ["'", "\"", "‘", "’"].foldl (fun l q => l.swap q (mark ++ q)) l
    let mut pieces := marked.parts mark
    let mut before := ""    -- the run of text outside of quotes, or what is in the quote on this line
    let mut first := true
    for _ in [0:pieces.length] do
      let p :: rest := pieces | break
      pieces := rest
      if first then before := p; first := false; continue
      let q := p.upto 1
      let p := p.rest 1
      -- an apostrophe within a word opens and closes nothing
      if q == "'" && alnum (lastOf before) && alnum (firstOf p) then before := before ++ q ++ p
      else if quote == "" then
        if q == "’" then before := before ++ q ++ p else
        now := run file line false (before.parts " ") now
        if now.toks.isEmpty then now := { now with start := line }
        quote := q; said := ""; before := p
      else if q != closer quote then before := before ++ q ++ p
      else match p, rest with
        | "", r :: rest =>
          -- a quote that is doubled is one of the text
          if r.starts q && quote != "‘" then before := before ++ r; pieces := rest
          else now := { now with toks := now.toks.push (if quote == "\"" then .qq (said ++ before) else .q (said ++ before)) }; quote := ""; before := ""
        | _, _ =>
          now := { now with toks := now.toks.push (if quote == "\"" then .qq (said ++ before) else .q (said ++ before)) }; quote := ""; before := p
    if quote == "" then now := run file line true (before.parts " ") now
    else said := said ++ before ++ "\n"
  if quote != "" then now := { now with toks := now.toks.push (.q said) }
  return if now.toks.isEmpty then now.out else now.out.push { toks := now.toks, file, line := now.start, trail := "?" }

end Scan

/-- A word with its first letter a capital. -/
def cap (s : String) : String := (s.upto 1).upper ++ s.rest 1

def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def isLetter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || 128 ≤ c

/-- The name a reading or a type is stored under: each of its words with a capital, and nothing between them. -/
def camel (s : String) : String := Id.run do
  let mut out : Array Nat := #[]
  let mut up := true
  for c in Text.codes s do
    if isDigit c || isLetter c then
      out := out.push (if up && 97 ≤ c && c ≤ 122 then c - 32 else c); up := false
    else up := true
  return Text.ofCodes out

def words (s : String) : List String := (s.parts " ").filter (· != "")

/-- Whether a text is a numeral. -/
def isNumeral (s : String) : Bool := Id.run do
  let cs := Text.codes s
  let mut dots := 0
  let mut digits := 0
  let mut i := 0
  for c in cs do
    if isDigit c then digits := digits + 1
    else if c == 46 then dots := dots + 1
    else if c != 45 || i != 0 then return false
    i := i + 1
  return digits > 0 && dots <= 1

/-! An identifier of several parts is one text, its parts joined by a dot. A dot or a stroke within a part stands behind
a stroke, so the parts can always be told apart. -/

def joinId (parts : Array String) : String :=
  if parts.size == 1 then parts[0]! else
  ".".between (parts.toList.map fun p => (p.swap "\\" "\\\\").swap "." "\\.")

def splitId (n : Nat) (s : String) : Array String := Id.run do
  if n <= 1 then return #[s]
  let mut out := #[]
  let mut cur : Array Nat := #[]
  let mut esc := false
  for c in Text.codes s do
    if esc then cur := cur.push c; esc := false
    else if c == 92 then esc := true
    else if c == 46 then out := out.push (Text.ofCodes cur); cur := #[]
    else cur := cur.push c
  return out.push (Text.ofCodes cur)

end Arest
