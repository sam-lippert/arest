import Ast.Path
/-! From a text to its sentences, and from a sentence to the names, values and words in it.

A token is an atom, the word or the mark of punctuation itself, or one of ⟨q, text⟩, what stands within quotes, and
⟨m, type, subscript, value, quantifier⟩, a type that is spoken of, with φ for what is not said. -/
namespace Ast
open Sq

/-- 1, 2 and so on: that many places. -/
def upTo (n : Nat) : List Ob := each (fun (i, _) => Ob.ofNat i) (numbered (fill n Ob.nil))
/-- A row of a relation of FILE, by the values of some of its columns. -/
def Cells.rows (file : Store) (t : String) (kv : List (Nat × Ob)) : List Ob :=
  each (·.part 3) ((file.at' (.ofText t)).asStore.restrict (each (fun (c, _) => .ofNat c) kv) (each (·.2) kv))
/-- A row put behind the others of a relation. -/
def Cells.addRow (file : Store) (t row : Ob) : Store :=
  let r := (file.at' t).asStore
  file.store t (.ofStore (r.store (.ofNat (r.size + 1)) row))
/-- A row that a sentence says, which its first `n` columns identify: it is there once, however often it is said, and what one of its sentences leaves
open another fills in. Where they say different things the first one stands, or this one, `over` it. -/
def Cells.sayRow (file : Store) (n : Nat) (t row : Ob) (over : Bool := false) : Store :=
  let r := (file.at' t).asStore
  match r.restrict (upTo n) (take n row.items) with
  | [] => file.addRow t row
  | c :: _ =>
    let now := Ob.ofList (each (fun (a, b) => if b.isNil || !over && !a.isNil then a else b) (zip (c.part 3).items row.items))
    if now == c.part 3 then file else file.store t (.ofStore (r.store (c.part 2) now))

/-! ### Words -/

/-- How many marks of punctuation a word ends with. -/
def marksAt : List Nat → Nat
  | c :: cs => if c == 44 || c == 59 || c == 58 || c == 46 || c == 63 || c == 41 then marksAt cs + 1 else 0
  | [] => 0
def runOf (c : Nat) : List Nat → Nat
  | d :: cs => if c == d then runOf c cs + 1 else 0
  | [] => 0
def marks (cs : List Nat) : List Ob := each (fun c => .ofText (Text.ofCodes [c])) cs

/-- What a word within quotes ends the text with: the word without the quote and the marks after it, the last one first, if it does. A quote that
stands twice is one of the text. -/
def closing (q : Nat) (w : String) : Option (String × List Ob) :=
  let cs := (Text.codes w).reverse
  let k := marksAt cs
  let body := drop k cs
  if runOf q body % 2 == 1 then some (Text.ofCodes (drop 1 body).reverse, marks (take k cs)) else none

/-- ⟨q, text⟩, with the mark that opens it where that is another than the one that closes it. -/
def literal (q : Nat) (ws : List String) : Ob :=
  let c := Text.ofCodes [q]
  let text := Ob.ofText (Text.swap (Text.join " " ws) (c ++ c) c)
  if q == 8221 then .ofList ["q", text, "“"] else .ofList ["q", text]

/-- The tokens so far, the last one first, and what stands within a quote that is open. -/
structure Lexed where
  out : List Ob := []
  quote : Nat := 0
  held : List String := []

def plainWord (s : Lexed) (w : String) : Lexed :=
  let cs := (Text.codes w).reverse
  let k := marksAt cs
  let k := if any (· == 40) cs then marksAt (each (fun c => if c == 41 then 0 else c) cs) else k
  if k == cs.length then { s with out := marks cs ++ s.out }
  else { s with out := marks (take k cs) ++ Ob.ofText (Text.ofCodes (drop k cs).reverse) :: s.out }

def lexWord (s : Lexed) (w : String) : Lexed :=
  if s.quote != 0 then match closing s.quote w with
    | some (w, ms) => { out := ms ++ literal s.quote (s.held ++ [w]) :: s.out }
    | none => { s with held := s.held ++ [w] }
  else if w == "" then s
  else
    let (s, w) := if Text.starts w "('" || Text.starts w "(\"" then ({ s with out := "(" :: s.out }, Text.rest w 1) else (s, w)
    let c := Text.upto w 1
    if member (.ofText c) ["'", "\"", "“"] then
      let q := if c == "'" then 39 else if c == "“" then 8221 else 34
      let w := Text.rest w 1
      match closing q w with
      | some (w, ms) => { out := ms ++ literal q [w] :: s.out }
      | none => { s with quote := q, held := [w] }
    else plainWord s w

def endLine (s : Lexed) : Lexed := if s.quote != 0 then s else { s with out := "\n" :: s.out }
def lex (ls : List String) : List Ob := (fold (fun s l => endLine (fold lexWord s (Text.split l " "))) ({} : Lexed) ls).out.reverse

/-! ### Sentences: ⟨mark before, tokens, mark after⟩ -/

def isMark (t : Ob) : Bool := t.atomic && member t ["*", "**", "+", "++"]
def isEnd (t : Ob) : Bool := t.is "." || t.is "?"
def newline (t : Ob) : Bool := t.is "\n"
/-- Whether a sentence may begin with this token. -/
def begins (t : Ob) : Bool := !t.atomic || isMark t || newline t || Text.isUpper t.shown || t.is "("

/-- The mark after a sentence, and what follows it. A mark that a word follows on its line stands before the next one. -/
def afterEnd (ts : List Ob) : Ob × List Ob := match ts with
  | m :: rest => if isMark m then (match rest with
      | n :: _ => if newline n || isMark n then (m, rest) else (.nil, ts)
      | [] => (m, [])) else (.nil, ts)
  | [] => (.nil, [])

def sentencesFrom : List Ob → List Ob → List Ob → List Ob
  | [], held, out => (if held.isEmpty then out else Ob.ofList held.reverse :: out).reverse
  | t :: ts, held, out =>
    if newline t then sentencesFrom ts held out
    else if isEnd t && (match ts with | [] => true | n :: _ => begins n) then
      sentencesFrom ts [] (Ob.ofList ((Ob.ofList ["end", (afterEnd ts).1, t]) :: held).reverse :: out)
    else sentencesFrom ts (t :: held) out

/-- A sentence from its tokens, the last of which tells how it ends. -/
def sentenceOf (ts : List Ob) : Ob :=
  let e := match last? ts with | some e => if !e.atomic && (e.part 1).is "end" then e else .nil | none => .nil
  let ts := if e.isNil then ts else init ts
  match ts with
  | m :: rest => if isMark m then .ofList [m, .ofList rest, e.part 2, e.part 3] else .ofList [.nil, .ofList ts, e.part 2, e.part 3]
  | [] => .ofList [.nil, .nil, e.part 2, e.part 3]

/-- The text without its remarks, headings and code. -/
def spoken (text : String) : List String :=
  let parts := Text.split (Text.swap text "\r" "") "<!--"
  let text := Text.join "" (match parts with | p :: ps => p :: each (fun p => Text.join "-->" (drop 1 (Text.split p "-->"))) ps | [] => [])
  let ls := each Text.strip (Text.split text "\n")
  (fold (fun (s : List String × Bool) l =>
    if Text.starts l "```" then (s.1, !s.2) else if s.2 || Text.starts l "#" then s else (l :: s.1, s.2)) ([], false) ls).1.reverse

/-- A mark that ended the sentence before does not begin one. -/
def unmarked : List Ob → Ob → List Ob
  | [], _ => []
  | s :: ss, m =>
    let ts := s.items
    let ts := if m.isNil then ts else match ts with | t :: rest => if t == m then rest else ts | [] => []
    let e := match last? ts with | some e => if !e.atomic && (e.part 1).is "end" then e.part 2 else .nil | none => .nil
    let s := sentenceOf ts
    if (s.part 2).isNil then unmarked ss e else s :: unmarked ss e

def sentences (text : String) : List Ob := unmarked (sentencesFrom (lex (spoken text)) [] []) .nil

/-! ### Said again -/

def quoted (x : String) : String := "'" ++ Text.swap x "'" "''" ++ "'"
/-- A value as it is written: the parts of one that several identify have a dot between them. -/
def written (x : Ob) : String := if x.atomic then x.shown else Text.join "." (each Ob.shown x.items)
def attaches (t : Ob) : Bool := t.atomic && member t [",", ";", ":", ".", "?", ")"]
def sayToken (t : Ob) : String := if t.atomic then t.shown else if (t.part 3).isNil then quoted (t.part 2).shown else "“" ++ (t.part 2).shown ++ "”"
def say (ts : List Ob) : String :=
  (fold (fun (s : String × Bool) t =>
    (s.1 ++ (if s.2 || attaches t then "" else " ") ++ sayToken t, t.is "(")) ("", true) ts).1
/-- A sentence with its mark before it, and how it ends. -/
def sayAll (s : Ob) : String :=
  (if (s.part 1).isNil then "" else (s.part 1).shown ++ " ") ++ say (s.part 2).items ++ (if (s.part 4).isNil then "" else (s.part 4).shown)

/-! ### Names -/

/-- A word without the number at its end, and that number. -/
def subscript (w : String) : String × String :=
  let cs := Text.codes w
  let ds := digitsOf cs.reverse
  (Text.ofCodes (take (cs.length - ds.length) cs), Text.ofCodes ds.reverse)
where digitsOf : List Nat → List Nat
  | c :: cs => if Text.digit c then c :: digitsOf cs else []
  | [] => []

/-- How far the words of a name stand at the start of the tokens: the subscript after them and what follows. -/
def nameAt : List Ob → List Ob → Option (String × List Ob)
  | [], ts => some ("", ts)
  | n :: ns, t :: ts =>
    if !t.atomic then none
    else if t == n then nameAt ns ts
    else if ns.isEmpty && !(t == n) then
      let (w, d) := subscript t.shown
      if Text.same w n.shown && d != "" then some (d, ts) else none
    else none
  | _ :: _, [] => none

/-- The longest name of a type that the tokens start with: the type, the subscript and what follows. -/
def typeAt (schema : Store) (ts : List Ob) : Option (Ob × String × List Ob) := match ts with
  | [] => none
  | t :: _ =>
    if !t.atomic then none else
    let named := fun (w : Ob) => schema.rows "Object Type" [(4, w)]
    let cands := named t
    let w := (subscript t.shown).1
    let cands := if Text.same w t.shown || w == "" then cands else cands ++ named (.ofText w)
    (fold (fun (best : Option (Ob × String × List Ob) × Nat) row =>
      let ns := (row.part 3).items
      if ns.length ≤ best.2 then best else match nameAt ns ts with
        | some (d, rest) => (some (row.part 1, d, rest), ns.length)
        | none => best) (none, 0) cands).1

def isNumber (t : Ob) : Bool := match numeral t with | some _ => true | none => false
/-- The tokens with each name of a type as one that speaks of it, with the value after it, which stands in quotes or is a number. -/
def mentions (schema : Store) : Nat → List Ob → List Ob
  | 0, ts => ts
  | _, [] => []
  | k + 1, t :: ts => match typeAt schema (t :: ts) with
    | none => t :: mentions schema k ts
    | some (type, sub, rest) =>
      let (v, rest) := match rest with
        | x :: more => if isNumber x then (x, more) else if x.atomic then (Ob.nil, rest) else (x.part 2, more)
        | [] => (Ob.nil, rest)
      .ofList ["m", type, if sub == "" then .nil else .ofText sub, v, .nil] :: mentions schema k rest

def isMention (t : Ob) : Bool := !t.atomic && (t.part 1).is "m"

end Ast
