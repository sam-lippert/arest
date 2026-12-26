import Ast.Words
/-! From the tokens of a sentence to a path, and from there to an object that names its kind first. What a sentence speaks of
is looked up in the relations of the metamodel, which are the cell SCHEMA of the app, as FILE is those of its population:

    Object Type   name, entity or value, words of the name, first word, ⟨part that identifies it, …⟩
    Subtype       type, supertype
    Objectifies   type, fact type, sentence
    Fact Type     name, mark
    Role          fact type, place, type
    Reading       words, fact type, ⟨role that each name fills, …⟩, ⟨type, …⟩, words with the hyphens that bind them -/
namespace Ast
open Sq

/-! ### What the metamodel says -/

def Cells.rolesOf (schema : Store) (f : Ob) : List Ob := each (·.part 3) (schema.rows "Role" [(1, f)])
/-- The type of each role of a fact type. A type has one role, its own, and a path as a fact type of its own says them. -/
def Cells.typesOf (schema : Store) (p : Ob) : List Ob :=
  if p.atomic then match schema.rolesOf p with | [] => [p] | ts => ts else match sources p with | x :: _ => (x.part 5).items | [] => []
def Cells.above (schema : Store) (t : Ob) : List Ob := each (·.part 2) (schema.rows "Subtype" [(1, t)])
/-- The types above one, itself first. -/
def Cells.supers (schema : Store) : Nat → List Ob → List Ob → List Ob
  | 0, _, seen => seen
  | _, [], seen => seen
  | k + 1, t :: ts, seen => if member t seen then supers schema k ts seen else supers schema k (ts ++ schema.above t) (seen ++ [t])
def Cells.lineOf (schema : Store) (t : Ob) : List Ob := schema.supers 100 [t] []
/-- The types below one, itself first. -/
def Cells.under (schema : Store) : Nat → List Ob → List Ob → List Ob
  | 0, _, seen => seen
  | _, [], seen => seen
  | k + 1, t :: ts, seen => if member t seen then under schema k ts seen else under schema k (ts ++ each (·.part 1) (schema.rows "Subtype" [(2, t)])) (seen ++ [t])
/-- The roles that something of a type may fill, as rows of Role. -/
def Cells.playedBy (schema : Store) (t : Ob) : List Ob :=
  gather (fun u => schema.rows "Role" [(3, u)]) (distinct (schema.lineOf t ++ schema.under 1000 [t] []))
def Cells.isType (schema : Store) (t : Ob) : Bool := !(schema.rows "Object Type" [(1, t)]).isEmpty
def Cells.isValue (schema : Store) (t : Ob) : Bool := any (fun t => any (fun r => (r.part 2).is "value") (schema.rows "Object Type" [(1, t)])) (schema.lineOf t)
/-- The parts that identify a type, which a subtype has from the type above it. -/
def Cells.partsOf (schema : Store) (t : Ob) : List Ob :=
  (pick (fun t => match gather (fun r => (r.part 5).items) (schema.rows "Object Type" [(1, t)]) with | [] => none | ps => some ps) (schema.lineOf t)).headD []

/-- A written value as one of the type: where several parts identify it, dots stand between them. -/
def Cells.valueOf (schema : Store) (t v : Ob) : Ob :=
  let k := (schema.partsOf t).length
  if k < 2 then v else
    let ps := Text.split v.shown "."
    if ps.length < k then v
    else .ofList (each Ob.ofText (take (k - 1) ps ++ [Text.join "." (drop (k - 1) ps)]))

/-! ### Quantifiers -/

def numberWords : List (String × Nat) :=
  [("once", 1), ("one", 1), ("two", 2), ("three", 3), ("four", 4), ("five", 5), ("six", 6), ("seven", 7), ("eight", 8), ("nine", 9), ("ten", 10)]
def numberOf (t : Ob) : Option Nat :=
  if !t.atomic then none else if Text.allDigits t.shown then some (Text.toNat t.shown)
  else match find? (fun p => Text.same p.1 t.shown) numberWords with | some p => some p.2 | none => none
def startsWith : List String → List Ob → Option (List Ob)
  | [], ts => some ts
  | w :: ws, t :: ts => if t.is w then startsWith ws ts else none
  | _, [] => none
def splitAt (w : String) : List Ob → List Ob → List (List Ob × List Ob)
  | _, [] => []
  | before, t :: ts => (if t.is w then [(before.reverse, ts)] else []) ++ splitAt w (t :: before) ts
/-- What stands before each place where a phrase stands, and behind it. -/
def splitBy (w : String) (ws : List String) (ts : List Ob) : List (List Ob × List Ob) :=
  pick (fun (a, b) => match startsWith ws b with | some b => some (a, b) | none => none) (splitAt w [] ts)
/-- What stands between marks of one sort. -/
def parted (mark : String) (us : List Ob) : List (List Ob) :=
  (fold (fun (out : List (List Ob) × List Ob) u => if u.is mark then (out.1 ++ [out.2], []) else (out.1, out.2 ++ [u])) ([], []) (us ++ [Ob.ofText mark])).1

/-- How many a phrase asks for, as ⟨least, most⟩ with φ for no limit, and what follows it. -/
def boundOf (ts : List Ob) : Option (Ob × List Ob) :=
  let read := fun (ws : List String) (f : Nat → Ob) => match startsWith ws ts with
    | some (n :: rest) => (match numberOf n with | some n => some (f n, rest) | none => none)
    | _ => none
  let two := fun (a b : Ob) => Ob.ofList [a, b]
  match pick id [read ["at", "most"] (fun n => two 0 n), read ["at", "least"] (fun n => two n .nil), read ["exactly"] (fun n => two n n),
      read ["more", "than"] (fun n => two (.ofNat (n + 1)) .nil), read ["fewer", "than"] (fun n => two 0 (.ofNat (n - 1))), read ["less", "than"] (fun n => two 0 (.ofNat (n - 1)))] with
  | [] => none
  | (b, rest) :: _ => match startsWith ["and", "at", "most"] rest with
    | some (n :: more) => (match numberOf n with | some n => some (.ofList [b.part 1, n], more) | none => some (b, rest))
    | _ => some (b, rest)

def quantifiers : List (List String × String) :=
  [(["the", "same"], "that"), (["that", "same"], "that"), (["some", "other"], "other"), (["another"], "other"), (["some"], "some"), (["a"], "some"), (["an"], "some"),
   (["any"], "some"), (["each"], "each"), (["every"], "each"), (["no"], "no"), (["that"], "that"), (["the"], "that"), (["what"], "what"), (["which"], "what")]
def startsMention : List Ob → Bool | t :: _ => isMention t | [] => false
/-- A word whose hyphen binds it to the name after it, as `home-`. -/
def binds (t : Ob) : Bool := t.atomic && Text.size t.shown > 1 && Text.ends t.shown "-"
def atMention : List Ob → Bool | t :: ts => isMention t || (binds t && atMention ts) | [] => false
/-- Words that join clauses or say something of a clause, so that no quantifier before them is one of the name behind them. -/
def joining : List String := ["and", "or", "if", "iff", "who", "whom", "whose", "where", "then", "such", "is", "has", "was", "are", "it", "not", "population"]
/-- Whether a name comes after a few words at most, as in 'at most one appointment URL': they are words of the reading. -/
def nearMention : Nat → List Ob → Bool
  | k + 1, t :: ts => isMention t || (t.atomic && !attaches t && !any t.is joining && !any (fun (ws, _) => (startsWith ws (t :: ts)).isSome) quantifiers
      && (boundOf (t :: ts)).isNone && nearMention k ts)
  | _, _ => false
/-- The next name with this quantifier, the words that say it, and how many stand between. -/
def quantify (q : Ob) (said : List Ob) : Nat → List Ob → List Ob
  | k, t :: ts => if isMention t then .ofList (put 7 k (put 6 (.ofList said) (put 5 q t.items))) :: ts else t :: quantify q said (k + 1) ts
  | _, [] => []
/-- The quantifier that stands before a name, and the name with what follows. -/
def quantifierOf (ts : List Ob) : Option (Ob × List Ob) :=
  let small := match ts with | t :: rest => if t.atomic then Ob.ofText (Text.lower t.shown) :: rest else ts | [] => ts
  let found := pick (fun (ws, q) => match startsWith ws small with
    | some rest => if atMention rest || (any (Text.same (ws.headD "")) ["some", "each", "every", "no"] && nearMention 4 rest) then some (Ob.ofText q, rest) else none
    | none => none) quantifiers
  match found with
  | x :: _ => some x
  | [] => match boundOf small with
    | none => none
    | some (b, rest) =>
      let rest := match startsWith ["instances", "of"] rest with | some more => more | none => rest
      if nearMention 4 rest then some (b, rest) else none

/-- The words and names of a clause, each name with its quantifier, and `itself` as the name that it stands for. -/
def units : Nat → Ob → List Ob → List Ob
  | 0, _, _ => []
  | _, _, [] => []
  | k + 1, first, t :: ts =>
    let (m, rest) := match startsWith ["if", "and", "only", "if"] (t :: ts) with
      | some rest => (Ob.ofText "iff", rest)
      | none => match quantifierOf (t :: ts) with
        | some (q, rest) => (match quantify q (take (ts.length + 1 - rest.length) (t :: ts)) 0 rest with | m :: rest => (m, rest) | [] => (t, ts))
        | none => (t, ts)
    if isMention m then m :: units k (if first.isNil then m else first) rest
    else if m.is "itself" && !first.isNil then Ob.ofList (put 5 "itself" first.items) :: units k first rest
    else m :: units k first rest

/-! ### Clauses -/

/-- What a sentence speaks of: ⟨type, subscript, quantifier⟩ for each variable, in the order of their numbers. -/
abbrev Scope := List Ob
def inScope (s : Scope) (v : Ob) : Ob := (drop (v.number - 1) s).headD .nil

/-- Whether something of one type may fill a role of another. A calculation is one of any values. -/
def plays (schema : Store) (t role : Ob) : Bool := t == role || role.is "Value" || member role (schema.lineOf t) || member t (schema.lineOf role)
/-- The last variable that a name speaks of, or 0: one of its type, or where it says 'that' one of a type above it or below it. -/
def place (schema : Store) (s : Scope) (m : Ob) : Nat :=
  let last := fun (p : Ob → Bool) => fold (fun best (i, x) => if p x then i else best) 0 (numbered s)
  let i := last (fun x => x.part 1 == m.part 2 && x.part 2 == m.part 3)
  let t := m.part 2
  if i != 0 || !(m.part 5).is "that" || !(m.part 3).isNil then i
  else last (fun x => (x.part 2).isNil && (member t (schema.lineOf (x.part 1)) || member (x.part 1) (schema.lineOf t)))
/-- The term for a name: a value, a variable there is, or a new one. -/
def termOf (schema : Store) (s : Scope) (m : Ob) : Ob × Scope :=
  if !(m.part 4).isNil then (.ofList ["CONST", schema.valueOf (m.part 2) (m.part 4)], s)
  else
    let q := m.part 5
    let i := place schema s m
    let new := !(q.isNil || q.is "that" || q.is "itself") && (m.part 3).isNil
    if i == 0 || new then (.ofNat (s.length + 1), s ++ [.ofList [m.part 2, m.part 3, q]]) else (.ofNat i, s)
/-- Those of a clause, where 'that' speaks of what came up before the clause if something did. -/
def termsOf (schema : Store) (s : Scope) (ms : List Ob) : List Ob × Scope :=
  fold (fun (ts, all') m =>
    if (m.part 5).is "itself" then (ts ++ [ts.headD .nil], all')
    else
      let i := if (m.part 5).is "that" && (m.part 4).isNil then place schema s m else 0
      if i != 0 then (ts ++ [Ob.ofNat i], all') else let (t, all') := termOf schema all' m; (ts ++ [t], all')) ([], s) ms

/-- Words whose quantifiers are words of the reading: 'Price recurs every Billing Interval', 'Person is no longer at Site', and a name after an article
is none, as in 'Customer called the Bank'. -/
def wordsOf (m : Ob) : List Ob := each Ob.ofText (Text.split ((m.part 2).shown ++ (m.part 3).shown) " ")
def isArticle (said : Ob) : Bool := (said.items.length == 1 && any (said.part 1).is ["the", "a", "an", "The", "A", "An"])
def isWorded (m : Ob) : Bool :=
  isMention m && ((m.part 5).is "itself" || !((m.part 6).isNil || !(m.part 5).atomic || any (m.part 5).is ["some", "other"] || (m.part 5).is "that" && !isArticle (m.part 6)))
def worded (us : List Ob) : List Ob := fold (fun out m =>
  if !isWorded m then out ++ [m] else if (m.part 5).is "itself" then out ++ [Ob.ofText "itself"]
  else if isArticle (m.part 6) && (m.part 4).isNil then out ++ (m.part 6).items ++ wordsOf m
  else
    let k := out.length - (m.part 7).number
    take k out ++ (m.part 6).items ++ drop k out ++ [.ofList (take 4 m.items ++ [.nil])]) [] us

def unbound (t : Ob) : String := if binds t then Text.butLast t.shown 1 else t.shown
def template (us : List Ob) : String := Text.join " " (each (fun u => if isMention u then "_" else unbound u) us)
def names (us : List Ob) : List Ob := keep isMention us

/-- The fact type that the words are a reading of, and the role that each name fills. -/
def readingOf (schema : Store) (us : List Ob) : Option (Ob × List Ob) :=
  let ts := each (·.part 2) (names us)
  let words := Ob.ofText (template us)
  let near := match schema.rows "Reading" [(1, words), (4, .ofList ts)] with
    | [] => keep (fun (r : Ob) => (r.part 4).items.length == ts.length && all (fun (t, u) => plays schema t u) (zip ts (r.part 4).items)) (schema.rows "Reading" [(1, words)])
    | exact => exact
  match near with | r :: _ => some (r.part 2, (r.part 3).items) | [] => none
/-- The same with the names that fill the roles, where quantifiers may be words of the reading. -/
def readingIn (schema : Store) (us : List Ob) : Option (Ob × List Ob × List Ob) := match readingOf schema us with
  | some (f, order) => some (f, order, names us)
  | none => if !any isWorded us then none else
    let us := worded us
    match readingOf schema us with | some (f, order) => some (f, order, names us) | none => none
/-- The place of each of these names among others: the first one that is called so and not taken yet, and 0 where there is none. -/
def rolesFilled (ts us : List Ob) : List Nat :=
  let named := fun (m : Ob) => Ob.ofList [m.part 2, m.part 3]
  (fold (fun (out : List Nat × List (Nat × Ob)) u => match find? (fun (_, t) => named t == named u) out.2 with
    | some (i, _) => (out.1 ++ [i], keep (fun (j, _) => i != j) out.2)
    | none => (out.1 ++ [0], out.2)) ([], numbered ts) us).1
/-- What the names of a reading say, in the order of the roles. -/
def byRole (order ts : List Ob) : List Ob := fold (fun out (r, t) => put r.number t out) [] (zip order ts)

/-- The variables that legs share with the path that they are in. -/
def spokenIn (w : World) (legs : List Ob) : List Ob := distinct (gather (fun leg => speaks (w.look (leg.part 1)) leg) legs)
/-- Those among them that there were before. -/
def sharedWith (s : Scope) (w : World) (legs : List Ob) : List Ob := keep (fun v => v.number ≤ s.length) (spokenIn w legs)

/-- A path with what the things are that none of its legs brings up: what it says of a thing it says of each one of the type, as how many children a
person has (the root of a role path, NORMA). Several things that something is counted for together are those that occur so, as a rank in a
department. Neither does a leg say what a thing is where it fills a role that a type above its own plays, as a Teacher does who uses an Extension.
`known` are the variables that the path is asked with, and `heads` those that it is to give. -/
def rooted (w : World) (s : Scope) (known heads legs : List Ob) : List Ob :=
  let types := fun (vs : List Ob) => each (fun (v : Ob) => (inScope s v).part 1) vs
  let there := known ++ gather (fun leg => brings (w.look (leg.part 1)) leg) legs
  let occur := pick (fun leg =>
    let x := together (w.look (leg.part 1)) leg
    let vs := (x.part 1).items
    if all (fun v => member v there) vs then none
    else some (Ob.ofList (.ofList ["rule", x.part 1, x.part 2, .ofNat s.length, .ofList (types vs)] :: vs))) legs
  let legs := occur ++ legs
  -- the variables that a leg brings up, each with the type of the role that it fills there
  let fills := gather (fun leg =>
    let vs := brings (w.look (leg.part 1)) leg
    keep (fun (v, _) => member v vs) (zip leg.items.tail (w.schema.typesOf (leg.part 1)))) legs
  let vs := keep (fun v => !member v known) (distinct (heads ++ gather (fun leg => speaks (w.look (leg.part 1)) leg) legs))
  pick (fun (t, v) => if t.isNil || any (fun (u, r) => u == v && (member t (w.schema.lineOf r) || r.is "Value" || !w.schema.isType r)) fills then none
    else some (Ob.ofList [t, v]))
    (zip (types vs) vs) ++ legs

/-- From what is spoken of before some words to what is after them, and the legs that they say. -/
abbrev Reader := Scope → List Ob → Option (Scope × List Ob)
/-- The first of these that reads the words. -/
def firstOf : List Reader → Reader
  | [], _, _ => none
  | r :: rs, s, us => match r s us with | some x => some x | none => firstOf rs s us
def everyOne (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x with
    | none => none
    | some y => match everyOne f xs with | some ys => some (y :: ys) | none => none

/-- A name with this quantifier in place of the one that it has. -/
def called (q : String) (m : Ob) : Ob := .ofList (take 4 m.items ++ [Ob.ofText q])
/-- Whether a quantifier says how many there are to be. -/
def isBound (q : Ob) : Bool := !q.isNil && !q.atomic
/-- The variables after the first `n`, each with its place. -/
def after (n : Nat) (s : Scope) : List (Nat × Ob) := keep (fun (i, _) => n < i) (numbered s)

/-- A fact, by a reading of its fact type. 'That' speaks of something that came up before, and 'some other Person' of another than the last one. -/
def factIn (w : World) : Reader := fun s us => match readingIn w.schema us with
  | none => none
  | some (f, order, ms) =>
    let (ts, all') := termsOf w.schema s ms
    let new := after s.length all'
    if any (fun (_, x) => (x.part 3).is "that") new then none else
    let others := pick (fun (i, x) =>
      let j := if !(x.part 3).is "other" then 0 else fold (fun best (j, y) => if j < i && y.part 1 == x.part 1 then j else best) 0 (numbered all')
      if j == 0 then none else some (Ob.ofList ["other", .ofList [.ofNat i], .ofList [.ofNat j]])) new
    some (all', .ofList (f :: byRole order ts) :: others)

/-- What something is: 'that Academic is a Teacher', 'that Teacher is an Academic that teaches some Subject', 'that Academic is both a Teacher
and a Professor'. -/
def isA (w : World) (path : Reader) : Reader := fun s us => match us with
  | [] => none
  | m :: rest => match (if isMention m then startsWith ["is"] rest else none) with
    | none => none
    | some rest =>
      let (t, s) := termOf w.schema s m
      let one := fun (s : Scope) (ks : List Ob) => match ks with
        | [] => none
        | k :: more =>
          if !(isMention k && (k.part 3).isNil && (k.part 4).isNil && (k.part 5).is "some") then none else
          let leg := Ob.ofList [k.part 2, t]
          match more with
          | [] => some (s, [leg])
          | p :: more => if p.is "that" || p.is "who" || p.is "which" then
              (match path s (called "that" m :: more) with | some (s, legs) => some (s, leg :: legs) | none => none)
            else none
      match startsWith ["both"] rest with
      | none => one s (match startsWith ["by", "definition"] rest with | some rest => rest | none => rest)
      | some rest => match splitAt "and" [] rest with
        | (a, b) :: _ => (match one s a, one s b with | some (_, xs), some (_, ys) => some (s, xs ++ ys) | _, _ => none)
        | [] => none

/-- That a thing of a type is the same as another one: the path of one thing twice, which finds each by the other. -/
def identity (t a b : Ob) : Ob := .ofList [.ofList ["rule", .ofList [1, 1], .ofList [.ofList [t, 1]], 1, .ofList [t, t]], a, b]
/-- 'some Customer is that Person', 'that Request is some Order', 'some Customer is identified by that Email Address', where its type goes by that. What
is said of a type alone, 'that Person is a Customer', is no other thing. -/
def sameThing (w : World) : Reader := fun s us => match us with
  | [] => none
  | m :: rest =>
    let schema := w.schema
    if !isMention m then none else
    let goesBy := fun (n : Ob) => Ob.ofList (schema.partsOf (m.part 2)) == .ofList [n.part 2]
    let found := match rest with
      | [i, n] => if !isMention n then none else if i.is "is" || (i.is "has" && goesBy n) then some n else none
      | _ => match startsWith ["is", "identified", "by"] rest with | some [n] => if isMention n && goesBy n then some n else none | _ => none
    match found with
    | none => none
    | some n =>
      let (a, s1) := termOf schema s m
      let (b, s2) := termOf schema s1 n
      let new := s.length < s2.length
      if isArticle (n.part 6) || (!new && (m.part 2 == n.part 2 || schema.isValue (m.part 2))) || any (fun (_, x) => (x.part 3).is "that" || (x.part 3).is "no" || isBound (x.part 3)) (after s.length s2) then none
      else if s1.length < s2.length then some (s2, [identity (n.part 2) b a]) else some (s2, [identity (m.part 2) a b])

/-- 'that Rating is less than 3', 'Date1 is less than or equal to Date2', 'Set1 is not Set2': the words, the leg that says so, whether its terms are
turned, and whether it is what doesn't hold. Those of NORMA are the first of each. -/
def comparisons : List (List String × String × Bool × Bool) :=
  [(["is", "less", "than", "or", "equal", "to"], "precedes", true, true), (["is", "less", "than"], "precedes", false, false),
   (["is", "greater", "than", "or", "equal", "to"], "precedes", false, true), (["is", "greater", "than"], "precedes", true, false),
   (["is", "not", "equal", "to"], "other", false, false), (["is", "equal", "to"], "other", false, true),
   (["is", "at", "most"], "precedes", true, true), (["is", "no", "more", "than"], "precedes", true, true), (["is", "no", "later", "than"], "precedes", true, true),
   (["is", "before"], "precedes", false, false), (["is", "earlier", "than"], "precedes", false, false),
   (["is", "at", "least"], "precedes", false, true), (["is", "no", "less", "than"], "precedes", false, true), (["is", "no", "earlier", "than"], "precedes", false, true),
   (["is", "more", "than"], "precedes", true, false), (["is", "after"], "precedes", true, false), (["is", "later", "than"], "precedes", true, false),
   (["exceeds"], "precedes", true, false), (["<="], "precedes", true, true), (["<"], "precedes", false, false), ([">="], "precedes", false, true),
   ([">"], "precedes", true, false), (["is", "the", "same", "as"], "other", false, true), (["="], "other", false, true), (["is", "not"], "other", false, false),
   (["is"], "other", false, true)]
def constant (n : Ob) : Ob := .ofList ["CONST", if n.atomic then n else n.part 2]
/-- The leg that compares two terms. -/
def comparing (kind : String) (not : Bool) (a b : Ob) : Ob :=
  let leg := Ob.ofList (if Text.same kind "other" then [kind, .ofList [a], .ofList [b]] else [kind, a, b])
  if not then .ofList ["none", .ofList [leg], .ofList (variables [a, b])] else leg
def compares (w : World) : Reader := fun s us => match us with
  | [] => none
  | m :: rest => if !isMention m then none else
    match find? (fun (ws, _) => match startsWith ws rest with | some [n] => isMention n && !((n.part 5).is "some") || !n.atomic || isNumber n | _ => false) comparisons with
    | none => none
    | some (_, kind, turned, not) =>
      let n := (last? rest).getD .nil
      let (a, s1) := termOf w.schema s m
      let (b, s2) := if isMention n then termOf w.schema s1 n else (constant n, s1)
      -- a comparison brings nothing up
      if s.length < s2.length then none else some (s2, [if turned then comparing kind not b a else comparing kind not a b])

/-- The words without one that a hyphen binds to the name after it. -/
def unboundName : List Ob → List Ob
  | t :: ts => if binds t && atMention ts then unboundName ts else t :: ts
  | [] => []
/-- The first of these names that 'some' brings up, as one that was there before. -/
def alreadyThere (ms : List Ob) : List Ob → List Ob
  | [] => []
  | u :: us => if isMention u && any (fun m => m.part 2 == u.part 2 && m.part 3 == u.part 3) ms then (if (u.part 5).is "some" then called "that" u else u) :: us
    else u :: alreadyThere ms us
def aggregates : List String := ["count", "sum", "min", "max"]
/-- 'Quantity is the count of Academic where …', 'line- Amount is the sum of Amount where …': what is counted or added, and all that follows. What is
added is one for each fact of the path, so the other things of the path stand behind it. -/
def aggregate (w : World) (path : Reader) : Reader := fun s us => match unboundName us with
  | m :: rest => match (if isMention m then startsWith ["is", "the"] rest else none) with
    | some (f :: o :: rest) => if !(o.is "of" && any f.is aggregates) then none else (match splitAt "where" [] rest with
      | [] => none
      | (over, inner) :: _ =>
        let (r, s0) := termOf w.schema s m
        let (vs, s1) := termsOf w.schema s0 (names over)
        match path s1 (alreadyThere (names over) inner) with
        | none => none
        | some (s2, legs) =>
          let shared := keep (fun v => !member v vs && !(v == r)) (sharedWith s1 w legs)
          let legs := rooted w s2 shared vs legs
          let each' := keep (fun v => !member v shared && !(v == r)) (gather (fun leg => speaks (w.look (leg.part 1)) leg) legs)
          if f.is "count" then some (s2, [.ofList [f, r, .ofList vs, .ofList legs, .ofList shared, m.part 2]])
          else if vs.length == 1 then some (s2, [.ofList [f, r, .ofList (distinct (vs ++ each')), .ofList legs, .ofList shared, m.part 2]]) else none)
    | _ => none
  | [] => none

/-- 'there is some Country such that that Person lives in that Country', 'some Country exists'. -/
def existing (w : World) (path : Reader) : Reader := fun s us =>
  let there := fun (us : List Ob) => match us with
    | m :: rest =>
      if !isMention m then none else
      let (t, s1) := termOf w.schema s m
      let leg := Ob.ofList [m.part 2, t]
      let more := match rest with
        | c :: more => if c.is "where" then some more else if c.is "who" || c.is "which" || c.is "that" then some (called "that" m :: more) else startsWith ["such", "that"] rest
        | [] => none
      if rest.isEmpty then some (s1, [leg]) else (match more with
        | none => none
        | some more => match path s1 more with | some (s2, legs) => some (s2, leg :: legs) | none => none)
    | [] => none
  match startsWith ["there", "is"] us, startsWith ["there", "are"] us, us with
  | some us, _, _ => there us
  | _, some us, _ => there us
  | _, _, [m, e] => if e.is "exists" || e.is "exist" then there [m] else none
  | _, _, _ => none

/-- The names that a pronoun follows: what stands before one, the name, the pronoun and what stands behind that. -/
def behind : List Ob → List Ob → List (List Ob × Ob × Ob × List Ob)
  | before, m :: p :: v :: rest =>
    let more := behind (m :: before) (p :: v :: rest)
    if isMention m && (if isMention v then p.is "whose" else p.is "that" || p.is "who" || p.is "which" || p.is "whom") then (before.reverse, m, p, v :: rest) :: more else more
  | _, _ => []
/-- What stands before each place, and behind it. -/
def halves (us : List Ob) : List (List Ob × List Ob) := each (fun (i, _) => (take i us, drop i us)) (numbered us.tail)
/-- What is said of a thing behind its name: 'who teaches some Subject', 'whose Rank is Rank 'P''. -/
def saidOf (path : Reader) (m p : Ob) : Reader := fun s us => if !p.is "whose" then path s (called "that" m :: us) else match us with
  | t :: rest => (match path s [called "that" m, "has", called "some" t] with
    | none => none
    | some (s, xs) => match path s (called "that" t :: rest) with | some (s, ys) => some (s, xs ++ ys) | none => none)
  | [] => none
/-- What is said of a thing and then of it again, by where the one ends: 'Order that is shipped has some Carrier'. -/
def saidTwice (path : Reader) (m p : Ob) : List (List Ob × List Ob) → Reader
  | [], _, _ => none
  | (a, b) :: more, s, us => match saidOf path m p s a with
    | none => saidTwice path m p more s us
    | some (s1, xs) => match path s1 (called "that" m :: b) with
      | some (s2, ys) => some (s2, xs ++ ys)
      | none => saidTwice path m p more s us
/-- 'that Academic occupies some Room that is in Building 69': what comes behind a name says more of what it names. -/
def relative (w : World) (path : Reader) : List (List Ob × Ob × Ob × List Ob) → Reader
  | [], _, _ => none
  | (a, m, p, b) :: more, s, us =>
    let found := if a.isEmpty then saidTwice path m p (halves b) (termOf w.schema s m).2 us else match factIn w s (a ++ [m]) with
      | none => none
      | some (s1, xs) => (match saidOf path m p s1 b with | some (s2, ys) => some (s2, xs ++ ys) | none => none)
    match found with | some x => some x | none => relative w path more s us

/-- That what some words say is not to be. -/
def impossibly (us : List Ob) : List Ob := each Ob.ofText ["it", "is", "impossible", "that"] ++ us
/-- The 'that' of 'it is not true that' is none of the name behind it. -/
def bare (us : List Ob) : List Ob := match us with
  | m :: rest => if isMention m && (m.part 5).is "that" then .ofList (take 4 m.items) :: rest else us
  | [] => []
/-- What a clause says not to be. -/
def untrue (us : List Ob) : Option (List Ob) := match pick (fun ws => startsWith ws us) [["it", "is", "not", "true"], ["it", "is", "impossible"]] with
  | rest :: _ => some (match startsWith ["that"] rest with | some rest => rest | none => bare rest)
  | [] => none
/-- The word for what one thing does, from that for what several do: 'own', 'owns'. -/
def third (v : String) : String :=
  if Text.same v "have" then "has" else if any (Text.ends v) ["s", "x", "z", "ch", "sh", "o"] then v ++ "es"
  else if Text.ends v "y" && !any (Text.ends v) ["ay", "ey", "oy", "uy"] then Text.butLast v 1 ++ "ies" else v ++ "s"
/-- What 'is not', 'does not own' and 'cannot' deny, as words that affirm it. -/
def affirmed : List Ob → List Ob → Option (List Ob)
  | before, v :: n :: rest =>
    if v.is "cannot" then some (before.reverse ++ Ob.ofText "can" :: n :: rest)
    else if !n.is "not" then affirmed (v :: before) (n :: rest)
    else if !v.is "does" then some (before.reverse ++ v :: rest)
    else match rest with
      | u :: more => if u.atomic then some (before.reverse ++ Ob.ofText (third u.shown) :: more) else none
      | [] => none
  | _, _ => none

/-- That these legs don't hold together for what came up before them. What they bring up no other speaks of. -/
def denied (w : World) (s : Scope) (x : Scope × List Ob) : Scope × List Ob :=
  let shared := sharedWith s w x.2
  (s ++ each (fun (_, y) => Ob.ofList [y.part 1, .ofList ["hidden"], "some"]) (after s.length x.1), [.ofList ["none", .ofList (rooted w x.1 shared [] x.2), .ofList shared]])
/-- 'that Person has no Phone Nr', 'that Academic teaches more than 2 Subject': that there is none, or how many there are, for each of what comes up
before it. Neither does another speak of what the clause brings up from there on. -/
def closed (w : World) (s : Scope) (x : Scope × List Ob) : Scope × List Ob :=
  match find? (fun (_, y) => (y.part 3).is "no" || isBound (y.part 3)) (after s.length x.1) with
  | none => x
  | some (i, y) =>
    let q := y.part 3
    let least := (q.part 1).number
    if q.is "no" then denied w (take (i - 1) x.1) x
    else if least == 1 && (q.part 2).isNil then x else
    let shared := keep (fun v => v.number < i) (spokenIn w x.2)
    let s := take (i - 1) x.1 ++ each (fun (_, y) => Ob.ofList [y.part 1, .ofList ["hidden"], "some"]) (after (i - 1) x.1)
    let n := Ob.ofNat (s.length + 1)
    let number := fun (k : Nat) => Ob.ofList ["CONST", k]
    (s ++ [Ob.ofList [.nil, .nil, .nil]], .ofList ["count", n, .ofList [i], .ofList x.2, .ofList shared, .nil]
      :: ((if least == 0 then [] else [Ob.ofList ["precedes", number (least - 1), n]])
        ++ if (q.part 2).isNil then [] else [Ob.ofList ["precedes", n, number ((q.part 2).number + 1)]]))

/-- One clause: a fact, what something is, what is compared or counted, or what is not. Where a sentence says itself how many there are to be of what
it brings up, `asked`, that is left to it. -/
def clause (w : World) (asked : Bool) (path : Reader) : Reader := fun s us =>
  let finish := fun (x : Scope × List Ob) =>
    if asked then some x else if any (fun (_, y) => (y.part 3).is "each") (after s.length x.1) then none else some (closed w s x)
  match factIn w s us with
  | some x => finish x
  | none => match untrue us with
    | some rest => (match path s rest with | some x => some (denied w s x) | none => none)
    | none => match firstOf [aggregate w path, existing w path, sameThing w, isA w path, compares w, relative w path (behind [] us)] s us with
      | some x => finish x
      | none => match us with
        | m :: rest => if !isMention m then none else (match affirmed [] rest with
          | none => none
          | some rest =>
            let s := (termOf w.schema s m).2
            match path s (called "that" m :: rest) with | some x => some (denied w s x) | none => none)
        | [] => none

/-- A clause that starts with a verb speaks of what the clause before it starts with. -/
def withSubject (a b : List Ob) : List Ob :=
  let b := match b with | t :: v :: _ => if t.is "that" && isMention v then b.tail else b | _ => b
  match a, b with
  | m :: _, v :: _ => if isMention m && !isMention v && !v.is "it" && !v.is "there" then called "that" m :: b else b
  | _, _ => b
def withoutComma (us : List Ob) : List Ob := match last? us with | some c => if c.is "," then init us else us | none => us
/-- Clauses that one word joins, by where it stands: the first that reads, with what follows it. -/
def joinedBy (one rest : Reader) : List (List Ob × List Ob) → Reader
  | [], _, _ => none
  | (a, b) :: more, s, us => match one s (withoutComma a) with
    | none => joinedBy one rest more s us
    | some (s1, xs) => match rest s1 (withSubject a b) with
      | some (s2, ys) => some (s2, xs ++ ys)
      | none => joinedBy one rest more s us
/-- 'Word1 has post_synonym Word2 or Word2 has post_synonym Word1': what the one path has, and what the other has. -/
def either (w : World) (path : Reader) (s : Scope) (alts : List (List Ob)) : Option (Scope × List Ob) := match alts with
  | a :: b :: more =>
    -- they are of the same thing where one of them leaves out whose it is
    let (s, a) := match a with
      | m :: rest => if isMention m && (m.part 5).is "some" && any (fun x => !startsMention x) (b :: more) then ((termOf w.schema s m).2, called "that" m :: rest) else (s, a)
      | [] => (s, a)
    match everyOne (fun us => path s us) (a :: each (withSubject a) (b :: more)) with
    | none => none
    | some alts =>
      let vs := distinct (gather (fun (_, legs) => sharedWith s w legs) alts)
      let types := Ob.ofList (each (fun v => (inScope s v).part 1) vs)
      some (s, [.ofList (.ofList ("any" :: each (fun (s1, legs) => Ob.ofList ["rule", .ofList vs, .ofList (rooted w s1 [] vs legs), .ofNat s1.length, types]) alts) :: vs)])
  | _ => none
/-- Whether a clause takes in all that follows it: what is counted, and what there is such that something holds. -/
def takesAll (us : List Ob) : Bool := match us with
  | m :: _ => m.is "there" || (match unboundName us with
    | _ :: rest => any (fun f => (startsWith ["is", "the", f, "of"] rest).isSome) aggregates
    | [] => false)
  | [] => false

/-- The legs that clauses joined by 'and' and 'or' say, and 'or' joins what 'and' has joined. -/
def pathOf (w : World) : Nat → Bool → Reader
  | 0, _, _, _ => none
  | k + 1, asked, s, us =>
    let one := clause w asked (pathOf w k false)
    match (if takesAll us then one s us else none) with
    | some x => some x
    | none => match either w (pathOf w k false) s (parted "or" us) with
      | some x => some x
      | none => match joinedBy one (pathOf w k asked) (splitAt "and" [] us ++ splitAt "where" [] us) s us with
        | some x => some x
        | none => one s us

/-! ### What a sentence asks. Something is given, a thing of each of some types or what a path has, and of that something is asked: that there is
something too, that there isn't, or how often. -/

/-- What is given: what it speaks of, and the legs that say more of that than of which types it is. -/
abbrev Given := Scope × List Ob

/-- A path as a fact type, and the variable that each role of it is: the fact type itself where the path is one of its facts and no more,
or else a rule without a name, with those of its variables that the sentence asks something of. -/
def pathObject (w : World) (s : Scope) (legs : List Ob) (asked : List Ob := upTo s.length) : Ob × List Ob :=
  let spoken := gather (fun leg => speaks (w.look (leg.part 1)) leg) legs
  let vs := keep (fun v => member v spoken && !((inScope s v).part 1).isNil) asked
  let whole := (Ob.ofList ["rule", .ofList vs, .ofList legs, .ofNat s.length, .ofList (each (fun v => (inScope s v).part 1) vs)], vs)
  match legs with
  | [leg] =>
    let ts := leg.items.tail
    if (leg.part 1).atomic && all (fun t => member t vs) ts && (brings (w.look (leg.part 1)) leg).length == ts.length then (leg.part 1, ts) else whole
  | _ => whole
def placeIn (ts : List Ob) (v : Ob) : Ob := .ofNat (fold (fun j (i, t) => if t == v then i else j) 0 (numbered ts))
/-- What a path says of these variables: ⟨fact type, role⟩, or ⟨fact type, ⟨role, …⟩⟩ where they are several. -/
def sideOf (w : World) (s : Scope) (vs legs : List Ob) : Ob :=
  let (p, ts) := pathObject w s legs
  match each (placeIn ts) vs with
  | [r] => .ofList [p, r]
  | rs => .ofList [p, .ofList rs]

/-- That what is given is in one of these too: each thing of its type, where it says no more. -/
def haveTo (w : World) (g : Given) (vs sides : List Ob) : Ob := match g.2, vs with
  | [], [v] => .ofList ("mandatory" :: (inScope g.1 v).part 1 :: sides)
  | _, _ => .ofList ("subset" :: sideOf w g.1 vs (rooted w g.1 [] vs g.2) :: sides)
/-- That these legs don't hold where something is given. -/
def neverBe (w : World) (g : Given) (s : Scope) (legs : List Ob) : Ob :=
  let shared := sharedWith g.1 w legs
  if g.2.isEmpty then .ofList ["impossible", (pathObject w s (rooted w s [] [] legs)).1]
  else .ofList ["exclusion", sideOf w g.1 shared (rooted w g.1 [] shared g.2), sideOf w s shared (rooted w s shared [] legs)]
/-- That there are so many of what a variable stands for, for what is given. One at least is what has to be. -/
def soMany (w : World) (g : Given) (s : Scope) (legs : List Ob) (b range : Ob) : List Ob :=
  let shared := sharedWith g.1 w legs
  let (p, ts) := pathObject w s (rooted w s [] [] (g.2 ++ legs)) (shared ++ [b])
  let ks := Ob.ofList (each (placeIn ts) shared)
  let least := (range.part 1).number
  if shared.isEmpty then [.ofList ["frequency", p, .nil, range]] else
  (if least == 0 then [] else [haveTo w g shared [sideOf w s shared (rooted w s shared [] legs)]])
    ++ (if range.part 2 == 1 then [.ofList ["uniqueness", p, ks]] else if least < 2 && (range.part 2).isNil then [] else [.ofList ["frequency", p, ks, range]])

/-- The legs in lots that have nothing in common but what is given, the first `n` variables. -/
def lots (w : World) (n : Nat) (legs : List Ob) : List (List Ob) :=
  fold (fun (out : List (List Ob)) leg =>
    let near := fun (lot : List Ob) => any (fun v => n < v.number && member v (spokenIn w lot)) (spokenIn w [leg])
    keep (fun l => !near l) out ++ [flat (keep near out) ++ [leg]]) [] legs
/-- What a lot of legs asks, by the one of what it brings up of which it says that there is none, or how many. -/
def lotAsks (w : World) (g : Given) (s : Scope) (legs : List Ob) : Option (List Ob) :=
  let vs := keep (fun v => g.1.length < v.number) (spokenIn w legs)
  let q := fun (v : Ob) => (inScope s v).part 3
  match keep (fun v => (q v).is "no" || (q v).is "each" || isBound (q v)) vs, legs with
  | [], [leg] => some [if (leg.part 1).is "none" && !ofValues w 20 leg then neverBe w g s (leg.part 2).items else also legs]
  | [], _ => some [also legs]
  | [v], _ => if (q v).is "no" then some [neverBe w g s legs] else if isBound (q v) then some (soMany w g s legs v (q v)) else none
  | _, _ => none
where also (legs : List Ob) : Ob := let shared := sharedWith g.1 w legs; haveTo w g shared [sideOf w s shared (rooted w s shared [] legs)]
/-- What a path asks of what is given, or that it doesn't hold: then there are not so many as it says. -/
def pathAsks (w : World) (g : Given) (us : List Ob) : Option (List Ob) := match untrue us with
  | none => (match pathOf w 20 true g.1 us with
    | none => none
    | some (s, legs) => match everyOne (lotAsks w g s) (lots w g.1.length legs) with | some os => some (flat os) | none => none)
  | some us =>
    let never := match pathOf w 20 false g.1 us with | some (s, legs) => some [neverBe w g s legs] | none => none
    match pathOf w 20 true g.1 us with
    | none => never
    | some (s, legs) => match after g.1.length s |> keep (fun (_, x) => (x.part 3).is "no" || (x.part 3).is "each" || isBound (x.part 3)) with
      | [(i, x)] =>
        let least := ((x.part 3).part 1).number
        if isBound (x.part 3) && ((x.part 3).part 2).isNil && 1 < least then some (soMany w g s legs i (.ofList [0, .ofNat (least - 1)])) else never
      | _ => never

/-- 'exactly one of the following holds: …; …' -/
def followings : List (List String × String) :=
  [(["exactly", "one"], "one"), (["at", "most", "one"], "most"), (["at", "least", "one"], "least"), (["some"], "least"), (["one", "or", "more"], "least"),
   (["all", "or", "none"], "same"), (["each"], "all"), (["all"], "all"), (["none"], "none")]
def followingOf (us : List Ob) : Option (String × List (List Ob)) :=
  (pick (fun (ws, how) => match startsWith (ws ++ ["of", "the", "following"]) us with
    | some rest => (match pick (fun ws => startsWith ws rest) [["holds", ":"], ["hold", ":"], ["is", "true", ":"], ["are", "true", ":"]] with
      | rest :: _ => some (how, keep (fun x => !x.isEmpty) (parted ";" rest))
      | [] => none)
    | none => none) followings).head?
/-- What is asked of several paths together. -/
def together' (w : World) (g : Given) (how : String) (alts : List (List Ob)) : Option (List Ob) :=
  let vs := upTo g.1.length
  match everyOne (fun alt => pathOf w 20 false g.1 alt) alts with
  | none => none
  | some alts =>
    let sides := fun (given : List Ob) => each (fun (s, legs) => sideOf w s vs (rooted w s [] vs (given ++ legs))) alts
    let exclusion := Ob.ofList ("exclusion" :: sides g.2)
    let least := haveTo w g vs (sides [])
    if Text.same how "one" then some [least, exclusion] else if Text.same how "most" then some [exclusion] else if Text.same how "least" then some [least]
    else if Text.same how "same" then some [.ofList ("equality" :: sides g.2)] else none

/-- The conditions that a path gives, one for each side of 'or', which may each speak of what the one before it brought up. -/
def conditions (w : World) (g : Given) (us : List Ob) : Option (List Given) :=
  match pathOf w 20 false g.1 us with
  | some (s, legs) => if s.length == g.1.length || (parted "or" us).length < 2 then some [(s, g.2 ++ legs)] else (match sides (parted "or" us) with
    | some gs => some gs
    -- 'or' is a word of a reading
    | none => some [(s, g.2 ++ legs)])
  | none => sides (parted "or" us)
where sides (alts : List (List Ob)) : Option (List Given) := match alts with
  | a :: b :: more => (fold (fun (out : Option (List Given) × Scope) alt => match out.1, pathOf w 20 false out.2 alt with
      | some gs, some (s, legs) => (some (gs ++ [(s, g.2 ++ legs)]), s)
      | _, _ => (none, out.2)) (some [], g.1) (a :: each (withSubject a) (b :: more))).1
  | _ => none

/-- 'No Person owns and wants to buy the same Car', as what is given, and the two that are not both so. -/
def theSame (w : World) (us : List Ob) : Option (Given × List (List Ob)) := match us, last? us with
  | m :: rest, some n =>
    let verbs := parted "and" (init rest)
    if isMention m && (m.part 5).is "no" && isMention n && (n.part 5).is "that" && !(m.part 2 == n.part 2 && m.part 3 == n.part 3) && 1 < verbs.length then
      some (((termsOf w.schema [] [called "each" m, called "each" n]).2, []), each (fun v => called "that" m :: v ++ [n]) verbs) else none
  | _, _ => none

/-- What a sentence asks of what is given. -/
def asked (w : World) : Nat → Given → List Ob → Option (List Ob)
  | 0, _, _ => none
  | k + 1, g, us =>
    let where' := fun (gs : Option (List Given)) (b : List Ob) => match gs with
      | none => none
      | some gs => match everyOne (fun g => asked w k g b) gs with | some os => some (flat os) | none => none
    match startsWith ["if"] us, followingOf us, splitAt "iff" [] us with
    | some rest, _, _ => (match splitAt "then" [] rest with
      | (a, b) :: _ => where' (conditions w g (withoutComma a)) (withSubject a b)
      | [] => none)
    | none, some (how, alts), _ =>
      if Text.same how "all" then (match everyOne (asked w k g) alts with | some os => some (flat os) | none => none)
      else if Text.same how "none" then (match everyOne (fun alt => asked w k g (impossibly alt)) alts with | some os => some (flat os) | none => none)
      else together' w g how alts
    | none, none, (a, b) :: _ => together' w g "same" [a, withSubject a b]
    | none, none, [] => match splitBy "only" ["if"] us, splitAt "if" [] us, us with
      | (a, b) :: _, _, _ => where' (conditions w g a) (withSubject a b)
      | [], (b, a) :: _, _ => where' (conditions w g a) b
      | [], [], m :: rest =>
        let q := m.part 5
        if !(isMention m && (q.is "each" || q.is "no")) then sides k g us else match theSame w us with
          | some (g, alts) => together' w g "most" alts
          | none =>
            let g' : Given := ((termOf w.schema g.1 (called "each" m)).2, g.2)
            let on := fun (g : Given) (us : List Ob) => asked w k g (let us := called "that" m :: us; if q.is "no" then impossibly us else us)
            match behind [] us with
            | (_, _, p, b) :: _ => if !(rest.length == b.length + 1) then on g' rest else
              first (fun (a, b) => match saidOf (pathOf w 20 false) m p g'.1 a with
                | some (s, legs) => on (s, g'.2 ++ legs) b
                | none => none) (halves b)
            | [] => on g' rest
      | [], [], [] => none
where
  first (f : List Ob × List Ob → Option (List Ob)) : List (List Ob × List Ob) → Option (List Ob)
    | [] => none
    | x :: xs => match f x with | some y => some y | none => first f xs
  /-- 'that Member coaches some Team or that Member plays for some Team' -/
  sides (_k : Nat) (g : Given) (us : List Ob) : Option (List Ob) := match parted "or" us with
    | a :: b :: more => if g.1.isEmpty then pathAsks w g us else (match together' w g "least" (a :: each (withSubject a) (b :: more)) with
      | some os => some os
      | none => pathAsks w g us)
    | _ => pathAsks w g us

/-- 'For each A, B and C, …', 'For each A and each B that …, …': what is given, and what follows. -/
def forEach (w : World) (us : List Ob) : Option (Given × List Ob) := match startsWith ["for"] us with
  | none => none
  | some rest =>
    let listed := fun (u : Ob) => isMention u && ((u.part 5).isNil || (u.part 5).is "each")
    let one := fun (g : Option Given) (item : List Ob) => match g, item with
      | some (s, legs), m :: more =>
        if !listed m then none else
        let s1 := (termOf w.schema s (called "each" m)).2
        (match more with
        | [] => some (s1, legs)
        | p :: b =>
          if p.is "combination" && b.isEmpty then some (s1, legs) else
          match (if p.is "where" then pathOf w 20 false s1 b else if p.is "that" || p.is "who" || p.is "which" || p.is "whose" then saidOf (pathOf w 20 false) m p s1 b else none) with
          | some (s2, xs) => some (s2, legs ++ xs)
          | none => none)
      | some g, [] => some g
      | _, _ => none
    -- the first comma behind which no more is listed
    (pick (fun (a, b) => match b with
      | n :: c :: _ => if n.is "and" || (listed n && (c.is "," || c.is "and")) then none else
        (match fold one (some (([] : Scope), ([] : List Ob))) (gather (parted ",") (parted "and" a)) with | some g => some (g, b) | none => none)
      | _ => none) (splitAt "," [] rest)).head?

/-! ### Values -/

/-- How a bound of values is said: the words, and the leg that says so as `comparisons` has it. NORMA's are the first of each. -/
def boundsOf : List (List String × Bool × Bool) :=
  [(["at", "least"], false, true), (["above"], true, false), (["at", "most"], true, true), (["below"], false, false), (["more", "than"], true, false),
   (["greater", "than"], true, false), (["less", "than"], false, false), (["no", "more", "than"], true, true), (["from"], false, true)]
def bounding (turned not : Bool) (v : Ob) : Ob := if turned then comparing "precedes" not v 1 else comparing "precedes" not 1 v
def isValue (v : Ob) : Bool := !v.atomic && (v.part 1).is "q" || isNumber v
/-- '[20..270]', '(0..1]' -/
def inBrackets (t : Ob) : Option (List Ob) := if !t.atomic then none else match Text.split t.shown ".." with
  | [a, b] =>
    let lo := if Text.starts a "[" || Text.starts a "(" then Text.rest a 1 else a
    let hi := if Text.ends b "]" || Text.ends b ")" then Text.butLast b 1 else b
    if !(Text.same lo "" || isNumber lo) || !(Text.same hi "" || isNumber hi) || (Text.same lo "" && Text.same hi "") then none else
    some ((if Text.same lo "" then [] else [bounding (Text.starts a "(") (!Text.starts a "(") (.ofList ["CONST", lo])])
      ++ if Text.same hi "" then [] else [bounding (!Text.ends b ")") (!Text.ends b ")") (.ofList ["CONST", hi])])
  | _ => none
/-- One of the possible values: ⟨CONST, x⟩, or the legs that bound it as variable 1, 'at least 1 to below 10'. -/
def valueIn (us : List Ob) : Option Ob :=
  let half := fun (us : List Ob) => (pick (fun (ws, turned, not) => match startsWith ws us with
    | some [v] => if isValue v then some (bounding turned not (constant v)) else none
    | _ => none) boundsOf).head?
  match us with
  | [v] => if isValue v then some (constant v) else (match inBrackets v with | some legs => some (.ofList legs) | none => none)
  | [v, to, x] => if to.is "to" && isValue v && isValue x then some (.ofList [bounding false true (constant v), bounding true true (constant x)]) else (match half us with | some leg => some (.ofList [leg]) | none => none)
  | _ => match half us with
    | some leg => some (.ofList [leg])
    | none => match splitAt "to" [] us ++ splitAt "and" [] us with
      | (a, b) :: _ => (match half a, (match b with | [v] => if isValue v then some (bounding true true (constant v)) else none | _ => half b) with
        | some x, some y => some (.ofList [x, y])
        | _, _ => none)
      | [] => none
/-- 'The possible values of Rank are 'P', 'SL', 'L'', of a type or, 'of Height in Person has Height', of a role. The value type that identifies
an entity type is called by both, 'Rank_code' or 'Rank(code)'. -/
def valuesOf (schema : Store) (us : List Ob) : Option (List Ob) := match startsWith ["the", "possible", "values", "of"] us with
  | none => none
  | some us => match splitAt "are" [] us with
    | [] => none
    | (of, vs) :: _ =>
      let parted' := fun (mark : String) (t : String) => match Text.split t mark with
        | [a, b] => let b := if Text.ends b ")" then Text.butLast b 1 else b
          if Ob.ofList (schema.partsOf (.ofText a)) == .ofList [.ofText b] then Ob.ofText a else .nil
        | _ => .nil
      let named := match of with
        | [t] => if isMention t then t.part 2 else (let a := parted' "_" t.shown; if a.isNil then parted' "(" t.shown else a)
        | _ => .nil
      let place := if !named.isNil then some (Ob.ofList [named, 1]) else match of with
        | m :: i :: r => if !i.is "in" then none else (match readingIn schema r with
          | some (f, order, ms) => (pick (fun (n, k) => if n.part 2 == m.part 2 && n.part 3 == m.part 3 then some (Ob.ofList [f, k]) else none) (zip ms order)).head?
          | none => none)
        | _ => none
      let items := gather (fun x => match x with
        | a :: rest => if a.is "and" || a.is "or" then [rest] else [x]
        | [] => []) (gather (parted ";") (parted "," vs))
      -- 'a' or 'b', the last two without a comma
      let items := gather (fun x => match x with | [v, o, y] => if (o.is "or" || o.is "and") && isValue v && isValue y then [[v], [y]] else [x] | _ => [x]) items
      match place, everyOne valueIn items with
      | some a, some vs => some [.ofList ("possible" :: a :: vs)]
      | _, _ => none

/-! ### Populations -/

/-- What a quoted reading says, as one that is not quoted. -/
def unquoted (schema : Store) (r : List Ob) : List Ob := match r with
  | [q] => if q.atomic || isMention q then r else units 1000 .nil (mentions schema 1000 (keep (fun t => !t.is "\n") (lex [(q.part 2).shown])))
  | _ => r
/-- 'Each population of President contains at most 2 instances', 'For each population of A r B, the number of A instances is at most 2'. -/
def containing (w : World) (us : List Ob) : Option (List Ob) :=
  let many := fun (p : Ob) (rest : List Ob) => match boundOf rest with
    | some (range, more) => if all (fun u => u.is "instances" || u.is "instance") more then some [Ob.ofList ["frequency", p, .nil, range]] else none
    | none => none
  match startsWith ["each", "population", "of"] us, startsWith ["for", "each", "population", "of"] us with
  | some (t :: c :: rest), _ => if isMention t && c.is "contains" then many (t.part 2) rest else none
  | _, some rest => (match splitBy "," ["the", "number", "of"] rest with
    | (r, t :: i :: is :: rest) :: _ => if !(i.is "instances" && is.is "is" && isMention t) then none else (match pathOf w 20 false [] (unquoted w.schema r) with
      | some (s, legs) =>
        let v := place w.schema s (called "that" t)
        if v == 0 then none else let (p, _) := pathObject w s legs [.ofNat v]; many (if p.atomic && 1 < s.length then Ob.ofList ["rule", .ofList [v], .ofList legs, s.length, .ofList [t.part 2]] else p) rest
      | none => none)
    | _ => none)
  | _, _ => none

/-- 'at most once', 'at least 2 and at most 3 times': how often, and what follows. -/
def oftenOf (us : List Ob) : Option (Ob × List Ob) := match boundOf us with
  | some (b, rest) => some (b, match startsWith ["times"] rest with | some rest => rest | none => rest)
  | none => none
/-- 'Each A, B combination occurs at most once in the population of A r B', 'Each A in the population of A r B occurs there at least 2 times', and
'In each population of A r B, each A, B combination occurs at most once'. -/
def occurring (schema : Store) (us : List Ob) : Option (List Ob) :=
  let there := fun (us : List Ob) => match startsWith ["there"] us with | some us => us | none => us
  let found := pick (fun (a, b) => match oftenOf (there b) with
    | none => none
    | some (range, rest) => match startsWith ["in", "the", "population", "of"] rest, splitBy "in" ["the", "population", "of"] a, startsWith ["in", "each", "population", "of"] a with
      | some r, _, _ => some (a, range, r)
      | none, (ks, r) :: _, _ => if rest.isEmpty then some (ks, range, r) else none
      | none, [], some r => (match parted "," r with | r :: ks :: more => if rest.isEmpty then some (flat (ks :: more), range, r) else none | _ => none)
      | _, _, _ => none) (splitAt "occurs" [] us)
    ++ pick (fun (a, b) => match startsWith ["unique", "in", "the", "population", "of"] b with | some r => some (a, Ob.ofList [0, 1], r) | none => none) (splitAt "is" [] us)
  match found with
  | [] => none
  | (ks, range, r) :: _ =>
    match readingIn schema (unquoted schema r) with
    | none => none
    | some (f, order, ms) =>
      let is := rolesFilled ms (names ks)
      if any (fun i => i == 0) is then none else
        let keys := Ob.ofList (each (fun i => (drop (i - 1) order).headD .nil) is)
        some [if (range.part 1).number < 2 && range.part 2 == 1 then .ofList ["uniqueness", f, keys] else .ofList ["frequency", f, keys, range]]

/-- The properties that a sentence says a fact type has as a ring, 'Task precedes Task is asymmetric, transitive', with the reading before them. -/
def ringWords : List (List String) :=
  [["irreflexive"], ["symmetric"], ["asymmetric"], ["antisymmetric"], ["transitive"], ["intransitive"], ["strongly", "intransitive"], ["acyclic"], ["reflexive"],
   ["purely", "reflexive"]]
def adjectivesOf (us : List Ob) : List (List Ob × List (List Ob)) :=
  keep (fun (r, ps) => (names r).length == 2 && !ps.isEmpty && all (fun p => any (fun ws => Ob.ofList p == .ofList (each Ob.ofText ws)) ringWords) ps)
    (each (fun (r, b) => (r, keep (fun p => !p.isEmpty) (gather (parted "and") (parted "," b)))) (splitAt "is" [] us))
/-- What NORMA says of such a ring, with the reading and names for its things: the words between the facts, and the names of each fact. -/
def ringSaid (r p : List Ob) : List Ob :=
  let named := fun (m : Ob) (i : Nat) => Ob.ofList ["m", m.part 2, .ofNat i, .nil, .nil]
  let fact := fun (i j : Nat) => (fold (fun (out, ks) u => if isMention u then (out ++ [named u (ks.headD 0)], ks.tail) else (out ++ [u], ks)) (([] : List Ob), [i, j]) r).1
  let m := (names r).headD .nil
  let w := fun (words : String) => each Ob.ofText (Text.split words " ")
  let is := fun (words : String) => Ob.ofList p == .ofList (w words)
  if is "irreflexive" then impossibly (fact 1 1)
  else if is "symmetric" then w "if" ++ fact 1 2 ++ w "then" ++ fact 2 1
  else if is "asymmetric" then w "if" ++ fact 1 2 ++ w "then" ++ impossibly (fact 2 1)
  else if is "antisymmetric" then w "if" ++ fact 1 2 ++ w "and" ++ [named m 1] ++ w "is not" ++ [named m 2] ++ w "then" ++ impossibly (fact 2 1)
  else if is "transitive" then w "if" ++ fact 1 2 ++ w "and" ++ fact 2 3 ++ w "then" ++ fact 1 3
  else if is "intransitive" then w "if" ++ fact 1 2 ++ w "and" ++ fact 2 3 ++ w "then" ++ impossibly (fact 1 3)
  else if is "reflexive" then w "if" ++ fact 1 2 ++ w "then" ++ fact 1 1
  else if is "purely reflexive" then w "if" ++ fact 1 2 ++ w "then" ++ [named m 1] ++ w "=" ++ [named m 2]
  else []

/-- What leads from one thing to another by one or more facts, in NORMA's words, and the fact type that is repeated so. -/
def repeating : String := "one or more traversals through "
def repeated (f : Ob) : Ob := .ofText (repeating ++ f.shown)
def repeats (c : Ob) : Ob := if c.atomic && Text.starts c.shown repeating then .ofText (Text.rest c.shown (Text.size repeating)) else .nil
/-- That it has those facts and, with one of them before it, its own. No other sentence states them. -/
def repeating' (schema : Store) (f : Ob) : List Ob :=
  let c := repeated f
  let t := (schema.typesOf f).headD .nil
  if !(schema.rows "Fact Type" [(1, c)]).isEmpty then [] else
    each (fun p => Ob.ofList ["subset", .ofList [p, .ofList [1, 2]], .ofList [c, .ofList [1, 2]]]) [f, onward t f c]
where onward (t f c : Ob) : Ob := .ofList ["rule", .ofList [1, 3], .ofList [.ofList [f, 1, 2], .ofList [c, 2, 3]], 3, .ofList [t, t]]
/-- Nothing leads back to itself. -/
def acyclic (schema : Store) (f : Ob) : List Ob :=
  let t := (schema.typesOf f).headD .nil
  repeating' schema f ++ [.ofList ["impossible", .ofList ["rule", .ofList [1], .ofList [.ofList [repeated f, 1, 1]], 1, .ofList [t]]]]
/-- Nothing leads to the same by one fact and by more than one. -/
def strongly (schema : Store) (f : Ob) : List Ob :=
  repeating' schema f ++ [.ofList ["exclusion", .ofList [f, .ofList [1, 2]], .ofList [repeating'.onward ((schema.typesOf f).headD .nil) f (repeated f), .ofList [1, 2]]]]
/-- 'No Task may cycle back to itself via one or more traversals through Task blocks Task', 'If Node1 leads to some Node2 then it is not true that Node1
is indirectly related to Node2 by repeatedly applying this fact type'. -/
def leadingBack (schema : Store) (us : List Ob) : Option (List Ob) :=
  let ring := fun (r : List Ob) (say : Ob → List Ob) => match readingOf schema r with
    | some (f, _) => (match schema.typesOf f with | [a, b] => if member a (schema.lineOf b) || member b (schema.lineOf a) then some (say f) else none | _ => none)
    | none => none
  match splitBy "via" ["one", "or", "more", "traversals", "through"] us, splitBy "is" ["indirectly", "related", "to"] us with
  | (m :: a, r) :: _, _ => if isMention m && (m.part 5).is "no" && (startsWith ["may", "cycle", "back", "to"] a).isSome then ring r (acyclic schema) else none
  | _, (a, _ :: b) :: _ => (match startsWith ["by", "repeatedly", "applying", "this", "fact", "type"] b, startsWith ["if"] a, splitAt "then" [] a with
    | some _, some _, (r, _) :: _ => ring r.tail (strongly schema)
    | _, _, _ => none)
  | _, _ => none

/-- 'Panel is independent', with NORMA's '(it may have instances that play no other roles)' or without it: the type. -/
def aloneOf (us : List Ob) : Option Ob := match us with
  | m :: rest => (match startsWith ["is", "independent"] rest with
    | some more => if isMention m && (m.part 4).isNil && (more.isEmpty || Text.starts (more.headD .nil).shown "(") then some (m.part 2) else none
    | none => none)
  | [] => none
/-- Its things are there by themselves, so what fills one of these roles is one that is there: the roles of the facts that are stated. -/
def independentOf (schema : Store) (us : List Ob) : Option (List Ob) := match aloneOf us with
  | some t => some [.ofList ("independent" :: t :: pick (fun r =>
      if any (fun f => (f.part 2).isNil) (schema.rows "Fact Type" [(1, r.part 1)]) && member t (schema.lineOf (r.part 3)) then some (Ob.ofList [r.part 1, r.part 2]) else none)
      (schema.rows "Role" []))]
  | none => none

/-! ### Rules -/

/-- That a fact type has the facts which a path gives with these terms in its roles: just those, which is an equality, or those among others, a
subset. A value among the terms leaves the facts with other values out of what an equality says, so that is one of two paths. -/
def ofPath (schema : Store) (whole : Bool) (f : Ob) (ts : List Ob) (n : Nat) (s : Scope) (legs : List Ob) : Ob :=
  let path := fun (hs legs : List Ob) (n : Nat) (types : List Ob) =>
    Ob.ofList [.ofList ["rule", .ofList hs, .ofList legs, .ofNat n, .ofList types], .ofList (upTo hs.length)]
  let types := schema.typesOf f
  let a := Ob.ofList [f, .ofList (upTo types.length)]
  let b := path ts legs s.length types
  if !whole then .ofList ["subset", b, a]
  else if all Ob.atomic ts && (distinct ts).length == ts.length then .ofList ["equality", a, b]
  else let own := each (·.part 1) (take n s); .ofList ["equality", path (upTo n) [.ofList (f :: ts)] n own, path (upTo n) legs s.length own]

/-- In a rule 'that' brings in what nothing before it speaks of: 'that Value is Amount1 plus Amount2'. -/
def broughtIn (schema : Store) (us : List Ob) : List Ob :=
  (fold (fun ((out, seen) : List Ob × List Ob) u =>
    if !isMention u || !(u.part 4).isNil then (out ++ [u], seen) else
    let t := u.part 2
    let there := any (fun (m : Ob) => m.part 3 == u.part 3 && (m.part 2 == t || (u.part 3).isNil && (member t (schema.lineOf (m.part 2)) || member (m.part 2) (schema.lineOf t)))) seen
    (out ++ [if (u.part 5).is "that" && !isArticle (u.part 6) && !there then .ofList (put 5 "some" u.items) else u], u :: seen)) ([], []) us).1

/-- '… iff …', '… if …', and '* Each Teacher is an Academic that …', which says what the type is. -/
def ruleOf (w : World) (us : List Ob) : Option Ob :=
  let schema := w.schema
  let us := broughtIn schema us
  let given := fun (whole : Bool) (f : Ob) (known ts : List Ob) (s : Scope) (b : List Ob) => match pathOf w 20 false s b with
    | some (s', legs) => some (ofPath schema whole f ts s.length s' (rooted w s' known (variables ts) legs))
    | none => none
  let halves := fun (a : String) => each (fun p => (Text.same a "iff", p)) (splitAt a [] us)
  match halves "iff" ++ halves "if" with
  | [] => (match us with
    | m :: rest => if !isMention m || !(m.part 5).is "each" then none else
      given true (m.part 2) [1] [1] (termsOf schema [] [m]).2 (called "that" m :: rest)
    | [] => none)
  | (whole, h, b) :: _ => match readingIn schema h with
    | none => none
    | some (f, order, ms) => let (ts, s) := termsOf schema [] ms; given whole f [] (byRole order ts) s b

/-! ### Sentences -/

/-- What the modal words of a sentence say: ⟨the word, the mode, φ where nothing is asked, whether it is what must not be⟩. -/
def modes : List (String × Ob × Bool) :=
  [("necessary", "necessary", false), ("obligatory", "obligatory", false), ("forbidden", "obligatory", true), ("prohibited", "obligatory", true), ("possible", .nil, false),
   ("permitted", .nil, false)]
/-- A sentence without 'it is obligatory that' and the like, with the mode that they give it. What must not be, is said to be impossible. -/
def modality : List Ob → List Ob → Ob × List Ob
  | before, us => match us with
    | [] => ("necessary", before.reverse)
    | u :: rest =>
      let found := if !(u.is "it" && (match before with | [] => true | b :: _ => b.is "," || b.is "then" || b.is ":")) then [] else match rest with
        | i :: m :: more => if !i.is "is" then [] else pick (fun (w, mode, never) => if m.is w then
            some (mode, before.reverse ++ (let more := (startsWith ["that"] more).getD (bare more); if never then impossibly more else more)) else none) modes
        | _ => []
      match found with
      | x :: _ => x
      | [] => modality (u :: before) rest
def lowerFirst (us : List Ob) : List Ob := match us with
  | u :: rest => if u.atomic then Ob.ofText (Text.lower u.shown) :: rest else us
  | [] => []

/-- Whether what a sentence says to be possible is something that the readings speak of: it says it as they do, or there is a fact type of the things that
each of its clauses names. It asks nothing. -/
def supposed (w : World) (us : List Ob) : Bool :=
  let free := each (fun u => if isMention u && (u.part 5).is "that" then .ofList (take 4 u.items) else u) (keep (fun u => !u.is "that") us)
  (pathOf w 20 true [] free).isSome || all (fun us =>
    let ts := each (·.part 2) (names us)
    !ts.isEmpty && any (fun (r : Ob) => let us := (r.part 4).items; all (fun t => any (plays w.schema t) us) ts) (w.schema.rows "Reading" [])) (parted "and" free)

/-- What a sentence asks of every state: the constraints that it says, if it is one that asks something. -/
def constraintsOf (w : World) (us : List Ob) : Option (List Ob) :=
  match firstOf' [valuesOf w.schema, independentOf w.schema, containing w, occurring w.schema, leadingBack w.schema, rings] us with
  | some os => some os
  | none => match forEach w us with
    | some (g, us) => asked w 20 g us
    | none => match us with
      -- a sentence that starts with a plain name is a reading, or says what is so
      | m :: _ => if isMention m && ((m.part 5).isNil || (m.part 5).is "that") && !any (fun u => u.is "if" || u.is "iff") us then none else asked w 20 ([], []) us
      | [] => none
where
  rings (us : List Ob) : Option (List Ob) := match adjectivesOf us with
    | (r, ps) :: _ =>
      let one := fun (p : List Ob) => match readingOf w.schema r with
        | none => none
        | some (f, _) => if Ob.ofList p == .ofList ["acyclic"] then some (acyclic w.schema f) else if Ob.ofList p == .ofList ["strongly", "intransitive"] then some (strongly w.schema f)
          else asked w 20 ([], []) (ringSaid r p)
      (match everyOne one ps with | some os => some (flat os) | none => none)
    | [] => none
  firstOf' : List (List Ob → Option (List Ob)) → List Ob → Option (List Ob)
  | [], _ => none
  | r :: rs, us => match r us with | some x => some x | none => firstOf' rs us

/-- A fact that a sentence states: the fact type and the values, in the order of the roles; or a thing by itself, as a fact of its type. -/
def factOf (schema : Store) (us : List Ob) : Option (Ob × List Ob) :=
  let valued := fun (ms : List Ob) => !ms.isEmpty && all (fun m => !(m.part 4).isNil) ms
  let value := fun (m : Ob) => schema.valueOf (m.part 2) (m.part 4)
  match readingIn schema us, us with
    | some (f, order, ms), _ => if valued ms then some (f, byRole order (each value ms)) else none
    | none, [m] => if isMention m && valued [m] then some (m.part 2, [value m]) else none
    | none, _ => none

end Ast
