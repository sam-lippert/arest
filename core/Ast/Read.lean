import Ast.Words
/-! From the tokens of a sentence to a path, and from there to an object that names its kind first. What a sentence speaks of
is looked up in the relations of the metamodel, which FILE holds beside those of the app:

    Object Type   name, entity or value, words of the name, first word, ⟨part that identifies it, …⟩
    Subtype       type, supertype
    Fact Type     name, mark
    Role          fact type, place, type
    Reading       words, fact type, ⟨role that each name fills, …⟩, ⟨type, …⟩ -/
namespace Ast
open Sq

/-! ### What the metamodel says -/

def Cells.rolesOf (file : Store) (f : Ob) : List Ob := each (·.part 3) (file.rows "Role" [(1, f)])
def Cells.isValue (file : Store) (t : Ob) : Bool := any (fun r => (r.part 2).is "value") (file.rows "Object Type" [(1, t)])
def Cells.partsOf (file : Store) (t : Ob) : List Ob := match file.rows "Object Type" [(1, t)] with | r :: _ => (r.part 5).items | [] => []
def Cells.above (file : Store) (t : Ob) : List Ob := each (·.part 2) (file.rows "Subtype" [(1, t)])
/-- The types above one, itself first. -/
def Cells.supers (file : Store) : Nat → List Ob → List Ob → List Ob
  | 0, _, seen => seen
  | _, [], seen => seen
  | k + 1, t :: ts, seen => if member t seen then supers file k ts seen else supers file k (ts ++ file.above t) (seen ++ [t])
def Cells.lineOf (file : Store) (t : Ob) : List Ob := file.supers 100 [t] []

/-- A written value as one of the type: where several parts identify it, dots stand between them. -/
def Cells.valueOf (file : Store) (t v : Ob) : Ob :=
  let k := (file.partsOf t).length
  if k < 2 then v else
    let ps := Text.split v.shown "."
    if ps.length < k then v
    else .ofList (each Ob.ofText (take (k - 1) ps ++ [Text.join "." (drop (k - 1) ps)]))

/-! ### Quantifiers -/

def numberWords : List (String × Nat) :=
  [("one", 1), ("two", 2), ("three", 3), ("four", 4), ("five", 5), ("six", 6), ("seven", 7), ("eight", 8), ("nine", 9), ("ten", 10)]
def numberOf (t : Ob) : Option Nat :=
  if !t.atomic then none else if Text.allDigits t.shown then some (Text.toNat t.shown)
  else match find? (fun p => Text.same p.1 t.shown) numberWords with | some p => some p.2 | none => none
def startsWith : List String → List Ob → Option (List Ob)
  | [], ts => some ts
  | w :: ws, t :: ts => if t.is w then startsWith ws ts else none
  | _, [] => none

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
  [(["the", "same"], "that"), (["that", "same"], "that"), (["some", "other"], "other"), (["some"], "some"), (["a"], "some"), (["an"], "some"), (["any"], "some"),
   (["each"], "each"), (["every"], "each"), (["no"], "no"), (["that"], "that"), (["the"], "that"), (["what"], "what"), (["which"], "what")]
def startsMention : List Ob → Bool | t :: _ => isMention t | [] => false
/-- The quantifier that stands before a name, and the name with what follows. -/
def quantifierOf (ts : List Ob) : Option (Ob × List Ob) :=
  let small := match ts with | t :: rest => if t.atomic then Ob.ofText (Text.lower t.shown) :: rest else ts | [] => ts
  let found := pick (fun (ws, q) => match startsWith ws small with
    | some rest => if startsMention rest then some (Ob.ofText q, rest) else none
    | none => none) quantifiers
  match found with
  | x :: _ => some x
  | [] => match boundOf small with
    | none => none
    | some (b, rest) =>
      let rest := match startsWith ["instances", "of"] rest with | some more => more | none => rest
      if startsMention rest then some (b, rest) else none

/-- The words and names of a clause, each name with its quantifier, and `itself` as the name that it stands for. -/
def units : Nat → Ob → List Ob → List Ob
  | 0, _, _ => []
  | _, _, [] => []
  | k + 1, first, t :: ts =>
    let (m, rest) := match quantifierOf (t :: ts) with
      | some (q, m :: rest) => (Ob.ofList (put 5 q m.items), rest)
      | _ => (t, ts)
    if isMention m then m :: units k (if first.isNil then m else first) rest
    else if m.is "itself" && !first.isNil then Ob.ofList (put 5 "itself" first.items) :: units k first rest
    else m :: units k first rest

/-! ### Clauses -/

/-- What a sentence speaks of: ⟨type, subscript, quantifier⟩ for each variable, in the order of their numbers. -/
abbrev Scope := List Ob

def place (s : Scope) (m : Ob) : Nat :=
  fold (fun best (i, x) => if x.part 1 == m.part 2 && x.part 2 == m.part 3 then i else best) 0 (numbered s)
/-- The term for a name: a value, a variable there is, or a new one. -/
def termOf (file : Store) (s : Scope) (m : Ob) : Ob × Scope :=
  if !(m.part 4).isNil then (.ofList ["CONST", file.valueOf (m.part 2) (m.part 4)], s)
  else
    let q := m.part 5
    let i := place s m
    let new := !(q.isNil || q.is "that" || q.is "itself") && (m.part 3).isNil
    if i == 0 || new then (.ofNat (s.length + 1), s ++ [.ofList [m.part 2, m.part 3, q]]) else (.ofNat i, s)
def termsOf (file : Store) (s : Scope) (ms : List Ob) : List Ob × Scope :=
  fold (fun (ts, s) m =>
    if (m.part 5).is "itself" then (ts ++ [ts.headD .nil], s)
    else let (t, s) := termOf file s m; (ts ++ [t], s)) ([], s) ms

/-- A word without the hyphen that binds it to the name after it. -/
def unbound (w : String) : String := if Text.size w > 1 && Text.ends w "-" then Text.butLast w 1 else w
def template (us : List Ob) : String := Text.join " " (each (fun u => if isMention u then "_" else unbound u.shown) us)
def names (us : List Ob) : List Ob := keep isMention us

/-- Whether something of one type may fill a role of another. -/
def fits (file : Store) (t role : Ob) : Bool := t == role || member role (file.lineOf t) || member t (file.lineOf role)
/-- The fact type that the words are a reading of, and the role that each name fills. -/
def readingOf (file : Store) (us : List Ob) : Option (Ob × List Ob) :=
  let ts := each (·.part 2) (names us)
  let rows := file.rows "Reading" [(1, template us)]
  let exact := keep (fun r => r.part 4 == .ofList ts) rows
  let near := if exact.isEmpty then keep (fun r => (r.part 4).items.length == ts.length && all (fun (t, u) => fits file t u) (zip ts (r.part 4).items)) rows else exact
  match near with | r :: _ => some (r.part 2, (r.part 3).items) | [] => none
/-- What the names of a reading say, in the order of the roles. -/
def byRole (order ts : List Ob) : List Ob := fold (fun out (r, t) => put r.number t out) [] (zip order ts)

/-- The variables among these that there were before. -/
def sharedWith (s : Scope) (w : World) (legs : List Ob) : List Ob :=
  keep (fun v => v.number ≤ s.length) (distinct (gather (fun leg => speaks (w.look (leg.part 1)) leg) legs))

def splitAt (w : String) : List Ob → List Ob → List (List Ob × List Ob)
  | _, [] => []
  | before, t :: ts => (if t.is w then [(before.reverse, ts)] else []) ++ splitAt w (t :: before) ts

abbrev Reader := Scope → List Ob → Option (Scope × List Ob)

/-- 'Quantity is the count of Academic where …' -/
def aggregate (file : Store) (w : World) (path : Reader) (s : Scope) (us : List Ob) : Option (Scope × List Ob) := match us with
  | m :: rest => match startsWith ["is", "the", "count", "of"] rest with
    | none => none
    | some rest => match splitAt "where" [] rest with
      | [] => none
      | (over, inner) :: _ =>
        let (r, s0) := termOf file s m
        let (vs, s1) := termsOf file s0 (names over)
        match path s1 inner with
        | none => none
        | some (s2, legs) =>
          let shared := keep (fun v => !member v vs && !(v == r)) (sharedWith s1 w legs)
          some (s2, [.ofList ["count", r, .ofList vs, .ofList legs, .ofList shared]])
  | [] => none

/-- One clause: a fact, or what is counted. -/
def clause (file : Store) (w : World) (path : Reader) (s : Scope) (us : List Ob) : Option (Scope × List Ob) :=
  match readingOf file us with
  | some (f, order) =>
    let (ts, s) := termsOf file s (names us)
    some (s, [.ofList (f :: byRole order ts)])
  | none => match startsWith ["it", "is", "not", "true", "that"] us with
    | some rest => (match path s rest with
      | some (s1, legs) => some (s1, [.ofList ["none", .ofList legs, .ofList (sharedWith s w legs)]])
      | none => none)
    | none => aggregate file w path s us

/-- The legs that clauses joined by `and` say. -/
def pathOf (file : Store) (w : World) : Nat → Reader
  | 0, _, _ => none
  | k + 1, s, us => match clause file w (pathOf file w k) s us with
    | some x => some x
    | none => match pick (fun (a, b) => match clause file w (pathOf file w k) s a with
        | none => none
        | some (s, xs) => (match pathOf file w k s b with | some (s, ys) => some (s, xs ++ ys) | none => none)) (splitAt "and" [] us) with
      | x :: _ => some x
      | [] => none

/-! ### Sentences that ask something of every state -/

/-- A path as an object: the fact type itself where that is all there is to it, or ⟨⟨leg, …⟩, how many variables⟩. The numbers of
variables that come with it are changed along. -/
def pathObject (s : Scope) (legs : List Ob) : Ob × (Ob → Ob) :=
  let whole := (Ob.ofList [.ofList legs, .ofNat s.length], id)
  match legs with
  | [leg] =>
    let ts := leg.items.tail
    if (leg.part 1).atomic && all Ob.atomic ts && (distinct ts).length == ts.length && ts.length == s.length then
      (leg.part 1, fun v => .ofNat (fold (fun j (i, t) => if t == v then i else j) 0 (numbered ts)))
    else whole
  | _ => whole

def varsWith (s : Scope) (p : Ob → Bool) : List Ob := pick (fun (i, x) => if p (x.part 3) then some (Ob.ofNat i) else none) (numbered s)

/-- The object of 'Each A …' and 'No A …'. -/
def quantified (file : Store) (w : World) (us : List Ob) : Option Ob := match pathOf file w 20 [] us with
  | none => none
  | some (s, legs) =>
    let keys := varsWith s (·.is "each")
    let none' := varsWith s (·.is "no")
    let bounds := varsWith s (fun q => !q.isNil && !q.atomic)
    let (p, at') := pathObject s legs
    if !none'.isEmpty then
      if !keys.isEmpty || !bounds.isEmpty then none
      else match legs with
        | [leg] =>
          let ts := leg.items.tail
          if s.length == 1 && ts.length == 2 then some (.ofList ["irreflexive", leg.part 1]) else some (.ofList ["never", .ofList legs, .ofNat s.length])
        | _ => some (.ofList ["never", .ofList legs, .ofNat s.length])
    else match keys, bounds with
      | [k], [] =>
        let t := (((drop (k.number - 1) s).headD .nil).part 1)
        some (.ofList ["mandatory", t, if p.atomic then .ofList [p, at' k] else .ofList [p, k]])
      | _ :: _, [b] =>
        let ks := Ob.ofList (each at' keys)
        let range := ((drop (b.number - 1) s).headD .nil).part 3
        some (if range == .ofList [0, 1] then .ofList ["uniqueness", p, ks]
          else if range == .ofList [1, 1] then .ofList ["one", p, ks]
          else .ofList ["frequency", p, ks, range])
      | _, _ => none

/-- ⟨rule, head, path, how many variables⟩ and the fact type that it gives, from '… iff …' or '… if …'. -/
def ruleOf (file : Store) (w : World) (us : List Ob) : Option (Ob × Ob) :=
  let halves := fun (a : String) => splitAt a [] us
  match halves "iff" ++ halves "if" with
  | [] => none
  | (h, b) :: _ => match readingOf file h with
    | none => none
    | some (f, order) =>
      let (ts, s) := termsOf file [] (names h)
      match pathOf file w 20 s b with
      | none => none
      | some (s, legs) => some (f, .ofList ["rule", .ofList (byRole order ts), .ofList legs, .ofNat s.length])

/-- A fact that a sentence states: the fact type and the values, in the order of the roles. -/
def factOf (file : Store) (us : List Ob) : Option (Ob × List Ob) :=
  let ms := names us
  if ms.isEmpty || any (fun m => (m.part 4).isNil) ms then none
  else match readingOf file us with
    | none => none
    | some (f, order) => some (f, byRole order (each (fun m => file.valueOf (m.part 2) (m.part 4)) ms))

end Ast
