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
def Cells.typesOf (schema : Store) (p : Ob) : List Ob := if p.atomic then match schema.rolesOf p with | [] => [p] | ts => ts else (p.part 5).items
def Cells.above (schema : Store) (t : Ob) : List Ob := each (·.part 2) (schema.rows "Subtype" [(1, t)])
/-- The types above one, itself first. -/
def Cells.supers (schema : Store) : Nat → List Ob → List Ob → List Ob
  | 0, _, seen => seen
  | _, [], seen => seen
  | k + 1, t :: ts, seen => if member t seen then supers schema k ts seen else supers schema k (ts ++ schema.above t) (seen ++ [t])
def Cells.lineOf (schema : Store) (t : Ob) : List Ob := schema.supers 100 [t] []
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
/-- A word whose hyphen binds it to the name after it, as `home-`. -/
def binds (t : Ob) : Bool := t.atomic && Text.size t.shown > 1 && Text.ends t.shown "-"
def atMention : List Ob → Bool | t :: ts => isMention t || (binds t && atMention ts) | [] => false
/-- The next name with this quantifier. -/
def quantify (q : Ob) : List Ob → List Ob
  | t :: ts => if isMention t then .ofList (put 5 q t.items) :: ts else t :: quantify q ts
  | [] => []
/-- The quantifier that stands before a name, and the name with what follows. -/
def quantifierOf (ts : List Ob) : Option (Ob × List Ob) :=
  let small := match ts with | t :: rest => if t.atomic then Ob.ofText (Text.lower t.shown) :: rest else ts | [] => ts
  let found := pick (fun (ws, q) => match startsWith ws small with
    | some rest => if atMention rest then some (Ob.ofText q, rest) else none
    | none => none) quantifiers
  match found with
  | x :: _ => some x
  | [] => match boundOf small with
    | none => none
    | some (b, rest) =>
      let rest := match startsWith ["instances", "of"] rest with | some more => more | none => rest
      if atMention rest then some (b, rest) else none

/-- The words and names of a clause, each name with its quantifier, and `itself` as the name that it stands for. -/
def units : Nat → Ob → List Ob → List Ob
  | 0, _, _ => []
  | _, _, [] => []
  | k + 1, first, t :: ts =>
    let (m, rest) := match quantifierOf (t :: ts) with
      | some (q, rest) => (match quantify q rest with | m :: rest => (m, rest) | [] => (t, ts))
      | none => (t, ts)
    if isMention m then m :: units k (if first.isNil then m else first) rest
    else if m.is "itself" && !first.isNil then Ob.ofList (put 5 "itself" first.items) :: units k first rest
    else m :: units k first rest

/-! ### Clauses -/

/-- What a sentence speaks of: ⟨type, subscript, quantifier⟩ for each variable, in the order of their numbers. -/
abbrev Scope := List Ob

def place (s : Scope) (m : Ob) : Nat :=
  fold (fun best (i, x) => if x.part 1 == m.part 2 && x.part 2 == m.part 3 then i else best) 0 (numbered s)
/-- The term for a name: a value, a variable there is, or a new one. -/
def termOf (schema : Store) (s : Scope) (m : Ob) : Ob × Scope :=
  if !(m.part 4).isNil then (.ofList ["CONST", schema.valueOf (m.part 2) (m.part 4)], s)
  else
    let q := m.part 5
    let i := place s m
    let new := !(q.isNil || q.is "that" || q.is "itself") && (m.part 3).isNil
    if i == 0 || new then (.ofNat (s.length + 1), s ++ [.ofList [m.part 2, m.part 3, q]]) else (.ofNat i, s)
def termsOf (schema : Store) (s : Scope) (ms : List Ob) : List Ob × Scope :=
  fold (fun (ts, s) m =>
    if (m.part 5).is "itself" then (ts ++ [ts.headD .nil], s)
    else let (t, s) := termOf schema s m; (ts ++ [t], s)) ([], s) ms

def unbound (t : Ob) : String := if binds t then Text.butLast t.shown 1 else t.shown
def template (us : List Ob) : String := Text.join " " (each (fun u => if isMention u then "_" else unbound u) us)
def names (us : List Ob) : List Ob := keep isMention us

/-- Whether something of one type may fill a role of another. -/
def plays (schema : Store) (t role : Ob) : Bool := t == role || member role (schema.lineOf t) || member t (schema.lineOf role)
/-- The fact type that the words are a reading of, and the role that each name fills. -/
def readingOf (schema : Store) (us : List Ob) : Option (Ob × List Ob) :=
  let ts := each (·.part 2) (names us)
  let words := Ob.ofText (template us)
  let near := match schema.rows "Reading" [(1, words), (4, .ofList ts)] with
    | [] => keep (fun (r : Ob) => (r.part 4).items.length == ts.length && all (fun (t, u) => plays schema t u) (zip ts (r.part 4).items)) (schema.rows "Reading" [(1, words)])
    | exact => exact
  match near with | r :: _ => some (r.part 2, (r.part 3).items) | [] => none
/-- What the names of a reading say, in the order of the roles. -/
def upTo (n : Nat) : List Ob := each (fun (i, _) => Ob.ofNat i) (numbered (fill n Ob.nil))
def byRole (order ts : List Ob) : List Ob := fold (fun out (r, t) => put r.number t out) [] (zip order ts)

/-- The variables among these that there were before. -/
def sharedWith (s : Scope) (w : World) (legs : List Ob) : List Ob :=
  keep (fun v => v.number ≤ s.length) (distinct (gather (fun leg => speaks (w.look (leg.part 1)) leg) legs))

def splitAt (w : String) : List Ob → List Ob → List (List Ob × List Ob)
  | _, [] => []
  | before, t :: ts => (if t.is w then [(before.reverse, ts)] else []) ++ splitAt w (t :: before) ts

abbrev Reader := Scope → List Ob → Option (Scope × List Ob)

/-- A path with what the things are that none of its legs brings up: what it says of a thing it says of each one of the type, as how many children a
person has (the root of a role path, NORMA). Several things that something is counted for together are those that occur so, as a rank in a
department. `known` are the variables that the path is asked with, and `heads` those that it is to give. -/
def rooted (w : World) (s : Scope) (known heads legs : List Ob) : List Ob :=
  let brought := fun (legs : List Ob) => known ++ gather (fun leg => brings (w.look (leg.part 1)) leg) legs
  let types := fun (vs : List Ob) => each (fun (v : Ob) => ((drop (v.number - 1) s).headD .nil).part 1) vs
  let there := brought legs
  let occur := pick (fun leg =>
    let x := together (w.look (leg.part 1)) leg
    let vs := (x.part 1).items
    if all (fun v => member v there) vs then none
    else some (Ob.ofList (.ofList ["rule", x.part 1, x.part 2, .ofNat s.length, .ofList (types vs)] :: vs))) legs
  let there := brought (occur ++ legs)
  let vs := keep (fun v => !member v there) (distinct (heads ++ gather (fun leg => speaks (w.look (leg.part 1)) leg) legs))
  keep (fun leg => !(leg.part 1).isNil) (each (fun (t, v) => Ob.ofList [t, v]) (zip (types vs) vs)) ++ occur ++ legs

/-- 'Quantity is the count of Academic where …' -/
def aggregate (schema : Store) (w : World) (path : Reader) (s : Scope) (us : List Ob) : Option (Scope × List Ob) := match us with
  | m :: rest => match startsWith ["is", "the", "count", "of"] rest with
    | none => none
    | some rest => match splitAt "where" [] rest with
      | [] => none
      | (over, inner) :: _ =>
        let (r, s0) := termOf schema s m
        let (vs, s1) := termsOf schema s0 (names over)
        match path s1 inner with
        | none => none
        | some (s2, legs) =>
          let shared := keep (fun v => !member v vs && !(v == r)) (sharedWith s1 w legs)
          some (s2, [.ofList ["count", r, .ofList vs, .ofList (rooted w s2 shared vs legs), .ofList shared]])
  | [] => none

/-- What something is: 'that Academic is a Teacher', 'that Teacher is an Academic that teaches some Subject', 'that Academic is both a Teacher
and a Professor'. -/
def isA (schema : Store) (path : Reader) (s : Scope) (us : List Ob) : Option (Scope × List Ob) := match us with
  | [] => none
  | m :: rest => match (if isMention m then startsWith ["is"] rest else none) with
    | none => none
    | some rest =>
      let (t, s) := termOf schema s m
      let one := fun (s : Scope) (ks : List Ob) => match ks with
        | [] => none
        | k :: more =>
          if !(isMention k && (k.part 3).isNil && (k.part 4).isNil && (k.part 5).is "some") then none else
          let leg := Ob.ofList [k.part 2, t]
          match more with
          | [] => some (s, [leg])
          | w :: more => if w.is "that" || w.is "who" || w.is "which" then
              (match path s (.ofList (put 5 "that" m.items) :: more) with | some (s, legs) => some (s, leg :: legs) | none => none)
            else none
      match startsWith ["both"] rest with
      | none => one s rest
      | some rest => match splitAt "and" [] rest with
        | (a, b) :: _ => (match one s a, one s b with | some (_, xs), some (_, ys) => some (s, xs ++ ys) | _, _ => none)
        | [] => none

/-- 'that Rating is less than 3', 'that Date1 is at least that Date2' -/
def comparisons : List (List String × Bool × Bool) :=
  [(["less", "than"], false, false), (["more", "than"], true, false), (["greater", "than"], true, false), (["at", "least"], false, true), (["at", "most"], true, true)]
def compares (schema : Store) (s : Scope) (us : List Ob) : Option (Scope × List Ob) := match us with
  | [] => none
  | m :: rest => match (if isMention m then startsWith ["is"] rest else none) with
    | none => none
    | some rest => match pick (fun (ws, turned, not) => match startsWith ws rest with | some [n] => some (n, turned, not) | _ => none) comparisons with
      | [] => none
      | (n, turned, not) :: _ =>
        let (a, s) := termOf schema s m
        let (b, s) := if isMention n then termOf schema s n else (.ofList ["CONST", if n.atomic then n else n.part 2], s)
        let leg := Ob.ofList (if turned then ["precedes", b, a] else ["precedes", a, b])
        some (s, [if not then .ofList ["none", .ofList [leg], .ofList (variables [a, b])] else leg])

/-- Facts with so many of what fills one of their roles, 'that Academic teaches more than 2 Subject': they are counted for each of the others that
the rest speaks of, which can't speak of what is counted. -/
def soMany (w : World) (s : Scope) (all' : Scope) (legs : List Ob) : Option (Scope × List Ob) :=
  let isBound := fun (x : Ob) => !(x.part 3).isNil && !(x.part 3).atomic
  let new := drop s.length (numbered all')
  match keep (fun (_, x) => isBound x) new with
  | [] => some (all', legs)
  | [(i, x)] =>
    let open' := each (fun (j, _) => Ob.ofNat j) (keep (fun (j, y) => j == i || (y.part 3).is "some") new)
    let shared := keep (fun v => !member v open') (distinct (gather (fun leg => speaks (w.look (leg.part 1)) leg) legs))
    let all' := each (fun (j, y) => if j != i && member (.ofNat j) open' || j == i then Ob.ofList [y.part 1, .ofList ["counted"], "some"] else y) (numbered all')
    let least := (x.part 3).part 1
    let most := (x.part 3).part 2
    let n := Ob.ofNat (all'.length + 1)
    let number := fun (k : Nat) => Ob.ofList ["CONST", k]
    if least.number == 1 && most.isNil then some (all', legs)
    else some (all' ++ [Ob.ofList [.nil, .nil, .nil]], .ofList ["count", n, .ofList [i], .ofList legs, .ofList shared]
      :: ((if least.number == 0 then [] else [Ob.ofList ["precedes", number (least.number - 1), n]])
        ++ if most.isNil then [] else [Ob.ofList ["precedes", n, number (most.number + 1)]]))
  | _ => none

/-- 'that Academic occupies some Room that is in Building 69': what comes behind the name says more of what it names. -/
def relative (path : Reader) (fact : Reader) (finish : Scope → Scope × List Ob → Option (Scope × List Ob)) (s : Scope) (us : List Ob) : Option (Scope × List Ob) :=
  match pick (fun (a, b) => match last? a, b with
    | some m, v :: _ => if !isMention m || isMention v then none else (match fact s a with
      | some (s1, xs) => (match path s1 (.ofList (put 5 "that" m.items) :: b) with | some (s2, ys) => finish s (s2, xs ++ ys) | none => none)
      | none => none)
    | _, _ => none) (gather (fun w => splitAt w [] us) ["that", "who", "which"]) with
  | x :: _ => some x
  | [] => none

/-- One clause: a fact, what something is, what is compared, or what is counted. Where a sentence says itself how many there are to be,
`asked`, that is left to it. -/
def clause (schema : Store) (w : World) (asked : Bool) (path : Reader) (s : Scope) (us : List Ob) : Option (Scope × List Ob) :=
  let fact : Reader := fun s us => match readingOf schema us with
    | some (f, order) => let (ts, all') := termsOf schema s (names us); some (all', [Ob.ofList (f :: byRole order ts)])
    | none => none
  let finish := fun s ((all', legs) : Scope × List Ob) => if asked then some (all', legs) else soMany w s all' legs
  match fact s us with
  | some x => finish s x
  | none => match startsWith ["it", "is", "not", "true"] us with
    | some rest => (match path s (match rest with | t :: more => if t.is "that" then more else rest | [] => []) with
      | some (s1, legs) => let shared := sharedWith s w legs; some (s1, [.ofList ["none", .ofList (rooted w s1 shared [] legs), .ofList shared]])
      | none => none)
    | none => match pick id [isA schema path s us, compares schema s us, aggregate schema w path s us] with
      | x :: _ => some x
      | [] => relative path fact finish s us

/-- A clause that starts with a verb speaks of what the clause before it starts with. -/
def withSubject (a b : List Ob) : List Ob := match a, b with
  | m :: _, v :: _ => if isMention m && !isMention v && !v.is "it" then .ofList (put 5 "that" m.items) :: b else b
  | _, _ => b

/-- The legs that clauses joined by `and` say. -/
def pathOf (schema : Store) (w : World) (asked : Bool) : Nat → Reader
  | 0, _, _ => none
  | k + 1, s, us => match clause schema w asked (pathOf schema w asked k) s us with
    | some x => some x
    | none => match pick (fun (a, b) => match clause schema w asked (pathOf schema w asked k) s a with
        | none => none
        | some (s, xs) => (match pathOf schema w asked k s (withSubject a b) with | some (s, ys) => some (s, xs ++ ys) | none => none)) (splitAt "and" [] us) with
      | x :: _ => some x
      | [] => none

/-! ### Sentences that ask something of every state -/

/-- A path as a fact type, and the variable that each role of it is: the fact type itself where the path is one of its facts and no more,
or else a rule without a name, with those of its variables that the sentence asks something of. -/
def pathObject (w : World) (s : Scope) (legs : List Ob) (asked : List Ob := upTo s.length) : Ob × List Ob :=
  let spoken := gather (fun leg => speaks (w.look (leg.part 1)) leg) legs
  let vs := keep (fun v => member v spoken && !(((drop (v.number - 1) s).headD .nil).part 1).isNil) asked
  let whole := (Ob.ofList ["rule", .ofList vs, .ofList legs, .ofNat s.length, .ofList (each (fun v => ((drop (v.number - 1) s).headD .nil).part 1) vs)], vs)
  match legs with
  | [leg] =>
    let ts := leg.items.tail
    if (leg.part 1).atomic && all (fun t => member t vs) ts && (distinct ts).length == ts.length then (leg.part 1, ts) else whole
  | _ => whole
def placeIn (ts : List Ob) (v : Ob) : Ob := .ofNat (fold (fun j (i, t) => if t == v then i else j) 0 (numbered ts))

/-- Whether everything that a sentence speaks of as 'that' came up before. -/
def grounded (s : Scope) : Bool := !any (fun x => (x.part 3).is "that") s
def varsWith (s : Scope) (p : Ob → Bool) : List Ob := pick (fun (i, x) => if p (x.part 3) then some (Ob.ofNat i) else none) (numbered s)

/-- The object of 'Each A …' and 'No A …', and of what follows 'For each A, …', where `s` is what it speaks of. -/
def quantified (schema : Store) (w : World) (s : Scope) (us : List Ob) : Option Ob := match pathOf schema w true 20 s us with
  | none => none
  | some (s, legs) => if !grounded s then none else
    let legs := rooted w s [] [] legs
    let keys := varsWith s (·.is "each")
    let none' := varsWith s (·.is "no")
    let bounds := varsWith s (fun q => !q.isNil && !q.atomic)
    let (p, ts) := pathObject w s legs (if bounds.isEmpty then upTo s.length else varsWith s (fun q => q.is "each" || !q.isNil && !q.atomic))
    let at' := placeIn ts
    if !none'.isEmpty then
      if !keys.isEmpty || !bounds.isEmpty then none
      else match legs with
        | [leg] =>
          let ts := leg.items.tail
          if s.length == 1 && ts.length == 2 then some (.ofList ["irreflexive", leg.part 1]) else some (.ofList ["never", p])
        | _ => some (.ofList ["never", p])
    else match keys, bounds with
      | [k], [] =>
        let t := (((drop (k.number - 1) s).headD .nil).part 1)
        some (.ofList ["mandatory", t, .ofList [p, at' k]])
      | _ :: _, [b] =>
        let ks := Ob.ofList (each at' keys)
        let range := ((drop (b.number - 1) s).headD .nil).part 3
        some (if range == .ofList [0, 1] then .ofList ["uniqueness", p, ks]
          else if range == .ofList [1, 1] then .ofList ["one", p, ks]
          else .ofList ["frequency", p, ks, range])
      | _, _ => none

/-- What stands between marks of one sort. -/
def parted (mark : String) (us : List Ob) : List (List Ob) :=
  (fold (fun (out : List (List Ob) × List Ob) u => if u.is mark then (out.1 ++ [out.2], []) else (out.1, out.2 ++ [u])) ([], []) (us ++ [Ob.ofText mark])).1

/-- 'For each A and B, …': what it speaks of, and what it says of them. -/
def forEach (schema : Store) (us : List Ob) : Option (Scope × List Ob) := match startsWith ["For"] us with
  | none => none
  | some rest => match splitAt "," [] rest with
    | [] => none
    | (ms, more) :: _ =>
      if startsMention ms && all (fun m => isMention m || m.is "and") ms then some ((termsOf schema [] (each (fun m => .ofList (put 5 "each" m.items)) (names ms))).2, more) else none
/-- What a path says of the first `n` of its variables: ⟨fact type, role⟩, or ⟨fact type, ⟨role, …⟩⟩ where they are several. -/
def rolesFor (w : World) (n : Nat) (s : Scope) (legs : List Ob) : Ob :=
  let (p, ts) := pathObject w s legs
  match each (placeIn ts) (upTo n) with
  | [r] => .ofList [p, r]
  | rs => .ofList [p, .ofList rs]
def everyOne (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x, everyOne f xs with | some y, some ys => some (y :: ys) | _, _ => none

/-- 'exactly one of the following holds: …; …', by how many may hold. -/
def followings : List (List String × String) :=
  [(["exactly", "one"], "either"), (["at", "most", "one"], "exclusion"), (["at", "least", "one"], "mandatory")]
def oneOf (schema : Store) (w : World) (s : Scope) (us : List Ob) : Option Ob :=
  match pick (fun (ws, kind) => match startsWith (ws ++ ["of", "the", "following", "holds", ":"]) us with | some rest => some (kind, rest) | none => none) followings with
  | [] => none
  | (kind, rest) :: _ =>
    match everyOne (fun alt => match pathOf schema w false 20 s alt with
        | some (s', legs) => if grounded s' then some (rolesFor w s.length s' (rooted w s' [] (upTo s.length) legs)) else none
        | none => none) (parted ";" rest) with
    | none => none
    | some alts => some (.ofList (kind :: (match s with | [x] => x.part 1 | _ => .nil) :: alts))

/-- 'If some A … then that A …' -/
def ifThen (schema : Store) (w : World) (us : List Ob) : Option Ob := match startsWith ["If"] us with
  | none => none
  | some rest => match splitAt "then" [] rest with
    | [] => none
    | (a, b) :: _ => match pathOf schema w false 20 [] a with
      | none => none
      | some (s, xs) => match pathOf schema w false 20 s b with
        | none => none
        | some (s', ys) => if !grounded s' then none else
          let (p, ts) := pathObject w s (rooted w s [] [] xs)
          let (q, us) := pathObject w s' (rooted w s' (upTo s.length) [] ys)
          let shared := keep (fun t => member t us) ts
          some (.ofList ["subset", .ofList [p, .ofList (each (placeIn ts) shared)], .ofList [q, .ofList (each (placeIn us) shared)]])

/-- 'The possible values of Rank are 'P', 'SL', 'L'.' -/
def valuesOf (us : List Ob) : Option Ob := match startsWith ["The", "possible", "values", "of"] us with
  | some (m :: rest) => (match (if isMention m then startsWith ["are"] rest else none) with
    | none => none
    | some vs =>
      let vs := parted "," vs
      if all (fun v => match v with | [v] => !v.atomic && (v.part 1).is "q" | _ => false) vs then
        some (.ofList ("among" :: m.part 2 :: each (fun v => (v.headD .nil).part 2) vs)) else none)
  | _ => none

/-- 'Each A, B combination occurs at most once in the population of A r B.' -/
def combination (schema : Store) (us : List Ob) : Option Ob := match splitAt "combination" [] us with
  | [] => none
  | (ks, rest) :: _ => match startsWith ["occurs", "at", "most", "once", "in", "the", "population", "of"] rest with
    | none => none
    | some r => match readingOf schema r with
      | none => none
      | some (f, order) => some (.ofList ["uniqueness", f, .ofList (each (fun m =>
          let i := placeIn (each (fun x => Ob.ofList [x.part 2, x.part 3]) (names r)) (.ofList [m.part 2, m.part 3])
          (drop (i.number - 1) order).headD .nil) (names ks))])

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

/-- '… iff …', '… if …', and '* Each Teacher is an Academic that …', which says what the type is. -/
def ruleOf (schema : Store) (w : World) (us : List Ob) : Option Ob :=
  let given := fun (whole : Bool) (f : Ob) (ts : List Ob) (s : Scope) (b : List Ob) => match pathOf schema w false 20 s b with
    | some (s', legs) => if grounded s' then some (ofPath schema whole f ts s.length s' (rooted w s' [] (variables ts) legs)) else none
    | none => none
  let halves := fun (a : String) => each (fun p => (Text.same a "iff", p)) (splitAt a [] us)
  match halves "iff" ++ halves "if" with
  | [] => (match us with
    | m :: rest => if !isMention m || !(m.part 5).is "each" then none else
      given true (m.part 2) [1] (termsOf schema [] [m]).2 (.ofList (put 5 "that" m.items) :: rest)
    | [] => none)
  | (whole, h, b) :: _ => match readingOf schema h with
    | none => none
    | some (f, order) => let (ts, s) := termsOf schema [] (names h); given whole f (byRole order ts) s b

/-- What a sentence asks of every state, as the object of its kind. -/
def constraintOf (schema : Store) (w : World) (us : List Ob) : Option Ob :=
  match forEach schema us with
  | some (s, us) => (match oneOf schema w s us with | some o => some o | none => quantified schema w s us)
  | none => match pick id [valuesOf us, combination schema us, ifThen schema w us] with
    | o :: _ => some o
    | [] => quantified schema w [] us

/-- A fact that a sentence states: the fact type and the values, in the order of the roles. -/
def factOf (schema : Store) (us : List Ob) : Option (Ob × List Ob) :=
  let ms := names us
  if ms.isEmpty || any (fun m => (m.part 4).isNil) ms then none
  else match readingOf schema us with
    | none => none
    | some (f, order) => some (f, byRole order (each (fun m => schema.valueOf (m.part 2) (m.part 4)) ms))

end Ast
