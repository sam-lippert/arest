import Arest.Machine
/-! The schema said back as sentences. A path is said clause by clause: a variable is `some` noun where it first comes
up and `that` noun from then on. What is said reads back to the same schema. -/
namespace Arest

structure SaySt where
  known : List Nat := []
  out : List String := []

/-- The noun that names a variable: with a number where another variable has the same noun. -/
def varNoun (s : Schema) (vars : Array Nat) (v : Nat) : String := Id.run do
  let t := vars[v]!
  let same := (List.range vars.size).filter fun u => vars[u]! == t
  let name := s.tname t
  if same.length ≤ 1 then return name
  return name ++ toString ((same.findIdx? (· == v)).getD 0 + 1)

def aggText : Agg → String
  | .count => "count" | .sum => "sum" | .max => "maximum" | .min => "minimum" | .avg => "average"

def cmpText : Cmp → String
  | .lt => "is less than" | .le => "is at most" | .gt => "is greater than" | .ge => "is at least"
  | .eq => "is equal to" | .ne => "is not equal to"

def quoted (v : String) : String := "'" ++ v.swap "'" "''" ++ "'"

mutual
/-- A noun with its quantifier; the first time a variable comes up it is `some`. -/
partial def sayTerm (s : Schema) (vars : Array Nat) (t : Term) (player : Nat) (adj : String) (known : List Nat) : String × List Nat :=
  let a := if adj == "" then "" else adj ++ " "
  match t with
  | .lit v => (a ++ s.tname player ++ " " ++ quoted v, known)
  | .var v => if known.contains v then ("that " ++ a ++ varNoun s vars v, known) else ("some " ++ a ++ varNoun s vars v, v :: known)

/-- “some Person has more than 2 Cars”: a count and what is said of it as one clause. -/
partial def sayCounted (s : Schema) (vars : Array Nat) (v : Nat) (cs : List Clause) (tests : List (Cmp × String)) (known : List Nat) : String × List Nat :=
  let (x, k) := sayAll s vars cs known " and "
  let find := fun (op : Cmp) => (tests.find? (·.1 == op)).bind fun (_, n) => n.nat?
  let many := match find .eq, find .ge, find .le with
    | some n, _, _ => s!"exactly {n}"
    | _, some n, none => s!"more than {n - 1}"
    | _, n, some m => s!"at least {n.getD 1} and at most {m}"
    | _, _, _ => "some"
  let noun := " " ++ varNoun s vars v
  match x.parts ("some" ++ noun) with
  | a :: rest => (a ++ many ++ noun ++ ("some" ++ noun).between rest, k.filter (· != v))
  | [] => (x, k)

partial def sayClause (s : Schema) (vars : Array Nat) (c : Clause) (known : List Nat) : String × List Nat := Id.run do
  match c with
  | .fact f args | .row f args =>
    let ft := s.facts[f]!
    match ft.kind, args with
    | .isA t, [x] =>
      let (a, k) := sayTerm s vars x t "" known
      let fresh := match x with | .var v => !known.contains v | _ => false
      return (if fresh then a ++ " is some " ++ s.tname t else a ++ " is a " ++ s.tname t, k)
    | _, _ =>
      -- a noun that names the same variable twice is `itself` the second time
      let rd := ft.readings[0]!
      let mut known := known
      let mut out := []
      for i in [0:rd.words.size] do
        if rd.words[i]! != "" then out := out ++ [rd.words[i]!]
        if i < rd.order.size then
          let r := rd.order[i]!
          let (a, k) := sayTerm s vars args[r]! ft.players[r]! rd.adjs[i]! known
          known := k; out := out ++ [a]
      return (" ".between out, known)
  | .no _ cs =>
    let (x, _) := sayAll s vars cs known " where "
    return ("it is not true that " ++ x, known)
  | .old f args =>
    let (x, k) := sayClause s vars (.fact f args) known
    return ("before, " ++ x, k)
  | .cmp op a b =>
    let ty := fun (t : Term) (o : Term) => match t, o with | .var v, _ => vars[v]! | _, .var v => vars[v]! | _, _ => 0
    let (x, k) := sayTerm s vars a (ty a b) "" known
    let (y, k) := sayTerm s vars b (ty b a) "" k
    return (s!"{x} {cmpText op} {y}", k)
  | .calc fn args out =>
    let some (pat, _, _) := functions.find? fun (_, n, _) => n == fn | return (fn, known)
    let mut known := known
    let mut words := []
    let mut ts := (match out with | some o => [o] | none => []) ++ args
    for w in pat do
      if w == noun then
        match ts with
        | t :: r =>
          let (a, k) := sayTerm s vars t (match t with | .var v => vars[v]! | _ => args.findSome? termVar |>.map (vars[·]!) |>.getD 0) "" known
          words := words ++ [a]; known := k; ts := r
        | [] => pure ()
      else words := words ++ [w]
    return (" ".between words, known)
  | .agg op over _ cs out =>
    let (o, k) := sayTerm s vars out (match out with | .var v => vars[v]! | _ => 0) "" known
    let o := match out with | .var v => if known.contains v then o else varNoun s vars v | _ => o
    let v := match over with | .var v => v | _ => 0
    let (x, _) := sayAll s vars cs (v :: k) " and "
    return (s!"{o} is the {aggText op} of {varNoun s vars v} where {x}", k)

/-- Clauses in an order in which each denial and aggregate comes after what it speaks of. -/
partial def sayAll (s : Schema) (vars : Array Nat) (cs : List Clause) (known : List Nat) (sep : String) : String × List Nat := Id.run do
  -- a count that only numbers speak of is said with its noun
  let numbers := fun (k : Nat) => cs.filterMap fun | .cmp op (.var u) (.lit n) => if u == k then some (op, n) else none | _ => none
  let counts := cs.filterMap fun | .agg .count (.var v) _ inner (.var k) => if vars[k]! == noType then some (k, v, inner) else none | _ => none
  let cs := cs.filter fun
    | .agg _ _ _ _ (.var k) | .cmp _ (.var k) (.lit _) => vars[k]! != noType
    | _ => true
  let isAgg := fun | Clause.agg .. => true | _ => false
  let isNo := fun | Clause.no .. => true | _ => false
  let outs := cs.filterMap fun | .agg _ _ _ _ (.var v) => some v | _ => none
  let later := fun (c : Clause) => !isAgg c && c.outer.any outs.contains
  let first := cs.filter fun c => !isAgg c && !isNo c && !later c
  let ordered := first ++ cs.filter (fun c => isNo c && !later c) ++ cs.filter isAgg ++ cs.filter later
  let mut known := known
  let mut out := []
  for c in ordered do
    let (x, k) := sayClause s vars c known
    out := out ++ [x]; known := k
  for (k, v, inner) in counts do
    let (x, k) := sayCounted s vars v inner (numbers k) known
    out := out ++ [x]; known := k
  return (sep.between out, known)
end

def sentence (x : String) : String := cap x ++ "."

def sayValue (v : String) : String := if isNumeral v then v else quoted v

def Range.text (r : Range) : String :=
  let low := r.low.map fun (a, c) => (if c then "at least " else "above ") ++ sayValue a
  let high := r.high.map fun (b, c) => (if c then "at most " else "below ") ++ sayValue b
  if r.low == r.high then (r.low.map fun (a, _) => sayValue a).getD "" else " to ".between (low.toList ++ high.toList)

def sayCount (least : Nat) (most : Option Nat) : String :=
  match most with
  | none => s!"at least {least}"
  | some m => if m == least then s!"exactly {m}" else if least == 0 then s!"at most {m}" else s!"at least {least} and at most {m}"

/-- A constraint as its sentences: one where its shape has a form of its own, else what may not be. -/
def sayConstraint (s : Schema) (c : Constraint) : List String :=
  let wrap := fun (x : String) => if c.deontic then s!"It is obligatory that {x}." else cap x ++ "."
  let reading := fun (f : Nat) (q : Nat → String) =>
    let rd := s.facts[f]!.readings[0]!
    rd.fill fun i =>
      let r := rd.order[i]!
      q r ++ (if rd.adjs[i]! == "" then "" else rd.adjs[i]! ++ " ") ++ named f r
  match c.shape with
  | .values t rs => [wrap s!"the possible values of {s.tname t} are {", ".between (rs.map Range.text)}"]
  | .valuesOf f r rs => [wrap s!"the possible values of {s.tname s.facts[f]!.players[r]!} in {s.facts[f]!.text s} are {", ".between (rs.map Range.text)}"]
  | .ring f "acyclic" => [wrap s!"no {s.tname s.facts[f]!.players[0]!} may cycle back to itself via one or more traversals through {s.facts[f]!.text s}"]
  | .ring f "strongly intransitive" => [wrap s!"{s.facts[f]!.text s} is strongly intransitive"]
  | .cardinality f least most =>
    let ft := s.facts[f]!
    let n := sayCount least most
    match ft.kind with
    | .isA t => [wrap s!"each population of {s.tname t} contains {n} {if most == some 1 then "instance" else "instances"}"]
    | _ => [wrap s!"for each population of \"{ft.text s}\", the number of {s.tname ft.players[0]!} instances is {n}"]
  | .frequency f rs least most =>
    let ps := s.facts[f]!.players
    if ps.toList.unique.length == ps.size then
      let names := rs.map fun r => s.tname ps[r]!
      [wrap s!"each {", ".between names}{if rs.length > 1 then " combination" else ""} in the population of \"{s.facts[f]!.text s}\" occurs there {sayCount least most} times"]
    else generic
  | .unique f rs =>
    let ps := s.facts[f]!.players
    let r0 := s.facts[f]!.readings[0]!.order[0]!
    if rs == [r0] && ps.size == 2 then [wrap (reading f fun r => if r == r0 then "each " else "at most one ")]
    else if rs.length == 1 && ps.size == 2 then [wrap s!"for each {named f rs.head!}, {reading f fun r => if rs.contains r then "that " else "at most one "}"]
    else if ps.toList.unique.length == ps.size then
      [wrap s!"each {", ".between (rs.map (named f))}{if rs.length > 1 then " combination" else ""} occurs at most once in the population of {s.facts[f]!.text s}"]
    else generic
  | .mandatory f r =>
    let r0 := s.facts[f]!.readings[0]!.order[0]!
    if r == r0 then [wrap (reading f fun x => if x == r then "each " else "some ")]
    else [wrap s!"for each {named f r}, {reading f fun x => if x == r then "that " else "some "}"]
  | _ => generic
where
  /-- the noun of a role, with a number where another role has the same one -/
  named (f r : Nat) : String :=
    let ps := s.facts[f]!.players
    let order := s.facts[f]!.readings[0]!.order.toList.filter fun x => ps[x]! == ps[r]!
    s.tname ps[r]! ++ (if order.length < 2 then "" else toString ((order.findIdx? (· == r)).getD 0 + 1))
  -- “If B then H1 or H2” and “For each A, H1 or H2”
  implied (d : Path) : Option String :=
    let isA := fun (x : Clause) => match x with | .fact f [.var v] => (match s.facts[f]!.kind with | .isA t => if d.vars[v]! == t then some v else none | _ => none) | _ => none
    let nos := d.clauses.filterMap fun | .no l cs => some (l, cs) | _ => none
    let body := d.clauses.filter fun | .no .. => false | _ => true
    let plain := fun (x : List Nat × List Clause) => match x with | (_, [.cmp ..]) | (_, [.no ..]) => false | (l, cs) => cs.length == 1 || !l.isEmpty
    if nos.isEmpty || body.isEmpty || !nos.all plain then none else
    let of := if body.all fun x => (isA x).isSome then some (body.filterMap isA) else none
    let (b, known) := match of with
      | some vs => ("for each " ++ " and ".between (vs.map (varNoun s d.vars)) ++ ", ", vs)
      | none => let (x, k) := sayAll s d.vars body [] " and "; ("if " ++ x ++ " then ", k)
    some (b ++ " or ".between (nos.map fun (_, cs) => (sayAll s d.vars cs known " and ").1))
  -- “new salary is at least old salary”, or the changes there may be, one by one
  change (d : Path) (f : Nat) (args : List Term) : Option String :=
    let known := fun (v : Term) => d.clauses.any fun | .fact _ xs => xs.contains v | _ => false
    match args, d.clauses.findSome? fun | .fact g xs => if f == g then some xs else none | _ => none with
    | [a, b], some [a', b'] => Id.run do
      let (i, x, y) := if known a then (1, b, b') else (0, a, a')
      let ft := s.facts[f]!
      let adj := (ft.readings[0]!.order.findIdx? (· == i)).map fun j => ft.readings[0]!.adjs[j]!
      let name := roleName (adj.getD "") (s.tname ft.players[i]!)
      let ways : List (String × String) := d.clauses.filterMap fun | .no [] [.cmp .eq _ (.lit o), .cmp .eq _ (.lit n)] => some (o, n) | _ => none
      let what := match d.clauses.findSome? fun | .cmp op p _ => some (op, p == y) | _ => none with
        | some (op, new') => s!"{if new' then "new" else "old"} {name} {cmpText (negateCmp op)} {if new' then "old" else "new"} {name}"
        | none => s!"in case old {name} =" ++ String.join ((ways.map fun (w : String × String) => w.1).unique.map fun (o : String) =>
            let to := (ways.filter fun (w : String × String) => w.1 == o).map fun (w : String × String) => quoted w.2
            s!" {quoted o}: new {name} {if to.length == 1 then "= " ++ to.head! else s!"in ({", ".between to})"}") ++ " end cases"
      let _ := x
      return some s!"for each {s.tname ft.players[1 - i]!}, {what}"
    | _, _ => none
  generic := c.denials.map fun d =>
    if let some x := (d.clauses.findSome? fun | .old f args => some (f, args) | _ => none).bind fun (f, args) => change d f args then
      if c.deontic then s!"It is obligatory that {x}." else cap x ++ "."
    else if let some x := implied d then (if c.deontic then s!"It is obligatory that {x}." else cap x ++ ".")
    else s!"It is {if c.deontic then "forbidden" else "impossible"} that {(sayAll s d.vars d.clauses [] " and ").1}."

def sayRule (s : Schema) (r : Rule) : String := Id.run do
  let ft := s.facts[r.head]!
  let mark := if ft.mark.derived then ft.mark.text else "*"
  match ft.kind with
  | .isA t =>
    -- a definition of a kind: each is one of its supertype that ...
    let v := match r.args with | [.var v] => v | _ => 0
    let kinds := r.body.clauses.filterMap fun
      | .fact f [.var u] => if u == v then (match s.facts[f]!.kind with | .isA t => some t | _ => none) else none
      | _ => none
    if kinds.length ≥ 2 && kinds.length == r.body.clauses.length then
      return s!"{mark} Each {s.tname t} is both {" and ".between (kinds.map fun k => "a " ++ s.tname k)}."
    let u := r.body.vars[v]!
    let rest := r.body.clauses.filter (· != .fact s.isA[u]! [.var v])
    let (b, _) := sayAll s r.body.vars rest [v] " and "
    if s.isSub t u && t != u && rest.length < r.body.clauses.length && (List.range r.body.vars.size).countP (fun w => r.body.vars[w]! == u) == 1 then
      return s!"{mark} Each {s.tname t} is a {s.tname u} where {b}."
    let (b, _) := sayAll s r.body.vars r.body.clauses [v] " and "
    return s!"{mark} {varNoun s r.body.vars v} is a {s.tname t} if {b}."
  | _ =>
    let rd := ft.readings[0]!
    let head := rd.fill fun i =>
      let x := r.args[rd.order[i]!]!
      (if rd.adjs[i]! == "" then "" else rd.adjs[i]! ++ " ") ++ match x with
        | .var v => varNoun s r.body.vars v
        | .lit l => s.tname ft.players[rd.order[i]!]! ++ " " ++ quoted l
    let (b, _) := sayAll s r.body.vars r.body.clauses (r.args.flatMap Term.vars) " and "
    return s!"{mark} {head} if {b}."

/-! ### Whether two paths say the same -/

/-- Matches two clause lists by a one-to-one naming of their variables. -/
partial def sameClauses (m : List (Nat × Nat)) (xs ys : List Clause) : Option (List (Nat × Nat)) :=
  match xs with
  | [] => if ys.isEmpty then some m else none
  | x :: xs => (List.range ys.length).findSome? fun i =>
      match sameClause m x ys[i]! with
      | some m' => sameClauses m' xs (ys.eraseIdx i)
      | none => none
where
  sameVar (m : List (Nat × Nat)) (a b : Nat) : Option (List (Nat × Nat)) :=
    match m.find? (·.1 == a), m.find? (·.2 == b) with
    | some (_, b'), some _ => if b' == b then some m else none
    | none, none => some ((a, b) :: m)
    | _, _ => none
  sameTerm (m : List (Nat × Nat)) : Term → Term → Option (List (Nat × Nat))
    | .var a, .var b => sameVar m a b
    | .lit a, .lit b => if a == b then some m else none
    | _, _ => none
  sameTerms (m : List (Nat × Nat)) : List Term → List Term → Option (List (Nat × Nat))
    | [], [] => some m
    | a :: r, b :: t => (sameTerm m a b).bind fun m => sameTerms m r t
    | _, _ => none
  sameClause (m : List (Nat × Nat)) : Clause → Clause → Option (List (Nat × Nat))
    | .fact f a, .fact g b | .old f a, .old g b => if f == g then sameTerms m a b else none
    | .no _ a, .no _ b => sameClauses m a b
    | .cmp p a b, .cmp q c d => if p == q then (sameTerms m [a, b] [c, d]).orElse fun _ => if p == .eq || p == .ne then sameTerms m [a, b] [d, c] else none else none
    | .calc f a o, .calc g b p => if f == g then (sameTerms m a b).bind fun m => match o, p with
        | some o, some p => sameTerm m o p | none, none => some m | _, _ => none
      else none
    | .agg p o _ a u, .agg q o' _ b v => if p == q then ((sameTerm m u v).bind fun m => sameTerm m o o').bind fun m => sameClauses m a b else none
    | _, _ => none

/-- Says every constraint and rule, reads it back, and gives those that do not come back as the same. -/
def readBack (st : St) : List (String × String × String) := Id.run do
  let s := st.s
  let mut out := []
  -- each sentence is read as any other, by a schema that says nothing yet
  let bare := { st with s := { s with constraints := #[], rules := #[], unread := #[] } }
  let read : List String → List Constraint × List Rule × String := fun xs =>
    let (_, st) := (readSentences (Scan.sentences "" ("\n".between xs))).run bare
    (st.s.constraints.toList, st.s.rules.toList, match st.s.unread[0]? with | some x => x.2 | none => "it says something else")
  for c in s.constraints do
    if c.isMeta then continue
    if let .subtype _ := c.shape then continue
    let said := sayConstraint s c
    let (cs, _, why) := read said
    let got := cs.flatMap (·.denials)
    let ok := match c.shape with
      | .values _ _ => (cs.map (·.shape)) == [c.shape]
      | _ => got.length == c.denials.length && cs.all (·.deontic == c.deontic) &&
        (c.denials.zip got).all fun (a, b) => (sameClauses [] (dropTypes s a.clauses) (dropTypes s b.clauses)).isSome
    if !ok then out := out ++ [(c.text, "\n".between said, why)]
  for r in s.rules do
    if r.isMeta || r.text == "" then continue
    let x := sayRule s r
    let ok := match read [x] with
      | (_, [q], _) => q.head == r.head && ((sameClauses.sameTerms [] r.args q.args).bind fun m => sameClauses m (dropTypes s r.body.clauses) (dropTypes s q.body.clauses)).isSome
      | _ => false
    if !ok then out := out ++ [(r.text, x, (read [x]).2.2)]
  return out

end Arest
