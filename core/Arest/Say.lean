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

def quoted (v : String) : String := "'" ++ v.replace "'" "''" ++ "'"

mutual
/-- A noun with its quantifier; the first time a variable comes up it is `some`. -/
partial def sayTerm (s : Schema) (vars : Array Nat) (t : Term) (player : Nat) (adj : String) (known : List Nat) : String × List Nat :=
  let a := if adj == "" then "" else adj ++ " "
  match t with
  | .lit v => (a ++ s.tname player ++ " " ++ quoted v, known)
  | .var v => if known.contains v then ("that " ++ a ++ varNoun s vars v, known) else ("some " ++ a ++ varNoun s vars v, v :: known)

partial def sayClause (s : Schema) (vars : Array Nat) (c : Clause) (known : List Nat) : String × List Nat := Id.run do
  match c with
  | .fact f args =>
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
      return (" ".intercalate out, known)
  | .no _ cs =>
    let (x, _) := sayAll s vars cs known " where "
    return ("it is not true that " ++ x, known)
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
    return (" ".intercalate words, known)
  | .agg op over _ cs out =>
    let (o, k) := sayTerm s vars out (match out with | .var v => vars[v]! | _ => 0) "" known
    let o := match out with | .var v => if known.contains v then o else varNoun s vars v | _ => o
    let v := match over with | .var v => v | _ => 0
    let (x, _) := sayAll s vars cs (v :: k) " and "
    return (s!"{o} is the {aggText op} of {varNoun s vars v} where {x}", k)

/-- Clauses in an order in which each denial and aggregate comes after what it speaks of. -/
partial def sayAll (s : Schema) (vars : Array Nat) (cs : List Clause) (known : List Nat) (sep : String) : String × List Nat := Id.run do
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
  return (sep.intercalate out, known)
end

def sentence (x : String) : String := cap x ++ "."

/-- A constraint as its sentences: one where its shape has a form of its own, else what may not be. -/
def sayConstraint (s : Schema) (c : Constraint) : List String :=
  let wrap := fun (x : String) => if c.deontic then s!"It is obligatory that {x}." else cap x ++ "."
  let reading := fun (f : Nat) (q : Nat → String) =>
    let rd := s.facts[f]!.readings[0]!
    rd.fill fun i =>
      let r := rd.order[i]!
      q r ++ (if rd.adjs[i]! == "" then "" else rd.adjs[i]! ++ " ") ++ s.tname s.facts[f]!.players[r]!
  match c.shape with
  | .values t => [s!"The possible values of {s.tname t} are {", ".intercalate (s.types[t]!.values.toList.map fun (a, b) => match b with | some b => s!"{quoted a} to {quoted b}" | none => quoted a)}."]
  | .unique f rs =>
    let ps := s.facts[f]!.players
    if ps.toList.eraseDups.length == ps.size then
      let names := rs.map fun r => s.tname ps[r]!
      let r0 := s.facts[f]!.readings[0]!.order[0]!
      if rs == [r0] && ps.size == 2 then [wrap (reading f fun r => if r == r0 then "each " else "at most one ")]
      else if rs.length == 1 && ps.size == 2 then [wrap s!"for each {names.head!}, {reading f fun r => if rs.contains r then "that " else "at most one "}"]
      else [wrap s!"each {", ".intercalate names} combination occurs at most once in the population of {s.facts[f]!.text s}"]
    else generic
  | .mandatory f r =>
    let ps := s.facts[f]!.players
    if ps.toList.eraseDups.length == ps.size then
      let r0 := s.facts[f]!.readings[0]!.order[0]!
      if r == r0 then [wrap (reading f fun x => if x == r then "each " else "some ")]
      else [wrap s!"for each {s.tname ps[r]!}, {reading f fun x => if x == r then "that " else "some "}"]
    else generic
  | _ => generic
where
  generic := c.denials.map fun d => s!"It is {if c.deontic then "forbidden" else "impossible"} that {(sayAll s d.vars d.clauses [] " and ").1}."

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
      return s!"{mark} Each {s.tname t} is both {" and ".intercalate (kinds.map fun k => "a " ++ s.tname k)}."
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
    | .fact f a, .fact g b => if f == g then sameTerms m a b else none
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
  let read := fun (x : String) => match (Scan.sentences "" x)[0]? with
    | none => Except.error "no sentence"
    | some sn => meaning { s, v := st.v, xs := st.v.items sn.toks } sn
  for c in s.constraints do
    if c.isMeta then continue
    if let .values _ := c.shape then continue
    if let .subtype _ := c.shape then continue
    let mut got : List Path := []
    let mut why := ""
    for x in sayConstraint s c do
      match read x with
      | .ok (.constraints cs) => got := got ++ cs.flatMap (·.denials)
      | .ok (.rules _) => why := "read as a rule"
      | .ok _ => why := "read as something else"
      | .error e => why := e
    let ok := why == "" && got.length == c.denials.length &&
      (c.denials.zip got).all fun (a, b) => (sameClauses [] (dropTypes s a.clauses) (dropTypes s b.clauses)).isSome
    if !ok then out := out ++ [(c.text, "\n".intercalate (sayConstraint s c), why)]
  for r in s.rules do
    if r.isMeta || r.text == "" then continue
    let x := sayRule s r
    match read x with
    | .ok (.rules [q]) =>
      let base := q.head == r.head && ((sameClauses.sameTerms [] r.args q.args).bind fun m => sameClauses m (dropTypes s r.body.clauses) (dropTypes s q.body.clauses)).isSome
      if !base then out := out ++ [(r.text, x, "it says something else")]
    | .ok _ => out := out ++ [(r.text, x, "not read as a rule")]
    | .error e => out := out ++ [(r.text, x, e)]
  return out

end Arest
