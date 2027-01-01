import LambdaHost.Core.Contribution
import Std.Data.HashMap
import Std.Data.HashSet
/-!
The readings of a package as a Lean module, for a proof to go on from. An entity type is a structure of what identifies
it, a value type is the type of its values, a fact type is a predicate, and each of its rules is a constructor, so what
the readings conclude is what Lean proves and nothing else. The facts that the readings say stand in a list beside the
predicate. A case brings facts of its own (`Case`), and every predicate is over a case.

The module needs nothing but Lean. What it can't say it leaves out and names at its end (Written.left).
-/
namespace Core.ToLean
open Join

/-- An object type: its name, the one whose Lean type it has (itself, or the supertype it descends from), the name of
what identifies it, none for a value type, whether that value is a number, and its direct supertypes. -/
structure Noun where
  name : String
  root : String
  key : Option String
  number : Bool
  ups : List String := []
deriving Repr

/-- What a module is written from. A rule is given with the sentence that says it. -/
structure Source where
  space : String
  title : String
  nouns : List Noun
  /-- each fact type's key, players and reading, and whether it is given by rules alone -/
  types : List (String × List String × String × Bool)
  facts : List (String × List String)
  rules : List (String × JRule)
  folds : List (String × Agg.ARule)
  /-- the roles of each fact type that a value stands in once -/
  keys : List (String × List Nat)
  /-- the fact type that says what an instance is an instance of -/
  instances : String
  /-- the sentences that hold less than they say already, each with why -/
  short : List (String × String) := []

/-! ### Names -/

private def keywords : List String :=
  ["at", "by", "do", "else", "end", "example", "exists", "extends", "for", "forall", "from", "fun", "have", "if", "import",
    "in", "instance", "let", "macro", "match", "mutual", "namespace", "open", "private", "protected", "return", "section",
    "show", "structure", "syntax", "then", "theorem", "universe", "variable", "where", "with", "rec", "class", "def",
    "inductive", "axiom", "calc", "notation", "prefix", "postfix", "infix", "abbrev", "attribute", "deriving", "set_option",
    "partial", "unsafe", "nomatch", "nofun", "suffices", "this", "obtain", "termination_by", "decreasing_by", "case", "c"]

/-- Names that Lean's own notation or this module uses, which an object type may not take. -/
private def taken : List String :=
  ["Type", "Prop", "Sort", "String", "Rat", "List", "Prod", "Nat", "Exists", "And", "Not", "Membership", "Case", "Fact", "Value"]

private def letters (w : String) : String := String.ofList (w.toList.filter fun c => c.isAlphanum || c == '_')

private def upperFirst (w : String) : String :=
  match w.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => ""

private def lowerFirst (w : String) : String :=
  -- an abbreviation is lowered whole, as in "vin"
  if (w.toList.all fun c => c.isUpper || c.isDigit) then w.toLower else
    match w.toList with
    | c :: cs => String.ofList (c.toLower :: cs)
    | [] => ""

private def wordsOf (n : String) : List String :=
  ((n.replace "-" " ").splitOn " ").map letters |>.filter (!·.isEmpty)

/-- A name in capitals and small letters, one that no digit starts and that is none of Lean's. -/
def upperName (n : String) : String :=
  let s := "".intercalate ((wordsOf n).map upperFirst)
  let s := if s.isEmpty then "Unnamed" else if (s.toList.head?.any Char.isDigit) then "N" ++ s else s
  if taken.contains s then s ++ "'" else s

def lowerName (n : String) : String :=
  let s := match wordsOf n with
    | w :: ws => "".intercalate (lowerFirst w :: ws.map upperFirst)
    | [] => "x"
  let s := if (s.toList.head?.any Char.isDigit) then "n" ++ s else s
  if keywords.contains s then s ++ "'" else s

/-- A fact type's name in the module: its key, which is one word already. -/
def predName (k : String) : String :=
  let s := letters k
  if s.isEmpty || s.toList.head?.any Char.isDigit then "N" ++ s else if taken.contains s then s ++ "'" else s

/-! ### Values -/

/-- A decimal number as Lean writes one, or none. -/
def number? (v : String) : Option String :=
  let (neg, d) := if v.startsWith "-" then (true, (v.drop 1).toString) else (false, v)
  let whole := fun (s : String) => !s.isEmpty && s.toList.all Char.isDigit
  let ok := match d.splitOn "." with
    | [a] => whole a
    | [a, b] => whole a && whole b
    | _ => false
  if ok then some (if neg then s!"(-{d})" else d) else none

private def quote (v : String) : String := String.quote v

/-- A comment's text: it can't end the comment it stands in. -/
private def comment (s : String) : String := (s.replace "-/" "- /").replace "/-" "/ -"

/-! ### The module -/

structure Written where
  text : String
  types : Nat
  rules : Nat
  facts : Nat
  /-- the sentences left out, each with why -/
  left : List (String × String)

private structure Ctx where
  nouns : Std.HashMap String Noun
  players : Std.HashMap String (List String)
  instances : String
  /-- how many values a fact type's list has, where it has one -/
  subs : Std.HashSet String

private def Ctx.noun (x : Ctx) (n : String) : Noun := x.nouns.getD n { name := n, root := n, key := none, number := false }

/-- The object type whose Lean type a player has. -/
private def Ctx.root (x : Ctx) (n : String) : Noun := x.noun (x.noun n).root

private def Ctx.type (x : Ctx) (n : String) : String := upperName (x.root n).name

private def Ctx.value (x : Ctx) (n v : String) : String :=
  let r := x.root n
  let lit := if r.number then (number? v).getD (quote v) else quote v
  if r.key.isSome then s!"⟨{lit}⟩" else lit

/-- The value to compare: a value itself, and an entity by what identifies it. -/
private def Ctx.compared (x : Ctx) (n t : String) : String :=
  match (x.root n).key with
  | some f => s!"{t}.{f}"
  | none => t

/-- A predicate that says what is an instance of a subtype. -/
def isName (n : String) : String := "Is" ++ upperName n

/-- Each variable's name and the player it first stands for, named after it; or why there is none. -/
private def Ctx.bind (x : Ctx) (r : JRule) : Except String (List (Nat × String × String)) := do
  let mut seen : List (Nat × String × String) := []
  let mut counts : Std.HashMap String Nat := {}
  let places := ((r.head, r.out) :: r.legs.map fun l => (l.ft, l.args)).flatMap fun (k, args) =>
    if k == x.instances then match args with
      | [.var i, .val n] => [(i, n)]
      | _ => []
    else args.zipIdx.filterMap fun (a, j) => match a, ((x.players.getD k [])[j]?) with
      | .var i, some n => some (i, n)
      | _, _ => none
  for (i, n) in places do
    match seen.lookup i with
    | some (_, m) =>
      if x.type m != x.type n then throw s!"{m} and {n} are one thing in it, and they have different types here"
    | none =>
      let base := lowerName n
      let k := counts.getD base 0
      counts := counts.insert base (k + 1)
      seen := seen ++ [(i, if k == 0 then base else s!"{base}{k + 1}", n)]
  for l in (r.head, r.out) :: r.legs.map (fun l => (l.ft, l.args)) do
    for a in l.2 do
      if let .var i := a then
        if (seen.lookup i).isNone then throw "it speaks of a thing whose type is not fixed"
  return seen

private def Ctx.arg (x : Ctx) (vs : List (Nat × String × String)) (n : String) : Arg → String
  | .var i => ((vs.lookup i).map (·.1)).getD "_"
  | .val v => x.value n v

/-- An atom over the case, or none where it says only that a thing is of the type that it has in Lean. -/
private def Ctx.atom (x : Ctx) (vs : List (Nat × String × String)) (k : String) (args : List Arg) :
    Except String (Option String) := do
  if k == x.instances then
    match args with
    | [a, .val n] => if x.subs.contains n then return some s!"{isName n} c {x.arg vs n a}" else return none
    | _ => throw "it asks what types a thing has"
  else
    let some ns := x.players[k]? | throw s!"it reads {k}, which the readings of this module do not declare"
    if ns.length != args.length then throw s!"it gives {k} another number of values"
    return some (" ".intercalate (predName k :: "c" :: (ns.zip args).map fun (n, a) => x.arg vs n a))

private def opText : Op → String
  | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥" | .eq | .same => "=" | .ne | .other => "≠"
  | .typed | .untyped => "∈"

private def playerOf (vs : List (Nat × String × String)) : Arg → Option String
  | .var i => (vs.lookup i).map (·.2)
  | .val _ => none

private def Ctx.comp (x : Ctx) (vs : List (Nat × String × String)) (k : Comp) : Except String String := do
  if k.op == .typed || k.op == .untyped then throw "it asks a value's data type, which is its Lean type"
  let some n := playerOf vs k.a <|> playerOf vs k.b | throw "it compares two values that are written out"
  let m := (playerOf vs k.b).getD n
  let n := (playerOf vs k.a).getD n
  if (x.root n).number != (x.root m).number then throw s!"it compares {n} with {m}, and only one of them is a number"
  let side := fun (p : String) (a : Arg) => match a with
    | .var _ => x.compared p (x.arg vs p a)
    | .val v => if (x.root p).number then (number? v).getD (quote v) else quote v
  return s!"{side n k.a} {opText k.op} {side m k.b}"

/-- The variables that a denied leg alone names: they are any at all, inside it. -/
private def inner (r : JRule) (l : Leg) : List Nat :=
  let outside := (r.out ++ (r.legs.filter (!·.neg)).flatMap (·.args)).filterMap fun | .var i => some i | _ => none
  (l.args.filterMap fun | .var i => if outside.contains i then none else some i | _ => none).eraseDups

private def Ctx.binder (x : Ctx) (vs : List (Nat × String × String)) (i : Nat) : String :=
  match vs.lookup i with
  | some (v, n) => s!"({v} : {x.type n})"
  | none => ""

/-- What a rule asks for, each part a proposition. -/
private def Ctx.body (x : Ctx) (vs : List (Nat × String × String)) (r : JRule) : Except String (List String) := do
  let mut out := #[]
  for l in r.legs do
    match ← x.atom vs l.ft l.args with
    | none => if l.neg then throw "it denies that a thing is of its own type"
    | some a =>
      if !l.neg then out := out.push a else
        let any := inner r l
        out := out.push (if any.isEmpty then s!"¬ {a}" else s!"(¬ ∃ {" ".intercalate (any.map (x.binder vs))}, {a})")
  for k in r.cmps do out := out.push (← x.comp vs k)
  return out.toList

private def Ctx.outer (vs : List (Nat × String × String)) (r : JRule) : List Nat :=
  let inside := (r.legs.filter (·.neg)).flatMap (inner r)
  (vs.map (·.1)).filter (!inside.contains ·)

private def Ctx.rule (x : Ctx) (name : String) (r : JRule) : Except String String := do
  let vs ← x.bind r
  let body ← x.body vs r
  let some head ← x.atom vs r.head r.out | throw "it concludes that a thing is of its own type"
  let names := (Ctx.outer vs r).map (x.binder vs) |>.map fun b => "{" ++ ((b.drop 1).dropEnd 1).toString ++ "}"
  let binders := if names.isEmpty then "" else " " ++ " ".intercalate names
  return s!"  | {name}{binders} : {" → ".intercalate (body ++ [head])}"

/-- A count or a sum over all that its clauses give: the rows, each once, and no other. -/
private def Ctx.fold (x : Ctx) (name : String) (a : Agg.ARule) : Except String String := do
  let r := a.jr
  -- the key and the value folded, then whatever else tells two rows apart
  let players ← match a.op with
    | .count | .sum => pure (x.players.getD a.head [])
    | _ => throw "it is the greatest, the least or a calculated value"
  let some valueNoun := players[a.pos]? | throw "its value has no place"
  let given := players.eraseIdx a.pos
  let r := { r with head := "", out := [] }
  let vs ← x.bind { r with head := a.head, out := a.jr.out.take a.nkey |> fun k => k.take a.pos ++ [.val ""] ++ k.drop a.pos }
  let body ← x.body vs { r with out := a.jr.out }
  let keyVars := (a.jr.out.take a.nkey).filterMap fun | .var i => some i | _ => none
  let rowVars := ((a.jr.out.drop a.nkey).filterMap fun | .var i => some i | _ => none).eraseDups.filter (!keyVars.contains ·)
  if rowVars.isEmpty then throw "it has nothing to add up"
  let bound := (r.legs.filter (!·.neg)).flatMap fun l => l.args.filterMap fun | .var i => some i | _ => none
  let hidden := bound.eraseDups.filter fun i => !keyVars.contains i && !rowVars.contains i
  let typeOf := fun i => ((vs.lookup i).map fun v => x.type v.2).getD "String"
  let nameOf := fun i => ((vs.lookup i).map (·.1)).getD "_"
  let tuple := fun (xs : List String) => match xs with | [y] => y | _ => s!"({", ".intercalate xs})"
  let said := " ∧ ".intercalate body
  let said := if hidden.isEmpty then said else s!"∃ {" ".intercalate (hidden.map (x.binder vs))}, {said}"
  let quant := if rowVars.isEmpty then "" else s!"∀ {" ".intercalate (rowVars.map (x.binder vs))}, "
  let total ← match a.op with
    | .count => pure "rows.length"
    | _ => match a.jr.out[a.nkey]? with
      | some (.var i) =>
        if !(((vs.lookup i).map fun v => (x.root v.2).number).getD false) then throw "it adds up what is no number"
        else pure (if rowVars.length == 1 then "rows.sum" else s!"(rows.map fun {tuple (rowVars.map nameOf)} => {nameOf i}).sum")
      | _ => throw "it adds up a value that is written out"
  if !(x.root valueNoun).number || (x.root valueNoun).key.isSome then throw s!"{valueNoun} is no number"
  let head := (given.zip (a.jr.out.take a.nkey)).map fun (n, t) => x.arg vs n t
  let head := head.take a.pos ++ [if a.op == .count then s!"({total} : Rat)" else total] ++ head.drop a.pos
  let binders := " ".intercalate (keyVars.eraseDups.map fun i => "{" ++ s!"{nameOf i} : {typeOf i}" ++ "}")
  let rowType := " × ".intercalate (rowVars.map typeOf)
  let some' := if rowVars.isEmpty then "" else "rows ≠ [] → "
  return s!"  | {name}{if binders.isEmpty then "" else " " ++ binders} (rows : List ({rowType})) : {some'}rows.Nodup → " ++
    s!"({quant}{tuple (rowVars.map nameOf)} ∈ rows ↔ {said}) → {" ".intercalate (predName a.head :: "c" :: head.map paren)}"
where
  paren (s : String) : String := if s.contains ' ' && !s.startsWith "(" && !s.startsWith "⟨" then s!"({s})" else s

/-- The predicates in an order in which each stands after those it reads, those that read each other together. -/
partial def order (names : List String) (reads : Std.HashMap String (List String)) : List (List String) := Id.run do
  -- depth first over the graph, then over its converse in the order that leaves the first last (Kosaraju)
  let known := Std.HashSet.ofList names
  let mut back : Std.HashMap String (List String) := {}
  for n in names do
    for m in reads.getD n [] do
      if known.contains m then back := back.insert m (n :: back.getD m [])
  let mut done : Std.HashSet String := {}
  let mut finished : List String := []
  for n in names do
    if done.contains n then continue
    let mut stack := [(n, reads.getD n [])]
    done := done.insert n
    while !stack.isEmpty do
      match stack with
      | (v, m :: ms) :: rest =>
        stack := (v, ms) :: rest
        if known.contains m && !done.contains m then
          done := done.insert m
          stack := (m, reads.getD m []) :: stack
      | (v, []) :: rest => finished := v :: finished; stack := rest
      | [] => pure ()
  -- finished holds the last finished first, and what is read finishes before what reads it
  let mut placed : Std.HashSet String := {}
  let mut out : List (List String) := []
  for n in finished do
    if placed.contains n then continue
    let mut group := []
    let mut todo := [n]
    placed := placed.insert n
    while !todo.isEmpty do
      match todo with
      | v :: rest =>
        group := v :: group
        todo := rest
        for m in back.getD v [] do
          if !placed.contains m then
            placed := placed.insert m
            todo := m :: todo
      | [] => pure ()
    out := group :: out
  return out

/-- The module that a source gives. -/
def write (s : Source) : Written := Id.run do
  -- a number is a number only where every value written of it is one
  let players := s.types.foldl (fun (m : Std.HashMap String (List String)) t => m.insert t.1 t.2.1) {}
  let nouns0 := s.nouns.foldl (fun (m : Std.HashMap String Noun) n => m.insert n.name n) {}
  let rootOf := fun (n : String) => (nouns0[n]?.map (·.root)).getD n
  let mut worded : Std.HashSet String := {}
  let atoms := s.facts ++ (s.rules.map (·.2) ++ s.folds.map (·.2.jr)).flatMap fun r =>
    ((r.head, r.out) :: r.legs.map fun l => (l.ft, l.args)).map fun (k, args) =>
      (k, args.map fun | .val v => v | .var _ => "0")
  for (k, vs) in atoms do
    if k == s.instances then
      if let [v, n] := vs then if (number? v).isNone then worded := worded.insert (rootOf n)
    else
      for (n, v) in (players.getD k []).zip vs do
        if (number? v).isNone then worded := worded.insert (rootOf n)
  let nouns := s.nouns.map fun n => { n with number := n.number && !worded.contains n.root }
  let table := nouns.foldl (fun (m : Std.HashMap String Noun) n => m.insert n.name n) {}
  let subs := nouns.filter fun n => n.root != n.name
  let x : Ctx := { nouns := table, players, instances := s.instances, subs := Std.HashSet.ofList (subs.map (·.name)) }
  let mut left : Array (String × String) := s.short.toArray
  -- the constructors of each predicate
  let mut made : Std.HashMap String (Array String) := {}
  let mut reads : Std.HashMap String (List String) := {}
  let mut nRules := 0
  let keyOf := fun (k : String) (args : List Arg) => if k == s.instances then match args with
      | [_, .val n] => if x.subs.contains n then some (isName n) else none
      | _ => none
    else some (predName k)
  for (said, r) in s.rules do
    let some h := keyOf r.head r.out | left := left.push (said, "it concludes that a thing is of its own type"); continue
    let had := made.getD h #[]
    match x.rule s!"rule{(had.filter (·.startsWith "  /--")).size + 1}" r with
    | .error why => left := left.push (said, why)
    | .ok t =>
      nRules := nRules + 1
      made := made.insert h (had ++ #[s!"  /-- {comment said} -/", t])
      reads := reads.insert h ((r.legs.filterMap fun l => keyOf l.ft l.args) ++ reads.getD h [])
  for (said, a) in s.folds do
    let h := predName a.head
    let had := made.getD h #[]
    match x.fold s!"rule{(had.filter (·.startsWith "  /--")).size + 1}" a with
    | .error why => left := left.push (said, why)
    | .ok t =>
      nRules := nRules + 1
      made := made.insert h (had ++ #[s!"  /-- {comment said} -/", t])
      reads := reads.insert h ((a.jr.legs.filterMap fun l => keyOf l.ft l.args) ++ reads.getD h [])
  -- the facts said, beside each predicate
  let mut told : Std.HashMap String (Array (List String)) := {}
  let mut nFacts := 0
  for (k, vs) in s.facts do
    if k == s.instances then
      if let [v, n] := vs then
        if x.subs.contains n then told := told.insert (isName n) ((told.getD (isName n) #[]).push [x.value n v]); nFacts := nFacts + 1
    else if let some ns := players[k]? then
      if ns.length == vs.length then
        told := told.insert (predName k) ((told.getD (predName k) #[]).push ((ns.zip vs).map fun (n, v) => x.value n v))
        nFacts := nFacts + 1
  let mut out : Array String := #[]
  out := out.push s!"/-!\n{comment s.title}\n\nWritten by AREST from the readings, and not to be edited: change the readings and write it again.\n\nA fact type is a predicate over a `Case`, which holds the facts that somebody states. What the readings say themselves\nstands in the list beside the predicate, and each rule is a constructor of what it concludes.\n-/\n\nset_option linter.unusedVariables false\nset_option genSizeOf false\n\nnamespace {s.space}\n"
  let used := Std.HashSet.ofList ((s.types.flatMap (·.2.1)).map rootOf ++ subs.map (·.root))
  for n in nouns do
    if n.root != n.name || !used.contains n.name then continue
    let t := if n.number then "Rat" else "String"
    match n.key with
    | some f => out := out.push s!"structure {upperName n.name} where\n  {f} : {t}\nderiving DecidableEq\n"
    | none => out := out.push s!"abbrev {upperName n.name} := {t}\n"
  let args := fun (ns : List String) => ns.map x.type
  -- one type for every fact, not one constructor for each fact type: Lean's work for an inductive type grows with the
  -- square of its constructors, and a package has thousands
  out := out.push ("inductive Value where\n  | text : String → Value\n  | number : Rat → Value\nderiving DecidableEq\n\n" ++
    "/-- A fact that a case can state: its fact type and its values. Each fact type has a function that makes one, as in\n" ++
    "`X.fact`. -/\nstructure Fact where\n  type : String\n  values : List Value\nderiving DecidableEq\n\n" ++
    "/-- The facts of a case, those that hold in it. -/\nabbrev Case := Fact → Prop\n")
  let part := fun (n v : String) => s!".{if (x.root n).number then "number" else "text"} {x.compared n v}"
  -- each predicate: its players' types, its words and whether a case can state it
  let mut preds : Std.HashMap String (List String × List String × String × Bool) := {}
  let mut names : Array String := #[]
  for (k, ns, text, derived) in s.types do
    preds := preds.insert (predName k) (args ns, ns, text, !derived)
    names := names.push (predName k)
  for n in subs do
    preds := preds.insert (isName n.name) ([x.type n.name], [n.name], s!"{n.name}, a kind of {", ".intercalate n.ups}", true)
    names := names.push (isName n.name)
  -- an instance of a subtype is one of its supertypes, and what plays a role is of the type that plays it
  for n in subs do
    for u in n.ups do
      if x.subs.contains u then
        made := made.insert (isName u) ((made.getD (isName u) #[]).push
          s!"  | of{isName n.name} \{x : {x.type n.name}} : {isName n.name} c x → {isName u} c x")
        reads := reads.insert (isName u) (isName n.name :: reads.getD (isName u) [])
  for (k, ns, _, _) in s.types do
    for (n, i) in ns.zipIdx do
      if x.subs.contains n then
        let vars := ns.zipIdx.map fun (_, j) => s!"x{j + 1}"
        let binders := " ".intercalate ((vars.zip ns).map fun (v, m) => "{" ++ s!"{v} : {x.type m}" ++ "}")
        made := made.insert (isName n) ((made.getD (isName n) #[]).push
          s!"  | in{predName k}{i + 1} {binders} : {" ".intercalate (predName k :: "c" :: vars)} → {isName n} c x{i + 1}")
        reads := reads.insert (isName n) (predName k :: reads.getD (isName n) [])
  for group in order names.toList reads do
    let mut before := #[]
    let mut body := #[]
    for p in group do
      let some (ts, ns, text, open_) := preds[p]? | continue
      let vars := ts.zipIdx.map fun (_, j) => s!"x{j + 1}"
      let binders := " ".intercalate ((vars.zip ts).map fun (v, t) => "{" ++ s!"{v} : {t}" ++ "}")
      let tuple := fun (xs : List String) => match xs with | [y] => y | _ => s!"({", ".intercalate xs})"
      if let some rows := told[p]? then
        before := before.push (s!"/-- What the readings say: {comment text}. -/\ndef {p}.facts : List ({" × ".intercalate ts}) := [\n" ++
          ",\n".intercalate (rows.toList.map fun r => "  " ++ tuple r) ++ "]\n")
      if open_ then
        before := before.push (s!"def {p}.fact {" ".intercalate ((vars.zip ts).map fun (v, t) => s!"({v} : {t})")} : Fact :=\n" ++
          s!"  ⟨{quote p}, [{", ".intercalate ((ns.zip vars).map fun (n, v) => part n v)}]⟩\n")
      body := body.push s!"/-- {comment text}. -/\ninductive {p} (c : Case) : {" → ".intercalate (ts ++ ["Prop"])} where"
      if (told[p]?).isSome then
        body := body.push s!"  | said {binders} : {tuple vars} ∈ {p}.facts → {" ".intercalate (p :: "c" :: vars)}"
      if open_ then
        body := body.push s!"  | given {binders} : c ({" ".intercalate (s!"{p}.fact" :: vars)}) → {" ".intercalate (p :: "c" :: vars)}"
      body := body ++ made.getD p #[]
      body := body.push ""
    out := out ++ before
    if group.length > 1 then out := out.push "mutual" ++ body |>.push "end\n" else out := out ++ body
  -- what a uniqueness says, for whoever wants to prove it of a case
  let mut nKeys : Std.HashMap String Nat := {}
  for (k, ps) in s.keys do
    let some ns := players[k]? | continue
    if ps.length ≥ ns.length || ps.isEmpty then continue
    let i := nKeys.getD k 0 + 1
    nKeys := nKeys.insert k i
    let rest := (List.range ns.length).filter (!ps.contains ·)
    let a := fun j => s!"x{j + 1}"
    let b := fun j => if ps.contains j then a j else s!"y{j + 1}"
    let vars := " ".intercalate (((List.range ns.length).map a) ++ rest.map b)
    let atom := fun (f : Nat → String) => " ".intercalate (predName k :: "c" :: (List.range ns.length).map f)
    out := out.push (s!"def {predName k}.unique{if i == 1 then "" else toString i} (c : Case) : Prop :=\n  ∀ {vars}, " ++
      s!"{atom a} → {atom b} → {" ∧ ".intercalate (rest.map fun j => s!"{a j} = {b j}")}\n")
  if !left.isEmpty then
    out := out.push ("/-! ### Left out\n\n" ++ "\n".intercalate (left.toList.map fun (t, why) => s!"* {comment t}\n  ({comment why})") ++ "\n-/\n")
  out := out.push s!"end {s.space}\n"
  return { text := "\n".intercalate out.toList, types := s.types.length, rules := nRules, facts := nFacts, left := left.toList }

/-! ### From the readings -/

open Verbalization in
/-- The object types that share instances through a subtype, each with the one whose Lean type they all have: a type
with no supertype, the one with most others below it. -/
private def together (ns : List Words) (sp : List (Words × Words)) : Std.HashMap Words Words := Id.run do
  let mut near : Std.HashMap Words (List Words) := {}
  for (a, b) in sp do near := (near.insert a (b :: near.getD a [])).insert b (a :: near.getD b [])
  let below := sp.foldl (fun (m : Std.HashSet Words) p => m.insert p.1) {}
  let mut out : Std.HashMap Words Words := {}
  for n in ns do
    if out.contains n then continue
    let mut group := #[n]
    let mut seen : Std.HashSet Words := Std.HashSet.emptyWithCapacity.insert n
    let mut i := 0
    while h : i < group.size do
      for m in near.getD group[i] [] do
        if !seen.contains m then seen := seen.insert m; group := group.push m
      i := i + 1
    let top := (group.filter (!below.contains ·)).foldl (fun (best : Words) m =>
      if best.isEmpty || (near.getD best []).length < (near.getD m []).length then m else best) []
    for m in group do out := out.insert m (if top.isEmpty then n else top)
  return out

/-- The data types whose values are numbers. -/
private def numeric (facts : List Fact) : List String :=
  facts.filterMap fun f => match f with
    | ("ConceptualDataTypeHasAbstractSQLType", [d, a]) =>
      if ["SMALLINT", "INTEGER", "BIGINT", "REAL", "DOUBLE PRECISION", "DECIMAL"].contains a then some d else none
    | _ => none

open Verbalization in
/-- What the module of a package is written from: the sentences it says, the core's names of its fact types, what each
sentence gives the schema and what the schema keeps of it, and the facts said. -/
def Source.of (space title : String) (own all : List Verbalization.Obj) (key : BReading → Option String) (only : String → Bool)
    (facts : List Fact) (claimed : List (String × CSchema)) (kept : CSchema) (instances : String) : Source :=
  let name := fun (w : Words) => " ".intercalate w
  let types := (declared own).filterMap fun r => (key r).map fun k =>
    (k, (Join.nounsOf r).map name, name r.words, only k)
  let types := (types.foldl (fun (s : Std.HashSet String × Array (String × List String × String × Bool)) t =>
    if s.1.contains t.1 then s else (s.1.insert t.1, s.2.push t)) ({}, #[])).2.toList
  let sp := (Join.subPairs all).eraseDups
  let said := own.filterMap fun o => match o with
    | .entityType n _ | .valueType n => some n
    | .subtype n _ => some n
    | _ => none
  let players := (declared own).flatMap Join.nounsOf
  let first := (said ++ players).eraseDups
  let ns := (first ++ first.flatMap fun n => Join.ancestorsIn sp sp.length [n]).eraseDups
  let roots := together ns sp
  let entities := all.foldl (fun (m : Std.HashMap Words String) o => match o with
    | .entityType n mode => if (m.getD n "").isEmpty then m.insert n mode else m
    | _ => m) {}
  let values := Std.HashSet.ofList (all.filterMap fun o => match o with | .valueType n => some n | _ => none)
  let types' := all.foldl (fun (m : Std.HashMap Words String) o => match o with | .dataType n t => m.insert n t | _ => m)
    (facts.foldl (fun (m : Std.HashMap Words String) f => match f with
      | ("ObjectTypeHasConceptualDataType", [n, d]) => m.insert (n.splitOn " ") d
      | _ => m) {})
  let numbers := numeric facts
  let number := fun (n : Words) => (types'[n]?).any numbers.contains
  let nouns := (ns ++ ns.filterMap (roots[·]?)).eraseDups.map fun n =>
    let mode := ((entities.getD n "").splitOn ".").filter (!·.isEmpty) |> " ".intercalate
    let modeWords := (mode.splitOn " ").filter (!·.isEmpty)
    { name := name n, root := name (roots.getD n n)
      key := if values.contains n then none else some (lowerName (if mode.isEmpty then "id" else mode))
      number := number n || number (n ++ modeWords) || (!modeWords.isEmpty && number modeWords)
      ups := (sp.filter (·.1 == n)).map fun p => name p.2 : Noun }
  let have' := Std.HashSet.ofList (types.map (·.1))
  let subs := Std.HashSet.ofList ((nouns.filter fun n => n.root != n.name).map (·.name))
  let facts := (facts.foldl (fun (s : Std.HashSet Fact × Array Fact) f => if s.1.contains f then s else (s.1.insert f, s.2.push f))
    ({}, #[])).2.toList.filter fun f => if f.1 == instances then (f.2[1]?).any subs.contains else have'.contains f.1
  { space, title, nouns, types, facts, instances
    rules := claimed.flatMap fun (s, c) => (c.rules.filter kept.rules.contains).map (s, ·)
    folds := claimed.flatMap fun (s, c) => (c.aggs.filter kept.aggs.contains).map (s, ·)
    keys := kept.ucs.eraseDups.filter fun k => have'.contains k.1 }

end Core.ToLean
