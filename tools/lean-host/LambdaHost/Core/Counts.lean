import LambdaHost.Core.Cycles
import LambdaHost.Core.Wording
/-!
HOW OFTEN AND HOW MANY. A frequency constraint bounds how often what occurs at some roles of a fact type occurs there
(Halpin 2001, section 7.2), and an object cardinality constraint how many objects a population has (section 7.4). Both
bound a count, and no join counts. So such a sentence is read as what it says: a fact type that holds the count, derived
by a rule (given), and that no count is less than the least or greater than the most it allows (tests).

`Each Expert in the population of “Expert reviews Lecture” occurs there at least 2 and at most 3 times` declares `Expert
occurs in expert reviews lecture Occurrence Count times`, which is derived: `Expert1 occurs in expert reviews lecture
Occurrence Count times iff Occurrence Count is the count of Lecture2 where that Expert1 reviews that Lecture2`. It says
that it is impossible that some Expert occurs there some Occurrence Count times and that Occurrence Count is less than 2,
and the same of greater than 3. The rule gives each expert who occurs there the number of facts they are in
(mem_counted), so the tests find nothing exactly where each occurs often enough and no more often (counted_tests).
-/
namespace Core.Counts
open Verbalization (Words BReading Atom Term Quant)
open Wording (Item)

/-- What is counted: the objects at the roles `of` of a reading's facts, a combination of them where there is more than
one, for each combination of objects at its roles `key`, or for all its facts together where there is none. A role in
`held` is held to the value beside it. -/
structure Counted where
  r : BReading
  key : List Nat := []
  of : List Nat
  held : List (Nat × String) := []
deriving DecidableEq, Repr

/-- The least and the most a count may be. -/
structure Bounds where
  least : Nat := 0
  most : Option Nat := none
deriving DecidableEq, Repr

/-! ### The fact type of a count -/

/-- The value type of a count. -/
def noun : Words := ["Occurrence", "Count"]

/-- Words as they are said within a predicate. -/
def within (ws : Words) : Words := (ws.filter (· != "-")).map String.toLower

/-- Which of a reading's roles are meant, where another role has the noun of one of them. -/
def which (r : BReading) (js : List Nat) : Words :=
  if js.all fun j => (Join.nounsOf r).count (Join.nounAt r j) == 1 then []
  else ["with"].intercalate (js.map fun j =>
    [["first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth"].getD j (toString (j + 1))])

/-- The reading of a count's fact type: `Expert occurs in expert reviews lecture Occurrence Count times`, `Occurrence
Count is how many president instances there are` and `Occurrence Count is how many prize instances there are in prize is
withheld`. -/
def Counted.reading (c : Counted) : BReading :=
  match c.key with
  | j :: js => ⟨Join.nounAt c.r j, js.map (fun k => (["with"], [], Join.nounAt c.r k)) ++
      [("occurs" :: which c.r c.key ++ "in" :: within c.r.words, [], noun)], ["times"]⟩
  | [] =>
    let many := fun (ws : Words) => ["is", "how", "many"] ++ within ws ++ ["instances", "there", "are"]
    match c.held with
    | [(_, n)] => ⟨noun, [], many (n.splitOn " ")⟩
    | _ => ⟨noun, [], many (Join.nounAt c.r (c.of.headD 0)) ++ which c.r c.of ++ "in" :: within c.r.words⟩

/-- An object at a role, as a rule's clause refers to it again. -/
def that (j : Nat) : Term := { q := .that, sub := some (j + 1) }

/-- The roles of a reading. -/
def rolesOf (r : BReading) : List Nat := List.range (r.mids.length + 1)

/-- A count over several roles is the sum of the counts at the first of them, one for each combination at the others. -/
def Counted.parts (c : Counted) : List Counted :=
  match c.of with
  | j :: k :: js => [{ c with key := (rolesOf c.r).filter fun i => (c.key ++ k :: js).contains i, of := [j] }, c]
  | _ => [c]

/-- The rule of a count: the number of the objects at the role counted, or the sum of the counts it is made of. -/
def Counted.rule (c : Counted) : Verbalization.Obj :=
  let says := Verbalization.Obj.agg true ⟨c.reading, c.key.map (fun j => { sub := some (j + 1) }) ++ [{}]⟩ (noun, none)
  match c.parts with
  | [p, _] => says .sum (noun, some 1) [(false, ⟨p.reading, p.key.map that ++ [{ q := .that, sub := some 1 }]⟩)]
  | _ =>
    let j := c.of.headD 0
    says .count (roleWords c.r j, some (j + 1)) [(false, ⟨c.r, (rolesOf c.r).map fun i =>
      match c.held.lookup i with
      | some v => { val := some v }
      | none => if c.key.contains i || c.of.contains i then that i else { q := .some, sub := some (i + 1) }⟩)]

/-- What a count is over the readings: its value type, and the fact types that hold it, each with its rule and, for each
of the objects it is counted for, one count. -/
def Counted.given (c : Counted) : List Verbalization.Obj :=
  [.valueType noun, .dataType noun "integer"] ++ c.parts.flatMap fun p =>
    .factType p.reading true :: p.rule :: match p.key.reverse with
      | j :: js => [.forEach (js.reverse.map (Join.nounAt p.r)) (Join.nounAt p.r j)
          ⟨p.reading, p.key.map (fun _ => { q := .that }) ++ [{ q := .quant .atMostOne }]⟩]
      | [] => []

/-- That no count is out of its bounds: less than the least, or greater than the most. What occurs occurs once, so a
least of one bounds nothing. -/
def Counted.tests (c : Counted) (b : Bounds) (duty : Bool) : List Verbalization.Obj :=
  let never := fun (verb : Words) (n : Nat) => Verbalization.Obj.impossible duty
    [⟨c.reading, c.key.map (fun j => { q := .some, sub := some (j + 1) }) ++ [{ q := .some }]⟩,
      ⟨⟨noun, [(verb, [], noun)], []⟩, [{ q := .that }, { val := some (toString n) }]⟩]
  (if 2 ≤ b.least then [never ["is", "less", "than"] b.least] else []) ++
    b.most.toList.map (never ["is", "greater", "than"])

/-- The reading that says what an instance is an instance of. -/
def membership : BReading := ⟨["Object", "Type", "Instance"], [(["is", "instance", "of"], [], ["Object", "Type"])], []⟩

/-- The object type a count over all facts together counts the instances of. -/
def Counted.whom (c : Counted) : String := match c.held with
  | [(_, n)] => n
  | _ => " ".intercalate (Join.nounAt c.r (c.of.headD 0))

/-- The reading that says that it counts none: `Object Type has no president instance` and `Object Type has no prize
instance in prize is withheld`. -/
def Counted.nobody (c : Counted) : BReading :=
  ⟨["Object", "Type"], [], ["has", "no"] ++ within (c.whom.splitOn " ") ++ ["instance"] ++
    if c.held.isEmpty then which c.r c.of ++ "in" :: within c.r.words else []⟩

/-- That an object type has an instance there. A count has no fact where there is nothing to count, so no test of a count
finds an empty population, and the object type is what the test is of (mem_nobody). -/
def Counted.any (c : Counted) (duty : Bool) : List Verbalization.Obj :=
  let it : Term := { val := some c.whom }
  [.factType c.nobody true,
    .drule true ⟨c.nobody, [it]⟩ [(false, ⟨membership, [it, { val := some "Object Type" }]⟩),
      (true, ⟨c.r, (rolesOf c.r).map fun i => match c.held.lookup i with
        | some v => { val := some v }
        | none => { q := .some, sub := some (i + 1) }⟩)],
    .impossible duty [⟨c.nobody, [{ q := .some }]⟩]]

/-- What occurs at a count's roles occurring once: the uniqueness over them, where a sentence says it. -/
def Counted.once (c : Counted) (duty : Bool) : Option Verbalization.Obj :=
  let said : Option Verbalization.Obj := match c.of, c.key.reverse with
    | [i], j :: js => some (.forEach (js.reverse.map (Join.nounAt c.r)) (Join.nounAt c.r j)
        ⟨c.r, (rolesOf c.r).map fun k => { q := if k = i then .quant .atMostOne else .that }⟩)
    | _, _ :: _ :: _ => some (.combination (c.key.map (Join.nounAt c.r)) c.r)
    | _, _ => none
  said.map fun o => if duty then .deontic .obligatory o else o

/-! ### A quantifier that says how often -/

/-- A quantifier that says more of how often than a uniqueness or a mandatory role does, as its bounds. -/
def often : Quant → Option Bounds
  | .atMost n => if n = 1 then none else some ⟨0, some n⟩
  | .atLeast n => if n ≤ 1 then none else some ⟨n, none⟩
  | .between n m => if n ≤ 1 ∧ m = 1 then none else some ⟨n, some m⟩
  | _ => none

/-- Where a sentence quantifies one role so for each object at another, or each combination at the others: `Each Expert
leads at most 2 Panel` and `For each Team and Season, at most 2 Player plays for that Team in that Season`. What it
counts, the bounds, and, of a fact type of two roles, that each object plays the one where it says a least. -/
def quantified : Verbalization.Obj → Option (Counted × Bounds × List Verbalization.Obj)
  | .quantified q a p adj b t => (often q).map fun n =>
    (⟨qReading a p adj b t, [0], [1], []⟩, n, if n.least = 0 then [] else [.quantified .atLeastOne a p adj b t])
  | .forEach xs x a =>
    let free := (rolesOf a.r).filter fun i => a.ts[i]?.map (·.q) != some .that
    match free with
    | [i] => match (a.ts[i]?.map Term.q : Option Verbalization.Q) with
      | some (.quant q) => (often q).bind fun n =>
        if n.least = 0 ∨ a.r.mids.length = 1 then
          some (⟨a.r, (rolesOf a.r).filter (· != i), [i], []⟩, n, if n.least = 0 then [] else
            [.forEach xs x { a with ts := a.ts.set i { q := .quant .atLeastOne } }])
        else none
      | _ => none
    | _ => none
  | _ => none

/-- A sentence that quantifies a role so, under a modality or not, with the reading's declared. -/
def counts (known : BReading → Bool) (o : Verbalization.Obj) : Option (Counted × Bounds × List Verbalization.Obj × Bool) :=
  match o with
  | .deontic .obligatory o => (quantified o).bind fun (c, b, rest) =>
    if known c.r then some (c, b, rest.map (.deontic .obligatory ·), true) else none
  | o => (quantified o).bind fun (c, b, rest) => if known c.r then some (c, b, rest, false) else none

/-- A sentence as those that test it: one that quantifies a role so as that each object plays it, where it says a least,
and that no count is out of the bounds. Any other is as it is said. -/
def restated (known : BReading → Bool) (o : Verbalization.Obj) : List Verbalization.Obj :=
  match counts known o with
  | some (c, b, rest, duty) => rest ++ c.tests b duty
  | none => [o]

/-- The counts that sentences bound, each once. -/
def allGiven (known : BReading → Bool) (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  (objs.flatMap fun o => match counts known o with | some (c, _) => c.given | none => []).eraseDups

/-! ### As NORMA says them -/

/-- Items after a phrase that opens them. -/
def after (ws : Words) (is : List Item) : Option (List Item) := Wording.after (ws.map .w) is

/-- Items before a phrase first said among them, and those after it. -/
def cut (ws : Words) : List Item → Option (List Item × List Item)
  | [] => none
  | i :: is => match after ws (i :: is) with
    | some rest => some ([], rest)
    | none => (cut ws is).map fun (a, b) => (i :: a, b)

/-- What stands before, between and after the commas among items. -/
def atCommas : List Item → List (List Item)
  | [] => [[]]
  | i :: is => if i = .p ',' then [] :: atCommas is else match atCommas is with
    | first :: rest => (i :: first) :: rest
    | [] => [[i]]

/-- What stands between quotation marks where items open with one, and what follows. -/
def quoted : List Item → Option (List Item × List Item)
  | .p '“' :: is => match is.span (· != .p '”') with
    | (inside, _ :: rest) => some (inside, rest)
    | _ => none
  | .w s :: is =>
    if s.startsWith "\"" then
      let ends := fun | Item.w s => s.endsWith "\"" | _ => false
      let bare := fun (i : Item) => match i with
        | .w s => Item.w (String.ofList (s.toList.filter (· != '"')))
        | i => i
      match (Item.w (s.drop 1).toString :: is).span (!ends ·) with
      | (inside, last :: rest) => some ((inside ++ [last]).map bare, rest)
      | _ => none
    else none
  | _ => none

/-- How many times, in words: `at least 2 and at most 3`, `exactly 2`, `at most 3`, `at least 2` and `exactly once`. -/
def bounds (is : List Item) : Option (Bounds × List Item) :=
  let number := fun (is : List Item) => match is with
    | .w s :: rest => (if s == "once" then some 1 else s.toNat?).map (·, rest)
    | _ => none
  match (after ["exactly"] is).bind number with
  | some (n, rest) => some (⟨n, some n⟩, rest)
  | none => match (after ["at", "most"] is).bind number with
    | some (m, rest) => some (⟨0, some m⟩, rest)
    | none => ((after ["at", "least"] is).bind number).map fun (n, rest) =>
      match (after ["and", "at", "most"] rest).bind number with
      | some (m, rest) => (⟨n, some m⟩, rest)
      | none => (⟨n, none⟩, rest)

/-- The one role of an atom an object type names, by the number after it where it has one. -/
def roleNamed (a : Atom) (is : List Item) : Option Nat :=
  let words := is.filterMap fun | .w s => some s | _ => none
  let says := fun (ws : Words) (sub : Option Nat) => (rolesOf a.r).filter fun j =>
    within (roleWords a.r j) == within ws && (sub.isNone || a.ts[j]?.bind (·.sub) == sub)
  let one := fun | [j] => some j | (_ : List Nat) => none
  match words.reverse with
  | last :: before =>
    let (stem, k) := Wording.unnumbered last
    (one (says words none)).orElse fun _ => if k == "" then none else one (says (before.reverse ++ [stem]) k.toNat?)
  | [] => none

/-- A frequency constraint as NORMA says it, over the atom the quoted reading is read as: `Each Team, Season combination
in the population of “Player plays for Team in Season” occurs there at most 2 times`. -/
def frequency (atom : List Item → Option Atom) (is : List Item) : Option (Counted × Bounds) := do
  let (who, rest) ← cut ["in", "the", "population", "of"] (← after ["each"] is)
  let (inside, rest) ← quoted rest
  let (b, rest) ← bounds (← after ["occurs", "there"] rest)
  if !(rest.isEmpty || rest == [.w "times"]) then none else
  let a ← atom inside
  let who := if who.getLast? == some (.w "combination") then who.dropLast else who
  let key ← (atCommas who).mapM (roleNamed a)
  let of := (rolesOf a.r).filter (!key.contains ·)
  if key.isEmpty || of.isEmpty || !decide key.Nodup then none else
  some (⟨a.r, (rolesOf a.r).filter key.contains, of, []⟩, b)

/-- An object cardinality constraint as NORMA says it, of an object type or of a role: `Each population of President
contains at most 2 instances` and `For each population of “Prize is withheld”, the number of Prize instances is at most
1`. -/
def cardinality (entity : Words → Bool) (atom : List Item → Option Atom) (is : List Item) : Option (Counted × Bounds) :=
  let instances := fun (rest : List Item) => rest == [.w "instance"] || rest == [.w "instances"]
  match after ["each", "population", "of"] is with
  | some rest => do
    let (who, rest) ← cut ["contains"] rest
    let (b, rest) ← bounds rest
    let words := who.filterMap fun | .w s => some s | _ => none
    if words.length == who.length && entity words && instances rest then
      some (⟨membership, [], [0], [(1, " ".intercalate words)]⟩, b) else none
  | none => do
    let (inside, rest) ← quoted (← after ["for", "each", "population", "of"] is)
    let (who, rest) ← cut ["is"] (← after ["the", "number", "of"] (← if rest.head? == some (.p ',') then some rest.tail else none))
    let (b, rest) ← bounds rest
    let a ← atom inside
    if rest.isEmpty && instances (who.drop (who.length - 1)) then
      some (⟨a.r, [], [← roleNamed a who.dropLast], []⟩, b) else none

/-- A frequency or an object cardinality constraint, or an obligation of one, in NORMA's words, as the sentences that
say it. What occurs somewhere occurs there once at least, and a population may be empty, so a least of one is a test of
a population alone (any). -/
def said (entity : Words → Bool) (atom : List Item → Option Atom) (is : List Item) : Option (List Verbalization.Obj) := do
  let duty := after ["it", "is", "obligatory", "that"] is
  let is := duty.getD is
  let (c, b) ← (frequency atom is).orElse fun _ => cardinality entity atom is
  match if b.most == some 1 then c.once duty.isSome else none with
  | some o => some [o]
  | none =>
    let tests := c.tests b duty.isSome
    let all := (if tests.isEmpty then [] else c.given ++ tests) ++
      if c.key.isEmpty && b.least != 0 then c.any duty.isSome else []
    if all.isEmpty then none else some all

/-! ### A number in a condition

`Person is a cosmopolitan iff that Person is a citizen of at least 2 Country` asks how many
countries a person is a citizen of, and no leg of a join counts. So such a clause is read as one of a fact type of its
own, that says of whom it is so (leastGiven): Person is a citizen of country at least 2 times. That one is derived from
the count (Counts), and holds exactly those who occur as often as that (mem_least). "At most" says that nobody occurs
there more often, "at most 2" that it is not so of at least 3, so whoever occurs nowhere is in it (clause). A
condition's conclusion that says a most is a prohibition: if some Person is a cosmopolitan then that Person drives at most
one Vehicle, so none that is drives at least 2 (rule).
-/

/-- A quantifier as the least and the most it allows. -/
def range : Quant → Bounds
  | .atMostOne => ⟨0, some 1⟩
  | .exactlyOne => ⟨1, some 1⟩
  | .atLeastOne | .some => ⟨1, none⟩
  | .atMost n => ⟨0, some n⟩
  | .atLeast n => ⟨n, none⟩
  | .between n m => ⟨n, some m⟩

/-- The reading that says who occurs somewhere at least n times: `Person occurs in person is a citizen of country at
least 2 times`. -/
def Counted.least (c : Counted) (n : Nat) : BReading :=
  let ks := c.key.map (Join.nounAt c.r)
  ⟨ks.headD [], ks.tail.map (["with"], [], ·),
    "occurs" :: which c.r c.key ++ "in" :: within c.r.words ++ ["at", "least", toString n, "times"]⟩

/-- What says that fact type: the count, and that it is no less than n. -/
def Counted.leastGiven (c : Counted) (n : Nat) : List Verbalization.Obj :=
  c.given ++ [.factType (c.least n) true, .drule true ⟨c.least n, c.key.map fun j => { sub := some (j + 1) }⟩
    [(false, ⟨c.reading, c.key.map that ++ [{ q := .some }]⟩),
      (false, ⟨⟨noun, [(["is", "greater", "than", "or", "equal", "to"], [], noun)], []⟩, [{ q := .that }, { val := some (toString n) }]⟩)]]

/-- A clause that says at the role i how many there are, as clauses that a join asks: whoever it is said of occurs at least
as often as the least, and not as often as one more than the most. A role of it that nothing else says is of any thing
that occurs there, so it has none that says a most, which one that occurs nowhere has as well; and what denies a clause of
two parts is no clause. -/
def clause (neg : Bool) (a : Atom) (i : Nat) (b : Bounds) : Option (List (Bool × Atom) × List Verbalization.Obj) :=
  let c : Counted := ⟨a.r, (rolesOf a.r).filter (· != i), [i], []⟩
  let key := c.key.map (a.ts.getD · {})
  let few := fun n => (⟨c.least n, key⟩ : Atom)
  let low := if b.least = 0 then [] else [(false, if b.least = 1 then a else few b.least)]
  let high := b.most.toList.map fun m => (true, if m = 0 then a else few (m + 1))
  let given := (if 2 ≤ b.least then c.leastGiven b.least else []) ++
    b.most.toList.flatMap fun m => if m = 0 then [] else c.leastGiven (m + 1)
  if c.key.isEmpty || (!high.isEmpty && key.any (·.q == .some)) then none else
  if neg then match low ++ high with
    | [(d, x)] => some ([(!d, x)], given)
    | _ => none
  else some (low ++ high, given)

/-- A sentence whose clauses say, at a role each that `said` finds, how many there are, as sentences that say it with no
number: a rule of which a clause does, or of which the conclusion says a most, and a prohibition. -/
def rule (said : Atom → Option (Nat × Bounds)) : Verbalization.Obj → Option (List Verbalization.Obj)
  | .drule i c as => match said c with
    | some (j, b) =>
      if i || b.least > 1 || as.any (fun a => a.1 || (said a.2).isSome) then none else do
      let (cs, given) ← clause false c j ⟨0, b.most⟩
      let never := cs.map fun x => Verbalization.Obj.impossible false (as.map (·.2) ++ [x.2])
      some (given ++ (if b.least = 1 then [.drule false c as] else []) ++ never)
    | none =>
      if as.all fun a => (said a.2).isNone then none else do
      let parts ← as.mapM fun a => match said a.2 with
        | some (j, b) => clause a.1 a.2 j b
        | none => some ([a], [])
      some ((parts.flatMap (·.2)).eraseDups ++ [.drule i c (parts.flatMap (·.1))])
  | .impossible d as =>
    if as.all fun a => (said a).isNone then none else do
    let parts ← as.mapM fun a => match said a with
      | some (j, b) => clause false a j b
      | none => some ([(false, a)], [])
    let all := parts.flatMap (·.1)
    if all.any (·.1) then none else
    some ((parts.flatMap (·.2)).eraseDups ++ [.impossible d (all.map (·.2))])
  | _ => none

/-- Which role of a clause says how many there are, and how many. -/
def saysMany (a : Verbalization.Atom) : Option (Nat × Bounds) :=
  match (a.ts.zipIdx).filterMap fun (t, i) => match t.q with | .quant q => some (i, range q) | _ => none with
  | [x] => some x
  | _ => none

/-- The same sentence with "some" for each number of things. -/
def uncounted (o : Verbalization.Obj) : Verbalization.Obj :=
  let atom := fun (a : Verbalization.Atom) => { a with ts := a.ts.map fun t => match t.q with
    | .quant _ => { t with q := .some } | _ => t }
  match o with
  | .drule i c as => .drule i (atom c) (as.map fun p => (p.1, atom p.2))
  | .impossible d as => .impossible d (as.map atom)
  | o => o

/-! ### Who occurs at least that often -/

/-- The rule of a least compiles to this join: whoever the count c says, where the count is no less than the bound. -/
def leastRule (l c : String) (m bound : Nat) : Join.JRule :=
  { head := l, out := (List.range m).map .var, legs := [{ ft := c, args := (List.range (m + 1)).map .var }]
    cmps := [{ op := .ge, a := .var m, b := .val (toString bound) }] }

/-! ### What the tests find

The count of the objects at the role j of the facts of k, each of n values, for each combination at the roles js, is
held by the fact type c. -/

/-- The values a fact has at the roles js. -/
def valuesAt (js : List Nat) (v : List String) : List String := js.map (v.getD · "")

/-- How many objects are at the role j of the facts of k that have the values ks at the roles js. -/
def times (P : List Fact) (k : String) (js : List Nat) (j : Nat) (ks : List String) : Nat :=
  (ddS (((ofType P k).filter fun v => decide (valuesAt js v = ks)).map (·.getD j ""))).length

/-- The aggregate a count's rule compiles to. -/
def countRule (c k : String) (n : Nat) (js : List Nat) (j : Nat) : Agg.ARule :=
  { head := c, nkey := js.length, pos := js.length, op := .count
    jr := { head := c, out := js.map .var ++ [.var j], legs := [{ ft := k, args := (List.range n).map .var }] } }

/-- The test that a count stands to a bound as it must not. -/
def countTest (c : String) (m : Nat) (op : Join.Op) (bound : Nat) : Join.JRule :=
  { head := c, out := (List.range (m + 1)).map .var, legs := [{ ft := c, args := (List.range (m + 1)).map .var }]
    cmps := [{ op, a := .var m, b := .val (toString bound) }] }

/-- What a join of one leg derives, each of whose variables is a role of its fact type. -/
theorem mem_one {P : List Fact} {q : Join.JRule} {k : String} {n : Nat}
    (hl : q.legs = [{ ft := k, args := (List.range n).map .var }]) (ho : ∀ i ∈ Join.vars q.out, i < n)
    (hc : ∀ c ∈ q.cmps, ∀ i ∈ Join.vars [c.a, c.b], i < n) (f : Fact) :
    f ∈ Join.derive P q ↔ ∃ v, v.length = n ∧ (k, v) ∈ P ∧
      (∀ c ∈ q.cmps, Join.holds c.op (Join.ev (v.getD · "") c.a) (Join.ev (v.getD · "") c.b) = true) ∧
      f = (q.head, q.out.map (Join.ev (v.getD · ""))) := by
  have hb : ∀ i, i < n → ∃ l ∈ [({ ft := k, args := (List.range n).map .var } : Join.Leg)], i ∈ Join.vars l.args :=
    fun i hi => ⟨_, List.mem_singleton_self _, by simp [Join.vars, List.filterMap_map, Function.comp_def, hi]⟩
  have read : ∀ σ : Nat → String, ((List.range n).map Join.Arg.var).map (Join.ev σ) = (List.range n).map σ := by
    intro σ
    simp [Function.comp_def, Join.ev]
  rw [mem_derive_bound (said := [{ ft := k, args := (List.range n).map .var }]) (denied := [])
    ⟨by simp [hl], by simp, by simp, fun i hi => hb i (ho i hi), fun c hc' i hi => hb i (hc c hc' i hi)⟩ (by simp)]
  simp only [List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, true_and, read]
  constructor
  · rintro ⟨σ, hs, hcm, rfl⟩
    have same : ∀ a : Join.Arg, (∀ i, a = .var i → i < n) →
        Join.ev (((List.range n).map σ).getD · "") a = Join.ev σ a := by
      intro a ha
      cases a with
      | val c => rfl
      | var i => simp [Join.ev, List.getD_eq_getElem?_getD, ha i rfl]
    refine ⟨(List.range n).map σ, by simp, hs, fun c hc' => ?_, ?_⟩
    · rw [same c.a fun i hi => hc c hc' i (by simp [Join.vars, hi]),
        same c.b fun i hi => hc c hc' i (by simp only [Join.vars, List.mem_filterMap]; exact ⟨c.b, by simp, by rw [hi]⟩)]
      exact hcm c hc'
    · rw [List.map_congr_left fun a ha => (same a fun i hi => ho i (by
        simp only [Join.vars, List.mem_filterMap]; exact ⟨a, ha, by rw [hi]⟩)).symm]
  · rintro ⟨v, hv, hs, hcm, rfl⟩
    exact ⟨(v.getD · ""), by rw [range_getD hv]; exact hs, hcm, rfl⟩

section
variable {P : List Fact} {k c : String} {n : Nat} {js : List Nat} {j : Nat}

private theorem mem_countRows (hjs : ∀ i ∈ js, i < n) (hj : j < n) {r : List String} :
    r ∈ (countRule c k n js j).rows P ↔ ∃ v, v.length = n ∧ (k, v) ∈ P ∧ r = valuesAt js v ++ [v.getD j ""] := by
  have out : ∀ v : List String, (countRule c k n js j).jr.out.map (Join.ev (v.getD · "")) =
      valuesAt js v ++ [v.getD j ""] := by
    intro v
    simp [countRule, valuesAt, Function.comp_def, Join.ev]
  have ho : ∀ i ∈ Join.vars (countRule c k n js j).jr.out, i < n := by
    intro i hi
    simp only [countRule, Join.vars, List.filterMap_append, List.filterMap_map, List.mem_append, List.mem_filterMap,
      Function.comp_apply, Option.some.injEq, exists_eq_right, List.mem_singleton] at hi
    rcases hi with h | ⟨a, rfl, h⟩
    · exact hjs i h
    · exact (Option.some.inj h) ▸ hj
  simp only [Agg.ARule.rows, mem_ddS, List.mem_map,
    mem_one (q := (countRule c k n js j).jr) rfl ho (by simp [countRule])]
  constructor
  · rintro ⟨f, ⟨v, hv, hs, -, rfl⟩, rfl⟩
    exact ⟨v, hv, hs, out v⟩
  · rintro ⟨v, hv, hs, rfl⟩
    exact ⟨_, ⟨v, hv, hs, by simp [countRule], rfl⟩, out v⟩

/-- A group's values are the objects counted, each once. -/
private theorem vals_length (har : ∀ v, (k, v) ∈ P → v.length = n) (hjs : ∀ i ∈ js, i < n) (hj : j < n)
    (ks : List String) : ((countRule c k n js j).vals P ks).length = times P k js j ks := by
  have hlen : ∀ v : List String, (valuesAt js v).length = js.length := by simp [valuesAt]
  let L := ((countRule c k n js j).rows P).filter fun r => decide (ks = r.take js.length)
  have hL : ∀ r, r ∈ L ↔ ∃ v, (k, v) ∈ P ∧ valuesAt js v = ks ∧ r = ks ++ [v.getD j ""] := by
    intro r
    simp only [L, List.mem_filter, mem_countRows hjs hj, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v, -, hv, rfl⟩, hk⟩
      rw [List.take_append_of_le_length (by simp [hlen]), List.take_of_length_le (by simp [hlen])] at hk
      exact ⟨v, hv, hk.symm, by rw [hk]⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      refine ⟨⟨v, har v hv, hv, rfl⟩, ?_⟩
      rw [List.take_append_of_le_length (by simp [hlen]), List.take_of_length_le (by simp [hlen])]
  have hv : (countRule c k n js j).vals P ks = L.map (·.getD js.length "") := by
    apply Agg.filterMap_get
    intro r hr
    obtain ⟨v, -, hk, rfl⟩ := (hL r).mp hr
    simp [← hk, hlen, countRule]
  have last : ∀ (x : String), ks.length = js.length → (ks ++ [x]).getD js.length "" = x := by
    intro x h
    simp [← h]
  rw [hv, times]
  apply List.Perm.length_eq
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_ddS _)).mpr fun x => ?_
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun {a b} ha hb hne h => hne ?_)
      ((nodup_ddS _).sublist (List.filter_sublist)))
    obtain ⟨v, -, hk, rfl⟩ := (hL a).mp ha
    obtain ⟨w, -, -, rfl⟩ := (hL b).mp hb
    have hks : ks.length = js.length := by rw [← hk, hlen]
    rw [last _ hks, last _ hks] at h
    rw [h]
  · simp only [List.mem_map, mem_ddS, List.mem_filter, decide_eq_true_eq, mem_ofType]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨v, hv, hk, rfl⟩ := (hL r).mp hr
      exact ⟨v, ⟨hv, hk⟩, (last _ (by rw [← hk, hlen])).symm⟩
    · rintro ⟨v, ⟨hv, hk⟩, rfl⟩
      exact ⟨_, (hL _).mpr ⟨v, hv, hk, rfl⟩, last _ (by rw [← hk, hlen])⟩

/-- **A count's rule gives each combination that occurs the number of objects it occurs with.** -/
theorem mem_counted (num : ∀ i, prim "ntoa" (.n i) = some (.a (toString i))) (har : ∀ v, (k, v) ∈ P → v.length = n)
    (hjs : ∀ i ∈ js, i < n) (hj : j < n) (f : Fact) :
    f ∈ (countRule c k n js j).derive P ↔
      ∃ v, (k, v) ∈ P ∧ f = (c, valuesAt js v ++ [toString (times P k js j (valuesAt js v))]) := by
  have hlen : ∀ v : List String, (valuesAt js v).length = js.length := by simp [valuesAt]
  have fact : ∀ ks : List String, ks.length = js.length →
      (countRule c k n js j).facts P ks = [(c, ks ++ [toString (times P k js j ks)])] := by
    intro ks h
    have hf : evF (countRule c k n js j).fold (.q (((countRule c k n js j).vals P ks).map .a)) =
        some (.a (toString (times P k js j ks))) := by
      rw [← vals_length (c := c) har hjs hj ks]
      show (prim "length" _).bind (prim "ntoa") = _
      rw [prim_length, Option.bind_some, List.length_map, num]
    have hs : (countRule c k n js j).op.single = false := rfl
    unfold Agg.ARule.facts Agg.ARule.fact?
    rw [hs, hf]
    simp [countRule, Agg.ARule.place, ← h]
  rw [Agg.mem_derive]
  simp only [Agg.ARule.keys, mem_ddS, List.mem_map, mem_countRows hjs hj]
  have cut : ∀ v : List String, (valuesAt js v ++ [v.getD j ""]).take (countRule c k n js j).nkey = valuesAt js v := by
    intro v
    show List.take js.length _ = _
    rw [List.take_append_of_le_length (by simp [hlen]), List.take_of_length_le (by simp [hlen])]
  constructor
  · rintro ⟨_, ⟨_, ⟨v, -, hv, rfl⟩, rfl⟩, hf⟩
    rw [cut, fact _ (hlen v), List.mem_singleton] at hf
    exact ⟨v, hv, hf⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨_, ⟨v, har v hv, hv, rfl⟩, rfl⟩, by rw [cut, fact _ (hlen v)]; exact List.mem_singleton_self _⟩

private theorem all_digits : ∀ {l : List Char}, (∀ d ∈ l, d.isDigit = true) →
    l.takeWhile Char.isDigit = l ∧ l.dropWhile Char.isDigit = []
  | [], _ => ⟨rfl, rfl⟩
  | d :: l, h => by
    have ih := all_digits fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [h d List.mem_cons_self, ih.1, ih.2]

/-- A number's numeral is a decimal of that value. -/
private theorem decimal_numeral {i : Nat} (h : i < 10 ^ 18) : Join.decimal? (toString i) = some ((i : Int), 0) := by
  have hd : (toString i).toList = Nat.toDigits 10 i := Nat.toList_repr
  have digits : ∀ d ∈ Nat.toDigits 10 i, d.isDigit = true :=
    fun _ hd => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hd
  obtain ⟨d, ds, he⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := i) (b := 10))
  have hs : Join.signSplit (Nat.toDigits 10 i) = (false, Nat.toDigits 10 i) := by
    have : d ≠ '-' := by
      rintro rfl
      exact absurd (digits '-' (by rw [he]; exact List.mem_cons_self)) (by decide)
    simp [Join.signSplit, he, this]
  have hl : (Nat.toDigits 10 i).length ≤ 18 := (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr h
  have hv : Join.digitsVal (Nat.toDigits 10 i) = i := by
    have := Nat.ofDigitChars_ten_toDigits (n := i)
    simpa [Join.digitsVal, Join.digitVal, Nat.ofDigitChars, Nat.mul_comm] using this
  have hp : Join.numParts (toString i) = some (false, Nat.toDigits 10 i, []) := by
    have he : (Nat.toDigits 10 i).isEmpty = false := by rw [he]; rfl
    simp only [Join.numParts, hd, hs, (all_digits digits).1, (all_digits digits).2, Join.fracOf, Option.bind_some, he,
      List.length_nil, Nat.add_zero, Bool.false_or, decide_eq_true_eq, Nat.not_lt.mpr hl, ite_false]
  unfold Join.decimal?
  rw [hp]
  simp [hv]

private theorem compare_numerals {a b : Nat} (ha : a < 10 ^ 18) (hb : b < 10 ^ 18) :
    Join.compareVal (toString a) (toString b) = compare a b := by
  unfold Join.compareVal
  rw [decimal_numeral ha, decimal_numeral hb]
  simp only [Int.pow_zero, Int.mul_one]
  simp only [compare, compareOfLessAndEq, Int.ofNat_lt, Int.ofNat_inj]

/-- **The tests of a count find nothing exactly where each combination that occurs, occurs with as many objects as it
must and no more than it may.** -/
theorem counted_tests (num : ∀ i, prim "ntoa" (.n i) = some (.a (toString i))) (har : ∀ v, (k, v) ∈ P → v.length = n)
    (hjs : ∀ i ∈ js, i < n) (hj : j < n) (hc : ∀ v, (c, v) ∉ P) (few : P.length < 10 ^ 18) {bound : Nat}
    (hb : bound < 10 ^ 18) :
    ((∀ f, f ∉ Join.derive (P ++ (countRule c k n js j).derive P) (countTest c js.length .lt bound)) ↔
        ∀ v, (k, v) ∈ P → bound ≤ times P k js j (valuesAt js v)) ∧
      ((∀ f, f ∉ Join.derive (P ++ (countRule c k n js j).derive P) (countTest c js.length .gt bound)) ↔
        ∀ v, (k, v) ∈ P → times P k js j (valuesAt js v) ≤ bound) := by
  have hlen : ∀ v : List String, (valuesAt js v).length = js.length := by simp [valuesAt]
  have small : ∀ ks, times P k js j ks < 10 ^ 18 := fun ks => by
    refine Nat.lt_of_le_of_lt (Nat.le_trans (length_ddS_le _) ?_) few
    rw [List.length_map]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    simp only [ofType, List.length_map]
    exact List.length_filter_le _ _
  have found : ∀ (op : Join.Op) (f : Fact),
      f ∈ Join.derive (P ++ (countRule c k n js j).derive P) (countTest c js.length op bound) ↔
        ∃ v, (k, v) ∈ P ∧ Join.holds op (toString (times P k js j (valuesAt js v))) (toString bound) = true ∧
          f = (c, valuesAt js v ++ [toString (times P k js j (valuesAt js v))]) := by
    intro op f
    rw [mem_one (q := countTest c js.length op bound) (n := js.length + 1) rfl
      (by simp [countTest, Join.vars, List.filterMap_map, Function.comp_def]) (by simp [countTest, Join.vars])]
    have hr : ∀ v : List String, v.length = js.length + 1 →
        (countTest c js.length op bound).out.map (Join.ev (v.getD · "")) = v := by
      intro v hv
      refine Eq.trans ?_ (range_getD hv)
      simp [countTest, Function.comp_def, Join.ev]
    constructor
    · rintro ⟨w, hw, hm, hcm, rfl⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact absurd hm (hc w)
      · obtain ⟨v, hv, he⟩ := (mem_counted num har hjs hj _).mp hm
        obtain rfl := congrArg Prod.snd he
        refine ⟨v, hv, ?_, by rw [hr _ hw]; rfl⟩
        have := hcm { op, a := .var js.length, b := .val (toString bound) } (by simp [countTest])
        simpa [Join.ev, ← hlen v] using this
    · rintro ⟨v, hv, hh, rfl⟩
      refine ⟨_, by simp [hlen], List.mem_append_right _ ((mem_counted num har hjs hj _).mpr ⟨v, hv, rfl⟩), ?_, ?_⟩
      · simpa [countTest, Join.ev, ← hlen v] using hh
      · rw [hr _ (by simp [hlen])]; rfl
  have hlt : ∀ ks, Join.holds .lt (toString (times P k js j ks)) (toString bound) = true ↔ times P k js j ks < bound := by
    intro ks
    unfold Join.holds
    rw [compare_numerals (small ks) hb]
    rcases h : compare (times P k js j ks) bound with _ | _ | _ <;> simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt] <;> omega
  have hgt : ∀ ks, Join.holds .gt (toString (times P k js j ks)) (toString bound) = true ↔ bound < times P k js j ks := by
    intro ks
    unfold Join.holds
    rw [compare_numerals (small ks) hb]
    rcases h : compare (times P k js j ks) bound with _ | _ | _ <;> simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt] <;> omega
  constructor
  · simp only [found, hlt, not_exists, not_and]
    exact ⟨fun h v hv => Nat.not_lt.mp fun hl => h _ v hv hl rfl, fun h f v hv hl => absurd (h v hv) (Nat.not_le.mpr hl)⟩
  · simp only [found, hgt, not_exists, not_and]
    exact ⟨fun h v hv => Nat.not_lt.mp fun hl => h _ v hv hl rfl, fun h f v hv hl => absurd (h v hv) (Nat.not_le.mpr hl)⟩
end

/-- **A least holds exactly those who occur at least that often.** -/
theorem mem_least {P : List Fact} {k c l : String} {n : Nat} {js : List Nat} {j : Nat}
    (num : ∀ i, prim "ntoa" (.n i) = some (.a (toString i))) (har : ∀ v, (k, v) ∈ P → v.length = n)
    (hjs : ∀ i ∈ js, i < n) (hj : j < n) (hc : ∀ v, (c, v) ∉ P) (few : P.length < 10 ^ 18) {bound : Nat}
    (hb : bound < 10 ^ 18) (f : Fact) :
    f ∈ Join.derive (P ++ (countRule c k n js j).derive P) (leastRule l c js.length bound) ↔
      ∃ v, (k, v) ∈ P ∧ bound ≤ times P k js j (valuesAt js v) ∧ f = (l, valuesAt js v) := by
  have hlen : ∀ v : List String, (valuesAt js v).length = js.length := by simp [valuesAt]
  have small : ∀ ks, times P k js j ks < 10 ^ 18 := fun ks => by
    refine Nat.lt_of_le_of_lt (Nat.le_trans (length_ddS_le _) ?_) few
    rw [List.length_map]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    simp only [ofType, List.length_map]
    exact List.length_filter_le _ _
  have hge : ∀ ks, Join.holds .ge (toString (times P k js j ks)) (toString bound) = true ↔ bound ≤ times P k js j ks := by
    intro ks
    unfold Join.holds
    rw [compare_numerals (small ks) hb]
    rcases h : compare (times P k js j ks) bound with _ | _ | _ <;> simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt] <;> omega
  rw [mem_one (q := leastRule l c js.length bound) (n := js.length + 1) rfl
    (by simp only [leastRule, Join.vars, List.filterMap_map, Function.comp_def]
        intro i hi
        simp at hi
        omega) (by simp [leastRule, Join.vars])]
  have hr : ∀ (ks : List String) (x : String), ks.length = js.length →
      (leastRule l c js.length bound).out.map (Join.ev ((ks ++ [x]).getD · "")) = ks := by
    intro ks x hk
    apply List.ext_getElem (by simp [leastRule, hk])
    intro i h1 h2
    simp [leastRule, Join.ev, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, h2]
  constructor
  · rintro ⟨w, hw, hm, hcm, rfl⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (hc w)
    · obtain ⟨v, hv, he⟩ := (mem_counted num har hjs hj _).mp hm
      obtain rfl := congrArg Prod.snd he
      refine ⟨v, hv, ?_, by rw [hr _ _ (hlen v)]; rfl⟩
      have := hcm { op := .ge, a := .var js.length, b := .val (toString bound) } (by simp [leastRule])
      rw [← hge]
      simpa [Join.ev, ← hlen v] using this
  · rintro ⟨v, hv, hh, rfl⟩
    refine ⟨_, by simp [hlen], List.mem_append_right _ ((mem_counted num har hjs hj _).mpr ⟨v, hv, rfl⟩), ?_, ?_⟩
    · have := (hge _).mpr hh
      simpa [leastRule, Join.ev, ← hlen v] using this
    · rw [hr _ _ (hlen v)]; rfl

/-! ### Where there is nothing to count -/

/-- The join that rule compiles to, over the instances ik and the fact type k that is counted. -/
def nobodyRule (e ik k t kind : String) (args : List Join.Arg) : Join.JRule :=
  { head := e, out := [.val t], legs := [{ ft := ik, args := [.val t, .val kind] }, { ft := k, args, neg := true }] }

/-- **It is so of the object type exactly where there is nothing to count.** -/
theorem mem_nobody {P : List Fact} {e ik k t kind : String} {args : List Join.Arg} (f : Fact) :
    f ∈ Join.derive P (nobodyRule e ik k t kind args) ↔
      (ik, [t, kind]) ∈ P ∧ (∀ τ : Nat → String, (k, args.map (Join.ev τ)) ∉ P) ∧ f = (e, [t]) := by
  rw [mem_derive_saidFirst (said := [{ ft := ik, args := [.val t, .val kind] }])
    (denied := [{ ft := k, args, neg := true }]) ⟨rfl, by simp, by simp, by
      constructor <;> simp [nobodyRule, Join.vars]⟩]
  simp [nobodyRule, Join.ev, Join.vars]

end Core.Counts
