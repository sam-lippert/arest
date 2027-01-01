import LambdaHost.Core.Change
import LambdaHost.Core.Reach
import LambdaHost.Core.Share
import LambdaHost.Core.Until

/-! # Following a change, as a program

A change is followed by the fact types it touches. For each fact type there are a few definitions, named for it, and a
changed fact calls those of its own type by name: what is concluded from it (from), what it stands in the way of
(against), and for a conclusion in doubt, what else gives it (again). So the program asks no rule that reads no changed
fact, and what the schema holds besides has no part in the count: a definition is found by its name, not among the
others.

A population is a state ⟨database, lost, gained⟩: what the store holds, less the facts lost, with the facts gained,
which it has by their fact types too. A join starts from the facts it is given and reads each leg after them from the
state, by a role whose value is known. -/
namespace Core.Change
open Mu Algebra
open Reach (op bin each nilF)

private def those (p xs : Form) : Form := .comp (.filter p) xs
private def minus (x y : Form) : Form := .comp diffF (.pair x y)
private def join (x y : Form) : Form := bin "concat" x y
private def uniq (x : Form) : Form := op "dedup" x
private def ifAny (x f : Form) : Form := .cond (op "null" x) nilF f

/-! ## Reading a state -/

/-- Over ⟨values, database, fact type, statement⟩: the facts of the fact type that the statement answers for the
values. -/
def askF : Form :=
  .cond (op "null" (.sel 1)) nilF (.comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.sel 3)
    (.comp (.prim "sqlite:query") (Core.listF [.sel 2, .sel 4, Core.listF [Sql.listTextF (.sel 1)]])))))

/-- Facts to the function from a fact type to its facts among them, each run of neighbours of one fact type a row. -/
def byTypeF : Form :=
  ifAny (.prim "id") (op "theta:keyed" (.pair (.const (.n 1)) (each (.pair (.comp (.sel 1) (.sel 1)) (each (.sel 2) (.prim "id")))
    (op "rmap:runs" (each (.pair (.sel 1) (.prim "id")) (.prim "id"))))))

/-- A state: the database, the facts lost and the facts gained, and each of the two by fact type. A read of one fact type
finds what the change holds of it by its name, not among the facts. -/
def stateF (db lost gained : Form) : Form :=
  .comp (Core.listF [.sel 1, .sel 2, .sel 3, .comp byTypeF (.sel 2), .comp byTypeF (.sel 3)])
    (Core.listF [db, lost, gained])

/-- Over ⟨state, fact type, facts of it that the store holds⟩: those the state has not lost, and those it gained. -/
def heldF : Form :=
  let ofIt := fun (n : Nat) => ifAny (.comp (.sel n) (.sel 1)) (op "concat" (each (.sel 2)
    (bin "theta:at_key" (.sel 2) (.comp (.sel n) (.sel 1)))))
  -- over ⟨the facts, those lost of it, those gained⟩
  let kept := Form.cond (op "null" (.sel 2)) (.sel 1) (minus (.sel 1) (.sel 2))
  .comp (.cond (op "null" (.sel 3)) kept (join kept (.sel 3))) (Core.listF [.sel 3, ofIt 4, ofIt 5])

/-- Over ⟨values, state⟩: the facts of a fact type in the state that hold one of the values at a role, or all of them.
What the state gained of the fact type is there whatever its values, since the leg that reads them tells. -/
def atF (k : String) (j : Option Nat) : Form :=
  let stored := match j with
    | some j => Form.comp (.prim "change:ask")
        (Core.listF [.sel 1, .comp (.sel 1) (.sel 2), .const (.a k), .prim (Sql.roleName Sql.manyAt k (j + 1))])
    | none => .comp (.alpha (.prim "apndl")) (.comp (.prim "distl") (.pair (.const (.a k))
        (.comp (.prim "sqlite:query") (Core.listF [.comp (.sel 1) (.sel 2), .prim ("read " ++ k), nilF]))))
  .comp (.prim "change:held") (Core.listF [.sel 2, .const (.a k), stored])

/-- ⟨state, lost, gained⟩ to the state after. -/
def shiftF : Form :=
  let less := fun i j => Form.cond (op "null" j) i (minus i j)
  stateF (.comp (.sel 1) (.sel 1)) (join (.comp (.sel 2) (.sel 1)) (.sel 2))
    (join (less (.comp (.sel 3) (.sel 1)) (.sel 2)) (.sel 3))

/-! ## A join from facts it is given -/

/-- What the joins are made in: the roles whose value names one fact, and the facts of the literal relations, which no
store holds. -/
structure Setting where
  single : Std.HashSet (String × Nat) := {}
  lits : Std.HashMap String (List Fact) := {}

/-- The role to read a leg at over the variables known: one whose value names one fact, then one a known variable
fills, then one that states a value. -/
def roleOf (E : Setting) (B : List Nat) (l : Join.Leg) : Option Nat :=
  let at' := l.args.zipIdx.filterMap fun (a, i) => match a with | .var v => if B.contains v then some i else none | _ => none
  let said := l.args.zipIdx.filterMap fun (a, i) => match a with | .val _ => some i | _ => none
  ((at' ++ said).find? fun j => E.single.contains (l.ft, j)).orElse fun _ => (at' ++ said).head?

/-- The values known at a role of a leg, over the rows. -/
def valuesF (B : List Nat) (l : Join.Leg) (j : Option Nat) : Form :=
  match j.bind (l.args[·]?) with
  | some (.var v) => uniq (each (.sel (B.idxOf v + 1)) (.prim "id"))
  | some (.val c) => .const (.q [.a c])
  | none => nilF

/-- Over ⟨rows, state⟩: the rows a leg leaves, its facts read from the state. -/
def legAtF (E : Setting) (B : List Nat) (l : Join.Leg) : Form :=
  let j := roleOf E B l
  let facts := match E.lits[l.ft]? with
    | some fs => .const (popObj fs)
    | none => Form.comp (atF l.ft j) (.pair (.comp (valuesF B l j) (.sel 1)) (.sel 2))
  .pair (.comp (.sel 1) (.comp (JoinForm.legForm B l) (.pair (.sel 1) facts))) (.sel 2)

/-- Leg after leg, while a row is left. -/
def legsAtF (E : Setting) : List Nat → List Join.Leg → Form
  | _, [] => .prim "id"
  | B, l :: ls => .cond (op "null" (.sel 1)) (.prim "id")
      (.comp (legsAtF E (JoinForm.nextB B l) ls) (legAtF E B l))

/-- Over ⟨facts, state⟩: what a rule concludes with its first leg one of the facts and its other legs read from the
state. -/
def joinF (E : Setting) (q : Join.JRule) : Form :=
  match q.legs with
  | [] => nilF
  | l :: ls =>
    let B := JoinForm.nextB [] l
    match q.out.mapM (JoinForm.outF (JoinForm.legsB B ls)) with
    | none => nilF
    | some fs =>
      let first := Form.comp (.sel 1) (.comp (JoinForm.legForm [] l) (.pair (.const (.q [.q []])) (.sel 1)))
      .comp (JoinForm.outRowsF q fs (JoinForm.legsB B ls)) (.comp (.sel 1) (.comp (legsAtF E B ls)
        (.pair first (.sel 2))))

/-- What the legs after those known read of the store: each fact type with the role it is read at, counted from 1, or
whole where no value of it is known. -/
def legsAsk (E : Setting) : List Nat → List Join.Leg → List (String × Option Nat)
  | _, [] => []
  | B, l :: ls => (if E.lits.contains l.ft then [] else [(l.ft, (roleOf E B l).map (· + 1))]) ++
      legsAsk E (JoinForm.nextB B l) ls

/-- Over ⟨facts, state⟩: each inference of a rule that concludes one of the facts, as ⟨the facts its said legs read, the
rule's sentence, the fact concluded⟩: the rule read from its own consequent (heldR), its legs from the state, as a write
asks it again. A value its readings list is no fact of the store, and a denied leg reads none: both are left out. The
three are asserted together, so each is an inference of Explain's (Explain.Inference), "p, therefore q". -/
def whyF (E : Setting) (text : String) (r : Join.JRule) : Form :=
  let q := heldR r
  match q.legs with
  | [] => nilF
  | l :: ls =>
    let B := JoinForm.nextB [] l
    let Bs := JoinForm.legsB B ls
    let fact := fun (k : String) (as : List Join.Arg) =>
      (as.mapM (JoinForm.outF Bs)).map fun fs => Core.listF (.const (.a k) :: fs)
    match fact r.head r.out, ((saidOf r).filter (!E.lits.contains ·.ft)).mapM (fun s => fact s.ft s.args) with
    | some h, some ps =>
      let first := Form.comp (.sel 1) (.comp (JoinForm.legForm [] l) (.pair (.const (.q [.q []])) (.sel 1)))
      each (Core.listF [Core.listF ps, .const (.a text), h]) (.comp (JoinForm.passF Bs q.cmps)
        (.comp (.sel 1) (.comp (legsAtF E B ls) (.pair first (.sel 2)))))
    | _, _ => nilF

/-- What a join reads of the store. -/
def joinAsks (E : Setting) (q : Join.JRule) : List (String × Option Nat) :=
  match q.legs with
  | [] => []
  | l :: ls => legsAsk E (JoinForm.nextB [] l) ls

/-! ## The definitions of a fact type -/

/-- What names a fact's definitions: its fact type, and of a fact type told apart by its second value, that value too. -/
def cellF (apart : List String) (p : String) : Form :=
  let named := fun fs => op "implode" (.pair (.const (.a "")) (Core.listF fs))
  let plain := named [.const (.a p), .sel 1]
  if apart.isEmpty then plain else
    .cond (bin "member" (.sel 1) (.const (.q (apart.map .a)))) (named [.const (.a p), .sel 1, .const (.a " "), .sel 3])
      plain

/-- Over ⟨facts, more⟩: what the definitions the facts name, under p, say of them, each given its own facts. Facts come
by their types, so neighbours of one name are kept together (rmap:runs, a step for each fact, where ordering them would
take many), and only where a name comes back are its groups looked for among the others, by key where they are many. -/
def callF (apart : List String) (p : String) : Form :=
  let groups := each (.pair (.comp (.sel 1) (.sel 1)) (each (.sel 2) (.prim "id")))
    (op "rmap:runs" (each (.pair (cellF apart p) (.prim "id")) (.sel 1)))
  -- over ⟨⟨name, facts⟩, more⟩
  let one := Form.comp (.prim "apply") (.pair (.comp (.sel 1) (.sel 1)) (.pair (.comp (.sel 2) (.sel 1)) (.sel 2)))
  -- over ⟨name, groups⟩
  let mine := op "concat" (each (.comp (.sel 2) (.sel 2))
    (.comp (.filter (bin "eq" (.sel 1) (.comp (.sel 1) (.sel 2)))) (.prim "distl")))
  -- over ⟨names, groups⟩
  let scanned := Form.comp (.alpha (.pair (.sel 1) mine)) (.prim "distr")
  let looked := Form.comp (.alpha (.pair (.sel 1) (op "concat" (each (.sel 2) (.prim "theta:at_key")))))
    (bin "distr" (.sel 1) (op "theta:keyed" (.pair (.const (.n 1)) (.sel 2))))
  let gathered := Form.cond (bin "eq" (op "length" (.sel 1)) (op "length" (.sel 2))) (.sel 2)
    (.cond (bin "gt" (op "length" (.sel 2)) (.const (.n 32))) looked scanned)
  .cond (op "null" (.sel 1)) nilF (op "concat" (each one (op "distr"
    (.pair (.comp gathered (.comp (.pair (uniq (each (.sel 1) (.prim "id"))) (.prim "id")) groups)) (.sel 2)))))

/-- Over ⟨facts, state⟩: the facts it does not hold. -/
def newF (apart : List String) : Form := ifAny (.sel 1) (minus (.sel 1) (callF apart "held "))

/-- What the rules a changed fact wakes conclude, over ⟨lost, gained, stage, state⟩ of the state before: from a fact
lost, and where one gained stands in the way. -/
def doubtsF (apart : List String) : Form :=
  let more := Form.pair (.sel 3) (.sel 4)
  join (.comp (callF apart "from ") (.pair (.sel 1) more)) (.comp (callF apart "against ") (.pair (.sel 2) more))

/-- The same of the state after: from a fact gained, and where one lost stood in the way. -/
def givesF (apart : List String) : Form := .comp (doubtsF apart) (Core.listF [.sel 2, .sel 1, .sel 3, .sel 4])

/-! ## A stage

The rules of a level conclude together. What a change puts in doubt of them is followed to its end first, then what of
it still stands or is new. -/

/-- Over ⟨doubted, new ones, stage, state⟩, once. -/
def doubtF (apart : List String) : Form :=
  let more := minus (uniq (.comp (callF apart "from ") (.pair (.sel 2) (.pair (.sel 3) (.sel 4))))) (.sel 1)
  .comp (Core.listF [join (.sel 1) (.sel 5), .sel 5, .sel 3, .sel 4])
    (Core.listF [.sel 1, .sel 2, .sel 3, .sel 4, more])

/-- Over ⟨gained, new ones, stage, state⟩, once. -/
def gainF (apart : List String) : Form :=
  let now := Form.comp shiftF (Core.listF [.sel 4, nilF, .sel 1])
  let more := Form.comp (newF apart) (.pair (uniq (.comp (callF apart "from ") (.pair (.sel 1) (.sel 2)))) (.comp (.sel 2) (.sel 2)))
  .comp (Core.listF [join (.sel 1) (.sel 5), .sel 5, .sel 3, .sel 4])
    (Core.listF [.sel 1, .sel 2, .sel 3, .sel 4, .comp more (.pair (.sel 2) (.pair (.sel 3) now))])

def whileNew (f : Form) : V := form "WHILE" [(op "not" (op "null" (.sel 2))).toV, f.toV]

/-- Over ⟨stage of its folds, stage of its rules, state before, lost, gained, lost of its own⟩: ⟨lost, gained, changed⟩
once the level is settled. -/
def levelF (apart : List String) : Form :=
  let sels := fun n => (List.range n).map fun i => Form.sel (i + 1)
  -- 7: the state after
  let s1 := Form.comp shiftF (Core.listF [.sel 3, .sel 4, .sel 5])
  -- 8: the groups a change touches, before or after
  let touched := uniq (join (.comp (doubtsF apart) (Core.listF [.sel 4, .sel 5, .sel 1, .sel 3]))
    (.comp (givesF apart) (Core.listF [.sel 4, .sel 5, .sel 1, .sel 7])))
  -- 9, 10: what they fold to before and after
  let folds := fun s => ifAny (.sel 8) (.comp (callF [] "") (.pair (.sel 8) s))
  -- 11: the first doubts, 12: all of them
  let first := uniq (Core.catF [.sel 6, minus (.sel 9) (.sel 10),
    .comp (doubtsF apart) (Core.listF [.sel 4, .sel 5, .sel 2, .sel 3])])
  let doubted := ifAny (.sel 11) (.comp (.sel 1) (.comp (.prim "change:doubt") (Core.listF [.sel 11, .sel 11, .sel 2, .sel 3])))
  -- 13: the state without them
  let left := Form.comp shiftF (Core.listF [.sel 7, .sel 12, nilF])
  -- 14: what still stands or is new at once, 15: all that does
  let stands := uniq (Core.catF [minus (.sel 10) (.sel 9), .comp (callF apart "again ") (.pair (.sel 12) (.sel 13)),
    .comp (givesF apart) (Core.listF [.sel 4, .sel 5, .sel 2, .sel 13])])
  let again := Form.comp (newF apart) (.pair stands (.sel 13))
  let gained := ifAny (.sel 14) (.comp (.sel 1) (.comp (.prim "change:gain") (Core.listF [.sel 14, .sel 14, .sel 2, .sel 13])))
  let lostNow := minus (.sel 12) (.sel 15)
  let newNow := minus (.sel 15) (.sel 12)
  -- over those and ⟨16: lost of the level, 17: gained of it⟩
  .comp (Core.listF [uniq (join (minus (.sel 4) (.sel 15)) (.sel 16)), join (.sel 5) (.sel 17), join (.sel 16) (.sel 17)])
    (.comp (Core.listF (sels 15 ++ [lostNow, newNow]))
    (.comp (Core.listF (sels 14 ++ [gained])) (.comp (Core.listF (sels 13 ++ [again]))
    (.comp (Core.listF (sels 12 ++ [left])) (.comp (Core.listF (sels 11 ++ [doubted]))
    (.comp (Core.listF (sels 10 ++ [first])) (.comp (Core.listF (sels 9 ++ [folds (.sel 7)]))
    (.comp (Core.listF (sels 8 ++ [folds (.sel 3)])) (.comp (Core.listF (sels 7 ++ [touched]))
    (Core.listF (sels 6 ++ [s1])))))))))))

/-! ## The levels a change wakes -/

private def least : Form := .insert (.cond (.prim "gt") (.sel 2) (.sel 1))

/-- The levels at which facts are read, over ⟨facts⟩. -/
def wakesF (apart : List String) (facts : Form) : Form := .comp (callF apart "wakes ") (.pair facts nilF)

/-- Over ⟨state before, lost, gained, levels to settle, ⟨level, fact⟩ of each fact given and lost that rules conclude
too⟩: the same with the lowest settled, and with the levels that wakes. -/
def nextF (apart : List String) : Form :=
  let own := each (.comp (.sel 2) (.sel 1)) (those (bin "eq" (.comp (.sel 1) (.sel 1)) (.sel 2)) (bin "distr" (.sel 5) (.sel 6)))
  let twice := bin "+" (.sel 6) (.sel 6)
  -- ⟨…, 6: the level, 7: its outcome⟩
  let settled := Form.comp (levelF apart) (Core.listF [twice, bin "+" twice (.const (.n 1)), .sel 1, .sel 2, .sel 3, own])
  let later := each (.sel 1) (those (bin "gt" (.sel 1) (.sel 2)) (bin "distr" (uniq (join (.sel 4)
    (wakesF apart (.comp (.sel 3) (.sel 7))))) (.sel 6)))
  .comp (Core.listF [.sel 1, .comp (.sel 1) (.sel 7), .comp (.sel 2) (.sel 7), later, .sel 5])
    (.comp (Core.listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .sel 6, settled])
      (Core.listF [.sel 1, .sel 2, .sel 3, .sel 4, .sel 5, .comp least (.sel 4)]))

/-- Over ⟨state, lost, gained⟩ of what is given: the first state of the levels. -/
def startF (apart : List String) : Form :=
  let lost := Form.comp (callF apart "held ") (.pair (.sel 2) (.sel 1))
  let gained := Form.comp (newF apart) (.pair (.sel 3) (.sel 1))
  let own := Form.comp (callF apart "own ") (.pair (.sel 2) nilF)
  .comp (Core.listF [.sel 1, .sel 2, .sel 3, uniq (join (wakesF apart (join (.sel 2) (.sel 3))) (each (.sel 1) (.sel 4))), .sel 4])
    (.comp (Core.listF [.sel 1, .sel 2, .sel 3, own]) (Core.listF [.sel 1, lost, gained]))

/-- Over ⟨state, lost, gained⟩ of what is given: ⟨lost, gained⟩ of all that follows. -/
def followV (apart : List String) : V :=
  form "COMP" [(Form.pair (.sel 2) (.sel 3)).toV,
    form "WHILE" [(op "not" (op "null" (.sel 4))).toV, (nextF apart).toV], (startF apart).toV]

/-! ## What a change breaks -/

/-- Over ⟨state before, state after, lost, gained⟩: each constraint the change adds a violation to, named, with the
violations, and once where one sentence says several that they break alike. The joins of the constraints that read a changed fact say which, at this stage of the definitions, and of a
subset at the next one what no longer covers it. -/
def breaksF (apart : List String) (stage : Nat) : Form :=
  let found := uniq (join (.comp (givesF apart) (Core.listF [.sel 3, .sel 4, .const (.n stage), .sel 2]))
    (.comp (doubtsF apart) (Core.listF [.sel 3, .sel 4, .const (.n (stage + 1)), .sel 1])))
  uniq (.comp (callF [] "told ") (.pair found (.pair (.sel 1) (.sel 2))))

deriving instance Hashable for Join.Arg, Join.Leg, Join.Op, Join.Comp, Join.JRule, Agg.AggOp, Agg.ARule
instance : Hashable Form := ⟨fun f => hashV f.toV⟩

/-- Things under names made of what each is, so that a name stays when others are added before it. Of several that are
one and the same, each after the first has its place among them too. -/
def namedByWhat {α : Type} [Hashable α] (word : String) (xs : List α) : List (String × α) :=
  (xs.foldl (init := (({} : Std.HashMap UInt64 Nat), (#[] : Array (String × α)))) fun (seen, out) x =>
    let h := hash x
    let n := seen.getD h 0
    (seen.insert h (n + 1), out.push (word ++ hex h ++ (if n == 0 then "" else "." ++ toString n), x))).2.toList

/-- A constraint: what it is told as, the joins whose rows break it, of which rows only those that a form keeps, the
joins whose rows do not, and how its violations are told from the facts of those rows. -/
structure Check where
  name : String
  rules : List Join.JRule
  /-- whether it is asked of a change alone, its first leg of what the change takes away (Until) -/
  update : Bool := false
  only : Option Form := none
  covered : List Join.JRule := []
  tell : Form := .prim "id"
deriving Hashable

/-- A pair of rows of n values each, from the fact of both. -/
private def rowsOfF (n : Nat) : Form :=
  .pair (Core.listF ((List.range n).map fun i => .sel (i + 2))) (Core.listF ((List.range n).map fun i => .sel (n + i + 2)))

/-- Pairs of rows that differ, and how they are told: by the rows, each once. -/
private def apartF (n : Nat) : Form :=
  .filter (.comp (op "not" (.prim "eq")) (rowsOfF n))
private def tellPairs (n : Nat) : Form := .comp (.comp (.prim "dedup") (.prim "concat")) (.alpha (rowsOfF n))

/-- Two rows of an external uniqueness: the join twice, alike in all it concludes but the first value. -/
def twiceRule (x : Join.JRule) : Join.JRule :=
  let n := past x
  let same := Join.vars x.out.tail
  let other := fun a => match a with
    | Join.Arg.var i => if same.contains i then Join.Arg.var i else .var (i + n)
    | a => a
  let ls := saidOf x ++ (saidOf x).map (fun l => { l with args := l.args.map other }) ++
    negLegs x ++ (negLegs x).map fun l => { l with args := l.args.map other }
  { x with out := x.out ++ x.out.map other, legs := ls
           cmps := x.cmps ++ x.cmps.map fun c => { c with a := other c.a, b := other c.b } }

/-- The mandatory constraints on one population: the roles its instances play, and each role they must play, under the
constraint's name among the definitions and as it is told. -/
structure Owed where
  players : List (String × Nat)
  roles : List (String × String × String × Nat)
deriving Hashable

/-- Over ⟨instances, state⟩: the instances that do not play a role. -/
private def lacksF (k : String) (j : Nat) : Form := minus (.sel 1) (each (.sel (j + 2)) (atF k (some j)))

/-- Over ⟨instances, state⟩: each role an instance owes, as a fact of the constraint. -/
def Owed.owesF (o : Owed) : Form :=
  Core.catF (o.roles.map fun (h, _, k, j) => each (Core.listF [.const (.a h), .prim "id"]) (lacksF k j))

/-- Over ⟨instances, state⟩: those that are of the population. -/
def Owed.playsF (o : Owed) : Form :=
  minus (.sel 1) (minus (.sel 1) (Core.catF (o.players.map fun (f, p) => each (.sel (p + 2)) (atF f (some p)))))

/-- Over ⟨facts of what is owed, ⟨state before, state after⟩⟩: the constraint with the instances that owe a role now
and did not before. -/
def Owed.toldF (plays : String) (name k : String) (j : Nat) : Form :=
  let now := Form.comp (.prim plays) (.pair (.sel 1) (.sel 3))
  let before := Form.comp (.comp (.prim plays) (.pair (lacksF k j) (.sel 2))) (.pair (.sel 1) (.sel 2))
  .comp (.comp (ifAny (.prim "id") (Core.listF [.pair (.const (.a name)) (.prim "id")])) (minus now before))
    (Core.listF [uniq (each (.sel 2) (.sel 1)), .comp (.sel 1) (.sel 2), .comp (.sel 2) (.sel 2)])

/-- The constraints of a schema, in the order a schema lists them, but for the mandatory ones, each under a word and what
it is. Those of its tests that are among updates are asked of a change alone. -/
def checksOf (word : String) (arity : Std.HashMap String Nat) (S : CSchema) (ns : List String)
    (updates : List Join.JRule := []) : List (String × Check) :=
  let n := fun k => arity.getD k 0
  let headed := fun (h : String) => Form.alpha (.comp (.prim "apndl") (.pair (.const (.a h)) (.prim "tl")))
  let cs := (S.ucs.map fun (k, span) =>
      { name := "", rules := if (List.range (n k)).all span.contains then [] else [Reach.alikeRule k k (n k) span],
        only := some (apartF (n k)), tell := tellPairs (n k) : Check }) ++
    (S.mcs.map fun _ => { name := "", rules := [] }) ++
    (S.tests.map fun q => { name := "", rules := [q], tell := headed q.head, update := updates.contains q }) ++
    (S.xucs.map fun x => { name := "", rules := [twiceRule x], only := some (apartF x.out.length), tell := tellPairs x.out.length }) ++
    S.subs.map fun s => { name := "", rules := [s.1], covered := [s.2], tell := headed s.1.head }
  namedByWhat word ((cs.zip (ns ++ List.replicate cs.length "")).filterMap fun (c, name) =>
    if c.rules.isEmpty then none else some { c with name })

/-- The mandatory constraints of a schema, those on one population together. -/
def owedOf (word : String) (S : CSchema) (ns : List String) : List Owed := Id.run do
  let names := ns.toArray
  let mut at' : Std.HashMap (List (String × Nat)) Nat := {}
  let mut out : Array Owed := #[]
  let roles := S.mcs.zipIdx.map fun ((ps, k, j), i) => (names.getD (S.ucs.length + i) "", ps, k, j)
  for (h, name, ps, k, j) in namedByWhat word roles do
    let role := (h, name, k, j)
    match at'[ps]? with
    | some g => out := out.modify g fun o => { o with roles := o.roles ++ [role] }
    | none =>
      at' := at'.insert ps out.size
      out := out.push { players := ps, roles := [role] }
  return out.toList

/-- Over ⟨facts of a constraint's rows, ⟨state before, state after⟩⟩: the constraint with the violations the change
adds, where it adds one. Each row of a constraint that is asked of a change is one the change makes. -/
def Check.toldF (E : Setting) (h : String) (c : Check) : Form :=
  let held := fun (rs : List Join.JRule) => Core.catF (rs.map fun r => joinF E (heldR { r with head := h }))
  let broken := if c.covered.isEmpty then held c.rules else minus (held c.rules) (held c.covered)
  let at' := fun i => Form.comp broken (.pair (.sel 1) (.comp (.sel i) (.sel 2)))
  .comp (ifAny (.prim "id") (Core.listF [.pair (.const (.a c.name)) c.tell]))
    (if c.update then uniq (.sel 1) else uniq (minus (at' 2) (at' 1)))

/-! ## The definitions of a schema -/

/-- What the definitions are made from: the schema, the constraints that refuse a change and those that warn, the fact
types told apart by their second value with the values each has, every fact type with a definition, what gives a fact
besides the rules, as the join from the fact in doubt, and the roles at which a fact type names an instance to move. -/
structure Source where
  S : CSchema
  refuse : List (String × Check) := []
  warn : List (String × Check) := []
  owed : List Owed := []
  owing : List Owed := []
  apart : List (String × List String) := []
  types : List String := []
  given : List (String × Form) := []
  subjects : List (String × Nat) := []
  /-- The rules a reading says, each with its sentence. -/
  wording : List (Join.JRule × String) := []

def Source.setting (E : Source) : Setting where
  single := .ofList (E.S.ucs.filterMap fun (k, span) => match span with | [i] => some (k, i) | _ => none)
  lits := E.S.lits.foldr (fun f m => m.insert f.1 (f :: m.getD f.1 [])) {}

/-- The names of the definitions a leg's facts call. -/
def cellsOf (ix : Std.HashMap String (List String)) (l : Join.Leg) : List String :=
  match ix[l.ft]? with
  | none => [l.ft]
  | some vs => match l.args[1]? with
    | some (Join.Arg.val c) => [l.ft ++ " " ++ c]
    | _ => vs.map fun v => l.ft ++ " " ++ v

/-- The name of a group of an aggregate's, and the rule that concludes it. -/
def groupRule (a : Agg.ARule) (i : Nat) : Join.JRule :=
  { a.jr with head := "fold " ++ a.head ++ " " ++ toString i, out := a.jr.out.take a.nkey }

/-- What an aggregate folds rows to that are given as facts. -/
def ofRows (a : Agg.ARule) : Agg.ARule :=
  let vars := (List.range a.jr.out.length).map Join.Arg.var
  { a with jr := { head := a.jr.head, out := vars, legs := [{ ft := a.jr.head, args := vars }] } }

/-- Over ⟨facts, state⟩: the facts of the aggregate's groups that a leg names, read from the facts. -/
def foldF (E : Setting) (a : Agg.ARule) (seed : Join.Leg) : Form :=
  .comp (Agg.aggF (ofRows a)) (joinF E (seedR a.jr seed))

/-- Any fact of a fact type, as a leg. -/
private def anyOf (k : String) : Join.Leg := ⟨k, (List.range 8).map .var, false⟩

/-- Over ⟨facts, state⟩: ⟨the facts' values at a role, state⟩. -/
private def playersF (p : Nat) : Form := .pair (uniq (each (.sel (p + 2)) (.sel 1))) (.sel 2)

/-- What the constraints that refuse are called among the definitions, and those that warn. -/
def must : String := "must "
def ought : String := "ought "

/-- A form for each stage, over ⟨facts, ⟨stage, state⟩⟩. -/
def stagesF : List (Nat × List Form) → Form
  | [] => nilF
  | (n, fs) :: rest => .cond (bin "eq" (.comp (.sel 1) (.sel 2)) (.const (.n n)))
      (.comp (Core.catF fs) (.pair (.sel 1) (.comp (.sel 2) (.sel 2)))) (stagesF rest)

private def push {α : Type} (m : Std.HashMap String (Array α)) (k : String) (x : α) : Std.HashMap String (Array α) :=
  m.alter k fun xs => some ((xs.getD #[]).push x)

private def byStage (xs : Array (Nat × Form)) : List (Nat × List Form) :=
  let l := xs.toList
  (l.map (·.1)).eraseDups.map fun n => (n, (l.filter (·.1 == n)).map (·.2))

/-- The level at which the facts of each fact type that a rule concludes are concluded. -/
def Source.levels (D : Source) : Std.HashMap String Nat := .ofList (Core.levels D.S.lv)

/-- The level at which a fact type's facts are concluded: the first one is that of what no rule concludes. -/
def levelIn (lv : Std.HashMap String Nat) (k : String) : Nat := lv.getD k 0 + 2

/-- The aggregates, each with its place among those of its head. -/
def Source.folds (D : Source) : List (Agg.ARule × Nat) := (D.S.aggs.foldl (init := (({} : Std.HashMap String Nat), #[]))
  fun (counts, (out : Array (Agg.ARule × Nat))) a =>
    let i := counts.getD a.head 0
    (counts.insert a.head (i + 1), out.push (a, i))).2.toList

/-- Every rule whose joins a changed fact wakes, with its stage and what of its rows is kept: the rules, the groups of
the aggregates and the constraints. -/
def Source.staged (D : Source) : List (Nat × Join.JRule × Option Form) :=
  let lv := D.levels
  (D.S.rules.map fun r => (2 * levelIn lv r.head + 1, r, none)) ++
    (D.folds.map fun (a, i) => (2 * levelIn lv a.head, groupRule a i, none)) ++
    [(0, D.refuse), (2, D.warn)].flatMap fun (stage, cs) => (cs.filter (!·.2.update)).flatMap fun (h, c) =>
      c.rules.map (fun r => (stage, { r with head := h }, c.only)) ++
        c.covered.map fun r => (stage + 1, { r with head := h }, none)

/-- Every rule that a change is asked by itself, with its stage: from the leg that what the change takes away answers. -/
def Source.updates (D : Source) : List (Nat × Join.Leg × Join.JRule) :=
  [(0, D.refuse), (2, D.warn)].flatMap fun (stage, cs) => (cs.filter (·.2.update)).flatMap fun (h, c) =>
    c.rules.filterMap fun r => (Until.asked { r with head := h }).map (stage, ·)

/-- The role at which a fact type's own facts are looked up. -/
def heldAt (E : Setting) (k : String) : Nat :=
  let j := (roleOf E [0, 1, 2, 3, 4, 5, 6, 7] (anyOf k)).getD 0
  if j < 8 then j else 0

/-- What the definitions read of the store: each fact type with the role it is read at, counted from 1, or whole. -/
def Source.asks (D : Source) : List (String × Option Nat) :=
  let E := D.setting
  let woken := D.staged.flatMap fun (_, r, _) => (heldR r :: (saidOf r).map (fromLeg r) ++ fromDenied r)
  let folded := D.folds.flatMap fun (a, i) => let g := groupRule a i
    [seedR a.jr ⟨g.head, g.out, false⟩, seedR a.jr ⟨a.head, (Reach.grouped a).out, false⟩]
  let owed := (D.owed ++ D.owing).flatMap fun o => o.players ++ o.roles.map fun (_, _, k, j) => (k, j)
  let all := (woken ++ folded ++ D.updates.map (·.2.2)).flatMap (joinAsks E) ++ D.types.map (fun k => (k, some (heldAt E k + 1))) ++
    owed.map fun (k, j) => (k, some (j + 1))
  (Std.HashSet.ofList all).toList

/-- The fact types that a rule with a sentence concludes. -/
def Source.worded (D : Source) : List String := (D.wording.map (·.1.head)).eraseDups

/-- The rounds in which the inferences that facts rest on are asked for, one for each link of a chain. -/
def links : Nat := 64

/-- Over ⟨facts, state⟩: the inferences that conclude the facts, and in turn those that conclude what these rest on, each
once, down to facts that no rule with a sentence concludes: a round for each link, links at most. A round asks each rule
that concludes one of its facts once, through the roles the fact binds. -/
def whysF (apart : List String) (heads : List String) : Form :=
  let concluded := fun xs => those (bin "member" (.sel 1) (.const (.q (heads.map .a)))) xs
  -- over ⟨⟨asked, pending, found⟩, state, the round's inferences⟩
  let asked := join (.comp (.sel 1) (.sel 1)) (.comp (.sel 2) (.sel 1))
  let rest := concluded (uniq (op "concat" (each (.sel 1) (.sel 3))))
  let next := Form.pair (Core.listF [asked, .cond (op "null" rest) nilF (minus rest asked),
    join (.comp (.sel 3) (.sel 1)) (.sel 3)]) (.sel 2)
  let round := Form.comp next (Core.listF [.sel 1, .sel 2,
    .comp (callF apart "why ") (.pair (.comp (.sel 2) (.sel 1)) (.sel 2))])
  uniq (.comp (.sel 3) (.comp (.sel 1) (.comp (.iter links (.cond (op "null" (.comp (.sel 2) (.sel 1))) (.prim "id") round))
    (.pair (Core.listF [nilF, concluded (.sel 1), nilF]) (.sel 2)))))

/-! ### What each definition is formed from

The definitions of a fact type are formed from what a record of them holds and from nothing else. So where the record is
the one of the compile before, what was written then is what would be written now (Item). -/

/-- What of a setting the joins that read some fact types ask. -/
structure Asked where
  single : List (String × Nat) := []
  lits : List (String × List Fact) := []
deriving Hashable

def Asked.setting (a : Asked) : Setting := { single := .ofList a.single, lits := .ofList a.lits }

/-- What a setting says of some fact types, given the roles of each whose value names one fact. -/
def Setting.of (E : Setting) (single : Std.HashMap String (List Nat)) (fts : List String) : Asked :=
  let fts := (Std.HashSet.ofList fts).toList
  { single := fts.flatMap fun k => (single.getD k []).map (k, ·), lits := fts.filterMap fun k => (E.lits[k]?).map (k, ·) }

/-- A join asks a setting of nothing but the fact types of its legs: two that say the same of these make one form. -/
theorem joinF_agree {E E' : Setting} {q : Join.JRule} (one : ∀ l ∈ q.legs, ∀ i,
    E.single.contains (l.ft, i) = E'.single.contains (l.ft, i)) (lits : ∀ l ∈ q.legs, E.lits[l.ft]? = E'.lits[l.ft]?) :
    joinF E q = joinF E' q := by
  have legs : ∀ (ls : List Join.Leg) (B : List Nat), (∀ l ∈ ls, l ∈ q.legs) → legsAtF E B ls = legsAtF E' B ls := by
    intro ls
    induction ls with
    | nil => intros; rfl
    | cons l ls ih =>
      intro B sub
      have role : roleOf E B l = roleOf E' B l := by
        simp only [roleOf, one l (sub l List.mem_cons_self)]
      simp only [legsAtF, legAtF, role, lits l (sub l List.mem_cons_self),
        ih _ fun x hx => sub x (List.mem_cons_of_mem _ hx)]
  unfold joinF
  split
  · rfl
  · rename_i l ls h
    simp only [legs ls _ fun x hx => h ▸ List.mem_cons_of_mem _ hx]

/-- A part of a definition. -/
inductive Part where
  /-- a join from the facts given, and of its rows those that a form keeps -/
  | joins (q : Join.JRule) (only : Option Form)
  /-- the groups of an aggregate that the facts given name, as its conclusions -/
  | groups (a : Agg.ARule) (head : Join.Leg)
  /-- what gives a fact besides the rules -/
  | given (f : Form)
  /-- the roles that the players of a role owe, by the definition that says it -/
  | owes (name : String) (p : Nat)
  /-- the players of a role that play it no more, as facts of a constraint -/
  | lacks (h k : String) (j : Nat)
deriving Hashable

/-- The fact types whose facts a part reads from the state. -/
def Part.reads : Part → List String
  | .joins q _ => q.legs.map (·.ft)
  | .groups a head => (seedR a.jr head).legs.map (·.ft)
  | _ => []

def Part.form (E : Setting) : Part → Form
  | .joins q only => match only with | some o => Form.comp o (joinF E q) | none => joinF E q
  | .groups a head => .comp (.comp diffF (.pair (.sel 1) (.comp diffF (.pair (.sel 1) (.sel 2)))))
      (.pair (.sel 1) (foldF E a head))
  | .given f => f
  | .owes name p => .comp (.prim name) (playersF p)
  | .lacks h k j => .comp (each (Core.listF [.const (.a h), .prim "id"]) (lacksF k j)) (playersF j)

/-- The definitions that are formed together, with all that they are formed from. -/
inductive Item where
  /-- those of a fact type, or of one value of it: the parts that wait for a fact of it at each stage, those that wait for
  the lack of one, what gives a fact again, the rules with a sentence that conclude it where there are any, the level its
  facts are concluded at where rules do, the roles that name an instance to move, and the role its facts are found by -/
  | cell (name type : String) (said denied : List (Nat × Part)) (again : List Part)
      (why : Option (List (Join.JRule × String))) (own : Option Nat) (subjects : List Nat) (held : Nat) (asked : Asked)
  /-- how a constraint is told -/
  | told (name : String) (c : Check) (asked : Asked)
  /-- the groups of an aggregate -/
  | folds (name : String) (a : Agg.ARule) (seed : Join.Leg) (asked : Asked)
  /-- what the mandatory constraints on one population owe, and how each is told -/
  | owed (owes plays : String) (o : Owed)
deriving Hashable

def Item.definitions : Item → List (String × (Unit → V))
  | .cell c k said denied again why own subjects held asked =>
    let E := asked.setting
    let wakes := (((said.map (·.1) ++ denied.map (·.1)).filter (4 ≤ ·)).map (· / 2)).eraseDups
    let staged := fun (ps : List (Nat × Part)) => (stagesF (byStage (ps.map fun (n, p) => (n, p.form E)).toArray)).toV
    [("from " ++ c, fun (_ : Unit) => staged said), ("against " ++ c, fun (_ : Unit) => staged denied),
     ("again " ++ c, fun (_ : Unit) => (Core.catF (again.map (·.form E))).toV)] ++
    (why.toList.map fun rs => ("why " ++ c, fun (_ : Unit) => (uniq (Core.catF (rs.map fun (r, text) => whyF E text r))).toV)) ++
    [("wakes " ++ c, fun (_ : Unit) => (Form.const (.q (wakes.map .n))).toV),
     ("own " ++ c, fun (_ : Unit) => (match own with
       | some n => each (.pair (.const (.n n)) (.prim "id")) (.sel 1)
       | none => nilF).toV),
     ("subject " ++ c, fun (_ : Unit) => (uniq (Core.catF (subjects.map fun i => each (.sel (i + 1)) (.sel 1)))).toV),
     ("held " ++ c, fun (_ : Unit) => (Form.comp (.comp diffF (.pair (.sel 1) diffF))
      (.pair (.sel 1) (.comp (atF k (some held)) (.pair (uniq (each (.sel (held + 2)) (.sel 1))) (.sel 2))))).toV)]
  | .told h c asked => [("told " ++ h, fun (_ : Unit) => (c.toldF asked.setting h).toV)]
  | .folds name a seed asked => [(name, fun (_ : Unit) => (foldF asked.setting a seed).toV)]
  | .owed owes plays o => [(owes, fun (_ : Unit) => o.owesF.toV), (plays, fun (_ : Unit) => o.playsF.toV)] ++
      o.roles.map fun (h, name, k, j) => ("told " ++ h, fun (_ : Unit) => (Owed.toldF plays name k j).toV)

/-- What the definitions of the schema's fact types are formed from. The stages 0 and 1 are those of the constraints that
refuse, 2 and 3 those of the ones that warn, and from 4 each level has one for its folds and one for its rules. -/
def Source.items (D : Source) : List Item := Id.run do
  let E := D.setting
  let single := D.S.ucs.foldr (fun (k, span) (m : Std.HashMap String (List Nat)) => match span with
    | [i] => m.insert k (i :: m.getD k [])
    | _ => m) {}
  let asked := E.of single
  let lv := D.levels
  let ix := Std.HashMap.ofList D.apart
  let mut said : Std.HashMap String (Array (Nat × Part)) := {}
  let mut denied : Std.HashMap String (Array (Nat × Part)) := {}
  let mut again : Std.HashMap String (Array Part) := {}
  let mut out : Array Item := #[]
  for (a, i) in D.folds do
    let g := groupRule a i
    let seed : Join.Leg := ⟨g.head, g.out, false⟩
    out := out.push (.folds g.head a seed (asked (Part.groups a seed).reads))
    let head : Join.Leg := ⟨a.head, (Reach.grouped a).out, false⟩
    for c in cellsOf ix head do again := push again c (.groups a head)
  for (stage, word, cs, owed) in [(0, must, D.refuse, D.owed), (2, ought, D.warn, D.owing)] do
    for (h, c) in cs do out := out.push (.told h c (asked ((c.rules ++ c.covered).flatMap fun r => (heldR r).legs.map (·.ft))))
    for (g, o) in namedByWhat word owed do
      out := out.push (.owed ("owes " ++ g) ("plays " ++ g) o)
      for (f, p) in o.players do
        for c in cellsOf ix (anyOf f) do said := push said c (stage, .owes ("owes " ++ g) p)
      for (h, _, k, j) in o.roles do
        for c in cellsOf ix (anyOf k) do denied := push denied c (stage, .lacks h k j)
  for r in D.S.rules do
    for c in cellsOf ix ⟨r.head, r.out, false⟩ do again := push again c (.joins (heldR r) none)
  for (h, f) in D.given do again := push again h (.given f)
  let worded := D.wording.foldl (fun (m : Std.HashMap String (List (Join.JRule × String))) x =>
    m.insert x.1.head (x :: m.getD x.1.head [])) {}
  let mut why : Std.HashMap String (Array (Join.JRule × String)) := {}
  for r in D.S.rules do
    if let some (_, text) := (worded.getD r.head []).find? (·.1 == r) then
      for c in cellsOf ix ⟨r.head, r.out, false⟩ do why := push why c (r, text)
  for (n, r, only) in D.staged do
    if Join.safeB { r with legs := saidOf r } then
      for l in saidOf r do
        unless E.lits.contains l.ft do
          for c in cellsOf ix l do said := push said c (n, .joins (fromLeg r l) only)
    for (l, q) in (negLegs r).zip (fromDenied r) do
      unless E.lits.contains l.ft do
        for c in cellsOf ix l do denied := push denied c (n, .joins q only)
  for (n, l, q) in D.updates do
    for c in cellsOf ix l do denied := push denied c (n, .joins q none)
  let cells := D.types.flatMap fun k => match ix[k]? with
    | some vs => vs.map fun v => (k, k ++ " " ++ v)
    | none => [(k, k)]
  let heads := Std.HashSet.ofList (ruleHeads D.S.lv)
  let subjects := D.subjects.foldr (fun (k, i) (m : Std.HashMap String (List Nat)) => m.insert k (i :: m.getD k [])) {}
  for (k, c) in cells do
    let (s, d, a) := ((said.getD c #[]).toList, (denied.getD c #[]).toList, (again.getD c #[]).toList)
    let whys := if worded.contains k then some (why.getD c #[]).toList else none
    out := out.push (.cell c k s d a whys (if heads.contains k then some (levelIn lv k) else none)
      ((subjects.getD k []).eraseDups) (heldAt E k) (asked ((s ++ d).flatMap (·.2.reads) ++ a.flatMap (·.reads) ++
        (whys.getD []).flatMap fun (r, _) => (heldR r).legs.map (·.ft))))
  return out.toList

/-- The definitions that follow a change through those of its fact types. -/
def Source.following (D : Source) : List (String × (Unit → V)) :=
  let apart := D.apart.map (·.1)
  [("change:ask", fun _ => askF.toV), ("change:held", fun _ => heldF.toV), ("change:doubt", fun _ => whileNew (doubtF apart)),
    ("change:gain", fun _ => whileNew (gainF apart)),
    ("change:follow", fun _ => followV apart), ("change:breaks", fun _ => (breaksF apart 0).toV),
    ("change:why", fun _ => (whysF apart D.worded).toV),
    ("change:warns", fun _ => (breaksF apart 2).toV)]

/-- Every definition of the schema's fact types. -/
def Source.definitions (D : Source) : List (String × (Unit → V)) := D.items.flatMap Item.definitions ++ D.following

end Core.Change
