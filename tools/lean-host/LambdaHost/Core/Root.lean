import LambdaHost.Core.Bridge
import LambdaHost.Core.Fixpoint
import LambdaHost.Core.Close
import Std.Data.String.ToNat
/-
A SCHEMA IS FACTS. A schema is itself a population, of the metaschema's fact types: each uniqueness constraint,
mandatory constraint, rule, membership test, external uniqueness constraint and aggregate is facts, and so is each
literal fact it states (describeC). An aggregate is its join, as an external uniqueness constraint's is, and a fact of
the fold it applies, the positions it groups by and the position it folds (aggFolds). It is held
apart from the population the app runs over, as the store's schema cells are from its business cells, so its facts need
not be binary and its fact type names do not meet the app's. A schema population is read by readC?: it is accepted where
it holds facts of the metaschema's fact types only, each fact type holding the facts the description of the schema read
off it holds, in any order, that schema is well formed, each membership test's said legs bind every variable its
consequent or a comparison reads (JoinsWF), and its rules and aggregates are stratified, an aggregate standing as a
rule that denies each leg of its join (CSchema.lv; Core.Strata: stratB); it is refused otherwise: a fact the reading
would drop, merge or misread (a span with no constraint, two constraints under one name, a position that is no numeral)
is a refusal, not a different schema, and so is a test a variable of whose consequent or comparisons no said leg binds,
and a schema whose rules and aggregates are not stratified, some rule denying or some aggregate folding a fact type it
depends on. A join's legs are facts in no order: its said legs
are read first, then its denied ones (Join.saidFirst), the order in which a denied leg reads what the said legs bind,
and a test answers the same bindings whatever the order of its said legs and of its denied legs (Core.Families:
derive_perm). Every well-formed schema whose joins list their said legs first, whose tests' said legs bind what they
read, and whose rules and aggregates are stratified is read back from its own description (readC?_describeC).

The app is what an accepted schema population compiles to (its create is createWV of what was read, adding each
stratum's aggregates' facts by Backus's insert and closing its rules by lambda's WHILE), as lambda objects run by
lambda's own mu over lambda/base's definitions: nothing of it is given but facts, since its schema is read off them and
its command is compiled from what was read. What that app is, the paper's results, is stated and proved in Core.App.

Each element of the schema is named by its index among its kind, written as a numeral (Nat.repr), and every fact about
it leads with that name, except a literal fact, which leads with its fact type (litFacts); positions are numerals too. A
fact type of the metaschema holds the facts of one kind only, so reading a kind is reading its fact types in the order
written.
-/
namespace Core
open Mu Algebra

/-! ## The metaschema's fact types for a schema -/

def ucOverFT := "UniquenessIsOverFactType"
def ucSpansPos := "UniquenessSpansPosition"
def mcOverRole := "MandatoryIsOverRole"
def mcCoversRole := "MandatoryCoversRole"
def ruleDerives := "RuleDerivesFactType"
def ruleLeg := "RuleHasLeg"
def ruleCmp := "RuleComparesValues"
def testOverFT := "MembershipTestIsOverFactType"
def testLeg := "MembershipTestHasLeg"
def testCmp := "MembershipTestComparesValues"
def litStated := "SchemaStatesFact"
def xucOver := "ExternalUniquenessIsOverJoin"
def xucLeg := "ExternalUniquenessHasLeg"
def xucCmp := "ExternalUniquenessComparesValues"
def aggOver := "AggregateIsOverJoin"
def aggLeg := "AggregateHasLeg"
def aggCmp := "AggregateComparesValues"
def aggFolds := "AggregateFolds"
def subOver := "SubsetArgumentIsOverJoin"
def subLeg := "SubsetArgumentHasLeg"
def subCmp := "SubsetArgumentComparesValues"
def supOver := "SupersetArgumentIsOverJoin"
def supLeg := "SupersetArgumentHasLeg"
def supCmp := "SupersetArgumentComparesValues"

/-- A numeral read back as a number. -/
def numeral (s : String) : Nat := s.toNat?.getD 0

theorem numeral_repr (k : Nat) : numeral (Nat.repr k) = k := by simp [numeral, Nat.toNat?_repr]

/-- A uniqueness constraint as facts: the fact type it is over, then each position it spans. -/
def ucFacts (i : Nat) (u : String × List Nat) : List Fact :=
  (ucOverFT, [Nat.repr i, u.1]) :: u.2.map fun k => (ucSpansPos, [Nat.repr i, Nat.repr k])

/-- A mandatory constraint as facts: the role it is over, then each role whose players it covers. -/
def mcFacts (i : Nat) (m : List (String × Nat) × String × Nat) : List Fact :=
  (mcOverRole, [Nat.repr i, m.2.1, Nat.repr m.2.2]) ::
    m.1.map fun fp => (mcCoversRole, [Nat.repr i, fp.1, Nat.repr fp.2])

/-- A rule's argument as two cells: a variable's number, or a value. -/
def argCells : Join.Arg → List String
  | .var i => ["var", Nat.repr i]
  | .val c => ["val", c]

/-- Arguments read back from their cells. -/
def readArgs : List String → List Join.Arg
  | t :: x :: rest => (if t = "var" then .var (numeral x) else .val x) :: readArgs rest
  | _ => []

theorem readArgs_cells : ∀ as : List Join.Arg, readArgs (as.flatMap argCells) = as
  | [] => rfl
  | .var i :: as => by simp [argCells, readArgs, numeral_repr, readArgs_cells as]
  | .val c :: as => by simp [argCells, readArgs, readArgs_cells as]

def opTag : Join.Op → String
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="
  | .eq => "="
  | .ne => "<>"
  | .same => "same"
  | .other => "other"
  | .typed => "typed"
  | .untyped => "untyped"

def opOf (s : String) : Join.Op :=
  if s = "<=" then .le else if s = ">" then .gt else if s = ">=" then .ge else if s = "=" then .eq else
    if s = "<>" then .ne else if s = "same" then .same else if s = "other" then .other else
    if s = "typed" then .typed else if s = "untyped" then .untyped else .lt

theorem readOp_tag (o : Join.Op) : opOf (opTag o) = o := by cases o <;> decide

def negTag (b : Bool) : String := if b then "T" else "F"

theorem negTag_read (b : Bool) : (negTag b == "T") = b := by cases b <;> decide

/-- A join as facts of three fact types: its consequent's fact type and arguments, then each leg (its fact type, whether
it is denied, its arguments), then each comparison (its operator and its two arguments). -/
def joinFacts (over leg cmp : String) (i : Nat) (r : Join.JRule) : List Fact :=
  (over, Nat.repr i :: r.head :: r.out.flatMap argCells) ::
    ((r.legs.map fun l => (leg, Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells)) ++
      r.cmps.map fun c => (cmp, Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b)))

/-- A rule as facts: the fact type it derives and its consequent's arguments, its legs and its comparisons. -/
def ruleFacts (i : Nat) (r : Join.JRule) : List Fact := joinFacts ruleDerives ruleLeg ruleCmp i r

/-- A membership test as facts: the fact type it constrains and the binding it answers, its legs and its comparisons. -/
def testFacts (i : Nat) (q : Join.JRule) : List Fact := joinFacts testOverFT testLeg testCmp i q

/-- A literal fact the schema states, as a fact: its fact type, then its values. -/
def litFacts (f : Fact) : List Fact := [(litStated, f.1 :: f.2)]

/-- An external uniqueness constraint as facts: the name of its join's rows and their arguments, its legs and its
comparisons. -/
def xucFacts (i : Nat) (x : Join.JRule) : List Fact := joinFacts xucOver xucLeg xucCmp i x

/-- An aggregate's join as facts: the fact type the aggregate derives and its consequent's arguments, its legs and its
comparisons. -/
def aggJoinFacts (i : Nat) (x : Join.JRule) : List Fact := joinFacts aggOver aggLeg aggCmp i x

/-- An aggregate's fold as a cell: its name, or a calculated value's function after a mark no name holds. -/
def aggTag : Agg.AggOp → String
  | .count => "count"
  | .sum => "sum"
  | .avg => "avg"
  | .max => "max"
  | .min => "min"
  | .calc f => String.ofList ('=' :: f.toList)

def aggOpOf (s : String) : Agg.AggOp :=
  match s.toList with
  | '=' :: f => .calc (String.ofList f)
  | _ => if s = "sum" then .sum else if s = "avg" then .avg else if s = "max" then .max else if s = "min" then .min else .count

theorem aggOpOf_tag (o : Agg.AggOp) : aggOpOf (aggTag o) = o := by
  cases o with
  | «calc» f => simp [aggOpOf, aggTag]
  | _ => decide

/-- What an aggregate folds, as cells: its key's width, where the fold's answer stands, and the fold. -/
def aggRow (a : Agg.ARule) : List String := [Nat.repr a.nkey, Nat.repr a.pos, aggTag a.op]

/-- An aggregate's fold as a fact: its name, then aggRow. -/
def aggFoldFacts (i : Nat) (a : Agg.ARule) : List Fact := [(aggFolds, Nat.repr i :: aggRow a)]

/-- A join subset's first join, its subset argument, as facts: the name of its bindings and their arguments, its legs
and its comparisons. -/
def subFacts (i : Nat) (x : Join.JRule) : List Fact := joinFacts subOver subLeg subCmp i x

/-- A join subset's second join, its superset argument, as facts. -/
def supFacts (i : Nat) (x : Join.JRule) : List Fact := joinFacts supOver supLeg supCmp i x

/-- A schema as facts. -/
def describeC (S : CSchema) : List Fact :=
  (S.ucs.zipIdx.flatMap fun (u, i) => ucFacts i u) ++ (S.mcs.zipIdx.flatMap fun (m, i) => mcFacts i m) ++
    (S.rules.zipIdx.flatMap fun (ru, i) => ruleFacts i ru) ++ (S.tests.zipIdx.flatMap fun (q, i) => testFacts i q) ++
      S.lits.flatMap litFacts ++ (S.xucs.zipIdx.flatMap fun (x, i) => xucFacts i x) ++
        ((S.aggs.map (·.jr)).zipIdx.flatMap fun (x, i) => aggJoinFacts i x) ++
          (S.aggs.zipIdx.flatMap fun (a, i) => aggFoldFacts i a) ++
            ((S.subs.map (·.1)).zipIdx.flatMap fun (x, i) => subFacts i x) ++
              (S.subs.map (·.2)).zipIdx.flatMap fun (x, i) => supFacts i x

/-- The facts of a fact type that lead with one name. -/
def about (P : List Fact) (ft : String) (id : String) : List (List String) := (ofType P ft).filter (·.head? == some id)

/-- Joins read off facts of three fact types: one for each fact of the first, with the legs that lead with its name, the
said ones first (Join.saidFirst), and the comparisons that lead with it. -/
def readJoins (over leg cmp : String) (P : List Fact) : List Join.JRule :=
  (ofType P over).map fun row =>
    { head := row.getD 1 "", out := readArgs (row.drop 2),
      legs := Join.saidFirst ((about P leg (row.getD 0 "")).map fun lr =>
        { ft := lr.getD 1 "", neg := lr.getD 2 "" == "T", args := readArgs (lr.drop 3) }),
      cmps := (about P cmp (row.getD 0 "")).map fun cr =>
        { op := opOf (cr.getD 1 ""), a := (readArgs (cr.drop 2)).headD (.val ""),
          b := (readArgs (cr.drop 2)).getD 1 (.val "") } }

/-- An aggregate read off its join and what it folds: named by the fact type its join derives. -/
def aggOfRow (jr : Join.JRule) (row : List String) : Agg.ARule :=
  { head := jr.head, jr := jr, nkey := numeral (row.getD 0 ""), pos := numeral (row.getD 1 ""),
    op := aggOpOf (row.getD 2 "") }

/-- A schema read off facts. -/
def readC (P : List Fact) : CSchema where
  ucs := (ofType P ucOverFT).map fun row =>
    (row.getD 1 "", (about P ucSpansPos (row.getD 0 "")).map fun r => numeral (r.getD 1 ""))
  mcs := (ofType P mcOverRole).map fun row =>
    ((about P mcCoversRole (row.getD 0 "")).map (fun r => (r.getD 1 "", numeral (r.getD 2 ""))),
      row.getD 1 "", numeral (row.getD 2 ""))
  rules := readJoins ruleDerives ruleLeg ruleCmp P
  tests := readJoins testOverFT testLeg testCmp P
  lits := (ofType P litStated).map fun row => (row.headD "", row.tail)
  xucs := readJoins xucOver xucLeg xucCmp P
  aggs := List.zipWith aggOfRow (readJoins aggOver aggLeg aggCmp P) ((ofType P aggFolds).map (·.drop 1))
  subs := (readJoins subOver subLeg subCmp P).zip (readJoins supOver supLeg supCmp P)

/-! ## Reading back what was described -/

/-- A fact type's facts in two populations appended: the first's, then the second's. -/
private theorem ofType_flatMap {α : Type} (L : List α) (g : α → List Fact) (ft : String) :
    ofType (L.flatMap g) ft = L.flatMap fun a => ofType (g a) ft := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, ofType_append, ih]

/-- Rows that lead with their element's name: those that lead with one element's name are that element's. -/
private theorem filter_tagged {α : Type} (t : α → Nat → List (List String))
    (ht : ∀ a i r, r ∈ t a i → r.head? = some (Nat.repr i)) :
    ∀ (L : List α) (n : Nat) (a : α) (i : Nat), (a, i) ∈ L.zipIdx n →
      ((L.zipIdx n).flatMap fun (b, i') => t b i').filter (·.head? == some (Nat.repr i)) = t a i
  | [], _, _, _, hm => by simp at hm
  | x :: L, n, a, i, hm => by
    simp only [List.zipIdx_cons, List.flatMap_cons, List.filter_append]
    have hnone : ∀ m, i < m → ((L.zipIdx m).flatMap fun (b, i') => t b i').filter (·.head? == some (Nat.repr i)) =
        [] := by
      intro m hm'
      rw [List.filter_eq_nil_iff]
      intro r hr
      simp only [List.mem_flatMap] at hr
      obtain ⟨⟨b, i'⟩, hbi, hr⟩ := hr
      have hi : m ≤ i' := (List.mem_zipIdx hbi).1
      rw [ht b i' r hr, beq_iff_eq, Option.some.injEq]
      intro he; have := Nat.repr_injective he; omega
    rw [List.zipIdx_cons, List.mem_cons] at hm
    rcases hm with he | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [hnone (i + 1) (by omega), List.append_nil, List.filter_eq_self.mpr (fun r hr => by simp [ht a i r hr])]
    · have hi : n + 1 ≤ i := (List.mem_zipIdx hm).1
      have hfirst : (t x n).filter (·.head? == some (Nat.repr i)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        rw [ht x n r hr, beq_iff_eq, Option.some.injEq]
        intro he; have := Nat.repr_injective he; omega
      rw [hfirst, List.nil_append, filter_tagged t ht L (n + 1) a i hm]

/-- A map over a kind's elements with their names that reads each element alone is a map over the elements. -/
private theorem map_zipIdx_of {α β : Type} (L : List α) (h : α × Nat → β) (f : α → β)
    (hf : ∀ p ∈ L.zipIdx, h p = f p.1) : L.zipIdx.map h = L.map f := by
  rw [List.map_congr_left hf, ← Function.comp_def f Prod.fst, ← List.map_map, List.zipIdx_map_fst]

private theorem flatMap_nil' {α β : Type} (l : List α) : l.flatMap (fun _ => ([] : List β)) = [] := by
  induction l <;> simp_all

private theorem filter_false' {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all

private theorem filter_true' {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp_all

section names
attribute [local simp] ucOverFT ucSpansPos mcOverRole mcCoversRole ruleDerives ruleLeg ruleCmp testOverFT testLeg
  testCmp litStated xucOver xucLeg xucCmp aggOver aggLeg aggCmp aggFolds subOver subLeg subCmp supOver supLeg supCmp
  ucFacts mcFacts joinFacts ruleFacts testFacts litFacts xucFacts aggJoinFacts aggFoldFacts subFacts supFacts
  List.filter_map Function.comp_def List.filter_cons filter_false' filter_true' flatMap_nil'

/-- The description's facts of one fact type, element by element. -/
theorem ofType_describeC (S : CSchema) (ft : String) : ofType (describeC S) ft =
    (S.ucs.zipIdx.flatMap fun (u, i) => ofType (ucFacts i u) ft) ++
      (S.mcs.zipIdx.flatMap fun (m, i) => ofType (mcFacts i m) ft) ++
        (S.rules.zipIdx.flatMap fun (ru, i) => ofType (ruleFacts i ru) ft) ++
          (S.tests.zipIdx.flatMap fun (q, i) => ofType (testFacts i q) ft) ++
            (S.lits.flatMap fun f => ofType (litFacts f) ft) ++
              (S.xucs.zipIdx.flatMap fun (x, i) => ofType (xucFacts i x) ft) ++
                ((S.aggs.map (·.jr)).zipIdx.flatMap fun (x, i) => ofType (aggJoinFacts i x) ft) ++
                  (S.aggs.zipIdx.flatMap fun (a, i) => ofType (aggFoldFacts i a) ft) ++
                    ((S.subs.map (·.1)).zipIdx.flatMap fun (x, i) => ofType (subFacts i x) ft) ++
                      (S.subs.map (·.2)).zipIdx.flatMap fun (x, i) => ofType (supFacts i x) ft := by
  simp only [describeC, ofType_append, ofType_flatMap]

theorem ofType_ucOverFT (S : CSchema) :
    ofType (describeC S) ucOverFT = S.ucs.zipIdx.flatMap fun (u, i) => [[Nat.repr i, u.1]] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_ucSpansPos (S : CSchema) :
    ofType (describeC S) ucSpansPos =
      S.ucs.zipIdx.flatMap fun (u, i) => u.2.map fun k => [Nat.repr i, Nat.repr k] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_mcOverRole (S : CSchema) :
    ofType (describeC S) mcOverRole = S.mcs.zipIdx.flatMap fun (m, i) => [[Nat.repr i, m.2.1, Nat.repr m.2.2]] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_mcCoversRole (S : CSchema) :
    ofType (describeC S) mcCoversRole =
      S.mcs.zipIdx.flatMap fun (m, i) => m.1.map fun fp => [Nat.repr i, fp.1, Nat.repr fp.2] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_ruleDerives (S : CSchema) :
    ofType (describeC S) ruleDerives =
      S.rules.zipIdx.flatMap fun (r, i) => [Nat.repr i :: r.head :: r.out.flatMap argCells] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_ruleLeg (S : CSchema) :
    ofType (describeC S) ruleLeg =
      S.rules.zipIdx.flatMap fun (r, i) =>
        r.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_ruleCmp (S : CSchema) :
    ofType (describeC S) ruleCmp =
      S.rules.zipIdx.flatMap fun (r, i) =>
        r.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_testOverFT (S : CSchema) :
    ofType (describeC S) testOverFT =
      S.tests.zipIdx.flatMap fun (q, i) => [Nat.repr i :: q.head :: q.out.flatMap argCells] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_testLeg (S : CSchema) :
    ofType (describeC S) testLeg =
      S.tests.zipIdx.flatMap fun (q, i) =>
        q.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_testCmp (S : CSchema) :
    ofType (describeC S) testCmp =
      S.tests.zipIdx.flatMap fun (q, i) =>
        q.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_xucOver (S : CSchema) :
    ofType (describeC S) xucOver =
      S.xucs.zipIdx.flatMap fun (x, i) => [Nat.repr i :: x.head :: x.out.flatMap argCells] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_xucLeg (S : CSchema) :
    ofType (describeC S) xucLeg =
      S.xucs.zipIdx.flatMap fun (x, i) =>
        x.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_xucCmp (S : CSchema) :
    ofType (describeC S) xucCmp =
      S.xucs.zipIdx.flatMap fun (x, i) =>
        x.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_subOver (S : CSchema) :
    ofType (describeC S) subOver =
      (S.subs.map (·.1)).zipIdx.flatMap fun (x, i) => [Nat.repr i :: x.head :: x.out.flatMap argCells] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_subLeg (S : CSchema) :
    ofType (describeC S) subLeg =
      (S.subs.map (·.1)).zipIdx.flatMap fun (x, i) =>
        x.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_subCmp (S : CSchema) :
    ofType (describeC S) subCmp =
      (S.subs.map (·.1)).zipIdx.flatMap fun (x, i) =>
        x.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_supOver (S : CSchema) :
    ofType (describeC S) supOver =
      (S.subs.map (·.2)).zipIdx.flatMap fun (x, i) => [Nat.repr i :: x.head :: x.out.flatMap argCells] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_supLeg (S : CSchema) :
    ofType (describeC S) supLeg =
      (S.subs.map (·.2)).zipIdx.flatMap fun (x, i) =>
        x.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_supCmp (S : CSchema) :
    ofType (describeC S) supCmp =
      (S.subs.map (·.2)).zipIdx.flatMap fun (x, i) =>
        x.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_aggOver (S : CSchema) :
    ofType (describeC S) aggOver =
      (S.aggs.map (·.jr)).zipIdx.flatMap fun (x, i) => [Nat.repr i :: x.head :: x.out.flatMap argCells] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_aggLeg (S : CSchema) :
    ofType (describeC S) aggLeg =
      (S.aggs.map (·.jr)).zipIdx.flatMap fun (x, i) =>
        x.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_aggCmp (S : CSchema) :
    ofType (describeC S) aggCmp =
      (S.aggs.map (·.jr)).zipIdx.flatMap fun (x, i) =>
        x.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_aggFolds (S : CSchema) :
    ofType (describeC S) aggFolds = S.aggs.zipIdx.flatMap fun (a, i) => [Nat.repr i :: aggRow a] := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_litStated (S : CSchema) :
    ofType (describeC S) litStated = S.lits.map fun f => f.1 :: f.2 := by
  rw [ofType_describeC]; simp [ofType]
  induction S.lits with
  | nil => rfl
  | cons f fs ih => simp [ih]

end names

private theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l <;> simp_all

/-- Joins read off facts of three fact types that hold the description of a list whose joins list their said legs first:
the list. -/
theorem readJoins_of (over leg cmp : String) (P : List Fact) (rs : List Join.JRule)
    (hr : ofType P over = rs.zipIdx.flatMap fun (r, i) => [Nat.repr i :: r.head :: r.out.flatMap argCells])
    (hl : ofType P leg = rs.zipIdx.flatMap fun (r, i) =>
      r.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells)
    (hk : ofType P cmp = rs.zipIdx.flatMap fun (r, i) =>
      r.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b))
    (hs : ∀ r ∈ rs, Join.saidFirst r.legs = r.legs) :
    readJoins over leg cmp P = rs := by
  simp only [readJoins, about, hr, hl, hk, flatMap_single, List.map_map]
  refine (map_zipIdx_of rs _ id ?_).trans (List.map_id _)
  rintro ⟨r, i⟩ hp
  rw [Function.comp_apply]
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
  rw [filter_tagged (fun r i => r.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells)
    (fun _ _ _ hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) rs 0 r i hp,
    filter_tagged (fun r i => r.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b))
    (fun _ _ _ hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) rs 0 r i hp]
  obtain ⟨head, out, legs, cmps⟩ := r
  have hsr : Join.saidFirst legs = legs := hs _ (List.fst_mem_of_mem_zipIdx hp)
  simp only [List.map_map, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons,
    List.drop_zero, readArgs_cells, negTag_read, readOp_tag, id_eq, Join.JRule.mk.injEq, true_and]
  constructor
  · refine Eq.trans ?_ hsr
    congr 1
    conv => rhs; rw [← List.map_id legs]
    apply List.map_congr_left
    intro l _
    cases l
    simp
  · conv => rhs; rw [← List.map_id cmps]
    apply List.map_congr_left
    intro c _
    obtain ⟨o, a, b⟩ := c
    have : readArgs (argCells a ++ argCells b) = [a, b] := by
      simpa using readArgs_cells [a, b]
    simp [this]

private theorem map_zipIdx_fst {α β : Type} (h : α → β) : ∀ (l : List α) (k : Nat),
    (l.zipIdx k).map (fun p => h p.1) = l.map h
  | [], _ => rfl
  | a :: l, k => by simp [List.zipIdx_cons, map_zipIdx_fst h l (k + 1)]

/-- Aggregates are read back off their joins and what they fold, where each join is named by its aggregate's head. -/
private theorem zipWith_aggOfRow : ∀ as : List Agg.ARule, (∀ a ∈ as, a.jr.head = a.head) →
    List.zipWith aggOfRow (as.map (·.jr)) (as.map aggRow) = as
  | [], _ => rfl
  | ⟨head, jr, nkey, pos, op⟩ :: as, h => by
    have hh : jr.head = head := h _ List.mem_cons_self
    simp only [List.map_cons, List.zipWith_cons_cons, aggOfRow, aggRow, List.getD_cons_zero, List.getD_cons_succ,
      numeral_repr, aggOpOf_tag, hh, zipWith_aggOfRow as fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-- A schema whose joins list their said legs first is read off its own description. -/
theorem readC_describeC (S : CSchema) (hJ : JoinsWF S) : readC (describeC S) = S := by
  have hA : List.zipWith aggOfRow (readJoins aggOver aggLeg aggCmp (describeC S))
      ((ofType (describeC S) aggFolds).map (·.drop 1)) = S.aggs := by
    rw [readJoins_of _ _ _ _ (S.aggs.map (·.jr)) (ofType_aggOver _) (ofType_aggLeg _) (ofType_aggCmp _)
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact (hJ.2.2.2.2 a ha).1), ofType_aggFolds,
      flatMap_single, List.map_map]
    simp only [Function.comp_def, List.drop_succ_cons, List.drop_zero]
    rw [map_zipIdx_fst aggRow S.aggs 0]
    exact zipWith_aggOfRow S.aggs fun a ha => (hJ.2.2.2.2 a ha).2
  have hB : (readJoins subOver subLeg subCmp (describeC S)).zip (readJoins supOver supLeg supCmp (describeC S)) =
      S.subs := by
    rw [readJoins_of _ _ _ _ (S.subs.map (·.1)) (ofType_subOver _) (ofType_subLeg _) (ofType_subCmp _)
        (fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hJ.2.2.2.1 s hs).1),
      readJoins_of _ _ _ _ (S.subs.map (·.2)) (ofType_supOver _) (ofType_supLeg _) (ofType_supCmp _)
        (fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact (hJ.2.2.2.1 s hs).2),
      ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  obtain ⟨ucs, mcs, rules, tests, lits, xucs, aggs, subs⟩ := S
  have hu := ofType_ucOverFT ⟨ucs, mcs, rules, tests, lits, xucs, aggs, subs⟩
  have hs := ofType_ucSpansPos ⟨ucs, mcs, rules, tests, lits, xucs, aggs, subs⟩
  have hm := ofType_mcOverRole ⟨ucs, mcs, rules, tests, lits, xucs, aggs, subs⟩
  have hc := ofType_mcCoversRole ⟨ucs, mcs, rules, tests, lits, xucs, aggs, subs⟩
  have hl := ofType_litStated ⟨ucs, mcs, rules, tests, lits, xucs, aggs, subs⟩
  simp only at hu hs hm hc hl hA hB
  simp only [readC, about, hu, hs, hm, hc, hl, hA, hB, flatMap_single, List.map_map, CSchema.mk.injEq, and_true]
  refine ⟨?_, ?_, readJoins_of _ _ _ _ rules (ofType_ruleDerives _) (ofType_ruleLeg _) (ofType_ruleCmp _) hJ.1,
    readJoins_of _ _ _ _ tests (ofType_testOverFT _) (ofType_testLeg _) (ofType_testCmp _)
      fun q hq => (hJ.2.1 q hq).1, ?_,
    readJoins_of _ _ _ _ xucs (ofType_xucOver _) (ofType_xucLeg _) (ofType_xucCmp _) hJ.2.2.1⟩
  · refine (map_zipIdx_of ucs _ id ?_).trans (List.map_id _)
    rintro ⟨u, i⟩ hp
    rw [Function.comp_apply]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [filter_tagged (fun u i => u.2.map fun k => [Nat.repr i, Nat.repr k]) (by simp) ucs 0 u i hp]
    simp [Function.comp_def, numeral_repr]
  · refine (map_zipIdx_of mcs _ id ?_).trans (List.map_id _)
    rintro ⟨m, i⟩ hp
    rw [Function.comp_apply]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [filter_tagged (fun m i => m.1.map fun fp => [Nat.repr i, fp.1, Nat.repr fp.2])
      (fun _ _ _ hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) mcs 0 m i hp]
    simp [Function.comp_def, numeral_repr]
  · simp [Function.comp_def]

/-! ## Reading a schema population -/

/-- RulesOn as a test: whether every rule that derives facts of a fact type of B derives pairs. -/
def rulesOnB (B : List String) (R : List Join.JRule) : Bool := R.all fun r => r.out.length == 2 || !B.contains r.head

theorem rulesOnB_iff (B : List String) (R : List Join.JRule) : rulesOnB B R = true ↔ RulesOn B R := by
  simp only [rulesOnB, RulesOn, List.all_eq_true]
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  by_cases h : r.head ∈ B <;> simp [h]

/-- AggsOn as a test: whether every aggregate is well formed and each that derives facts of a fact type of B derives
pairs. -/
def aggsOnB (B : List String) (A : List Agg.ARule) : Bool :=
  A.all fun a => decide (a.nkey < a.jr.out.length) && (!B.contains a.head || a.nkey == 1)

theorem aggsOnB_iff (B : List String) (A : List Agg.ARule) : aggsOnB B A = true ↔ AggsOn B A := by
  simp only [aggsOnB, AggsOn, Agg.ARule.WF, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine forall_congr' fun a => imp_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases h : a.head ∈ B <;> simp [h]

/-- RulesPos as a test: whether every rule that derives facts of a fact type with a position in B derives a value
there. -/
def rulesPosB (B : List (String × Nat)) (R : List Join.JRule) : Bool :=
  R.all fun r => B.all fun bp => bp.1 != r.head || decide (bp.2 < r.out.length)

theorem rulesPosB_iff (B : List (String × Nat)) (R : List Join.JRule) : rulesPosB B R = true ↔ RulesPos B R := by
  simp only [rulesPosB, RulesPos, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h r hr p hb
    rcases h r hr _ hb with h | h
    · exact absurd rfl h
    · exact h
  · intro h r hr bp hb
    by_cases he : bp.1 = r.head
    · right
      obtain ⟨b, q⟩ := bp
      simp only at he
      subst he
      exact h r hr q hb
    · exact Or.inl he

/-- AggsPos as a test: whether every aggregate is well formed and each that derives facts of a fact type with a
position in B derives a value there. -/
def aggsPosB (B : List (String × Nat)) (A : List Agg.ARule) : Bool :=
  A.all fun a => decide (a.nkey < a.jr.out.length) && B.all fun bp => bp.1 != a.head || decide (bp.2 < a.nkey + 1)

theorem aggsPosB_iff (B : List (String × Nat)) (A : List Agg.ARule) : aggsPosB B A = true ↔ AggsPos B A := by
  simp only [aggsPosB, AggsPos, Agg.ARule.WF, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine forall_congr' fun a => imp_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h p hb
    rcases h _ hb with h | h
    · exact absurd rfl h
    · exact h
  · intro h bp hb
    by_cases he : bp.1 = a.head
    · right
      obtain ⟨b, q⟩ := bp
      simp only at he
      subst he
      exact h q hb
    · exact Or.inl he

/-- WF as a test: whether every rule and aggregate that derives facts of a fact type a mandatory constraint reads
derives a value at each position the constraint reads there. -/
def wfB (S : CSchema) : Bool := rulesPosB S.mcPos S.rules && aggsPosB S.mcPos S.aggs

theorem wfB_iff (S : CSchema) : wfB S = true ↔ WF S := by
  simp [wfB, WF, rulesPosB_iff, aggsPosB_iff]

/-- Whether every rule, membership test, external uniqueness, join subset's join and aggregate lists its said legs
first, every test's said legs bind what it reads, and each aggregate's join is named by its head. -/
def joinsWFB (S : CSchema) : Bool :=
  S.rules.all (fun r => Join.saidFirst r.legs == r.legs) &&
    (S.tests.all fun q => Join.saidFirst q.legs == q.legs && Join.safeB { q with legs := q.legs.filter (!·.neg) }) &&
      (S.xucs.all fun x => Join.saidFirst x.legs == x.legs) &&
        (S.subs.all fun s => Join.saidFirst s.1.legs == s.1.legs && Join.saidFirst s.2.legs == s.2.legs) &&
          S.aggs.all fun a => Join.saidFirst a.jr.legs == a.jr.legs && a.jr.head == a.head

theorem joinsWFB_iff (S : CSchema) : joinsWFB S = true ↔ JoinsWF S := by
  simp [joinsWFB, JoinsWF, Join.safeB_iff, and_assoc]

/-- The metaschema's fact types for a schema. -/
def metaFTs : List String :=
  [ucOverFT, ucSpansPos, mcOverRole, mcCoversRole, ruleDerives, ruleLeg, ruleCmp, testOverFT, testLeg, testCmp,
    litStated, xucOver, xucLeg, xucCmp, aggOver, aggLeg, aggCmp, aggFolds, subOver, subLeg, subCmp, supOver, supLeg,
    supCmp]

/-- Whether a population holds a schema's description: facts of the metaschema's fact types only, each fact type
holding what the description holds, in any order. -/
def describes (S : CSchema) (Q : List Fact) : Bool :=
  Q.all (fun f => metaFTs.contains f.1) && metaFTs.all fun ft => (ofType Q ft).isPerm (ofType (describeC S) ft)

/-- A schema population read: the schema read off it, where the population holds that schema's description, the schema
is well formed, its tests' said legs bind what they read (JoinsWF), and its rules and aggregates are stratified, each
aggregate as a rule whose legs are all denied (CSchema.lv); nothing otherwise. -/
def readC? (Q : List Fact) : Option CSchema :=
  if describes (readC Q) Q = true ∧ wfB (readC Q) = true ∧ joinsWFB (readC Q) = true ∧
      stratB (readC Q).lv = true then
    some (readC Q)
  else none

/-- Of what readC? accepts as S: the population holds facts of the metaschema's fact types only, each holding what S's
description holds, and S is well formed (that its joins are as JoinsWF asks is readC?_joins, and that its rules are
stratified readC?_strat). -/
theorem readC?_sound {Q : List Fact} {S : CSchema} (h : readC? Q = some S) :
    (∀ f ∈ Q, f.1 ∈ metaFTs) ∧ (∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) ∧ WF S := by
  unfold readC? at h
  split at h
  · rename_i hc; injection h with h; subst h
    obtain ⟨hd, hw, -⟩ := hc
    simp only [describes, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.isPerm_iff] at hd
    exact ⟨hd.1, hd.2, (wfB_iff _).mp hw⟩
  · cases h

/-- An accepted schema's rules and aggregates are stratified. -/
theorem readC?_strat {Q : List Fact} {S : CSchema} (h : readC? Q = some S) : stratB S.lv = true := by
  unfold readC? at h
  split at h
  · rename_i hc; injection h with h; subst h
    exact hc.2.2.2
  · cases h

/-- Every rule and membership test of an accepted schema lists its said legs first, and each test's said legs bind every
variable its consequent or a comparison reads. -/
theorem readC?_joins {Q : List Fact} {S : CSchema} (h : readC? Q = some S) : JoinsWF S := by
  unfold readC? at h
  split at h
  · rename_i hc; injection h with h; subst h
    exact (joinsWFB_iff _).mp hc.2.2.1
  · cases h

theorem describeC_metaFTs (S : CSchema) : ∀ f ∈ describeC S, f.1 ∈ metaFTs := by
  intro f hf
  simp only [describeC, List.mem_append, List.mem_flatMap, ucFacts, mcFacts, ruleFacts, testFacts, joinFacts, litFacts,
    xucFacts, aggJoinFacts, aggFoldFacts, subFacts, supFacts, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hf
  simp only [metaFTs, List.mem_cons, List.not_mem_nil, or_false]
  rcases hf with ((((((((⟨_, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) |
      ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩) | ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩ <;>
    simp_all

/-- Every well-formed schema whose joins list their said legs first, whose tests' said legs bind what they read, and
whose rules and aggregates are stratified is read back from its own description. -/
theorem readC?_describeC (S : CSchema) (hS : WF S) (hJ : JoinsWF S) (hF : stratB S.lv = true) :
    readC? (describeC S) = some S := by
  have hd : describes S (describeC S) = true := by
    simp only [describes, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.isPerm_iff]
    exact ⟨describeC_metaFTs S, fun _ _ => List.Perm.refl _⟩
  unfold readC?
  simp only [readC_describeC S hJ, hd, (wfB_iff S).mpr hS, (joinsWFB_iff S).mpr hJ,
    hF, and_self, ↓reduceIte]

end Core
