import LambdaHost.Core.JoinForm
import LambdaHost.Core.UCv
import LambdaHost.Core.Aggregate
import LambdaHost.Core.UCInc
/-
THE COMMAND, COMPILED: THEOREM 1 OF THE PAPER OVER THE CORE'S FORMS. create takes ⟨P, I⟩, the population and the input
facts, resolves P' = P ++ I, derives n rounds of the schema's rules over it (each round the population followed by every
rule's derived facts, each rule a join of any number of legs, Core.JoinCore), and validates the result: each uniqueness
constraint by its verdict (Core.UCv: the facts of its type that hold every position it spans, without repeats, hold as
many keys as facts, in applications linear in the population in Core.Cost's count, which counts a dedup as one, where
answering every violating pair is quadratic), each mandatory constraint by whether it answers no violation, and each
membership test by whether its join answers no binding over the population beside the schema's literal relations, the
facts the schema states itself (a value constraint's possible values), which a round neither derives nor stores and a
test reads in place of the population's facts of their fact types, so a population or an input holding such facts does
not add to a relation (withLits), and each external uniqueness by whether no two rows of its join that agree on every
value it spans differ, a uniqueness constraint's verdict over the join's rows, each a fact of the join's head
(xucVF_correct), and each join subset by whether every binding of its antecedent's join extends to its consequent
(subVF_correctR). Where every check passes it commits ⟨P'', T⟩, and otherwise answers ⟨P, F⟩, the state as it was.
Each stage is a form, and the whole command is one form (createF). The app runs create with closing in place of n rounds
(Core.Close: createWV), which adds each derived fact once, in the round that first derives it, where n rounds hold a
derived fact once for each way each round derives it.

A uniqueness constraint spans any positions of a fact type of any arity: its verdict reads the facts of its type that
hold every position it spans, the only facts that can offend it, and asks nothing of arity (ucVF_correct). A mandatory
constraint reads positions of fact types of any arity: its mandatory role, and each role whose players it counts, a
role of a unary, a binary or a longer fact type; the facts of each fact type it reads hold a value at each position it
reads there (PosOn, over mcPos), while a fact of any other type has as many values as it has. A rule that derives facts
of a fact type a mandatory reads derives a value at each position it reads (RulesPos), so a derivation round keeps that
(iter_posOn); any other rule derives facts of its consequent's arity. A rule's
comparisons are tests on the rows its legs join, each the order Join.compareVal says (Core.Compare.holdsF). A membership
test asks nothing of arity: its form answers its join's bindings over any population (JoinForm.compileJR_correct), and a
schema that states literal relations gives each test's form the population without its facts of the fact types of the
literal facts the test reads, then those facts (dropLitsF_correct, overLits_correct), which derive what all of the
schema's would (derive_litsFor).

Proved.
  step_correct: a derivation round as a form is the population followed by every rule's derived facts.
  iter_correct: n rounds as a form are n rounds of the specification.
  xucVF_correct: an external uniqueness's verdict is whether its join's rows offend no uniqueness over their values.
  valid_correct: validity as a form is whether every constraint's violations are empty, each uniqueness constraint
    asked by its verdict.

-/
namespace Core

/-- A schema: its uniqueness constraints ⟨fact type, positions⟩, over fact types of any arity, and its mandatory
constraints ⟨played roles, fact type, position⟩, over fact types of any arity, its rules, its membership tests, each a
join whose answers are the bindings that offend it (Definition 6's violations), its consequent the binding reported, and
its literal relations, the facts it states itself, which its tests read beside the population: constants entering as
literal relations, as a value constraint's possible values do; and its external uniqueness constraints, each a join
whose rows are an entity and the values it is joined to, of which no two rows of different entities hold the same values
(Halpin's external uniqueness over the roles of fact types joined on the role none of them spans); and its aggregates,
each deriving a fact for each group of a join's rows, a count or a sum of the group's values (Core.Aggregate); and its
join subsets, each a pair of joins answering bindings of the same variables, every binding the first answers one the
second answers too: Halpin's subset constraint whose arguments are join paths, the first the antecedent's join and the
second the antecedent's with the consequent's legs, and an equality between join paths the two subsets, one each way. -/
structure CSchema where
  ucs : List (String × List Nat)
  mcs : List (List (String × Nat) × String × Nat)
  rules : List Join.JRule
  tests : List Join.JRule := []
  lits : List Fact := []
  xucs : List Join.JRule := []
  aggs : List Agg.ARule := []
  subs : List (Join.JRule × Join.JRule) := []

/-- The schema's rules as its levels see them: its join rules, and each aggregate as a rule whose legs are all denied
(Agg.ARule.stand), so that an aggregate's head stands above every fact type it reads. -/
def CSchema.lv (S : CSchema) : List Join.JRule := S.rules ++ S.aggs.map Agg.ARule.stand

theorem CSchema.lv_nil {S : CSchema} (h : S.aggs = []) : S.lv = S.rules := by simp [CSchema.lv, h]

/-- Every fact of a fact type in B has two values; a fact of any other type has as many as it has. -/
def BinOn (B : List String) (P : List Fact) : Prop := ∀ f ∈ P, f.1 ∈ B → f.2.length = 2

/-- Every fact of a fact type with a position in B holds a value at that position; a fact of any other type has as many
as it has. -/
def PosOn (B : List (String × Nat)) (P : List Fact) : Prop := ∀ f ∈ P, ∀ p, (f.1, p) ∈ B → p < f.2.length

/-- The positions the schema's mandatory constraints read, at which validation reads facts: each mandatory constraint's
mandatory role and the roles whose players it counts. A uniqueness constraint's and a membership test's are not among
them: their forms read facts of any arity. -/
def CSchema.mcPos (S : CSchema) : List (String × Nat) :=
  S.mcs.flatMap fun m => (m.2.1, m.2.2) :: m.1

/-- Rules each of which derives pairs where it derives facts of a fact type of B. -/
def RulesOn (B : List String) (R : List Join.JRule) : Prop := ∀ r ∈ R, r.head ∈ B → r.out.length = 2

/-- Aggregates each well formed (Agg.ARule.WF), each of which derives pairs where it derives facts of a fact type of
B. -/
def AggsOn (B : List String) (A : List Agg.ARule) : Prop := ∀ a ∈ A, a.WF ∧ (a.head ∈ B → a.nkey = 1)

/-- Rules each of which derives a value at each position of B of its consequent. -/
def RulesPos (B : List (String × Nat)) (R : List Join.JRule) : Prop :=
  ∀ r ∈ R, ∀ p, (r.head, p) ∈ B → p < r.out.length

/-- Aggregates each well formed (Agg.ARule.WF), each of which derives a value at each position of B of its consequent: a
value for each of its key's roles and one for the fold. -/
def AggsPos (B : List (String × Nat)) (A : List Agg.ARule) : Prop :=
  ∀ a ∈ A, a.WF ∧ ∀ p, (a.head, p) ∈ B → p < a.nkey + 1

/-- Every rule and aggregate that derives facts of a fact type a mandatory constraint reads derives a value at each
position the constraint reads there (RulesPos, AggsPos). -/
def WF (S : CSchema) : Prop := RulesPos S.mcPos S.rules ∧ AggsPos S.mcPos S.aggs

/-- Every rule, membership test, external uniqueness, join subset's join and aggregate lists its said legs first
(Join.saidFirst), the order a schema population's joins are read in, every test's said legs bind each variable its
consequent or a comparison reads, so the bindings it answers are Definition 6's violations (Core.Families:
mem_denialViol), and each aggregate's join is named by the fact type the aggregate derives, which is what its
description names it by. -/
def JoinsWF (S : CSchema) : Prop :=
  (∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) ∧
    (∀ q ∈ S.tests, Join.saidFirst q.legs = q.legs ∧ Join.Safe { q with legs := q.legs.filter (!·.neg) }) ∧
      (∀ x ∈ S.xucs, Join.saidFirst x.legs = x.legs) ∧
        (∀ s ∈ S.subs, Join.saidFirst s.1.legs = s.1.legs ∧ Join.saidFirst s.2.legs = s.2.legs) ∧
          ∀ a ∈ S.aggs, Join.saidFirst a.jr.legs = a.jr.legs ∧ a.jr.head = a.head

/-! ## The specification -/

def stepSpec (R : List Join.JRule) (P : List Fact) : List Fact := P ++ R.flatMap (Join.derive P)
def iterSpec (R : List Join.JRule) (n : Nat) (P : List Fact) : List Fact := n.repeat (stepSpec R) P

/-- The population a membership test reads beside the literal facts L: the population's facts of no fact type a
literal fact of L is of, then L. A literal relation is the schema's, so facts of its fact type that a population or an
input holds do not add to it. -/
def withLits (L P : List Fact) : List Fact := P.filter (fun f => !L.any fun g => g.1 == f.1) ++ L

theorem mem_withLits {L P : List Fact} {f : Fact} :
    f ∈ withLits L P ↔ (f ∈ P ∧ ∀ g ∈ L, g.1 ≠ f.1) ∨ f ∈ L := by
  simp only [withLits, List.mem_append, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, ne_eq]

theorem withLits_nil (P : List Fact) : withLits [] P = P := by simp [withLits]

/-- The positions an external uniqueness spans over its join's rows: every one but the first, the entity's. -/
def xucKs (x : Join.JRule) : List Nat := (List.range x.out.length).tail

/-- A join subset's violations: the bindings its first join answers that its second does not, each a binding of the
antecedent that no binding of the consequent extends. -/
def subViol (P : List Fact) (s : Join.JRule × Join.JRule) : List Fact :=
  (Join.derive P s.1).filter fun f => !decide (f ∈ Join.derive P s.2)

theorem mem_subViol {P : List Fact} {s : Join.JRule × Join.JRule} {f : Fact} :
    f ∈ subViol P s ↔ f ∈ Join.derive P s.1 ∧ f ∉ Join.derive P s.2 := by
  simp [subViol]

theorem subViol_nil (P : List Fact) (s : Join.JRule × Join.JRule) :
    (subViol P s).isEmpty = true ↔ ∀ f ∈ Join.derive P s.1, f ∈ Join.derive P s.2 := by
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, mem_subViol, not_and, Classical.not_not]

/-- Valid: no uniqueness or mandatory constraint has a violation, no membership test's join answers a binding over the
population beside the schema's literal relations (withLits), no external uniqueness's join answers two rows that
differ and agree on every value, and no join subset's first join answers a binding its second does not. -/
def validSpec (S : CSchema) (P : List Fact) : Bool :=
  S.ucs.all (fun u => (ucSpec P u.1 u.2).isEmpty) && S.mcs.all (fun m => (mcSpec P m.1 m.2.1 m.2.2).isEmpty) &&
    (S.tests.all fun q => (Join.derive (withLits S.lits P) q).isEmpty) &&
      (S.xucs.all fun x => (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty) &&
        S.subs.all fun s => (subViol P s).isEmpty

/-! ## The forms -/

def stepF (R : List Join.JRule) : Form :=
  .comp (.prim "concat") (.pair (.prim "id") (catF (R.map JoinForm.compileJR)))

/-- Every form true. -/
def andAllF : List Form → Form
  | [] => .const T
  | f :: fs => and2 f (andAllF fs)

/-- The literal facts a test reads: the schema's literal facts of the fact types its legs say or deny. -/
def litsFor (S : CSchema) (q : Join.JRule) : List Fact := S.lits.filter fun f => q.legs.any fun l => l.ft == f.1

/-- The fact types of the literal facts L, each once. -/
def litKeys (L : List Fact) : List String := (L.map (·.1)).eraseDups

/-- The population's facts of no fact type among keys. -/
def dropLitsF (keys : List String) : Form :=
  .filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1) (.const (.q (keys.map .a))))))

/-- A form over the population beside the literal facts the test q reads: the population without its facts of their
fact types, then those facts; the form itself where q reads none. -/
def overLits (S : CSchema) (q : Join.JRule) (f : Form) : Form :=
  if (litsFor S q).isEmpty then f
  else .comp f (.comp (.prim "concat") (.pair (dropLitsF (litKeys (litsFor S q))) (.const (popObj (litsFor S q)))))

/-- An external uniqueness's violations: the pairs of rows of its join that differ and agree on every value, asked of
the rows the join answers (JoinForm.compileJR), applying no dedup, so in applications quadratic in those rows. -/
def xucViolF (x : Join.JRule) (rd : String → Form := rowsF) : Form :=
  .comp (ucViolF x.head (xucKs x)) (JoinForm.compileJR x rd)

/-- An external uniqueness's violations as a form are the pairs of its join's rows that offend a uniqueness over their
values, over any population. -/
theorem xucViolF_correct (P : List Fact) (x : Join.JRule) :
    evF (xucViolF x) (popObj P) = some (.q ((ucSpec (Join.derive P x) x.head (xucKs x)).map pairObj)) := by
  have hj : evF (JoinForm.compileJR x) (popObj P) = some (popObj (Join.derive P x)) := JoinForm.compileJR_correct P x
  rw [xucViolF, evF_comp, hj, Option.bind_some, ucViolF_correct]

/-- An external uniqueness's verdict: a uniqueness constraint's verdict over its join's rows, each a fact of the join's
head, so that the rows that hold every position it spans, without repeats, hold as many keys as rows (ucVF), in
applications linear in those rows where Core.Cost counts a dedup as one. -/
def xucVF (x : Join.JRule) (rd : String → Form := rowsF) : Form :=
  .comp (ucVF x.head (xucKs x)) (JoinForm.compileJR x rd)

/-- An external uniqueness's verdict is whether its join's rows offend no uniqueness over their values, over any
population. -/
theorem xucVF_correct (P : List Fact) (x : Join.JRule) :
    evF (xucVF x) (popObj P) = some (tv (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty) := by
  have hj : evF (JoinForm.compileJR x) (popObj P) = some (popObj (Join.derive P x)) := JoinForm.compileJR_correct P x
  rw [xucVF, evF_comp, hj, Option.bind_some, ucVF_correct]

/-! ### Join subsets -/

/-- The members of a list that another does not hold. -/
def except (xs ys : List Obj) : List Obj := xs.filter fun x => !ys.any (Obj.beq x)

theorem except_nil (xs : List Obj) : except xs [] = xs := by simp [except]

/-- The members of the first list that the second does not hold, over ⟨xs, ys⟩. -/
def exceptF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "member"))) (.prim "distr"))

theorem exceptF_correct (xs ys : List Obj) : evF exceptF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  have hp : ∀ x : Obj, evF (.comp (.prim "not") (.prim "member")) (.q [x, .q ys]) =
      some (tv !(ys.any (Obj.beq x))) := by
    intro x
    simp only [evF_comp, evF_prim, prim_member, Option.bind_some, prim_not]
  rw [exceptF, evF_comp, evF_comp, evF_prim, prim_distr, Option.bind_some,
    evF_filter _ _ (by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [hp]
      rfl), Option.bind_some, evF_alpha]
  rw [List.filter_map, List.mapM_map]
  rw [mapM_some (evF (.sel 1) ∘ fun x => Obj.q [x, .q ys]) id]
  · simp only [List.map_id, except, Option.map_some]
    congr 2
    apply List.filter_congr
    intro x _
    simp only [Function.comp, hp, holds_tv]
  · intro x _
    simp [evF_sel]

/-- Where the hosts' equality on an embedding is equality, what one embedded list holds that another does not is the
embedding of what the first list holds that the second does not. -/
theorem except_emb {α : Type} [DecidableEq α] (emb : α → Obj)
    (he : ∀ a b, Obj.beq (emb a) (emb b) = decide (a = b)) (P Q : List α) :
    except (P.map emb) (Q.map emb) = (P.filter fun p => !decide (p ∈ Q)).map emb := by
  rw [except, List.filter_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Function.comp_apply, any_beq_emb emb he p Q]

/-- The hosts' equality on facts is equality. -/
theorem obj_beq_eq (a b : Fact) : Obj.beq a.obj b.obj = decide (a = b) := by
  rw [show a.obj = row (a.1 :: a.2) from rfl, show b.obj = row (b.1 :: b.2) from rfl, beq_rows_eq]
  apply decide_eq_decide.mpr
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp

/-- A join subset's violations as a form: the rows its first join answers less the rows its second answers, each join
read through rd (JoinForm.compileJR), applying no dedup. -/
def subViolF (s : Join.JRule × Join.JRule) (rd : String → Form := rowsF) : Form :=
  .comp exceptF (.pair (JoinForm.compileJR s.1 rd) (JoinForm.compileJR s.2 rd))

/-- A join subset's violations as a form are its violations, over whatever a reader reads a population from. -/
theorem subViolF_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P)
    (s : Join.JRule × Join.JRule) : evF (subViolF s rd) X = some (.q ((subViol P s).map Fact.obj)) := by
  rw [subViolF, evF_comp, evF_pair, JoinForm.compileJR_correctR hX s.1, JoinForm.compileJR_correctR hX s.2]
  simp only [Option.bind_some]
  rw [exceptF_correct, except_emb Fact.obj obj_beq_eq]
  simp only [Option.some.injEq, Obj.q.injEq, subViol]
  congr 1
  apply List.filter_congr
  intro y _
  by_cases hy : y ∈ Join.derive P s.2 <;> simp [hy]

theorem subViolF_correct (P : List Fact) (s : Join.JRule × Join.JRule) :
    evF (subViolF s) (popObj P) = some (.q ((subViol P s).map Fact.obj)) :=
  subViolF_correctR (rows_reads P) s

/-- A join subset's verdict: whether its first join answers no binding its second does not. -/
def subVF (s : Join.JRule × Join.JRule) (rd : String → Form := rowsF) : Form :=
  .comp (.prim "null") (subViolF s rd)

theorem subVF_correctR {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P)
    (s : Join.JRule × Join.JRule) : evF (subVF s rd) X = some (tv (subViol P s).isEmpty) := by
  rw [subVF, evF_comp, subViolF_correctR hX s, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]

theorem subVF_correct (P : List Fact) (s : Join.JRule × Join.JRule) :
    evF (subVF s) (popObj P) = some (tv (subViol P s).isEmpty) :=
  subVF_correctR (rows_reads P) s

/-- Validation: each uniqueness constraint's verdict at any arity, each mandatory constraint answering no violation,
each membership test answering no binding over the population beside the literal relations (withLits), each external
uniqueness's verdict, and each join subset answering no violation. -/
def validF (S : CSchema) : Form :=
  andAllF ((S.ucs.map fun u => ucVF u.1 u.2) ++
    (S.mcs.map fun m => Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2)) ++
      (S.tests.map fun q => Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q))) ++ S.xucs.map xucVF ++
        S.subs.map subVF)

def createF (S : CSchema) (n : Nat) : Form :=
  .comp (.cond (.comp (validF S) (.sel 1)) (.pair (.sel 1) (.const T)) (.pair (.sel 2) (.const F)))
    (.pair (.comp (.iter n (stepF S.rules)) (.comp (.prim "concat") (.pair (.sel 1) (.sel 2)))) (.sel 1))

/-! ## Why it is right -/

theorem popObj_append (P Q : List Fact) : popObj (P ++ Q) = .q ((P.map Fact.obj) ++ (Q.map Fact.obj)) := by
  simp [popObj]

theorem litKeys_contains (L : List Fact) (x : String) : (litKeys L).contains x = L.any fun g => g.1 == x := by
  apply Bool.eq_iff_iff.mpr
  simp only [litKeys, List.contains_iff_mem, List.mem_eraseDups, List.mem_map, List.any_eq_true, beq_iff_eq]

theorem atoms_any_beq (keys : List String) (x : String) :
    (keys.map Obj.a).any (Obj.beq (.a x)) = keys.contains x := by
  induction keys with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.any_cons, ih, List.contains_cons, beq_atoms]

/-- The drop form keeps the population's facts of no fact type among the keys. -/
theorem dropLitsF_correct (keys : List String) (P : List Fact) :
    evF (dropLitsF keys) (popObj P) = some (popObj (P.filter fun f => !keys.contains f.1)) := by
  have hm : ∀ f : Fact, evF (.comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1)
      (.const (.q (keys.map .a)))))) (Fact.obj f) = some (tv !keys.contains f.1) := by
    intro f
    rw [evF_comp, evF_comp, evF_pair, Fact.obj, evF_sel, evF_const]
    simp only [List.getElem?_cons_zero, Nat.sub_self, Option.bind_some, evF_prim]
    rw [show prim "member" (.q [.a f.1, .q (keys.map .a)]) = some (tv ((keys.map Obj.a).any (Obj.beq (.a f.1))))
      by simp [prim], atoms_any_beq, Option.bind_some, evF_prim, prim_not]
  unfold dropLitsF popObj
  rw [evF_filter _ _ (by
    intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    rw [hm]; rfl)]
  simp only [List.filter_map, Function.comp_def, hm, holds_tv]

/-- A form over a test's literal facts reads the population beside the literal facts the test reads. -/
theorem overLits_correct (S : CSchema) (q : Join.JRule) (f : Form) (P : List Fact) :
    evF (overLits S q f) (popObj P) = evF f (popObj (withLits (litsFor S q) P)) := by
  unfold overLits
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, withLits_nil]
  · rw [evF_comp, evF_comp, evF_pair, dropLitsF_correct, Option.bind_some, evF_const, Option.bind_some,
      Option.bind_some, evF_prim, show popObj (P.filter fun f => !(litKeys (litsFor S q)).contains f.1) =
        Obj.q ((P.filter fun f => !(litKeys (litsFor S q)).contains f.1).map Fact.obj) from rfl,
      show popObj (litsFor S q) = Obj.q ((litsFor S q).map Fact.obj) from rfl, prim_concat2, Option.bind_some]
    simp only [withLits, popObj, List.map_append, litKeys_contains]

/-- A test derives over the population beside the literal facts it reads what it derives beside all the schema's: it
reads no other literal fact, and of each fact type it reads, the one holds a literal fact where the other does. -/
theorem derive_litsFor (S : CSchema) (q : Join.JRule) (P : List Fact) :
    Join.derive (withLits (litsFor S q) P) q = Join.derive (withLits S.lits P) q := by
  apply Join.derive_congr
  intro l hl
  have hk : ((litsFor S q).any fun g => g.1 == l.ft) = (S.lits.any fun g => g.1 == l.ft) := by
    apply Bool.eq_iff_iff.mpr
    simp only [litsFor, List.any_eq_true, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨g, ⟨hg, _⟩, he⟩ => ⟨g, hg, he⟩, fun ⟨g, hg, he⟩ => ⟨g, ⟨hg, l, hl, he.symm⟩, he⟩⟩
  have hl' : (litsFor S q).filter (fun g => g.1 == l.ft) = S.lits.filter (fun g => g.1 == l.ft) := by
    unfold litsFor
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    by_cases he : g.1 = l.ft
    · simp [he]
      exact ⟨l, hl, rfl⟩
    · simp [he]
  have hp : (P.filter fun f => !(litsFor S q).any fun g => g.1 == f.1).filter (fun f => f.1 == l.ft) =
      (P.filter fun f => !S.lits.any fun g => g.1 == f.1).filter (fun f => f.1 == l.ft) := by
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases he : f.1 = l.ft
    · rw [he, hk]
    · have hb : (f.1 == l.ft) = false := by simp [he]
      simp [hb]
  simp only [ofType, withLits, List.filter_append, List.map_append, hl', hp]

/-- A test reads the same beside two lists of literal facts that hold the same facts of each fact type a leg of it
reads. -/
theorem derive_withLits {P A B : List Fact} {q : Join.JRule}
    (h : ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ A ↔ (l.ft, v) ∈ B) :
    ∀ f, f ∈ Join.derive (withLits A P) q ↔ f ∈ Join.derive (withLits B P) q := by
  have hk : ∀ l ∈ q.legs, (∀ g ∈ A, g.1 ≠ l.ft) ↔ (∀ g ∈ B, g.1 ≠ l.ft) := by
    intro l hl
    constructor
    · intro hA g hg he
      obtain ⟨ft, v⟩ := g
      simp only at he
      subst he
      exact hA _ ((h l hl v).mpr hg) rfl
    · intro hB g hg he
      obtain ⟨ft, v⟩ := g
      simp only at he
      subst he
      exact hB _ ((h l hl v).mp hg) rfl
  have e : ∀ l ∈ q.legs, ∀ v, (l.ft, v) ∈ withLits A P ↔ (l.ft, v) ∈ withLits B P := by
    intro l hl v
    rw [mem_withLits, mem_withLits, hk l hl, h l hl v]
  intro f
  exact ⟨fun hf => (Join.derive_on e).1 f hf, fun hf => (Join.derive_on e).2 f hf⟩

/-- Concatenating what the forms answer, for any lists. -/
theorem cat_obj (x : Obj) : ∀ fs : List (Form × List Obj), (∀ fv ∈ fs, evF fv.1 x = some (.q fv.2)) →
    evF (catF (fs.map Prod.fst)) x = some (.q (fs.flatMap Prod.snd))
  | [], _ => rfl
  | fv :: fs, h => by
    rw [List.map_cons, catF, evF_comp, evF_pair, h fv (by simp), Option.bind_some,
      cat_obj x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_concat2]
    simp [List.flatMap_cons]

theorem binOn_binary {B : List String} {P : List Fact} (h : BinOn B P) {ft : String} (hft : ft ∈ B) : Binary P ft := by
  intro v hv
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq] at hv
  obtain ⟨f, ⟨hf, he⟩, rfl⟩ := hv
  exact h f hf (he ▸ hft)

/-- BinOn, decided. -/
def binOnB (B : List String) (P : List Fact) : Bool := P.all fun f => !B.contains f.1 || f.2.length == 2

theorem binOnB_iff (B : List String) (P : List Fact) : binOnB B P = true ↔ BinOn B P := by
  simp only [binOnB, BinOn, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h f hf hb
    rcases h f hf with h | h
    · rw [List.contains_iff_mem.mpr hb] at h; cases h
    · exact h
  · intro h f hf
    by_cases hb : f.1 ∈ B
    · exact Or.inr (h f hf hb)
    · exact Or.inl (Bool.eq_false_iff.mpr fun hc => hb (List.contains_iff_mem.mp hc))

theorem binOn_append {B : List String} {P Q : List Fact} (hP : BinOn B P) (hQ : BinOn B Q) : BinOn B (P ++ Q) := by
  intro f hf hb
  rcases List.mem_append.mp hf with hf | hf
  · exact hP f hf hb
  · exact hQ f hf hb

theorem posOn_arity {B : List (String × Nat)} {P : List Fact} (h : PosOn B P) {ft : String} {k : Nat}
    (hb : (ft, k) ∈ B) : Arity P ft k := by
  intro r hr
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq] at hr
  obtain ⟨f, ⟨hf, he⟩, rfl⟩ := hr
  exact h f hf k (he ▸ hb)

theorem posOn_sub {B : List (String × Nat)} {P Q : List Fact} (hs : ∀ f ∈ Q, f ∈ P) (h : PosOn B P) : PosOn B Q :=
  fun f hf => h f (hs f hf)

theorem posOn_append {B : List (String × Nat)} {P Q : List Fact} (hP : PosOn B P) (hQ : PosOn B Q) :
    PosOn B (P ++ Q) := fun f hf => (List.mem_append.mp hf).elim (hP f) (hQ f)

/-- PosOn, decided. -/
def posOnB (B : List (String × Nat)) (P : List Fact) : Bool :=
  P.all fun f => B.all fun bp => bp.1 != f.1 || decide (bp.2 < f.2.length)

theorem posOnB_iff (B : List (String × Nat)) (P : List Fact) : posOnB B P = true ↔ PosOn B P := by
  simp only [posOnB, PosOn, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h f hf p hb
    rcases h f hf _ hb with h | h
    · exact absurd rfl h
    · exact h
  · intro h f hf bp hb
    by_cases he : bp.1 = f.1
    · right
      obtain ⟨b, q⟩ := bp
      simp only at he
      subst he
      exact h f hf q hb
    · exact Or.inl he

theorem step_correct (R : List Join.JRule) (P : List Fact) :
    evF (stepF R) (popObj P) = some (popObj (stepSpec R P)) := by
  have hc := cat_obj (popObj P) (R.map fun r => (JoinForm.compileJR r, (Join.derive P r).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      exact JoinForm.compileJR_correct P r)
  rw [List.map_map] at hc
  rw [stepF, evF_comp, evF_pair, evF_prim, prim_id, Option.bind_some]
  have hfst : (Prod.fst ∘ fun r : Join.JRule => (JoinForm.compileJR r, (Join.derive P r).map Fact.obj)) =
      JoinForm.compileJR := rfl
  rw [hfst] at hc
  rw [hc]
  simp only [Option.bind_some]
  rw [evF_prim, show popObj P = Obj.q (P.map Fact.obj) from rfl, prim_concat2, stepSpec, popObj_append]
  simp [List.flatMap_map, List.map_flatMap]

/-- A derived fact is of the rule's consequent, with a value for each of its arguments. -/
theorem derive_shape {P : List Fact} {r : Join.JRule} {f : Fact} (h : f ∈ Join.derive P r) :
    f.1 = r.head ∧ f.2.length = r.out.length := by
  simp only [Join.derive, List.mem_filterMap] at h
  obtain ⟨e, _, he⟩ := h
  split at he
  · cases hm : r.out.mapM (Join.inst e) with
    | none => rw [hm] at he; cases he
    | some vs =>
      rw [hm] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨rfl, JoinForm.mapM_length hm⟩
  · cases he

theorem step_binOn {B : List String} (R : List Join.JRule) (hR : RulesOn B R) (P : List Fact) (h : BinOn B P) :
    BinOn B (stepSpec R P) := by
  intro f hf hb
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf hb
  · obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp hf
    rw [(derive_shape hf).2]
    exact hR r hr ((derive_shape hf).1 ▸ hb)

theorem iter_binOn {B : List String} (R : List Join.JRule) (hR : RulesOn B R) :
    ∀ (n : Nat) (P : List Fact), BinOn B P → BinOn B (iterSpec R n P)
  | 0, _, h => h
  | n + 1, P, h => step_binOn R hR _ (iter_binOn R hR n P h)

theorem step_posOn {B : List (String × Nat)} (R : List Join.JRule) (hR : RulesPos B R) (P : List Fact)
    (h : PosOn B P) : PosOn B (stepSpec R P) := by
  intro f hf p hb
  rcases List.mem_append.mp hf with hf | hf
  · exact h f hf p hb
  · obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp hf
    rw [(derive_shape hf).2]
    exact hR r hr p ((derive_shape hf).1 ▸ hb)

theorem iter_posOn {B : List (String × Nat)} (R : List Join.JRule) (hR : RulesPos B R) :
    ∀ (n : Nat) (P : List Fact), PosOn B P → PosOn B (iterSpec R n P)
  | 0, _, h => h
  | n + 1, P, h => step_posOn R hR _ (iter_posOn R hR n P h)

theorem mc_pos {S : CSchema} {m : List (String × Nat) × String × Nat} (hm : m ∈ S.mcs) : (m.2.1, m.2.2) ∈ S.mcPos :=
  List.mem_flatMap.mpr ⟨m, hm, List.mem_cons_self⟩

theorem mc_role_pos {S : CSchema} {m : List (String × Nat) × String × Nat} (hm : m ∈ S.mcs)
    {fp : String × Nat} (hfp : fp ∈ m.1) : fp ∈ S.mcPos :=
  List.mem_flatMap.mpr ⟨m, hm, List.mem_cons_of_mem _ hfp⟩

theorem iter_correct (R : List Join.JRule) : ∀ (n : Nat) (P : List Fact),
    evF (.iter n (stepF R)) (popObj P) = some (popObj (iterSpec R n P))
  | 0, _ => rfl
  | n + 1, P => by
    rw [evF_iter_succ, iter_correct R n P, Option.bind_some, step_correct R]
    rfl

/-- Every form answering a truth value: their conjunction. -/
theorem andAll_correct (x : Obj) : ∀ fs : List (Form × Bool), (∀ fb ∈ fs, evF fb.1 x = some (tv fb.2)) →
    evF (andAllF (fs.map Prod.fst)) x = some (tv (fs.all Prod.snd))
  | [], _ => rfl
  | fb :: fs, h => by
    rw [List.map_cons, andAllF, and2, evF_comp, evF_pair, h fb (by simp), Option.bind_some,
      andAll_correct x fs (fun g hg => h g (by simp [hg])), Option.bind_some, Option.bind_some, evF_prim, prim_and]
    simp [List.all_cons]

theorem valid_correct (S : CSchema) (P : List Fact) (h : PosOn S.mcPos P) :
    evF (validF S) (popObj P) = some (tv (validSpec S P)) := by
  have ha := andAll_correct (popObj P)
    ((S.ucs.map fun u => (ucVF u.1 u.2, (ucSpec P u.1 u.2).isEmpty)) ++
      (S.mcs.map fun m => (Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2), (mcSpec P m.1 m.2.1 m.2.2).isEmpty)) ++
        (S.tests.map fun q => (Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)),
          (Join.derive (withLits S.lits P) q).isEmpty)) ++
          (S.xucs.map fun x => (xucVF x, (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty)) ++
            (S.subs.map fun s => (subVF s, (subViol P s).isEmpty)))
    (by
      intro fb hfb
      rcases List.mem_append.mp hfb with hmx | hs
      rotate_left
      · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hs
        exact subVF_correct P s
      rcases List.mem_append.mp hmx with humt | hx
      · rcases List.mem_append.mp humt with hum | ht
        · rcases List.mem_append.mp hum with hu | hm
          · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
            exact ucVF_correct P u.1 u.2
          · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
            rw [evF_comp, compileMC_correct P m.1 m.2.1 m.2.2
              (fun fp hfp => posOn_arity h (mc_role_pos hm' hfp)) (posOn_arity h (mc_pos hm')), Option.bind_some,
              evF_prim, prim_null]
            simp
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
          rw [evF_comp, overLits_correct, JoinForm.compileJR_correct (withLits (litsFor S q) P) q, derive_litsFor,
            Option.bind_some, evF_prim, prim_null]
          simp
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
        exact xucVF_correct P x)
  simp only [List.map_append, List.map_map] at ha
  rw [validF]
  have e1 : (Prod.fst ∘ fun u : String × List Nat => (ucVF u.1 u.2, (ucSpec P u.1 u.2).isEmpty)) =
      fun u => ucVF u.1 u.2 := rfl
  have e2 : (Prod.fst ∘ fun m : List (String × Nat) × String × Nat => (Form.comp (.prim "null")
      (compileMC m.1 m.2.1 m.2.2), (mcSpec P m.1 m.2.1 m.2.2).isEmpty)) =
      fun m => Form.comp (.prim "null") (compileMC m.1 m.2.1 m.2.2) := rfl
  have e3 : (Prod.fst ∘ fun q : Join.JRule => (Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)),
      (Join.derive (withLits S.lits P) q).isEmpty)) =
      fun q => Form.comp (.prim "null") (overLits S q (JoinForm.compileJR q)) := rfl
  have e4 : (Prod.fst ∘ fun x : Join.JRule => (xucVF x, (ucSpec (Join.derive P x) x.head (xucKs x)).isEmpty)) =
      xucVF := rfl
  have e5 : (Prod.fst ∘ fun s : Join.JRule × Join.JRule => (subVF s, (subViol P s).isEmpty)) = subVF := rfl
  rw [e1, e2, e3, e4, e5] at ha
  rw [ha, validSpec]
  simp [List.all_append, List.all_map, Function.comp_def, Bool.and_assoc]

end Core
