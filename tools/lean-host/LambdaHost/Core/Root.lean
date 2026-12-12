import LambdaHost.Core.Bridge
import LambdaHost.Core.Fixpoint
import LambdaHost.Core.Close
import Std.Data.String.ToNat
/-
AN APP IS DERIVED FROM FACTS. A schema is itself a population, of the metaschema's fact types: each uniqueness
constraint, mandatory constraint and rule is facts (describeC). It is held apart from the population the app runs
over, as the store's schema cells are from its business cells, so its facts need not be binary and its fact type names
do not meet the app's. A schema population is read by readC?: it is accepted where it holds facts of the metaschema's
fact types only, each fact type holding the facts the description of the schema read off it holds, in any order, and
that schema is well formed; it is refused otherwise, so a fact the reading would drop, merge or misread (a span with no
constraint, two constraints under one name, a position that is no numeral) is a refusal, not a different schema.
Every well-formed schema is read back from its own description (readC?_describeC).

The app is what an accepted schema population compiles to (createF of what was read): run by lambda's own mu over
lambda/base's definitions, it commits exactly the derived population when that validates and otherwise answers the
population as it was (app_from_facts). Run with as many rounds as there are candidate facts, the population it commits
is below every set above the population and the input that a round leaves as it is and that holds, of each fact type
a rule denies, only their facts; so where a round adds nothing to it, it is the least such model of the rules, the
least model where every leg is said, and from the bound Lemma 1 counts from the facts on it is always one, where every
denied leg's fact type is one no rule derives (app_from_facts_least). Nothing of the app is given but facts: its schema is read off them, its command is compiled
from what was read, and the evaluator is the one the hosts run.

Each element of the schema is named by its index among its kind, written as a numeral (Nat.repr), and every fact about
it leads with that name; positions are numerals too. A fact type of the metaschema holds the facts of one kind only, so
reading a kind is reading its fact types in the order written.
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

/-- A numeral read back as a number. -/
def numeral (s : String) : Nat := s.toNat?.getD 0

theorem numeral_repr (k : Nat) : numeral (Nat.repr k) = k := by simp [numeral, Nat.toNat?_repr]

/-- A uniqueness constraint as facts: the fact type it is over, then each position it spans. -/
def ucFacts (i : Nat) (u : String × List Nat) : List Fact :=
  (ucOverFT, [Nat.repr i, u.1]) :: u.2.map fun k => (ucSpansPos, [Nat.repr i, Nat.repr k])

/-- A mandatory constraint as facts: the role it is over, then each role whose players it covers. -/
def mcFacts (i : Nat) (m : List (String × Nat) × String × Nat) : List Fact :=
  (mcOverRole, [Nat.repr i, m.2.1, Nat.repr m.2.2]) :: m.1.map fun fp => (mcCoversRole, [Nat.repr i, fp.1, Nat.repr fp.2])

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

def opOf (s : String) : Join.Op :=
  if s = "<=" then .le else if s = ">" then .gt else if s = ">=" then .ge else .lt

theorem readOp_tag (o : Join.Op) : opOf (opTag o) = o := by cases o <;> decide

def negTag (b : Bool) : String := if b then "T" else "F"

theorem negTag_read (b : Bool) : (negTag b == "T") = b := by cases b <;> decide

/-- A rule as facts: the fact type it derives and its consequent's arguments, then each leg (its fact type, whether it
is denied, its arguments), then each comparison (its operator and its two arguments). -/
def ruleFacts (i : Nat) (r : Join.JRule) : List Fact :=
  (ruleDerives, Nat.repr i :: r.head :: r.out.flatMap argCells) ::
    ((r.legs.map fun l => (ruleLeg, Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells)) ++
      r.cmps.map fun c => (ruleCmp, Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b)))

/-- A schema as facts. -/
def describeC (S : CSchema) : List Fact :=
  (S.ucs.zipIdx.flatMap fun (u, i) => ucFacts i u) ++ (S.mcs.zipIdx.flatMap fun (m, i) => mcFacts i m) ++
    (S.rules.zipIdx.flatMap fun (ru, i) => ruleFacts i ru)

/-- The facts of a fact type that lead with one name. -/
def about (P : List Fact) (ft : String) (id : String) : List (List String) := (ofType P ft).filter (·.head? == some id)

/-- A schema read off facts. -/
def readC (P : List Fact) : CSchema where
  ucs := (ofType P ucOverFT).map fun row =>
    (row.getD 1 "", (about P ucSpansPos (row.getD 0 "")).map fun r => numeral (r.getD 1 ""))
  mcs := (ofType P mcOverRole).map fun row =>
    ((about P mcCoversRole (row.getD 0 "")).map (fun r => (r.getD 1 "", numeral (r.getD 2 ""))),
      row.getD 1 "", numeral (row.getD 2 ""))
  rules := (ofType P ruleDerives).map fun row =>
    { head := row.getD 1 "", out := readArgs (row.drop 2),
      legs := (about P ruleLeg (row.getD 0 "")).map fun lr =>
        { ft := lr.getD 1 "", neg := lr.getD 2 "" == "T", args := readArgs (lr.drop 3) },
      cmps := (about P ruleCmp (row.getD 0 "")).map fun cr =>
        { op := opOf (cr.getD 1 ""), a := (readArgs (cr.drop 2)).headD (.val ""),
          b := (readArgs (cr.drop 2)).getD 1 (.val "") } }

/-! ## Reading back what was described -/

private theorem ofType_append (P Q : List Fact) (ft : String) : ofType (P ++ Q) ft = ofType P ft ++ ofType Q ft := by
  simp [ofType, List.filter_append]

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
attribute [local simp] ucOverFT ucSpansPos mcOverRole mcCoversRole ruleDerives ruleLeg ruleCmp ucFacts mcFacts ruleFacts
  List.filter_map Function.comp_def List.filter_cons filter_false' filter_true' flatMap_nil'

/-- The description's facts of one fact type, element by element. -/
theorem ofType_describeC (S : CSchema) (ft : String) : ofType (describeC S) ft =
    (S.ucs.zipIdx.flatMap fun (u, i) => ofType (ucFacts i u) ft) ++
      (S.mcs.zipIdx.flatMap fun (m, i) => ofType (mcFacts i m) ft) ++
        (S.rules.zipIdx.flatMap fun (ru, i) => ofType (ruleFacts i ru) ft) := by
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
      S.rules.zipIdx.flatMap fun (r, i) => r.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells := by
  rw [ofType_describeC]; simp [ofType]

theorem ofType_ruleCmp (S : CSchema) :
    ofType (describeC S) ruleCmp =
      S.rules.zipIdx.flatMap fun (r, i) => r.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b) := by
  rw [ofType_describeC]; simp [ofType]

end names

private theorem flatMap_single {α β : Type} (l : List α) (f : α → β) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l <;> simp_all

theorem readC_describeC (S : CSchema) : readC (describeC S) = S := by
  obtain ⟨ucs, mcs, rules⟩ := S
  have hu := ofType_ucOverFT ⟨ucs, mcs, rules⟩
  have hs := ofType_ucSpansPos ⟨ucs, mcs, rules⟩
  have hm := ofType_mcOverRole ⟨ucs, mcs, rules⟩
  have hc := ofType_mcCoversRole ⟨ucs, mcs, rules⟩
  have hr := ofType_ruleDerives ⟨ucs, mcs, rules⟩
  have hl := ofType_ruleLeg ⟨ucs, mcs, rules⟩
  have hk := ofType_ruleCmp ⟨ucs, mcs, rules⟩
  simp only at hu hs hm hc hr hl hk
  simp only [readC, about, hu, hs, hm, hc, hr, hl, hk, flatMap_single, List.map_map, CSchema.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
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
  · refine (map_zipIdx_of rules _ id ?_).trans (List.map_id _)
    rintro ⟨r, i⟩ hp
    rw [Function.comp_apply]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
    rw [filter_tagged (fun r i => r.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg :: l.args.flatMap argCells)
      (fun _ _ _ hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) rules 0 r i hp,
      filter_tagged (fun r i => r.cmps.map fun c => Nat.repr i :: opTag c.op :: (argCells c.a ++ argCells c.b))
      (fun _ _ _ hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) rules 0 r i hp]
    obtain ⟨head, out, legs, cmps⟩ := r
    simp only [List.map_map, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero, readArgs_cells, negTag_read, readOp_tag, id_eq, Join.JRule.mk.injEq, true_and]
    constructor
    · conv => rhs; rw [← List.map_id legs]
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
      simp [this, readOp_tag]

/-! ## Reading a schema population -/

/-- Whether every constrained position is one of a binary fact's two, as a test. -/
def wfB (S : CSchema) : Bool :=
  S.ucs.all (fun u => u.2.all (· < 2)) && S.mcs.all (fun m => m.1.all (·.2 < 2) && decide (m.2.2 < 2)) &&
    S.rules.all fun r => r.cmps.isEmpty && r.out.length == 2

theorem wfB_iff (S : CSchema) : wfB S = true ↔ WF S := by
  simp [wfB, WF, RulesWF, and_assoc]

/-- The metaschema's fact types for a schema. -/
def metaFTs : List String := [ucOverFT, ucSpansPos, mcOverRole, mcCoversRole, ruleDerives, ruleLeg, ruleCmp]

/-- Whether a population holds a schema's description: facts of the metaschema's fact types only, each fact type
holding what the description holds, in any order. -/
def describes (S : CSchema) (Q : List Fact) : Bool :=
  Q.all (fun f => metaFTs.contains f.1) && metaFTs.all fun ft => (ofType Q ft).isPerm (ofType (describeC S) ft)

/-- A schema population read: the schema read off it, where the population holds that schema's description and the
schema is well formed; nothing otherwise. -/
def readC? (Q : List Fact) : Option CSchema :=
  if describes (readC Q) Q = true ∧ wfB (readC Q) = true then some (readC Q) else none

/-- What readC? accepts: the population holds facts of the metaschema's fact types only, each holding what the
schema's description holds, and the schema is well formed. -/
theorem readC?_sound {Q : List Fact} {S : CSchema} (h : readC? Q = some S) :
    (∀ f ∈ Q, f.1 ∈ metaFTs) ∧ (∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) ∧ WF S := by
  unfold readC? at h
  split at h
  · rename_i hc; injection h with h; subst h
    obtain ⟨hd, hw⟩ := hc
    simp only [describes, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.isPerm_iff] at hd
    exact ⟨hd.1, hd.2, (wfB_iff _).mp hw⟩
  · cases h

theorem describeC_metaFTs (S : CSchema) : ∀ f ∈ describeC S, f.1 ∈ metaFTs := by
  intro f hf
  simp only [describeC, List.mem_append, List.mem_flatMap, ucFacts, mcFacts, ruleFacts, List.mem_cons,
    List.mem_map] at hf
  simp only [metaFTs, List.mem_cons, List.not_mem_nil, or_false]
  rcases hf with (⟨_, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)⟩ <;>
    simp_all

/-- Every well-formed schema is read back from its own description. -/
theorem readC?_describeC (S : CSchema) (hS : WF S) : readC? (describeC S) = some S := by
  have hd : describes S (describeC S) = true := by
    simp only [describes, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.isPerm_iff]
    exact ⟨describeC_metaFTs S, fun _ _ => List.Perm.refl _⟩
  unfold readC?
  simp only [readC_describeC, hd, (wfB_iff S).mpr hS, and_self, ↓reduceIte]

/-! ## The root -/

/-- An app is derived from facts: an accepted schema population compiles to a command that lambda's own mu, over
lambda/base's definitions, runs to exactly Theorem 1's answer for the schema read. -/
theorem app_from_facts (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : BinOn S.binFTs (P ++ I)) :
    Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (createSpec S n P I).toV :=
  create_lambda reg S (readC?_sound hQ).2.2 n P I h

/-- The root. An app is derived from facts: the schema read off an accepted schema population, compiled, and run by
lambda's own mu for any number of rounds, answers Theorem 1's answer; the population that answer commits, where it
commits, holds the population and the input and lies below every set above them that a round leaves as it is, so where
a round adds nothing to it it is the least model of the schema's rules, and from the bound Lemma 1 counts on it always
is one: that, where every denied leg's fact type is one no rule derives (Join.DeniedFixed), the sets compared being
those that hold, of each fact type a rule denies, only the population's and the input's facts. Every
well-formed schema's description is accepted (readC?_describeC), so no app is out of its reach. -/
theorem app_from_facts_least (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S) (n : Nat)
    (P I : List Fact) (h : BinOn S.binFTs (P ++ I)) (hok : Join.DeniedFixed S.rules) :
    let M := iterSpec S.rules n (P ++ I)
    Den coreTable reg (createF S n).toV (Obj.q [popObj P, popObj I]).toV = some (createSpec S n P I).toV ∧
      createSpec S n P I = (if validSpec S M then Obj.q [popObj M, T] else Obj.q [popObj P, F]) ∧
      Finiteness.Sub (P ++ I) M ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Join.DeniedIn S.rules (P ++ I) Q' → Finiteness.Sub (stepSpec S.rules Q') Q' →
        Finiteness.Sub M Q') ∧
      (rounds S.rules (P ++ I) ≤ n → Finiteness.Sub (stepSpec S.rules M) M) :=
  ⟨app_from_facts reg Q S hQ n P I h, rfl, (iterSpec_least S.rules (P ++ I) n).1, (iterSpec_least S.rules (P ++ I) n).2,
    iterSpec_fixed S.rules hok (readC?_sound hQ).2.2.2.2 (P ++ I) n⟩

theorem coreTable_while : coreTable["WHILE"]? = none := by
  simp only [coreTable, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl

/-- The root, closing. The schema read off an accepted schema population, compiled with lambda's WHILE in place of a
number of rounds, is run by lambda's own mu to the closed population and T where that validates, and to the
population as it was and F otherwise, with no round count to choose. The closed population holds the population and
the input, a round adds nothing to it, and it lies below every set above them that a round leaves as it is and that
holds, of each fact type a rule denies, only the population's and the input's facts; where no rule derives a fact type
a rule denies it is such a set itself, so it is the least one. From Lemma 1's bound on, whatever the rules deny, it
holds exactly the facts the root's iterate holds, and it validates exactly where that does, so it commits exactly
where the root's create does. -/
theorem app_closes (reg : Reg) (Q : List Fact) (S : CSchema) (hQ : readC? Q = some S)
    (P I : List Fact) (h : BinOn S.binFTs (P ++ I)) :
    let C := closeSpec S.rules (P ++ I)
    Den coreTable reg (createWV S) (Obj.q [popObj P, popObj I]).toV = some (createWSpec S P I).toV ∧
      createWSpec S P I = (if validSpec S C then Obj.q [popObj C, T] else Obj.q [popObj P, F]) ∧
      Finiteness.Sub (P ++ I) C ∧ Finiteness.Sub (stepSpec S.rules C) C ∧
      (∀ Q', Finiteness.Sub (P ++ I) Q' → Join.DeniedIn S.rules (P ++ I) Q' → Finiteness.Sub (stepSpec S.rules Q') Q' →
        Finiteness.Sub C Q') ∧
      (Join.DeniedFixed S.rules → Join.DeniedIn S.rules (P ++ I) C) ∧
      (∀ n, rounds S.rules (P ++ I) ≤ n →
        Same C (iterSpec S.rules n (P ++ I)) ∧ validSpec S C = validSpec S (iterSpec S.rules n (P ++ I))) := by
  have hS := (readC?_sound hQ).2.2
  have hc := close_least S.rules hS.2.2 (P ++ I)
  exact ⟨createW_mu coreTable_defs coreTable_while S hS P I h, rfl, hc.1, hc.2.1, hc.2.2.1,
    hc.2.2.2, fun n hn => ⟨close_iter S.rules hS.2.2 (P ++ I) n hn,
      validSpec_same S (close_iter S.rules hS.2.2 (P ++ I) n hn)⟩⟩

end Core
