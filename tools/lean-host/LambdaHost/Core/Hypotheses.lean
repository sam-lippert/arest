import LambdaHost.Core.Root
import LambdaHost.Core.DedupRuns
/-
LEMMA 1'S HYPOTHESES, OF THE CORE'S RULES (the paper's Corollary 1). Lemma 1 asks that the rules' negation be
stratified, that every base operation they use be total, and that no value-introducing rule lie on a cycle. The second
and third hold of the core's rules by construction: their one kind of base operation is a comparison of two values,
which is total, and they introduce no value, since a derived fact's values are the population's or the ones its rule
names, so closing stays among Lemma 1's candidates (stratSpec_cand). The first, stratification, is decided by each
rule's level (Core.Strata: stratB), exactly as the paper's reachability query over the rules' dependency graph decides
it (stratB_iff_stratified, over Finiteness.stratifiedB), a query the mu answers over the schema's facts
(Core.StratQuery: stratV), and create closes the strata in order, so a rule may deny a fact type a rule of a lower
stratum derives: closing every rule at once could derive a fact of the denying rule while the fact it denies is still to
be derived, and the strata closed in order do not (twoStrata). Where every denied leg's fact type is one no rule derives
(Join.DeniedFixed), the rules are one stratum (strata_fixed), and that condition is a restriction over the schema's
facts, as Corollary 1 has the graph hypotheses decided by such restrictions: deniedFixedF asks whether any fact type the
RuleHasLeg facts of denied legs name is one the RuleDerivesFactType facts name, and answers T exactly where none is,
over any population whose facts of each fact type of the metaschema are those of a schema's description, in any order
(deniedFixedF_describes), the mu answering the same (deniedFixedF_mu). The reader refuses a schema population whose
rules are not stratified (readC?, Core.Root), and admission an extension whose extended rules are not (admitB,
Core.Represent).
-/
namespace Core
open Mu Algebra

/-- The fact types the schema's rules derive, as its facts give them: the second value of each RuleDerivesFactType
fact. -/
def derivedFTsF : Form := .comp (.alpha (.sel 2)) (rowsF ruleDerives)

/-- Whether a RuleHasLeg fact is of a denied leg: its third value is T. -/
def deniedLegF : Form := .comp (.prim "eq") (.pair (.sel 3) (.const (.a "T")))

/-- The fact types the schema's rules deny: the second value of each RuleHasLeg fact of a denied leg. -/
def deniedFTsF : Form := .comp (.alpha (.sel 2)) (.comp (.filter deniedLegF) (rowsF ruleLeg))

/-- The one-stratum condition as a query over the schema's facts: no fact type a rule denies is one a rule derives. -/
def deniedFixedF : Form :=
  .comp (.prim "null") (.comp (.filter (.prim "member")) (.comp (.prim "distr") (.pair deniedFTsF derivedFTsF)))

/-- The fact types a schema population's rule facts say are derived. -/
def headsOf (Q : List Fact) : List String := (ofType Q ruleDerives).map fun x => x.getD 1 ""

/-- The fact types a schema population's rule facts say are denied. -/
def deniedOf (Q : List Fact) : List String :=
  ((ofType Q ruleLeg).filter fun x => x.getD 2 "" == "T").map fun x => x.getD 1 ""

/-- The second value of a fact's row. -/
theorem sel2_row (x : List String) (h : 2 ≤ x.length) : evF (.sel 2) (row x) = some (.a (x.getD 1 "")) := by
  rw [row, evF_sel]
  simp only [Nat.add_one_sub_one, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 1 < x.length), Option.map_some, Option.getD_some]

/-- Whether a RuleHasLeg fact's row is of a denied leg. -/
theorem deniedLeg_row (x : List String) (h : 3 ≤ x.length) :
    evF deniedLegF (row x) = some (tv (x.getD 2 "" == "T")) := by
  rw [deniedLegF, evF_comp, evF_pair, row, evF_sel, evF_const]
  simp only [Nat.add_one_sub_one, List.getElem?_map, List.getElem?_eq_getElem (by omega : 2 < x.length),
    Option.map_some, Option.bind_some, List.getD_eq_getElem?_getD, Option.getD_some]
  rw [evF_prim, prim_eq, beq_atoms]

/-- The query's fact types derived are those the RuleDerivesFactType facts name, in their order. -/
theorem derivedFTs_correct (Q : List Fact) (hD : ∀ x ∈ ofType Q ruleDerives, 2 ≤ x.length) :
    evF derivedFTsF (popObj Q) = some (.q ((headsOf Q).map .a)) := by
  rw [derivedFTsF, evF_comp, rows_correct, Option.bind_some, evF_alpha,
    mapM_some (evF (.sel 2)) (fun o => .a ((o.seq?.getD []).filterMap Obj.atom? |>.getD 1 ""))]
  · simp [headsOf, row, Obj.seq?, Obj.atom?, Function.comp_def]
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    rw [sel2_row x (hD x hx)]
    simp [row, Obj.seq?, Obj.atom?, Function.comp_def]

/-- The query's fact types denied are those the RuleHasLeg facts of denied legs name, in their order. -/
theorem deniedFTs_correct (Q : List Fact) (hL : ∀ x ∈ ofType Q ruleLeg, 3 ≤ x.length) :
    evF deniedFTsF (popObj Q) = some (.q ((deniedOf Q).map .a)) := by
  rw [deniedFTsF, evF_comp, evF_comp, rows_correct, Option.bind_some, evF_filter _ _ (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [deniedLeg_row x (hL x hx)]; rfl), Option.bind_some, evF_alpha]
  have hf : ((ofType Q ruleLeg).map row).filter (fun y => holds (evF deniedLegF y)) =
      ((ofType Q ruleLeg).filter fun x => x.getD 2 "" == "T").map row := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x hx
    simp only [Function.comp_apply]
    rw [deniedLeg_row x (hL x hx), holds_tv]
  rw [hf, mapM_some (evF (.sel 2)) (fun o => .a ((o.seq?.getD []).filterMap Obj.atom? |>.getD 1 ""))]
  · simp [deniedOf, row, Obj.seq?, Obj.atom?, Function.comp_def]
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    have h3 := hL x (List.mem_filter.mp hx).1
    rw [sel2_row x (by omega)]
    simp [row, Obj.seq?, Obj.atom?, Function.comp_def]

/-- The core's rules introduce no value, so closing stays among Lemma 1's candidates: the population's facts and each
rule's head over as many of the values the population's facts and the rules' consequents hold as its consequent has
arguments. -/
theorem closeSpec_cand (R : List Join.JRule) (P : List Fact) :
    Finiteness.Sub (closeSpec R P) (cand R P) := by
  obtain ⟨B, hB, -, -, hs⟩ :=
    closeN_adds R P (rounds R P) [] List.nodup_nil (by simp) (by simpa using sub_cand R P)
  have hc : closeSpec R P = P ++ B := by simpa [closeSpec] using hB
  rw [hc]
  exact hs

/-- What the query answers of a schema population whose rule facts hold the values it reads: whether no fact type its
rule facts say is denied is one they say is derived. -/
theorem deniedFixedF_correct (Q : List Fact) (hD : ∀ x ∈ ofType Q ruleDerives, 2 ≤ x.length)
    (hL : ∀ x ∈ ofType Q ruleLeg, 3 ≤ x.length) :
    evF deniedFixedF (popObj Q) = some (tv !((deniedOf Q).any fun d => decide (d ∈ headsOf Q))) := by
  rw [deniedFixedF, evF_comp, evF_comp, evF_comp, evF_pair, deniedFTs_correct Q hL, Option.bind_some,
    derivedFTs_correct Q hD, Option.bind_some, Option.bind_some, evF_prim, prim_distr, Option.bind_some,
    evF_filter _ _ (by
      intro y hy
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
      rw [evF_prim, prim_member]; rfl), Option.bind_some, evF_prim, prim_null]
  congr 2
  rw [List.filter_map, List.isEmpty_map, filter_isEmpty]
  congr 1
  rw [List.any_map]
  congr 1
  funext d
  simp only [Function.comp_apply, evF_prim, prim_member, any_beq_atoms, holds_tv]

private theorem exists_zipIdx {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i, (a, i) ∈ l.zipIdx := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr hi⟩

/-- A schema's description names as derived exactly the fact types its rules derive. -/
theorem mem_headsOf_describeC (S : CSchema) (d : String) :
    d ∈ headsOf (describeC S) ↔ ∃ r ∈ S.rules, r.head = d := by
  simp only [headsOf, ofType_ruleDerives, List.mem_map, List.mem_flatMap, List.mem_singleton]
  constructor
  · rintro ⟨x, ⟨⟨r, i⟩, hri, rfl⟩, rfl⟩
    exact ⟨r, List.fst_mem_of_mem_zipIdx hri, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi⟩ := exists_zipIdx hr
    exact ⟨_, ⟨⟨r, i⟩, hi, rfl⟩, by simp⟩

/-- A schema's description names as denied exactly the fact types its rules' denied legs are of. -/
theorem mem_deniedOf_describeC (S : CSchema) (d : String) :
    d ∈ deniedOf (describeC S) ↔ ∃ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = true ∧ l.ft = d := by
  simp only [deniedOf, ofType_ruleLeg, List.mem_map, List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨x, ⟨⟨⟨r, i⟩, hri, l, hl, rfl⟩, hT⟩, rfl⟩
    refine ⟨r, List.fst_mem_of_mem_zipIdx hri, l, hl, ?_, by simp⟩
    simpa [negTag_read] using hT
  · rintro ⟨r, hr, l, hl, hn, rfl⟩
    obtain ⟨i, hi⟩ := exists_zipIdx hr
    exact ⟨_, ⟨⟨⟨r, i⟩, hi, l, hl, rfl⟩, by simp [negTag, hn]⟩, by simp⟩

/-- Each RuleDerivesFactType fact of a schema's description holds the values the query reads. -/
theorem ruleDerives_rows (S : CSchema) : ∀ x ∈ ofType (describeC S) ruleDerives, 2 ≤ x.length := by
  intro x hx
  rw [ofType_ruleDerives] at hx
  simp only [List.mem_flatMap, List.mem_singleton] at hx
  obtain ⟨⟨r, i⟩, _, rfl⟩ := hx
  simp

/-- Each RuleHasLeg fact of a schema's description holds the values the query reads. -/
theorem ruleLeg_rows (S : CSchema) : ∀ x ∈ ofType (describeC S) ruleLeg, 3 ≤ x.length := by
  intro x hx
  rw [ofType_ruleLeg] at hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨r, i⟩, _, l, _, rfl⟩ := hx
  simp

/-- Over a population whose facts of each fact type of the metaschema are those of a schema's description, in any order,
the query answers whether the schema's rules deny no fact type a rule derives. -/
theorem deniedFixedF_describes (S : CSchema) (Q : List Fact)
    (hp : ∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) :
    evF deniedFixedF (popObj Q) = some (tv (Join.deniedFixedB S.rules)) := by
  have hD := hp ruleDerives (by simp [metaFTs])
  have hL := hp ruleLeg (by simp [metaFTs])
  rw [deniedFixedF_correct Q (fun x hx => ruleDerives_rows S x (hD.subset hx))
    (fun x hx => ruleLeg_rows S x (hL.subset hx))]
  have hh : ∀ d, d ∈ headsOf Q ↔ ∃ r ∈ S.rules, r.head = d := fun d => by
    rw [← mem_headsOf_describeC]; exact (hD.map _).mem_iff
  have hn : ∀ d, d ∈ deniedOf Q ↔ ∃ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = true ∧ l.ft = d := fun d => by
    rw [← mem_deniedOf_describeC]; exact ((hL.filter _).map _).mem_iff
  congr 2
  apply Bool.eq_iff_iff.mpr
  rw [Join.deniedFixedB_iff, Bool.not_eq_true', List.any_eq_false]
  simp only [decide_eq_true_eq]
  constructor
  · intro h r hr l hl hneg r' hr' he
    exact h l.ft ((hn _).mpr ⟨r, hr, l, hl, hneg, rfl⟩) ((hh _).mpr ⟨r', hr', he⟩)
  · intro h d hd hm
    obtain ⟨r, hr, l, hl, hneg, rfl⟩ := (hn d).mp hd
    obtain ⟨r', hr', he⟩ := (hh _).mp hm
    exact h r hr l hl hneg r' hr' he

/-- The query applies no dedup, so the mu answers it as evF does, with no bound on the population (bridge_pure). -/
theorem deniedFixedF_noDedup : deniedFixedF.usesDedup = false := rfl

/-- Run by lambda's own mu over lambda/base's definitions, under any registered functions, the query answers over a
population whose facts of each fact type of the metaschema are those of a schema's description, in any order whether the
schema's rules deny no fact type a rule derives. -/
theorem deniedFixedF_mu (reg : Reg) (S : CSchema) (Q : List Fact)
    (hp : ∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) :
    Den dedupTable reg deniedFixedF.toV (popObj Q).toV = some (tv (Join.deniedFixedB S.rules)).toV :=
  bridge_pure dedupTable_defs.toCoreDefs deniedFixedF deniedFixedF_noDedup _ _ (deniedFixedF_describes S Q hp)

/-- A stratified rule set of two strata: B(x, y) if A(x, y), and C(x, y) if A(x, y) and it is not true that B(x, y).
C's rule denies the fact type B's derives, a stratum below it. -/
def twoStrata : List Join.JRule :=
  [{ head := "B", out := [.var 0, .var 1], legs := [{ ft := "A", args := [.var 0, .var 1] }] },
   { head := "C", out := [.var 0, .var 1],
     legs := [{ ft := "A", args := [.var 0, .var 1] }, { ft := "B", args := [.var 0, .var 1], neg := true }] }]

/-- The one-stratum condition is stricter than stratification: the rule set is stratified and fails it, and closing
every rule at once over A(1, 2) derives C(1, 2) in the round that derives B(1, 2), where closing the strata in order, as
create does, holds B(1, 2) and no C(1, 2). -/
example : stratB twoStrata = true ∧ Join.deniedFixedB twoStrata = false ∧
    ("B", ["1", "2"]) ∈ closeSpec twoStrata [("A", ["1", "2"])] ∧
    ("C", ["1", "2"]) ∈ closeSpec twoStrata [("A", ["1", "2"])] ∧
    ("B", ["1", "2"]) ∈ stratSpec twoStrata [("A", ["1", "2"])] ∧
    ("C", ["1", "2"]) ∉ stratSpec twoStrata [("A", ["1", "2"])] := by
  decide

end Core
