import LambdaHost.Core.Hypotheses
/-
COROLLARY 1'S STRATIFICATION QUERY, AS RULES THE MU CLOSES. Corollary 1 has the graph hypotheses decided by queries over
the schema's facts, and stratification by reachability over the rules' dependency graph (Finiteness.stratifiedB): no
denied edge lies on a cycle. That query is stated here over the facts that describe a schema (Core.Root: describeC),
as the mu answers it:

* a restriction reads the dependency graph off the rule facts (edgesF): each RuleDerivesFactType fact joined with the
  RuleHasLeg facts of its rule gives a fact of `Fact Type depends on Fact Type` for each leg, and of
  `Fact Type depends negatively on Fact Type` for each denied one; an aggregate's AggregateIsOverJoin and
  AggregateHasLeg facts give both for each leg, since the levels stand an aggregate as a rule denying each leg of its
  join (CSchema.lv);
* rules close it (reachRules), by the closing every derivation runs (closeV):
  `Fact Type1 reaches Fact Type2 if Fact Type1 depends on Fact Type2`,
  `Fact Type1 reaches Fact Type3 if Fact Type1 reaches Fact Type2 and Fact Type2 depends on Fact Type3`, and
  `Fact Type1 is on a negative cycle if Fact Type1 depends negatively on Fact Type2 and Fact Type2 reaches Fact Type1`;
* and the answer is whether no fact type is on a negative cycle (stratV).

The closed rules hold of `Fact Type reaches Fact Type` exactly the pairs a path joins (negCycle_empty_iff), and the
answer is the rules' and aggregates' stratification, stratB, over any population whose facts of each fact type of the
metaschema are those of a schema's description, in any order (stratV_describes), the mu answering it (stratV_mu). A
denied edge from a fact type to itself is a cycle of one edge, so the query needs no separate test for it.
-/
namespace Core
open Finiteness Mu Algebra

/-! ### The dependency graph's fact types and the query's rules -/

/-- `Fact Type1 depends on Fact Type2`: a rule deriving the first has a leg of the second (Definition 7's edge). -/
def dependsOn := "FactTypeDependsOnFactType"

/-- `Fact Type1 depends negatively on Fact Type2`: a rule deriving the first denies a leg of the second, or an aggregate
deriving the first folds a join with a leg of it. -/
def dependsNeg := "FactTypeDependsNegativelyOnFactType"

/-- `Fact Type1 reaches Fact Type2`: a path of dependencies leads from the first to the second. -/
def reachesFT := "FactTypeReachesFactType"

/-- `Fact Type is on a negative cycle`: it depends negatively on a fact type that reaches it. -/
def negCycle := "FactTypeIsOnANegativeCycle"

/-- `Fact Type1 reaches Fact Type2 if Fact Type1 depends on Fact Type2`. -/
def reachBase : Join.JRule :=
  { head := reachesFT, out := [.var 0, .var 1], legs := [{ ft := dependsOn, args := [.var 0, .var 1] }] }

/-- `Fact Type1 reaches Fact Type3 if Fact Type1 reaches Fact Type2 and Fact Type2 depends on Fact Type3`. -/
def reachStep : Join.JRule :=
  { head := reachesFT, out := [.var 0, .var 2],
    legs := [{ ft := reachesFT, args := [.var 0, .var 1] }, { ft := dependsOn, args := [.var 1, .var 2] }] }

/-- The rule
`Fact Type1 is on a negative cycle if Fact Type1 depends negatively on Fact Type2 and Fact Type2 reaches Fact Type1`. -/
def negCycleRule : Join.JRule :=
  { head := negCycle, out := [.var 0],
    legs := [{ ft := dependsNeg, args := [.var 0, .var 1] }, { ft := reachesFT, args := [.var 1, .var 0] }] }

/-- The reachability query as rules. -/
def reachRules : List Join.JRule := [reachBase, reachStep, negCycleRule]

theorem reachRules_positive : ∀ r ∈ reachRules, Join.Positive r := by
  simp [reachRules, reachBase, reachStep, negCycleRule, Join.Positive]

theorem reachBase_derive {C : List Fact} {f : Fact} :
    f ∈ Join.derive C reachBase ↔ ∃ a b, (dependsOn, [a, b]) ∈ C ∧ f = (reachesFT, [a, b]) := by
  rw [Join.mem_derive (reachRules_positive _ (by simp [reachRules])) ((Join.safeB_iff _).mp rfl)]
  constructor
  · rintro ⟨σ, hl, -, rfl⟩
    exact ⟨σ 0, σ 1, hl _ (List.mem_singleton_self _), rfl⟩
  · rintro ⟨a, b, h, rfl⟩
    refine ⟨fun i => if i = 0 then a else b, ?_, by simp [reachBase], by simp [reachBase, Join.ev]⟩
    intro l hl
    simp only [reachBase, List.mem_singleton] at hl
    subst hl
    simpa [Join.ev] using h

theorem reachStep_derive {C : List Fact} {f : Fact} :
    f ∈ Join.derive C reachStep ↔
      ∃ a b c, (reachesFT, [a, b]) ∈ C ∧ (dependsOn, [b, c]) ∈ C ∧ f = (reachesFT, [a, c]) := by
  rw [Join.mem_derive (reachRules_positive _ (by simp [reachRules])) ((Join.safeB_iff _).mp rfl)]
  constructor
  · rintro ⟨σ, hl, -, rfl⟩
    exact ⟨σ 0, σ 1, σ 2, hl _ List.mem_cons_self, hl _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  · rintro ⟨a, b, c, h1, h2, rfl⟩
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, ?_, by simp [reachStep],
      by simp [reachStep, Join.ev]⟩
    intro l hl
    simp only [reachStep, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Join.ev] using h1
    · simpa [Join.ev] using h2

theorem negCycleRule_derive {C : List Fact} {f : Fact} :
    f ∈ Join.derive C negCycleRule ↔
      ∃ h g, (dependsNeg, [h, g]) ∈ C ∧ (reachesFT, [g, h]) ∈ C ∧ f = (negCycle, [h]) := by
  rw [Join.mem_derive (reachRules_positive _ (by simp [reachRules])) ((Join.safeB_iff _).mp rfl)]
  constructor
  · rintro ⟨σ, hl, -, rfl⟩
    exact ⟨σ 0, σ 1, hl _ List.mem_cons_self, hl _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
  · rintro ⟨h, g, h1, h2, rfl⟩
    refine ⟨fun i => if i = 0 then h else g, ?_, by simp [negCycleRule], by simp [negCycleRule, Join.ev]⟩
    intro l hl
    simp only [negCycleRule, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simpa [Join.ev] using h1
    · simpa [Join.ev] using h2

/-! ### What closing the rules holds -/

/-- Every fact closing rules that deny nothing holds has a property where the population's facts have it and each
rule, over facts that have it, derives only facts that have it: the closure's induction principle. -/
theorem close_ind (R : List Join.JRule) (P : List Fact) (p : Fact → Prop) (hpos : ∀ r ∈ R, Join.Positive r)
    (hP : ∀ x ∈ P, p x) (hstep : ∀ C : List Fact, (∀ x ∈ C, p x) → ∀ r ∈ R, ∀ x ∈ Join.derive C r, p x) :
    ∀ x ∈ closeSpec R P, p x := by
  classical
  obtain ⟨hsub, hcl, hleast, -⟩ := close_least R P
  have hQ : ∀ x, x ∈ (closeSpec R P).filter (fun y => decide (p y)) ↔ x ∈ closeSpec R P ∧ p x := fun x => by
    simp
  have hPQ : Sub P ((closeSpec R P).filter fun y => decide (p y)) := fun x hx => (hQ x).mpr ⟨hsub x hx, hP x hx⟩
  have hd : Join.DeniedIn R P ((closeSpec R P).filter fun y => decide (p y)) := by
    intro r hr l hl hn
    rw [hpos r hr l hl] at hn; cases hn
  have hstepQ : Sub (stepSpec R ((closeSpec R P).filter fun y => decide (p y)))
      ((closeSpec R P).filter fun y => decide (p y)) := by
    intro x hx
    rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hxr⟩
    · exact hx
    · have hm := Join.derive_mono_denied (r := r) (fun y hy => ((hQ y).mp hy).1)
        (fun l hl hn => by rw [hpos r hr l hl] at hn; cases hn) x hxr
      exact (hQ x).mpr ⟨hcl x (mem_stepSpec.mpr (Or.inr ⟨r, hr, hm⟩)),
        hstep _ (fun y hy => ((hQ y).mp hy).2) r hr x hxr⟩
  intro x hx
  exact ((hQ x).mp (hleast _ hPQ hd hstepQ x hx)).2

/-- The edges a population's `Fact Type depends on Fact Type` facts give. -/
def depOf (s : List Fact) : List (String × String) :=
  (ofType s dependsOn).filterMap fun v => match v with
    | [a, b] => some (a, b)
    | _ => none

theorem mem_depOf {s : List Fact} {a b : String} : (a, b) ∈ depOf s ↔ (dependsOn, [a, b]) ∈ s := by
  constructor
  · intro h
    obtain ⟨v, hv, he⟩ := List.mem_filterMap.mp h
    rcases v with _ | ⟨a', _ | ⟨b', _ | ⟨c', w⟩⟩⟩ <;> simp at he
    obtain ⟨rfl, rfl⟩ := he
    exact mem_ofType.mp hv
  · intro h
    exact List.mem_filterMap.mpr ⟨[a, b], mem_ofType.mpr h, rfl⟩

/-- What each fact of the closing has: a dependency is the population's, a reaching is a path, and a fact type on a
negative cycle depends negatively on one a path leads back from. -/
def ReachInv (s : List Fact) (x : Fact) : Prop :=
  (x.1 = dependsOn → x ∈ s) ∧ (x.1 = dependsNeg → x ∈ s) ∧
    (x.1 = reachesFT → ∃ a b, x.2 = [a, b] ∧ Path (depOf s) a b) ∧
      (x.1 = negCycle → ∃ h g, x.2 = [h] ∧ (dependsNeg, [h, g]) ∈ s ∧ Path (depOf s) g h)

theorem reach_ne_dep : reachesFT ≠ dependsOn := by simp [reachesFT, dependsOn]
theorem reach_ne_neg : reachesFT ≠ dependsNeg := by simp [reachesFT, dependsNeg]
theorem reach_ne_cycle : reachesFT ≠ negCycle := by simp [reachesFT, negCycle]
theorem cycle_ne_dep : negCycle ≠ dependsOn := by simp [negCycle, dependsOn]
theorem cycle_ne_neg : negCycle ≠ dependsNeg := by simp [negCycle, dependsNeg]
theorem dep_ne_neg : dependsOn ≠ dependsNeg := by simp [dependsOn, dependsNeg]

/-- Of a population of dependencies, closing the rules holds only what ReachInv says. -/
theorem reach_sound (s : List Fact) (hs : ∀ x ∈ s, x.1 = dependsOn ∨ x.1 = dependsNeg) :
    ∀ x ∈ closeSpec reachRules s, ReachInv s x := by
  refine close_ind reachRules s (ReachInv s) reachRules_positive ?_ ?_
  · intro x hx
    refine ⟨fun _ => hx, fun _ => hx, fun h => ?_, fun h => ?_⟩
    · rcases hs x hx with e | e <;> rw [e] at h
      · exact absurd h.symm reach_ne_dep
      · exact absurd h.symm reach_ne_neg
    · rcases hs x hx with e | e <;> rw [e] at h
      · exact absurd h.symm cycle_ne_dep
      · exact absurd h.symm cycle_ne_neg
  · intro C hC r hr x hx
    simp only [reachRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · obtain ⟨a, b, hab, rfl⟩ := reachBase_derive.mp hx
      have hs' := (hC _ hab).1 rfl
      refine ⟨fun h => absurd h reach_ne_dep, fun h => absurd h reach_ne_neg,
        fun _ => ⟨a, b, rfl, Path.edge (mem_depOf.mpr hs')⟩, fun h => absurd h reach_ne_cycle⟩
    · obtain ⟨a, b, c, h1, h2, rfl⟩ := reachStep_derive.mp hx
      obtain ⟨a', b', he, hp⟩ := (hC _ h1).2.2.1 rfl
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨fun h => absurd h reach_ne_dep, fun h => absurd h reach_ne_neg,
        fun _ => ⟨a, c, rfl, Path.step hp (mem_depOf.mpr ((hC _ h2).1 rfl))⟩, fun h => absurd h reach_ne_cycle⟩
    · obtain ⟨h, g, h1, h2, rfl⟩ := negCycleRule_derive.mp hx
      obtain ⟨g', h', he, hp⟩ := (hC _ h2).2.2.1 rfl
      simp only [List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨fun e => absurd e cycle_ne_dep, fun e => absurd e cycle_ne_neg, fun e => absurd e.symm reach_ne_cycle,
        fun _ => ⟨h, g, rfl, (hC _ h1).2.1 rfl, hp⟩⟩

/-- Closing the rules holds that a fact type reaches another wherever a path of dependencies joins them. -/
theorem reach_complete (s : List Fact) {a b : String} (h : Path (depOf s) a b) :
    (reachesFT, [a, b]) ∈ closeSpec reachRules s := by
  obtain ⟨hsub, hcl, -, -⟩ := close_least reachRules s
  induction h with
  | edge he =>
    exact hcl _ (mem_stepSpec.mpr (Or.inr ⟨reachBase, by simp [reachRules],
      reachBase_derive.mpr ⟨_, _, hsub _ (mem_depOf.mp he), rfl⟩⟩))
  | step _ he ih =>
    exact hcl _ (mem_stepSpec.mpr (Or.inr ⟨reachStep, by simp [reachRules],
      reachStep_derive.mpr ⟨_, _, _, ih, hsub _ (mem_depOf.mp he), rfl⟩⟩))

/-- Of a population of dependencies, closing the rules leaves no fact type on a negative cycle exactly where no path
leads back from a fact type to one that depends negatively on it. -/
theorem negCycle_empty_iff (s : List Fact) (hs : ∀ x ∈ s, x.1 = dependsOn ∨ x.1 = dependsNeg) :
    (ofType (closeSpec reachRules s) negCycle).isEmpty = true ↔
      ∀ h g, (dependsNeg, [h, g]) ∈ s → ¬ Path (depOf s) g h := by
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hE h g hn hp
    obtain ⟨hsub, hcl, -, -⟩ := close_least reachRules s
    have hc : (negCycle, [h]) ∈ closeSpec reachRules s :=
      hcl _ (mem_stepSpec.mpr (Or.inr ⟨negCycleRule, by simp [reachRules],
        negCycleRule_derive.mpr ⟨h, g, hsub _ hn, reach_complete s hp, rfl⟩⟩))
    exact hE [h] (mem_ofType.mpr hc)
  · intro H v hv
    obtain ⟨h, g, rfl, hn, hp⟩ := (reach_sound s hs _ (mem_ofType.mp hv)).2.2.2 rfl
    exact H h g hn hp

/-! ### The dependency graph, read off the schema's facts -/

/-- Each fact of one fact type paired with each of another's, as the pairs of their rows, kept where the two rows lead
with one value: a rule's or an aggregate's fact paired with each fact of its legs. -/
def joinedF (over leg : String) : Form :=
  .comp (.filter (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 1) (.sel 2)))))
    (.comp (.prim "concat") (.comp (.alpha (.prim "distl")) (.comp (.prim "distr") (.pair (rowsF over) (rowsF leg)))))

/-- A dependency as a fact of a fact type: the second value of the pair's first row, then of its second. -/
def edgeF (ft : String) : Form :=
  .comp (.prim "apndl") (.pair (.const (.a ft)) (listF [.comp (.sel 2) (.sel 1), .comp (.sel 2) (.sel 2)]))

/-- The dependency graph as facts, read off a schema's facts: a dependency for each leg of each rule and each
aggregate, and a negative one for each denied leg of a rule and each leg of an aggregate. -/
def edgesF : Form :=
  catF [.comp (.alpha (edgeF dependsOn)) (joinedF ruleDerives ruleLeg),
    .comp (.alpha (edgeF dependsNeg)) (.comp (.filter (.comp deniedLegF (.sel 2))) (joinedF ruleDerives ruleLeg)),
    .comp (.alpha (edgeF dependsOn)) (joinedF aggOver aggLeg),
    .comp (.alpha (edgeF dependsNeg)) (joinedF aggOver aggLeg)]

/-- What joinedF answers: the pairs of rows that lead with one value. -/
def legPairs (Q : List Fact) (over leg : String) : List (List String × List String) :=
  ((ofType Q over).flatMap fun x => (ofType Q leg).map fun y => (x, y)).filter fun p => p.1.getD 0 "" == p.2.getD 0 ""

/-- A pair's dependency as a fact. -/
def edgeOf (ft : String) (p : List String × List String) : Fact := (ft, [p.1.getD 1 "", p.2.getD 1 ""])

/-- What edgesF answers. -/
def edgeSpec (Q : List Fact) : List Fact :=
  (legPairs Q ruleDerives ruleLeg).map (edgeOf dependsOn) ++
    ((((legPairs Q ruleDerives ruleLeg).filter fun p => p.2.getD 2 "" == "T").map (edgeOf dependsNeg)) ++
      ((legPairs Q aggOver aggLeg).map (edgeOf dependsOn) ++ (legPairs Q aggOver aggLeg).map (edgeOf dependsNeg)))

theorem sel1_row (x : List String) (h : 1 ≤ x.length) : evF (.sel 1) (row x) = some (.a (x.getD 0 "")) := by
  rw [row, evF_sel]
  simp only [Nat.sub_self, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 0 < x.length), Option.map_some, Option.getD_some]

/-- Each element of one list paired with each of another's. -/
theorem cross_correct (a b : Form) (x : Obj) (as bs : List Obj) (ha : evF a x = some (.q as))
    (hb : evF b x = some (.q bs)) :
    evF (.comp (.prim "concat") (.comp (.alpha (.prim "distl")) (.comp (.prim "distr") (.pair a b)))) x =
      some (.q (as.flatMap fun u => bs.map fun w => .q [u, w])) := by
  rw [evF_comp, evF_comp, evF_comp, evF_pair, ha, hb]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, Option.bind_some, evF_alpha,
    mapM_some (evF (.prim "distl")) (fun o => match o with | .q [u, _] => .q (bs.map fun w => .q [u, w]) | o => o)]
  · rw [Option.map_some, Option.bind_some, List.map_map]
    have : ((fun o => match o with | .q [u, _] => Obj.q (bs.map fun w => .q [u, w]) | o => o) ∘
        fun y => Obj.q [y, .q bs]) = Obj.q ∘ fun u => bs.map fun w => .q [u, w] := by
      funext u; rfl
    rw [this, ← List.map_map, evF_prim, prim_concat, List.flatMap]
  · intro o ho
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ho
    exact (evF_prim _ _).trans (prim_distl u bs)

theorem mapM_over_map {α β γ : Type} (f : β → Option γ) (h : α → β) (k : α → γ) :
    ∀ l : List α, (∀ a ∈ l, f (h a) = some (k a)) → (l.map h).mapM f = some (l.map k)
  | [], _ => rfl
  | a :: l, H => by
    rw [List.map_cons, List.mapM_cons, H a (by simp), mapM_over_map f h k l (fun b hb => H b (by simp [hb]))]
    rfl

/-- A pair of rows as an object. -/
def pairRows (p : List String × List String) : Obj := .q [row p.1, row p.2]

theorem joined_correct (Q : List Fact) (over leg : String) (hO : ∀ x ∈ ofType Q over, 1 ≤ x.length)
    (hL : ∀ x ∈ ofType Q leg, 1 ≤ x.length) :
    evF (joinedF over leg) (popObj Q) = some (.q ((legPairs Q over leg).map pairRows)) := by
  have hv : ∀ p ∈ (ofType Q over).flatMap (fun x => (ofType Q leg).map fun y => (x, y)),
      evF (.comp (.prim "eq") (.pair (.comp (.sel 1) (.sel 1)) (.comp (.sel 1) (.sel 2)))) (pairRows p) =
        some (tv (p.1.getD 0 "" == p.2.getD 0 "")) := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ : ∃ x ∈ ofType Q over, ∃ y ∈ ofType Q leg, p = (x, y) := by
      simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨x, hx, y, hy, rfl⟩ := hp
      exact ⟨x, hx, y, hy, rfl⟩
    simp only [pairRows, evF_comp, evF_pair, evF_sel, Nat.sub_self, List.getElem?_cons_zero, Option.bind_some,
      List.getElem?_cons_succ, sel1_row x (hO x hx), sel1_row y (hL y hy), evF_prim, prim_eq, beq_atoms]
  have hl : ((ofType Q over).map row).flatMap (fun u => ((ofType Q leg).map row).map fun w => Obj.q [u, w]) =
      ((ofType Q over).flatMap fun x => (ofType Q leg).map fun y => (x, y)).map pairRows := by
    simp [List.flatMap_map, List.map_flatMap]
    rfl
  rw [joinedF, evF_comp, cross_correct _ _ _ _ _ (rows_correct Q over) (rows_correct Q leg), Option.bind_some, hl,
    evF_filter _ _ (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      rw [hv p hp]; rfl)]
  rw [List.filter_map, legPairs]
  congr 2
  congr 1
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply, hv p hp, holds_tv]

theorem edgeF_pair (ft : String) (x y : List String) (hx : 2 ≤ x.length) (hy : 2 ≤ y.length) :
    evF (edgeF ft) (pairRows (x, y)) = some (edgeOf ft (x, y)).obj := by
  simp [edgeF, pairRows, evF_comp, evF_pair, evF_const, evF_listF, evF_sel, sel2_row x hx, sel2_row y hy, evF_prim,
    prim_apndl, edgeOf, Fact.obj]

theorem edges_part (ft : String) (ps : List (List String × List String))
    (h2 : ∀ p ∈ ps, 2 ≤ p.1.length ∧ 2 ≤ p.2.length) :
    evF (.alpha (edgeF ft)) (.q (ps.map pairRows)) = some (.q ((ps.map (edgeOf ft)).map Fact.obj)) := by
  rw [evF_alpha, mapM_over_map _ pairRows (fun p => (edgeOf ft p).obj) ps (fun p hp => edgeF_pair ft p.1 p.2
    (h2 p hp).1 (h2 p hp).2)]
  simp [List.map_map]

theorem mem_legPairs {Q : List Fact} {over leg : String} {p : List String × List String} :
    p ∈ legPairs Q over leg ↔ p.1 ∈ ofType Q over ∧ p.2 ∈ ofType Q leg ∧ p.1.getD 0 "" = p.2.getD 0 "" := by
  obtain ⟨x, y⟩ := p
  simp [legPairs, List.mem_filter, List.mem_flatMap, List.mem_map, and_assoc]

/-- What the restriction answers of a schema population whose rule and aggregate facts hold the values it reads. -/
theorem edgesF_correct (Q : List Fact) (hD : ∀ x ∈ ofType Q ruleDerives, 2 ≤ x.length)
    (hL : ∀ x ∈ ofType Q ruleLeg, 3 ≤ x.length) (hAO : ∀ x ∈ ofType Q aggOver, 2 ≤ x.length)
    (hAL : ∀ x ∈ ofType Q aggLeg, 2 ≤ x.length) :
    evF edgesF (popObj Q) = some (popObj (edgeSpec Q)) := by
  have hR := joined_correct Q ruleDerives ruleLeg (fun x hx => by have := hD x hx; omega)
    (fun x hx => by have := hL x hx; omega)
  have hA := joined_correct Q aggOver aggLeg (fun x hx => by have := hAO x hx; omega)
    (fun x hx => by have := hAL x hx; omega)
  have h2R : ∀ p ∈ legPairs Q ruleDerives ruleLeg, 2 ≤ p.1.length ∧ 2 ≤ p.2.length := fun p hp => by
    obtain ⟨h1, h2, -⟩ := mem_legPairs.mp hp
    exact ⟨hD _ h1, by have := hL _ h2; omega⟩
  have h2A : ∀ p ∈ legPairs Q aggOver aggLeg, 2 ≤ p.1.length ∧ 2 ≤ p.2.length := fun p hp => by
    obtain ⟨h1, h2, -⟩ := mem_legPairs.mp hp
    exact ⟨hAO _ h1, hAL _ h2⟩
  have hF : evF (.filter (.comp deniedLegF (.sel 2))) (.q ((legPairs Q ruleDerives ruleLeg).map pairRows)) =
      some (.q (((legPairs Q ruleDerives ruleLeg).filter fun p => p.2.getD 2 "" == "T").map pairRows)) := by
    have hv : ∀ p ∈ legPairs Q ruleDerives ruleLeg,
        evF (.comp deniedLegF (.sel 2)) (pairRows p) = some (tv (p.2.getD 2 "" == "T")) := by
      intro p hp
      rw [evF_comp, pairRows, evF_sel]
      simp only [Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
      exact deniedLeg_row p.2 (hL _ (mem_legPairs.mp hp).2.1)
    rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      rw [hv p hp]; rfl), List.filter_map]
    congr 2
    congr 1
    apply List.filter_congr
    intro p hp
    simp only [Function.comp_apply, hv p hp, holds_tv]
  have hc := cat_obj (popObj Q)
    [(.comp (.alpha (edgeF dependsOn)) (joinedF ruleDerives ruleLeg),
        ((legPairs Q ruleDerives ruleLeg).map (edgeOf dependsOn)).map Fact.obj),
      (.comp (.alpha (edgeF dependsNeg)) (.comp (.filter (.comp deniedLegF (.sel 2))) (joinedF ruleDerives ruleLeg)),
        ((((legPairs Q ruleDerives ruleLeg).filter fun p => p.2.getD 2 "" == "T").map (edgeOf dependsNeg)).map
          Fact.obj)),
      (.comp (.alpha (edgeF dependsOn)) (joinedF aggOver aggLeg),
        ((legPairs Q aggOver aggLeg).map (edgeOf dependsOn)).map Fact.obj),
      (.comp (.alpha (edgeF dependsNeg)) (joinedF aggOver aggLeg),
        ((legPairs Q aggOver aggLeg).map (edgeOf dependsNeg)).map Fact.obj)]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl | rfl | rfl
      · rw [evF_comp, hR, Option.bind_some, edges_part _ _ h2R]
      · rw [evF_comp, evF_comp, hR, Option.bind_some, hF, Option.bind_some,
          edges_part _ _ (fun p hp => h2R p (List.mem_filter.mp hp).1)]
      · rw [evF_comp, hA, Option.bind_some, edges_part _ _ h2A]
      · rw [evF_comp, hA, Option.bind_some, edges_part _ _ h2A])
  rw [edgesF]
  refine hc.trans ?_
  simp [popObj, edgeSpec, List.map_append]

/-! ### The graph the schema's description gives -/

/-- A rule's or an aggregate's fact and a fact of one of its legs, that leg denied where only denied ones are asked
for, give a dependency from the one's second value to the other's. -/
def JoinEdge (Q : List Fact) (over leg : String) (all : Bool) (a b : String) : Prop :=
  ∃ x ∈ ofType Q over, ∃ y ∈ ofType Q leg,
    x.getD 0 "" = y.getD 0 "" ∧ (all || y.getD 2 "" == "T") = true ∧ x.getD 1 "" = a ∧ y.getD 1 "" = b

theorem mem_edgeSpec (Q : List Fact) (ft a b : String) :
    (ft, [a, b]) ∈ edgeSpec Q ↔
      (ft = dependsOn ∧ (JoinEdge Q ruleDerives ruleLeg true a b ∨ JoinEdge Q aggOver aggLeg true a b)) ∨
        (ft = dependsNeg ∧ (JoinEdge Q ruleDerives ruleLeg false a b ∨ JoinEdge Q aggOver aggLeg true a b)) := by
  simp only [edgeSpec, List.mem_append, List.mem_map, List.mem_filter, edgeOf, Prod.mk.injEq, List.cons.injEq,
    and_true, JoinEdge, Bool.true_or, Bool.false_or, beq_iff_eq]
  constructor
  · rintro (⟨p, hp, rfl, h1, h2⟩ | ⟨p, ⟨hp, hT⟩, rfl, h1, h2⟩ | ⟨p, hp, rfl, h1, h2⟩ | ⟨p, hp, rfl, h1, h2⟩) <;>
      obtain ⟨hx, hy, h0⟩ := mem_legPairs.mp hp
    · exact Or.inl ⟨rfl, Or.inl ⟨p.1, hx, p.2, hy, h0, trivial, h1, h2⟩⟩
    · exact Or.inr ⟨rfl, Or.inl ⟨p.1, hx, p.2, hy, h0, hT, h1, h2⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨p.1, hx, p.2, hy, h0, trivial, h1, h2⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨p.1, hx, p.2, hy, h0, trivial, h1, h2⟩⟩
  · rintro (⟨rfl, ⟨x, hx, y, hy, h0, -, h1, h2⟩ | ⟨x, hx, y, hy, h0, -, h1, h2⟩⟩ |
      ⟨rfl, ⟨x, hx, y, hy, h0, hT, h1, h2⟩ | ⟨x, hx, y, hy, h0, -, h1, h2⟩⟩)
    · exact Or.inl ⟨(x, y), mem_legPairs.mpr ⟨hx, hy, h0⟩, rfl, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨(x, y), mem_legPairs.mpr ⟨hx, hy, h0⟩, rfl, h1, h2⟩))
    · exact Or.inr (Or.inl ⟨(x, y), ⟨mem_legPairs.mpr ⟨hx, hy, h0⟩, hT⟩, rfl, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨(x, y), mem_legPairs.mpr ⟨hx, hy, h0⟩, rfl, h1, h2⟩))

theorem edgeSpec_fts (Q : List Fact) : ∀ x ∈ edgeSpec Q, x.1 = dependsOn ∨ x.1 = dependsNeg := by
  intro x hx
  simp only [edgeSpec, List.mem_append, List.mem_map, List.mem_filter, edgeOf] at hx
  rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem joinEdge_congr {Q Q' : List Fact} {over leg : String} (h1 : ∀ x, x ∈ ofType Q over ↔ x ∈ ofType Q' over)
    (h2 : ∀ x, x ∈ ofType Q leg ↔ x ∈ ofType Q' leg) (all : Bool) (a b : String) :
    JoinEdge Q over leg all a b ↔ JoinEdge Q' over leg all a b := by
  simp only [JoinEdge, h1, h2]

/-- The joins a description holds, of rules or of aggregates, give a dependency exactly for each leg of each join,
denied where only denied ones are asked for. -/
theorem joinEdge_rows (R : List Join.JRule) (all : Bool) (a b : String) :
    (∃ x ∈ R.zipIdx.flatMap (fun (r, i) => [Nat.repr i :: r.head :: r.out.flatMap argCells]),
      ∃ y ∈ R.zipIdx.flatMap (fun (r, i) => r.legs.map fun l => Nat.repr i :: l.ft :: negTag l.neg ::
        l.args.flatMap argCells),
        x.getD 0 "" = y.getD 0 "" ∧ (all || y.getD 2 "" == "T") = true ∧ x.getD 1 "" = a ∧ y.getD 1 "" = b) ↔
      ∃ r ∈ R, ∃ l ∈ r.legs, (all || l.neg) = true ∧ r.head = a ∧ l.ft = b := by
  constructor
  · rintro ⟨x, hx, y, hy, h0, hT, h1, h2⟩
    simp only [List.mem_flatMap, List.mem_singleton, List.mem_map] at hx hy
    obtain ⟨⟨r, i⟩, hri, rfl⟩ := hx
    obtain ⟨⟨r', i'⟩, hri', l, hl, rfl⟩ := hy
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 hT
    have hii : i = i' := Nat.repr_injective h0
    subst hii
    have hr : r = r' := by
      have e1 := List.mem_zipIdx_iff_getElem?.mp hri
      have e2 := List.mem_zipIdx_iff_getElem?.mp hri'
      simp only at e1 e2
      rw [e1] at e2; exact Option.some.inj e2
    subst hr
    refine ⟨r, List.fst_mem_of_mem_zipIdx hri, l, hl, ?_, h1, h2⟩
    rwa [negTag_read] at hT
  · rintro ⟨r, hr, l, hl, hT, rfl, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hz : (r, i) ∈ R.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simpa using hi)
    refine ⟨_, List.mem_flatMap.mpr ⟨(r, i), hz, List.mem_singleton_self _⟩,
      _, List.mem_flatMap.mpr ⟨(r, i), hz, List.mem_map.mpr ⟨l, hl, rfl⟩⟩, rfl, ?_, rfl, rfl⟩
    simpa [negTag_read] using hT

theorem joinEdge_rules (S : CSchema) (all : Bool) (a b : String) :
    JoinEdge (describeC S) ruleDerives ruleLeg all a b ↔ ∃ r ∈ S.rules, ∃ l ∈ r.legs, (all || l.neg) = true ∧
      r.head = a ∧ l.ft = b := by
  rw [JoinEdge, ofType_ruleDerives, ofType_ruleLeg]
  exact joinEdge_rows S.rules all a b

theorem joinEdge_aggs (S : CSchema) (a b : String) :
    JoinEdge (describeC S) aggOver aggLeg true a b ↔ ∃ g ∈ S.aggs, ∃ l ∈ g.jr.legs, g.jr.head = a ∧ l.ft = b := by
  rw [JoinEdge, ofType_aggOver, ofType_aggLeg, joinEdge_rows (S.aggs.map (·.jr)) true a b]
  constructor
  · rintro ⟨_, hr, l, hl, -, h1, h2⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact ⟨g, hg, l, hl, h1, h2⟩
  · rintro ⟨g, hg, l, hl, h1, h2⟩
    exact ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, l, hl, rfl, h1, h2⟩

/-- The levels' graph's edges: a leg of a rule, or of an aggregate's join. -/
theorem lv_depEdge (S : CSchema) (ha : ∀ g ∈ S.aggs, g.jr.head = g.head) (a b : String) :
    (a, b) ∈ depEdges S.lv ↔ (∃ r ∈ S.rules, ∃ l ∈ r.legs, r.head = a ∧ l.ft = b) ∨
      ∃ g ∈ S.aggs, ∃ l ∈ g.jr.legs, g.jr.head = a ∧ l.ft = b := by
  rw [mem_depEdges, CSchema.lv]
  simp only [List.mem_append, List.mem_map, Agg.ARule.stand]
  constructor
  · rintro ⟨r, hr | ⟨g, hg, rfl⟩, l, hl, rfl, rfl⟩
    · exact Or.inl ⟨r, hr, l, hl, rfl, rfl⟩
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact Or.inr ⟨g, hg, l', hl', ha g hg, rfl⟩
  · rintro (⟨r, hr, l, hl, rfl, rfl⟩ | ⟨g, hg, l, hl, rfl, rfl⟩)
    · exact ⟨r, Or.inl hr, l, hl, rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨g, hg, rfl⟩, { l with neg := true }, List.mem_map.mpr ⟨l, hl, rfl⟩, (ha g hg).symm, rfl⟩

/-- The levels' graph's denied edges: a denied leg of a rule, or any leg of an aggregate's join. -/
theorem lv_negEdge (S : CSchema) (ha : ∀ g ∈ S.aggs, g.jr.head = g.head) (a b : String) :
    (a, b) ∈ negEdges S.lv ↔ (∃ r ∈ S.rules, ∃ l ∈ r.legs, l.neg = true ∧ r.head = a ∧ l.ft = b) ∨
      ∃ g ∈ S.aggs, ∃ l ∈ g.jr.legs, g.jr.head = a ∧ l.ft = b := by
  rw [mem_negEdges, CSchema.lv]
  simp only [List.mem_append, List.mem_map, Agg.ARule.stand]
  constructor
  · rintro ⟨r, hr | ⟨g, hg, rfl⟩, l, hl, hn, rfl, rfl⟩
    · exact Or.inl ⟨r, hr, l, hl, hn, rfl, rfl⟩
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact Or.inr ⟨g, hg, l', hl', ha g hg, rfl⟩
  · rintro (⟨r, hr, l, hl, hn, rfl, rfl⟩ | ⟨g, hg, l, hl, rfl, rfl⟩)
    · exact ⟨r, Or.inl hr, l, hl, hn, rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨g, hg, rfl⟩, { l with neg := true }, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl, (ha g hg).symm,
        rfl⟩

theorem path_congr {E E' : List (String × String)} (h : ∀ e, e ∈ E ↔ e ∈ E') {a b : String} (hp : Path E a b) :
    Path E' a b := by
  induction hp with
  | edge he => exact Path.edge ((h _).mp he)
  | step _ he ih => exact Path.step ih ((h _).mp he)

/-- The levels are stratified exactly where no path leads back from a fact type to one that depends negatively on it:
the reachability query, a denied edge from a fact type to itself being a path back of one edge. -/
theorem stratB_lv_iff (R : List Join.JRule) :
    stratB R = true ↔ ∀ h g, (h, g) ∈ negEdges R → ¬ Path (depEdges R) g h := by
  rw [stratB_iff_stratified, stratifiedB_iff _ _ _ (depEdges_closed R)]
  constructor
  · intro H h g hn
    exact (H (h, g) hn).2
  · intro H e he
    refine ⟨fun heq => ?_, H e.1 e.2 he⟩
    obtain ⟨r, hr, l, hl, -, h1, h2⟩ := mem_negEdges.mp he
    apply H e.1 e.2 he
    rw [← heq]
    exact Path.edge (mem_depEdges.mpr ⟨r, hr, l, hl, h1, heq ▸ h2⟩)

/-! ### The query -/

/-- The stratification query: the dependency graph read off the schema's facts, closed by the reachability rules, and
whether no fact type is on a negative cycle. -/
def stratV : V :=
  form "COMP" [(Form.comp (.prim "null") (rowsF negCycle)).toV, closeV reachRules, edgesF.toV]

theorem edgesF_noDedup : edgesF.usesDedup = false := rfl

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hdd : DedupSpec defs reg)
include hd hdd

/-- The mu answers the query as the closing does. -/
theorem stratV_den (Q : List Fact) (hD : ∀ x ∈ ofType Q ruleDerives, 2 ≤ x.length)
    (hL : ∀ x ∈ ofType Q ruleLeg, 3 ≤ x.length) (hAO : ∀ x ∈ ofType Q aggOver, 2 ≤ x.length)
    (hAL : ∀ x ∈ ofType Q aggLeg, 2 ≤ x.length) :
    Den defs reg stratV (popObj Q).toV =
      some (tv (ofType (closeSpec reachRules (edgeSpec Q)) negCycle).isEmpty).toV := by
  have hb := hd.base
  rw [stratV, Den_comp defs reg hb.comp, compL, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ edgesF_noDedup _ _ (edgesF_correct Q hD hL hAO hAL), Option.bind_some,
    closeV_den hd hdd reachRules _ _ (close_closed reachRules (edgeSpec Q)), Option.bind_some]
  refine bridge_pure hd _ rfl _ _ ?_
  rw [evF_comp, rows_correct, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  rfl

end mu

theorem aggOver_rows (S : CSchema) : ∀ x ∈ ofType (describeC S) aggOver, 2 ≤ x.length := by
  intro x hx
  rw [ofType_aggOver] at hx
  simp only [List.mem_flatMap, List.mem_singleton] at hx
  obtain ⟨⟨r, i⟩, _, rfl⟩ := hx
  simp

theorem aggLeg_rows (S : CSchema) : ∀ x ∈ ofType (describeC S) aggLeg, 2 ≤ x.length := by
  intro x hx
  rw [ofType_aggLeg] at hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨r, i⟩, _, l, _, rfl⟩ := hx
  simp

/-- Over a population whose facts of each fact type of the metaschema are those of a schema's description, in any
order, the closing leaves no fact type on a negative cycle exactly where the schema's rules and aggregates are
stratified. -/
theorem stratV_describes (S : CSchema) (Q : List Fact)
    (hp : ∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) (ha : ∀ g ∈ S.aggs, g.jr.head = g.head) :
    (ofType (closeSpec reachRules (edgeSpec Q)) negCycle).isEmpty = stratB S.lv := by
  have hm : ∀ ft ∈ metaFTs, ∀ x, x ∈ ofType Q ft ↔ x ∈ ofType (describeC S) ft := fun ft hft x =>
    (hp ft hft).mem_iff
  have hRD := hm ruleDerives (by simp [metaFTs])
  have hRL := hm ruleLeg (by simp [metaFTs])
  have hAO := hm aggOver (by simp [metaFTs])
  have hAL := hm aggLeg (by simp [metaFTs])
  have hdep : ∀ a b, (dependsOn, [a, b]) ∈ edgeSpec Q ↔ (a, b) ∈ depEdges S.lv := by
    intro a b
    simp only [mem_edgeSpec, joinEdge_congr hRD hRL, joinEdge_congr hAO hAL, joinEdge_rules, joinEdge_aggs,
      lv_depEdge S ha]
    simp [dep_ne_neg]
  have hneg : ∀ a b, (dependsNeg, [a, b]) ∈ edgeSpec Q ↔ (a, b) ∈ negEdges S.lv := by
    intro a b
    simp only [mem_edgeSpec, joinEdge_congr hRD hRL, joinEdge_congr hAO hAL, joinEdge_rules, joinEdge_aggs,
      lv_negEdge S ha]
    simp [dep_ne_neg.symm]
  have hE : ∀ e, e ∈ depOf (edgeSpec Q) ↔ e ∈ depEdges S.lv := fun e => by
    obtain ⟨a, b⟩ := e
    rw [mem_depOf, hdep]
  apply Bool.eq_iff_iff.mpr
  rw [negCycle_empty_iff _ (edgeSpec_fts Q), stratB_lv_iff]
  constructor
  · intro H h g hn hp
    exact H h g ((hneg h g).mpr hn) (path_congr (fun e => (hE e).symm) hp)
  · intro H h g hn hp
    exact H h g ((hneg h g).mp hn) (path_congr hE hp)

/-- Corollary 1's stratification query, answered by the mu: over a population whose facts of each fact type of the
metaschema are those of a schema's description, in any order, and under any registered functions, it answers whether
the schema's rules and aggregates are stratified. -/
theorem stratV_mu (reg : Reg) (S : CSchema) (Q : List Fact)
    (hp : ∀ ft ∈ metaFTs, (ofType Q ft).Perm (ofType (describeC S) ft)) (ha : ∀ g ∈ S.aggs, g.jr.head = g.head) :
    Den dedupTable reg stratV (popObj Q).toV = some (tv (stratB S.lv)).toV := by
  have hrows : ∀ ft ∈ metaFTs, ∀ n, (∀ x ∈ ofType (describeC S) ft, n ≤ x.length) →
      ∀ x ∈ ofType Q ft, n ≤ x.length := fun ft hft n h x hx => h x ((hp ft hft).subset hx)
  rw [stratV_den dedupTable_core (dedupSpec dedupTable_defs) Q
    (hrows ruleDerives (by simp [metaFTs]) 2 (ruleDerives_rows S))
    (hrows ruleLeg (by simp [metaFTs]) 3 (ruleLeg_rows S))
    (hrows aggOver (by simp [metaFTs]) 2 (aggOver_rows S))
    (hrows aggLeg (by simp [metaFTs]) 2 (aggLeg_rows S)), stratV_describes S Q hp ha]


/-! ### Examples -/

/-- What the query's closing answers of a schema's description. -/
def stratQ (S : CSchema) : Bool := (ofType (closeSpec reachRules (edgeSpec (describeC S))) negCycle).isEmpty

/-- A rule that denies the fact type it derives: P(x) if A(x) and it is not true that P(x). -/
def selfDenial : List Join.JRule :=
  [{ head := "P", out := [.var 0],
     legs := [{ ft := "A", args := [.var 0] }, { ft := "P", args := [.var 0], neg := true }] }]

/-- Two rules on a cycle through a denial: Q(x) if A(x) and it is not true that R(x), and R(x) if Q(x). -/
def twoRuleCycle : List Join.JRule :=
  [{ head := "Q", out := [.var 0],
     legs := [{ ft := "A", args := [.var 0] }, { ft := "R", args := [.var 0], neg := true }] },
   { head := "R", out := [.var 0], legs := [{ ft := "Q", args := [.var 0] }] }]

/-- A count of the facts of a fact type, its head that fact type or another. -/
def countAgg (head ft : String) : Agg.ARule :=
  { head := head, jr := { head := head, out := [.var 0, .var 1], legs := [{ ft := ft, args := [.var 0, .var 1] }] },
    nkey := 1, pos := 1, op := .count }

#guard stratQ { ucs := [], mcs := [], rules := twoStrata } && stratB twoStrata
#guard !stratQ { ucs := [], mcs := [], rules := selfDenial } && !stratB selfDenial
#guard !stratQ { ucs := [], mcs := [], rules := twoRuleCycle } && !stratB twoRuleCycle
#guard stratQ { ucs := [], mcs := [], rules := twoStrata, aggs := [countAgg "N" "C"] } &&
  stratB ({ ucs := [], mcs := [], rules := twoStrata, aggs := [countAgg "N" "C"] } : CSchema).lv
#guard !stratQ { ucs := [], mcs := [], rules := [], aggs := [countAgg "N" "N"] } &&
  !stratB ({ ucs := [], mcs := [], rules := [], aggs := [countAgg "N" "N"] } : CSchema).lv

end Core
