import LambdaHost.Core.Repair
import LambdaHost.Core.BuildCost
import LambdaHost.Core.Local

/-! The signed repair model runs the full stratum's round program with a
guarded initial frontier. Where no other producer can add a fact, each later
round has exactly the same frontier as closing only the selected producers.
Charge the actual program, including the guards on all producers. -/
namespace Core
open Mu Algebra Finiteness

def ImpactClosed (S : CSchema) (H : List String) : Prop :=
  ∀ r ∈ S.lv, ∀ t ∈ joinReads r, t ∈ H → r.head ∈ H

abbrev RepairStratum := List Join.JRule × List Agg.ARule

def repairRules (H : List String) (R : List Join.JRule) : List Join.JRule :=
  R.filter fun r => H.contains r.head

def repairAggs (H : List String) (A : List Agg.ARule) : List Agg.ARule :=
  A.filter fun a => H.contains a.head

def repairStrata (H : List String) (qs : List RepairStratum) : List RepairStratum :=
  qs.map fun p => (repairRules H p.1, repairAggs H p.2)

/-- A row and arity budget for the population entering a stratum
bounds the number of WHILE body iterations, without inspecting values.
The selected rules can also introduce their literal output values. -/
def repairRoundCap (R : List Join.JRule) (H : List String) (rows arity : Nat) : Nat :=
  let D := repairRules H R
  let n := rows * arity + (D.flatMap outVals).length
  rows + (D.map fun r => n ^ r.out.length).sum

theorem repairRounds_le (R : List Join.JRule) (H : List String) (s : List Fact)
    {rows arity : Nat} (hs : s.length ≤ rows) (ha : ∀ f ∈ s, f.2.length ≤ arity) :
    roundsUB (repairRules H R) s ≤ repairRoundCap R H rows arity := by
  let D := repairRules H R
  have fields : (s.flatMap Prod.snd).length ≤ rows * arity := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right arity hs)
    clear hs
    induction s with
    | nil => simp
    | cons f tail ih =>
      have hl := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      have hf := ha f List.mem_cons_self
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  have hv : (vals s).length ≤ rows * arity :=
    Nat.le_trans (length_eraseDups_le _ _ (Nat.le_refl _)) fields
  have hc : (cvals D s).length ≤ rows * arity + (D.flatMap outVals).length := by
    unfold cvals
    refine Nat.le_trans (length_eraseDups_le _ _ (Nat.le_refl _)) ?_
    rw [List.length_append]
    exact Nat.add_le_add_right hv _
  have powers : ∀ q : List Join.JRule, (q.map fun r => (cvals D s).length ^ r.out.length).sum ≤
      (q.map fun r => (rows * arity + (D.flatMap outVals).length) ^ r.out.length).sum := by
    intro q
    induction q with
    | nil => exact Nat.le_refl _
    | cons r t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.pow_le_pow_left hc _) ih
  exact Nat.add_le_add hs (powers D)

namespace Signed

def Closed (R : List Join.JRule) (H : List String) : Prop :=
  ∀ r ∈ R, ∀ t ∈ legTypes r, t ∈ H → r.head ∈ H

/-- A said leg reads a fact type of which there is no fact and which no
selected producer gives. -/
def Bare (H : List String) (s : List Fact) (r : Join.JRule) : Prop :=
  ∃ l ∈ r.legs, l.neg = false ∧ l.ft ∉ H ∧ ∀ v, (l.ft, v) ∉ s

theorem Bare.grow {H : List String} {s s' : List Fact} {r : Join.JRule} (h : Bare H s r)
    (hs : ∀ f ∈ s', f ∈ s ∨ f.1 ∈ H) : Bare H s' r :=
  have ⟨l, hl, hn, hh, he⟩ := h
  ⟨l, hl, hn, hh, fun v hv => (hs _ hv).elim (he v) hh⟩

theorem Bare.nil {H : List String} {s : List Fact} {r : Join.JRule} (h : Bare H s r) : Join.derive s r = [] :=
  have ⟨_, hl, hn, _, he⟩ := h
  derive_nil_of_said hl hn he

/-- No producer left out can add a fact: it reads no selected head, or it is
bare. -/
def Idle (R : List Join.JRule) (H : List String) (s : List Fact) : Prop :=
  ∀ r ∈ R, r.head ∈ H ∨ (∀ t ∈ legTypes r, t ∉ H) ∨ Bare H s r

theorem Closed.idle {R : List Join.JRule} {H : List String} (h : Closed R H) (s : List Fact) : Idle R H s :=
  fun r hr => (Classical.em (r.head ∈ H)).imp_right fun hn => .inl fun t ht hm => hn (h r hr t ht hm)

theorem Idle.grow {R : List Join.JRule} {H : List String} {s s' : List Fact} (h : Idle R H s)
    (hs : ∀ f ∈ s', f ∈ s ∨ f.1 ∈ H) : Idle R H s' :=
  fun r hr => (h r hr).imp_right fun h => h.imp_right fun h => h.grow hs

theorem mem_repairRules {R : List Join.JRule} {H : List String} {r : Join.JRule} (h : r ∈ repairRules H R) :
    r ∈ R ∧ r.head ∈ H := by simpa [repairRules] using h

theorem grown {R : List Join.JRule} {H : List String} {s : List Fact} :
    ∀ f ∈ growSpec (repairRules H R) s, f ∈ s ∨ f.1 ∈ H := fun _ hf =>
  (List.mem_append.mp hf).imp_right fun hf => by
    obtain ⟨r, hr, hf⟩ := List.mem_flatMap.mp (mem_newSpec.mp hf).1
    exact (derive_fst hf).1 ▸ (mem_repairRules hr).2

theorem closed {R : List Join.JRule} {H : List String} {s : List Fact} :
    ∀ f ∈ closeSpec (repairRules H R) s, f ∈ s ∨ f.1 ∈ H := by
  obtain ⟨B, hc, hB⟩ := closeSpec_appends (repairRules H R) s
  rw [hc]
  exact fun f hf => (List.mem_append.mp hf).imp_right fun hf => by
    obtain ⟨_, r, hr, he⟩ := hB f hf
    exact he ▸ (mem_repairRules hr).2

theorem folded {A : List Agg.ARule} {H : List String} {s : List Fact} :
    ∀ f ∈ aggStep (repairAggs H A) s, f ∈ s ∨ f.1 ∈ H := fun f hf =>
  (List.mem_append.mp hf).imp_right fun hf => by
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.mp hf
    exact (Agg.derive_head hf) ▸ (by simpa [repairAggs] using ha : a ∈ A ∧ a.head ∈ H).2

/-- A full round examines the same producers as a restricted round
whenever the frontier came from the selected producers. -/
theorem next (R : List Join.JRule) (H : List String) (s : List Fact) (h : Idle R H s) :
    freshQSpec R (growSpec (repairRules H R) s) (freshSpec (repairRules H R) s) =
      freshSpec (repairRules H R) (growSpec (repairRules H R) s) := by
  rw [← freshQ_eq]
  have rest : ∀ r ∈ R, r.head ∉ H → (if touches r (freshSpec (repairRules H R) s) then
      Join.derive (growSpec (repairRules H R) s) r else []) = [] := by
    intro r hr hn
    split
    · rename_i ht
      rcases (h.grow grown r hr).resolve_left hn with quiet | bare
      · obtain ⟨f, hf, ht⟩ := List.any_eq_true.mp ht
        obtain ⟨p, hp, hfp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hf).1
        exact absurd ((derive_fst hfp).1 ▸ (mem_repairRules hp).2) (quiet f.1 (List.contains_iff_mem.mp ht))
      · exact bare.nil
    · rfl
  unfold freshQSpec
  congr 1
  generalize freshSpec (repairRules H R) s = ds at rest ⊢
  generalize growSpec (repairRules H R) s = P at rest ⊢
  clear h
  induction R with
  | nil => rfl
  | cons r R ih =>
    have hi := ih fun p hp => rest p (List.mem_cons_of_mem _ hp)
    unfold repairRules at *
    cases he : H.contains r.head with
    | true => simp only [List.filter_cons, he, ↓reduceIte, List.flatMap_cons, hi]
    | false =>
      have hr := rest r List.mem_cons_self (by simpa using he)
      simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, hr, List.nil_append, hi]

private theorem derived_selected {H : List String} {s : List Fact} : ∀ R : List Join.JRule,
    (∀ r ∈ R, r.head ∈ H ∨ Bare H s r) → derivedSpec (repairRules H R) s = derivedSpec R s
  | [], _ => rfl
  | r :: R, h => by
    have hi := derived_selected R fun p hp => h p (List.mem_cons_of_mem _ hp)
    unfold repairRules derivedSpec at *
    cases he : H.contains r.head with
    | true => simp only [List.filter_cons, he, ↓reduceIte, List.flatMap_cons, hi]
    | false =>
      have hr := ((h r List.mem_cons_self).resolve_left (by simpa using he)).nil
      simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, hr, List.nil_append, hi]

/-- Where every producer left out is bare, closing the selected ones closes them all. -/
theorem close_selected (R : List Join.JRule) (H : List String) (s : List Fact)
    (h : ∀ r ∈ R, r.head ∈ H ∨ Bare H s r) : closeSpec (repairRules H R) s = closeSpec R s := by
  have derived : ∀ s, (∀ r ∈ R, r.head ∈ H ∨ Bare H s r) → newSpec (repairRules H R) s = newSpec R s := by
    intro s h
    unfold newSpec freshSpec
    rw [derived_selected R h]
  have rounds' : ∀ k s, (∀ r ∈ R, r.head ∈ H ∨ Bare H s r) → closeN (repairRules H R) k s = closeN R k s ∧
      ∀ r ∈ R, r.head ∈ H ∨ Bare H (closeN R k s) r := by
    intro k
    induction k with
    | zero => exact fun s h => ⟨rfl, h⟩
    | succ k ih =>
      intro s h
      simp only [closeN, growSpec, derived s h]
      split
      · exact ⟨rfl, h⟩
      · refine ih _ fun r hr => (h r hr).imp_right fun h => h.grow ?_
        rw [← derived s ‹_›]
        exact grown
  obtain ⟨same, bare⟩ := rounds' (rounds R s) s h
  rw [closeSpec_eq _ s (rounds R s) (by rw [same, derived _ bare]; exact close_closed R s), same]
  rfl

theorem agg_nil {H : List String} {s : List Fact} {a : Agg.ARule} (h : Bare H s a.jr) : a.keys s = [] := by
  rw [Agg.ARule.keys, Agg.ARule.rows, h.nil]; rfl

private theorem aggs_selected {H : List String} {s : List Fact} : ∀ A : List Agg.ARule,
    (∀ a ∈ A, a.head ∈ H ∨ Bare H s a.jr) →
      (repairAggs H A).flatMap (·.derive s) = A.flatMap (·.derive s) ∧
        (repairAggs H A).all (·.answers s) = A.all (·.answers s)
  | [], _ => ⟨rfl, rfl⟩
  | a :: A, h => by
    obtain ⟨h1, h2⟩ := aggs_selected A fun p hp => h p (List.mem_cons_of_mem _ hp)
    unfold repairAggs at *
    cases he : H.contains a.head with
    | true => simp only [List.filter_cons, he, ↓reduceIte, List.flatMap_cons, List.all_cons, h1, h2, and_self]
    | false =>
      have hk := agg_nil ((h a List.mem_cons_self).resolve_left (by simpa using he))
      have hd : a.derive s = [] := by simp [Agg.ARule.derive, hk]
      have hw : a.answers s = true := by simp [Agg.ARule.answers, hk]
      simp only [List.filter_cons, he, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.all_cons, hd, hw,
        List.nil_append, Bool.true_and, h1, h2, and_self]

/-- The same of a schema's strata, and each aggregate answers where the selected ones do. -/
theorem strata_selected (H : List String) : ∀ (qs : List RepairStratum) (s : List Fact),
    (∀ p ∈ qs, (∀ r ∈ p.1, r.head ∈ H ∨ Bare H s r) ∧ ∀ a ∈ p.2, a.head ∈ H ∨ Bare H s a.jr) →
      closeStrataA (repairStrata H qs) s = closeStrataA qs s ∧ answersA (repairStrata H qs) s = answersA qs s
  | [], _, _ => ⟨rfl, rfl⟩
  | (R, A) :: qs, s, h => by
    obtain ⟨hr, ha⟩ := h _ List.mem_cons_self
    have step : aggStep (repairAggs H A) s = aggStep A s ∧ (repairAggs H A).all (·.answers s) = A.all (·.answers s) :=
      ⟨congrArg (s ++ ·) (aggs_selected A ha).1, (aggs_selected A ha).2⟩
    have after : ∀ f ∈ aggStep A s, f ∈ s ∨ f.1 ∈ H := step.1 ▸ folded
    have close := close_selected R H (aggStep A s) fun r h => (hr r h).imp_right fun h => h.grow after
    have rest := strata_selected H qs (closeSpec R (aggStep A s)) fun p hp =>
      have grow : ∀ f ∈ closeSpec R (aggStep A s), f ∈ s ∨ f.1 ∈ H := close ▸ fun f hf => (closed f hf).elim (after f) .inr
      ⟨fun r h' => ((h p (List.mem_cons_of_mem _ hp)).1 r h').imp_right fun h => h.grow grow,
        fun a h' => ((h p (List.mem_cons_of_mem _ hp)).2 a h').imp_right fun h => h.grow grow⟩
    simp only [repairStrata, List.map_cons, closeStrataA, answersA, step.1, step.2, close] at rest ⊢
    exact ⟨rest.1, by rw [rest.2]⟩

def pick (k : String) (f : Form) : Form :=
  .cond (.comp (.prim "member") (.pair (.const (.a k)) (.sel 2))) (.comp f (.sel 1)) (.const (.q []))

def first (R : List Join.JRule) : Form :=
  .comp (catF (R.map fun r => pick r.head (lacksRF (allTypes R) r)))
    (.pair (.comp (slicesF (allTypes R)) (.sel 1)) (.sel 2))

def aggs (A : List Agg.ARule) : Form :=
  .pair (.comp (.prim "concat") (listF (.sel 1 :: A.map fun a => pick a.head (Agg.aggF a)))) (.sel 2)

def input (s : List Fact) (H : List String) : Obj := .q [popObj s, atoms H]

theorem pick_eval (H : List String) (x : Obj) (k : String) (f : Form) :
    evF (pick k f) (.q [x, atoms H]) =
      if H.contains k then evF f x else some (.q []) := by
  have hm : evF (.comp (.prim "member") (.pair (.const (.a k)) (.sel 2))) (.q [x, atoms H]) =
      some (tv (H.contains k)) := by
    rw [evF_comp, evF_pair, evF_const, evF_sel]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Nat.reduceSub]
    rw [evF_prim, atoms, member_atoms]
  unfold pick
  cases e : H.contains k
  · rw [evF_cond_F _ _ _ _ (by rw [hm, e]; rfl), evF_const]; rfl
  · rw [evF_cond_T _ _ _ _ (by rw [hm, e]; rfl), evF_comp, evF_sel]; rfl

private theorem selected_flat {α β : Type} (p : α → Bool) (g : α → List β) (xs : List α) :
    (xs.filter p).flatMap g = xs.flatMap fun a => if p a then g a else [] := by
  induction xs with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]

theorem first_eval (R : List Join.JRule) (H : List String) (s : List Fact) :
    evF (.pair (.sel 1) (first R)) (input s H) =
      some (.q [popObj s, popObj (freshSpec (repairRules H R) s)]) := by
  let t := Obj.q ((allTypes R).map fun k => popObj (sliceOf s k))
  have hc := cat_obj (.q [t, atoms H])
    (R.map fun r => (pick r.head (lacksRF (allTypes R) r),
      ((if H.contains r.head then Join.derive s r else []).filter fun f => !decide (f ∈ s)).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hfv
      have ht : ∀ a ∈ r.head :: legTypes r, a ∈ allTypes R := fun a ha =>
        mem_uniqS.mpr (List.mem_flatMap.mpr ⟨r, hr, ha⟩)
      rw [pick_eval, show evF (lacksRF (allTypes R) r) t = _ from lacksRF_correct s _ r ht]
      cases he : H.contains r.head <;> simp [popObj])
  rw [List.map_map] at hc
  simp only [Function.comp_def] at hc
  have hs : evF (.pair (.comp (slicesF (allTypes R)) (.sel 1)) (.sel 2)) (input s H) =
      some (.q [t, atoms H]) := by
    rw [evF_pair, evF_comp, show evF (.sel 1) (input s H) = some (popObj s) from rfl, Option.bind_some,
      slicesF_correct]; rfl
  rw [evF_pair, show evF (.sel 1) (input s H) = some (popObj s) from rfl, first, evF_comp, hs,
    Option.bind_some, Option.bind_some, hc]
  simp [popObj, freshSpec, derivedSpec, repairRules, selected_flat, List.filter_flatMap, List.map_flatMap,
    List.flatMap_map]

theorem first_pure (R : List Join.JRule) : (Form.pair (.sel 1) (first R)).usesDedup = false := by
  have hc : (catF (R.map fun r => pick r.head (lacksRF (allTypes R) r))).usesDedup = false :=
    catF_noDedup _ (by
      intro f hf
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
      simp [pick, Form.usesDedup, lacksRF_noDedup])
  simp [first, Form.usesDedup, hc, slicesF_noDedup]

theorem aggs_pure (A : List Agg.ARule) : (aggs A).usesDedup = false := by
  simp only [aggs, Form.usesDedup, Bool.or_eq_false_iff]
  refine ⟨⟨rfl, JoinForm.listF_noDedup _ fun f hf => ?_⟩, trivial⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    simp [pick, Form.usesDedup, aggF_noDedup]

theorem aggs_eval (A : List Agg.ARule) (H : List String) (s : List Fact) (hw : ∀ a ∈ A, a.WF)
    (ha : (repairAggs H A).all (·.answers s) = true) :
    evF (aggs A) (input s H) = some (input (aggStep (repairAggs H A) s) H) := by
  let rows := fun a : Agg.ARule => if H.contains a.head then a.derive s else []
  have hm : (A.map fun a => pick a.head (Agg.aggF a)).mapM (fun f => evF f (input s H)) =
      some (A.map fun a => popObj (rows a)) := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      simp only [List.map_cons, List.mapM_cons, input, pick_eval]
      unfold repairAggs at ha
      have htail : (repairAggs H A).all (·.answers s) = true := by
        unfold repairAggs
        apply List.all_eq_true.mpr
        intro b hb
        obtain ⟨hb, hp⟩ := List.mem_filter.mp hb
        exact List.all_eq_true.mp ha b (List.mem_filter.mpr ⟨List.mem_cons_of_mem a hb, hp⟩)
      have ht := ih (fun b hb => hw b (List.mem_cons_of_mem a hb)) htail
      unfold input at ht
      rw [ht]
      cases h : H.contains a.head with
      | false => simp only [rows, h, Bool.false_eq_true, ↓reduceIte]; rfl
      | true =>
        have he : a.answers s = true := List.all_eq_true.mp ha a (List.mem_filter.mpr ⟨List.mem_cons_self, h⟩)
        rw [Agg.aggF_correct a s (hw a List.mem_cons_self) he]
        simp only [rows, h, ↓reduceIte]; rfl
  have hc := prim_concat ((s.map Fact.obj) :: A.map fun a => (rows a).map Fact.obj)
  simp only [List.map_cons, List.map_map, Function.comp_def] at hc
  rw [aggs, evF_pair, evF_comp, evF_listF, List.mapM_cons, hm]
  simp only [input, evF_sel, Nat.reduceSub, Nat.sub_self, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, popObj]
  rw [evF_prim, hc]
  rw [aggStep, repairAggs, selected_flat, List.flatten_cons, List.map_append, List.map_flatMap, List.flatMap_def]
  simp [rows]

/-- A closing round grows s by the derived facts it lacks, then finds those the grown population lacks. -/
def roundCost (ps : String → Obj → Nat) (R : List Join.JRule) (H : List String) (s : List Fact) : Nat :=
  1 + (8 + addCost ps s (freshSpec (repairRules H R) s) + 1) +
    kc ps (.pair (.sel 1) (freshQF R))
      (.q [popObj (growSpec (repairRules H R) s), popObj (freshSpec (repairRules H R) s)])

/-- Charge each WHILE round's test and body over at most k rounds from s, including the final test. -/
def roundsCost (ps : String → Obj → Nat) (R : List Join.JRule) (H : List String) : Nat → List Fact → Nat
  | 0, s => 1 + kc ps pendingF (.q [popObj s, popObj (freshSpec (repairRules H R) s)])
  | k + 1, s =>
      if (newSpec (repairRules H R) s).isEmpty then
        1 + kc ps pendingF (.q [popObj s, popObj (freshSpec (repairRules H R) s)])
      else kc ps pendingF (.q [popObj s, popObj (freshSpec (repairRules H R) s)]) +
        roundCost ps R H s + roundsCost ps R H k (growSpec (repairRules H R) s)

def closeProgram (R : List Join.JRule) : V :=
  form "COMP" [(Form.sel 1).toV, roundsV R, (Form.pair (.sel 1) (first R)).toV]

def pairProgram (R : List Join.JRule) : V :=
  if R.isEmpty then (Form.prim "id").toV else form "CONS" [closeProgram R, (Form.sel 2).toV]

def pairCost (ps : String → Obj → Nat) (R : List Join.JRule) (H : List String) (s : List Fact) : Nat :=
  if R.isEmpty then 1 else
    8 + (1 + kc ps (.pair (.sel 1) (first R)) (input s H) +
      roundsCost ps R H (roundsUB (repairRules H R) s) s + 1) + 1

def stageCost (ps : String → Obj → Nat) (R : List Join.JRule) (A : List Agg.ARule)
    (H : List String) (s : List Fact) : Nat :=
  if A.isEmpty then pairCost ps R H s else
    1 + kc ps (aggs A) (input s H) + pairCost ps R H (aggStep (repairAggs H A) s)

def budget (ps : String → Obj → Nat) (H : List String) : List RepairStratum → List Fact → Nat
  | [], _ => 1
  | (R, A) :: qs, s => 1 + stageCost ps R A H s +
      budget ps H qs (closeSpec (repairRules H R) (aggStep (repairAggs H A) s))

def program (qs : List RepairStratum) : V :=
  qs.foldr (fun (rs, as) rest => form "COMP" [rest, repairStratumV rs as]) (Form.sel 1).toV

section steps
variable {defs : Defs} {reg : Reg} {ps : String → Obj → Nat}
variable (hd : BaseDefs defs) (hps : PrimSteps defs reg ps)
include hd hps

/-- The mu takes a closing round in at most roundCost steps. -/
theorem roundV_steps (R : List Join.JRule) (H : List String) (s : List Fact) (hH : Idle R H s) :
    ∃ k, Steps.Steps defs reg (roundV R)
    (Obj.q [popObj s, popObj (freshSpec (repairRules H R) s)]).toV
    (Obj.q [popObj (growSpec (repairRules H R) s),
      popObj (freshSpec (repairRules H R) (growSpec (repairRules H R) s))]).toV k ∧ k ≤ roundCost ps R H s := by
  have hb := hd.base
  obtain ⟨ka, hka, hla⟩ := addV_steps hd hps s (freshSpec (repairRules H R) s)
  have hs2 : Steps.Steps defs reg (Form.sel 2).toV (Obj.q [popObj s, popObj (freshSpec (repairRules H R) s)]).toV
      (popObj (freshSpec (repairRules H R) s)).toV 1 := by
    rw [toV_pair]; exact steps_sel2 _ _
  have hcons : Steps.Steps defs reg (form "CONS" [addV, (Form.sel 2).toV])
      (Obj.q [popObj s, popObj (freshSpec (repairRules H R) s)]).toV
      (Obj.q [popObj (growSpec (repairRules H R) s), popObj (freshSpec (repairRules H R) s)]).toV (8 + ka + 1) := by
    rw [toV_pair (popObj (growSpec (repairRules H R) s))]; exact steps_cons2 hb hka hs2
  obtain ⟨kp, hkp, hlp⟩ := steps_form hd hps (freshQF_noDedup R)
    (x := .q [popObj (growSpec (repairRules H R) s), popObj (freshSpec (repairRules H R) s)])
    (v := .q [popObj (growSpec (repairRules H R) s),
      popObj (freshSpec (repairRules H R) (growSpec (repairRules H R) s))]) (by
      rw [evF_pair, show evF (.sel 1)
        (.q [popObj (growSpec (repairRules H R) s), popObj (freshSpec (repairRules H R) s)]) =
        some (popObj (growSpec (repairRules H R) s)) from rfl, freshQF_correct, next R H s hH]
      rfl)
  refine ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hcons, hkp, rfl⟩, ?_⟩
  simp only [roundCost]
  omega

/-- Where k closing rounds close s, the mu takes closing's rounds in at most roundsCost steps. -/
theorem roundsV_steps (R : List Join.JRule) (H : List String) :
    ∀ k s, Idle R H s → (newSpec (repairRules H R) (closeN (repairRules H R) k s)).isEmpty = true →
    ∃ K, Steps.Steps defs reg (roundsV R) (Obj.q [popObj s, popObj (freshSpec (repairRules H R) s)]).toV
      (Obj.q [popObj (closeN (repairRules H R) k s),
        popObj (freshSpec (repairRules H R) (closeN (repairRules H R) k s))]).toV K ∧ K ≤ roundsCost ps R H k s
  | 0, s, _, h => by
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (f := pendingF) rfl (pendingF_correct s (freshSpec (repairRules H R) s))
    simp only [closeN] at h ⊢
    rw [newSpec_isEmpty] at h
    refine ⟨1 + a, steps_while_stop hd.while_ ha (by simp only [isT_tv, h, Bool.not_true]), ?_⟩
    simp only [roundsCost]
    omega
  | k + 1, s, hH, h => by
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (f := pendingF) rfl (pendingF_correct s (freshSpec (repairRules H R) s))
    by_cases he : (newSpec (repairRules H R) s).isEmpty = true
    · simp only [closeN, he, ↓reduceIte] at h ⊢
      have hf : (freshSpec (repairRules H R) s).isEmpty = true := by rw [← newSpec_isEmpty]; exact he
      refine ⟨1 + a, steps_while_stop hd.while_ ha (by simp only [isT_tv, hf, Bool.not_true]), ?_⟩
      simp only [roundsCost, he, ↓reduceIte]
      omega
    · have hc : closeN (repairRules H R) (k + 1) s = closeN (repairRules H R) k (growSpec (repairRules H R) s) := by
        simp [closeN, he]
      rw [hc] at h ⊢
      have hf : (freshSpec (repairRules H R) s).isEmpty = false := by
        rw [← newSpec_isEmpty]; simpa using he
      obtain ⟨c, hc', hlc⟩ := roundV_steps hd hps R H s hH
      obtain ⟨K, hK, hlK⟩ := roundsV_steps R H k (growSpec (repairRules H R) s) (hH.grow grown) h
      refine ⟨a + c + K, steps_while_step hd.while_ ha (by simp only [isT_tv, hf, Bool.not_false]) hc' hK, ?_⟩
      simp only [Bool.not_eq_true] at he
      simp only [roundsCost, he, Bool.false_eq_true, ↓reduceIte]
      omega

theorem pairProgram_steps (R : List Join.JRule) (H : List String) (s : List Fact) (h : Idle R H s) :
    ∃ k, Steps.Steps defs reg (pairProgram R) (input s H).toV
      (input (closeSpec (repairRules H R) s) H).toV k ∧ k ≤ pairCost ps R H s := by
  unfold pairProgram pairCost
  split
  · rename_i hr
    have h0 : closeSpec (repairRules H R) s = s := by
      have e : R = [] := List.isEmpty_iff.mp hr
      rw [e, closeSpec]
      cases rounds (repairRules H []) s <;> rfl
    rw [h0]
    exact ⟨1, steps_id hd _, Nat.le_refl _⟩
  · have hb := hd.base
    let D := repairRules H R
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (first_pure R) (first_eval R H s)
    have closed : (newSpec D (closeN D (roundsUB D s) s)).isEmpty = true := by
      change (newSpec D (closeSpecFast D s)).isEmpty = true
      rw [← closeSpec_eq_closeSpecFast]
      exact close_closed D s
    obtain ⟨b, hb', hlb⟩ := roundsV_steps hd hps R H _ _ h closed
    rw [show closeN D (roundsUB D s) s = closeSpec D s from
      (congrFun (congrFun closeSpec_eq_closeSpecFast D) s).symm] at hb'
    have h3 : Steps.Steps defs reg (Form.sel 1).toV
        (Obj.q [popObj (closeSpec D s), popObj (freshSpec D (closeSpec D s))]).toV
        (popObj (closeSpec D s)).toV 1 := by
      rw [toV_pair]; exact steps_sel1 _ _
    have hs2 : Steps.Steps defs reg (Form.sel 2).toV (input s H).toV (atoms H).toV 1 := by
      rw [input, toV_pair]; exact steps_sel2 _ _
    rw [show (input (closeSpec D s) H).toV = _ from toV_pair _ _]
    refine ⟨_, steps_cons2 hb (steps_comp3 hb.comp ha hb' h3) hs2, ?_⟩
    dsimp only [D] at hlb
    omega

theorem stage_steps (R : List Join.JRule) (A : List Agg.ARule) (H : List String)
    (s : List Fact) (h : Idle R H s) (hw : ∀ a ∈ A, a.WF) (ha : (repairAggs H A).all (·.answers s) = true) :
    ∃ k, Steps.Steps defs reg (repairStratumV R A) (input s H).toV
      (input (closeSpec (repairRules H R) (aggStep (repairAggs H A) s)) H).toV k ∧
        k ≤ stageCost ps R A H s := by
  have eq : repairStratumV R A = if A.isEmpty then pairProgram R
       else form "COMP" [pairProgram R, (aggs A).toV] := rfl
  rw [eq, stageCost]
  split
  · rename_i he
    rw [List.isEmpty_iff.mp he, show repairAggs H [] = [] from rfl, aggStep_nil]
    exact pairProgram_steps hd hps R H s h
  · obtain ⟨a, ha', hla⟩ := steps_form hd hps (aggs_pure A) (aggs_eval A H s hw ha)
    obtain ⟨b, hb, hlb⟩ := pairProgram_steps hd hps R H (aggStep (repairAggs H A) s) (h.grow folded)
    exact ⟨_, (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, ha', hb, rfl⟩, by omega⟩

theorem program_steps (S : CSchema) (H : List String) (hw : ∀ a ∈ S.aggs, a.WF) :
    ∀ (qs : List RepairStratum) (s : List Fact), Idle S.rules H s → (∀ p ∈ qs, p ∈ strataA S) → answersA (repairStrata H qs) s = true →
      ∃ k, Steps.Steps defs reg (program qs) (input s H).toV
        (popObj (closeStrataA (repairStrata H qs) s)).toV k ∧ k ≤ budget ps H qs s
  | [], s, _, _, _ => by
    rw [input, toV_pair]
    exact ⟨1, steps_sel1 _ _, Nat.le_refl _⟩
  | (R, A) :: qs, s, h, hm, ha => by
    obtain ⟨hr, hg⟩ := mem_strataA (hm _ List.mem_cons_self)
    have hR : Idle R H s := fun r hr' => h r (hr r hr')
    simp only [repairStrata, List.map_cons, answersA, Bool.and_eq_true] at ha
    obtain ⟨a, ha', hla⟩ := stage_steps hd hps R A H s hR (fun a h' => hw a (hg a h')) ha.1
    obtain ⟨b, hb, hlb⟩ := program_steps S H hw qs _ (h.grow fun f hf => (closed f hf).elim (folded f) .inr) (fun p hp => hm p (List.mem_cons_of_mem _ hp)) ha.2
    exact ⟨_, (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, ha', hb, rfl⟩, by simp only [budget]; omega⟩

end steps
end Signed

theorem ImpactClosed.idle {S : CSchema} {H : List String} (h : ImpactClosed S H) (s : List Fact) :
    Signed.Idle S.rules H s :=
  Signed.Closed.idle (fun r hr t ht hm => h r (rule_lv hr) t (by simpa [joinReads, legTypes] using ht) hm) s

/-- The charge for the actual generated signed repair model. -/
def repairCost (ps : String → Obj → Nat) (S : CSchema) (H : List String) (s : List Fact) : Nat :=
  Signed.budget ps H (strataA S) s

/-- Closing at the impacted heads takes at most this many mu steps.
The population is the repair input after removing invalidated heads.
Storage, effects, and external timing are outside this evaluator bound. -/
theorem repairModelV_steps {defs : Defs} {reg : Reg} {ps : String → Obj → Nat}
    (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) (S : CSchema) (H : List String) (s : List Fact)
    (h : Signed.Idle S.rules H s) (hw : ∀ a ∈ S.aggs, a.WF) (ha : answersA (repairStrata H (strataA S)) s = true) :
    ∃ k, Steps.Steps defs reg (repairModelV S) (Obj.q [popObj s, atoms H]).toV
      (popObj (closeStrataA (repairStrata H (strataA S)) s)).toV k ∧ k ≤ repairCost ps S H s :=
  Signed.program_steps hd hps S H hw _ s h (fun _ hp => hp) ha

end Core
