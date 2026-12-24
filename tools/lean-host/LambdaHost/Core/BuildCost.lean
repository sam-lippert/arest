import LambdaHost.Core.Close
import LambdaHost.Core.PrimCost
/-
WHAT BUILDING AN APP'S MODEL TAKES IN STEPS OF THE MU. The model is the population closed stratum by stratum, each
stratum's aggregates and then its rules by lambda's WHILE (Core.Close: closeStrataAV). Its forms are counted by the
mu's charges (Core.MuCost: muK), kc being that count at an operand, and the WHILE loops by their rounds: where the mu
takes at most ps steps for each primitive the core names, for dedup on a list it is asked to keep once (PrimSteps,
DedupSteps), it takes a closing round in at most roundCost (roundV_steps) and the rounds k closing takes in at most
roundsCost (roundsV_steps), so closes a population in at most closeCost (closeV_steps), and builds the model of every population whose aggregates answer in at
most strataCost (closeStrataAV_steps): the count of each form the build applies, at the population it applies it to,
summed over the strata and their rounds, with the loops' own steps. Core.PrimCost states ps for lambda/base's
definitions.
-/
namespace Core
open Mu Algebra

/-- What the mu's charges (muK) count for a form at an operand where it answers, and 0 where it answers nothing. -/
def kc (ps : String → Obj → Nat) (f : Form) (x : Obj) : Nat := ((evK (muK ps) f x).map Prod.snd).getD 0

theorem evK_kc (ps : String → Obj → Nat) {f : Form} {x v : Obj} (h : evF f x = some v) :
    evK (muK ps) f x = some (v, kc ps f x) := by
  have hv := evK_val (muK ps) f x
  rw [h] at hv
  unfold kc
  cases he : evK (muK ps) f x with
  | none => rw [he] at hv; exact nomatch hv
  | some r =>
    obtain ⟨a, c⟩ := r
    rw [he] at hv
    simp only [Option.map_some, Option.some.injEq] at hv
    subst hv
    rfl

theorem isT_tv (b : Bool) : isT (tv b).toV = b := by rw [isT_toV]; exact holds_tv b

theorem toV_pair (a b : Obj) : (Obj.q [a, b]).toV = .q #[a.toV, b.toV] := by simp [Obj.toV, Obj.toVL]

/-- A closing round as one form: s grown by the derived facts it lacks, then those the grown population lacks. -/
def roundF (R : List Join.JRule) : Form := .comp (.pair (.sel 1) (freshQF R)) (.pair addF (.sel 2))

/-- What a closing round takes over s, paired with the derived facts it lacks. -/
def roundCost (ps : String → Obj → Nat) (R : List Join.JRule) (s : List Fact) : Nat :=
  kc ps (roundF R) (.q [popObj s, popObj (freshSpec R s)])

/-- What closing's WHILE takes over at most k rounds from s: each round's test and the round, and the last test. -/
def roundsCost (ps : String → Obj → Nat) (R : List Join.JRule) : Nat → List Fact → Nat
  | 0, s => 1 + kc ps pendingF (.q [popObj s, popObj (freshSpec R s)])
  | k + 1, s => if (newSpec R s).isEmpty then 1 + kc ps pendingF (.q [popObj s, popObj (freshSpec R s)])
      else kc ps pendingF (.q [popObj s, popObj (freshSpec R s)]) + roundCost ps R s + roundsCost ps R k (growSpec R s)

/-- What closing s takes: pairing it with the derived facts it lacks, the rounds, and the closed population. -/
def closeCost (ps : String → Obj → Nat) (R : List Join.JRule) (k : Nat) (s : List Fact) : Nat :=
  1 + kc ps (withFreshF R) (popObj s) + roundsCost ps R k s + 1

/-- What a stratum takes over s: its aggregates, where it has any, then closing by its rules. -/
def stratCost (ps : String → Obj → Nat) (p : List Join.JRule × List Agg.ARule) (s : List Fact) : Nat :=
  if p.2.isEmpty then closeCost ps p.1 (rounds p.1 s) s
  else 1 + kc ps (aggStepF p.2) (popObj s) + closeCost ps p.1 (rounds p.1 (aggStep p.2 s)) (aggStep p.2 s)

/-- What the strata take over s, in order: each over what the strata before it close. -/
def strataCost (ps : String → Obj → Nat) : List (List Join.JRule × List Agg.ARule) → List Fact → Nat
  | [], _ => 1
  | [p], s => stratCost ps p s
  | p :: q :: rest, s => 1 + stratCost ps p s + strataCost ps (q :: rest) (closeSpec p.1 (aggStep p.2 s))

section steps
variable {defs : Defs} {reg : Reg} {ps : String → Obj → Nat}

/-- A form that applies no dedup runs under the mu to evF's answer in at most its count. -/
theorem steps_form (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) {f : Form} (hu : f.usesDedup = false)
    {x v : Obj} (h : evF f x = some v) : ∃ k, Steps.Steps defs reg f.toV x.toV v.toV k ∧ k ≤ kc ps f x :=
  bridge_steps hd hps f hu x v _ (evK_kc ps h)

/-- A form runs under the mu to evF's answer at an operand in at most its count. -/
def Counted (defs : Defs) (reg : Reg) (ps : String → Obj → Nat) (f : Form) (x : Obj) : Prop :=
  ∀ v, evF f x = some v → ∃ k, Steps.Steps defs reg f.toV x.toV v.toV k ∧ k ≤ kc ps f x

theorem kc_of {f : Form} {x v : Obj} {c : Nat} (h : evK (muK ps) f x = some (v, c)) : kc ps f x = c := by
  simp only [kc, h, Option.map_some, Option.getD_some]

variable (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) (hds : DedupSteps defs reg ps)

theorem counted_pure (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) {f : Form} (hu : f.usesDedup = false) (x : Obj) :
    Counted defs reg ps f x := fun _ h => steps_form hd hps hu h

theorem counted_comp (hd : BaseDefs defs) {f g : Form} {x : Obj} (hg : Counted defs reg ps g x)
    (hf : ∀ u, evF g x = some u → Counted defs reg ps f u) : Counted defs reg ps (.comp f g) x := by
  intro v h
  rw [evF_comp] at h
  obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, hla⟩ := hg u hu
  obtain ⟨b, hb, hlb⟩ := hf u hu v hv
  refine ⟨1 + a + b, (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, ha, hb, rfl⟩, ?_⟩
  have e : evK (muK ps) (.comp f g) x = some (v, 1 + kc ps g x + kc ps f u) := by
    simp only [evK, evK_kc ps hu, Option.bind_some, evK_kc ps hv, Option.map_some]; rfl
  rw [kc_of e]
  omega

theorem counted_pair (hd : BaseDefs defs) {f g : Form} {x : Obj} (hf : Counted defs reg ps f x)
    (hg : Counted defs reg ps g x) : Counted defs reg ps (.pair f g) x := by
  intro v h
  rw [evF_pair] at h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨a, ha, hla⟩ := hf u hu
  obtain ⟨b, hb, hlb⟩ := hg w hw
  refine ⟨8 + a + b, by rw [toV_pair]; exact steps_cons2 hd.base ha hb, ?_⟩
  have e : evK (muK ps) (.pair f g) x = some (.q [u, w], 8 + kc ps f x + kc ps g x) := by
    simp only [evK, evK_kc ps hu, Option.bind_some, evK_kc ps hw, Option.map_some]; rfl
  rw [kc_of e]
  omega

theorem counted_cond (hd : BaseDefs defs) {p f g : Form} {x : Obj} {b : Bool} (hb : evF p x = some (tv b))
    (hp : Counted defs reg ps p x) (h : if b then Counted defs reg ps f x else Counted defs reg ps g x) :
    Counted defs reg ps (.cond p f g) x := by
  intro v hv
  rw [Compare.evF_cond_tv hb] at hv
  obtain ⟨a, ha, hla⟩ := hp _ hb
  cases b
  · obtain ⟨c, hc, hlc⟩ := h v hv
    refine ⟨1 + a + c, (Steps.steps_cond hd.base.cond).mpr ⟨_, _, _, ha, ?_, rfl⟩, ?_⟩
    · rw [ite_eq_right (by rw [isT_tv]; decide)]; exact hc
    · have e : evK (muK ps) (.cond p f g) x = some (v, 1 + kc ps p x + kc ps g x) := by
        simp only [evK, evK_kc ps hb, Option.bind_some, tv, F, evK_kc ps (show evF g x = some v from hv),
          Option.map_some, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [kc_of e]
      omega
  · obtain ⟨c, hc, hlc⟩ := h v hv
    refine ⟨1 + a + c, (Steps.steps_cond hd.base.cond).mpr ⟨_, _, _, ha, ?_, rfl⟩, ?_⟩
    · rw [ite_eq_left (by rw [isT_tv])]; exact hc
    · have e : evK (muK ps) (.cond p f g) x = some (v, 1 + kc ps p x + kc ps f x) := by
        simp only [evK, evK_kc ps hb, Option.bind_some, tv, T, evK_kc ps (show evF f x = some v from hv),
          Option.map_some, ↓reduceIte]; rfl
      rw [kc_of e]
      omega

theorem counted_listF (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) (x : Obj) : ∀ fs : List Form,
    (∀ f ∈ fs, Counted defs reg ps f x) → Counted defs reg ps (listF fs) x
  | [], _ => counted_pure hd hps rfl x
  | f :: fs, h => counted_comp hd
      (counted_pair hd (h f List.mem_cons_self) (counted_listF hd hps x fs fun g hg => h g (List.mem_cons_of_mem _ hg)))
      fun u _ => counted_pure hd hps rfl u

include hd hps hds

/-- Keeping a list once is counted: dedup behind the test of its length. -/
theorem counted_onceF : ∀ x : Obj, Counted defs reg ps Agg.onceF x
  | .a s => fun _ h => by rw [show evF Agg.onceF (.a s) = none from rfl] at h; cases h
  | .n n => fun _ h => by rw [show evF Agg.onceF (.n n) = none from rfl] at h; cases h
  | .q xs => by
    refine counted_cond hd (Agg.evF_shortF xs) (counted_pure hd hps rfl _) ?_
    split
    · rename_i hl
      intro v h
      rw [evF_prim, prim_dedup] at h
      cases h
      obtain ⟨k, hk, hle⟩ := hds xs (of_decide_eq_true hl)
      refine ⟨k, hk, ?_⟩
      have e : evK (muK ps) (.prim "dedup") (.q xs) = some (.q (dedupL xs), ps "dedup" (.q xs)) := by
        simp only [evK, prim_dedup, Option.map_some, muK]
      rw [kc_of e]
      exact hle
    · exact counted_pure hd hps rfl _

theorem counted_aggF (a : Agg.ARule) (x : Obj) : Counted defs reg ps (Agg.aggF a) x := by
  have pure : ∀ f : Form, f.usesDedup = false → ∀ u, Counted defs reg ps f u := fun _ hu u => counted_pure hd hps hu u
  unfold Agg.aggF
  split
  · exact counted_comp hd (counted_comp hd
      (counted_comp hd (pure _ (by simp [Form.usesDedup, JoinForm.compileJR_noDedup]) x)
        fun u _ => counted_onceF hd hps hds u)
      fun u _ => pure _ (by simp [Form.usesDedup, rowF_noDedup]) u) fun u _ => pure _ rfl u
  refine counted_comp hd (counted_comp hd
    (counted_comp hd (pure _ (by simp [Form.usesDedup, JoinForm.compileJR_noDedup]) x)
      fun u _ => counted_onceF hd hps hds u)
    fun u _ => counted_pair hd (counted_comp hd (pure _ (by simp [Form.usesDedup, aggKeyF_noDedup]) u)
      fun w _ => counted_onceF hd hps hds w) (pure _ rfl u)) fun u _ => pure _ ?_ u
  simp [Agg.factF, Agg.factKF, Agg.valsF, Agg.valsKF, Agg.keyedRowsF, Agg.keyRowF, Agg.fitsF, Compare.gtF,
    Form.usesDedup, aggKeyF_noDedup, placeF_noDedup, fold_noDedup]

theorem counted_aggStepF (A : List Agg.ARule) (x : Obj) : Counted defs reg ps (aggStepF A) x := by
  refine counted_comp hd (counted_comp hd (counted_pure hd hps (by simp [Form.usesDedup, slicesF_noDedup]) x)
    fun u _ => counted_listF hd hps u _ fun f hf => ?_) fun u _ => counted_pure hd hps rfl u
  rcases List.mem_cons.mp hf with rfl | hf
  · exact counted_pure hd hps rfl u
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    exact counted_comp hd (counted_pure hd hps (by simp [Form.usesDedup, subPopF_noDedup]) u)
      fun w _ => counted_aggF hd hps hds a w

/-- A closing round is counted, over any population and facts to add. -/
theorem counted_roundF (R : List Join.JRule) (s ds : List Fact) :
    Counted defs reg ps (roundF R) (.q [popObj s, popObj ds]) :=
  counted_comp hd (counted_pair hd
    (counted_comp hd (counted_pair hd (counted_pure hd hps rfl _) (counted_comp hd (counted_pure hd hps rfl _)
      fun u _ => counted_onceF hd hps hds u)) fun u _ => counted_pure hd hps rfl u)
    (counted_pure hd hps rfl _)) fun u _ => counted_pure hd hps (freshQF_noDedup R) u

/-- The mu takes a closing round in at most roundCost steps. -/
theorem roundV_steps (R : List Join.JRule) (s : List Fact) : ∃ k, Steps.Steps defs reg (roundV R)
    (Obj.q [popObj s, popObj (freshSpec R s)]).toV
    (Obj.q [popObj (growSpec R s), popObj (freshSpec R (growSpec R s))]).toV k ∧ k ≤ roundCost ps R s :=
  counted_roundF hd hps hds R _ _ _ (by
    rw [roundF, evF_comp, evF_pair, addF_correct, Option.bind_some]
    show (evF (.pair (.sel 1) (freshQF R)) (.q [popObj (growSpec R s), popObj (freshSpec R s)])) = _
    rw [evF_pair, freshQF_correct, freshQ_eq]
    rfl)

/-- Where k closing rounds close s, the mu takes closing's rounds in at most roundsCost steps. -/
theorem roundsV_steps (R : List Join.JRule) : ∀ k s, (newSpec R (closeN R k s)).isEmpty = true →
    ∃ K, Steps.Steps defs reg (roundsV R) (Obj.q [popObj s, popObj (freshSpec R s)]).toV
      (Obj.q [popObj (closeN R k s), popObj (freshSpec R (closeN R k s))]).toV K ∧ K ≤ roundsCost ps R k s
  | 0, s, h => by
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (f := pendingF) rfl (pendingF_correct s (freshSpec R s))
    simp only [closeN] at h ⊢
    rw [newSpec_isEmpty] at h
    refine ⟨1 + a, steps_while_stop hd.while_ ha (by simp only [isT_tv, h, Bool.not_true]), ?_⟩
    simp only [roundsCost]
    omega
  | k + 1, s, h => by
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (f := pendingF) rfl (pendingF_correct s (freshSpec R s))
    by_cases he : (newSpec R s).isEmpty = true
    · simp only [closeN, he, ↓reduceIte] at h ⊢
      have hf : (freshSpec R s).isEmpty = true := by rw [← newSpec_isEmpty]; exact he
      refine ⟨1 + a, steps_while_stop hd.while_ ha (by simp only [isT_tv, hf, Bool.not_true]), ?_⟩
      simp only [roundsCost, he, ↓reduceIte]
      omega
    · have hc : closeN R (k + 1) s = closeN R k (growSpec R s) := by simp [closeN, he]
      rw [hc] at h ⊢
      have hf : (freshSpec R s).isEmpty = false := by
        rw [← newSpec_isEmpty]; simpa using he
      obtain ⟨c, hc', hlc⟩ := roundV_steps hd hps hds R s
      obtain ⟨K, hK, hlK⟩ := roundsV_steps R k (growSpec R s) h
      refine ⟨a + c + K, steps_while_step hd.while_ ha (by simp only [isT_tv, hf, Bool.not_false]) hc' hK, ?_⟩
      simp only [Bool.not_eq_true] at he
      simp only [roundsCost, he, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Where k closing rounds close s, the mu closes s in at most closeCost steps. -/
theorem closeV_steps (R : List Join.JRule) (k : Nat) (s : List Fact) (h : (newSpec R (closeN R k s)).isEmpty = true) :
    ∃ K, Steps.Steps defs reg (closeV R) (popObj s).toV (popObj (closeN R k s)).toV K ∧ K ≤ closeCost ps R k s := by
  have hb := hd.base
  obtain ⟨a, ha, hla⟩ := steps_form hd hps (withFreshF_noDedup R) (withFreshF_correct R s)
  obtain ⟨b, hb', hlb⟩ := roundsV_steps hd hps hds R k s h
  have h3 : Steps.Steps defs reg (Form.sel 1).toV
      (Obj.q [popObj (closeN R k s), popObj (freshSpec R (closeN R k s))]).toV (popObj (closeN R k s)).toV 1 := by
    rw [toV_pair]; exact steps_sel1 _ _
  exact ⟨_, steps_comp3 hb.comp ha hb' h3, by simp only [closeCost]; omega⟩

/-- The mu takes a stratum over s, its aggregates answering on s, in at most stratCost steps. -/
theorem stratAV_steps (p : List Join.JRule × List Agg.ARule) (s : List Fact) (hw : ∀ a ∈ p.2, a.WF)
    (ha : p.2.all (·.answers s) = true) :
    ∃ K, Steps.Steps defs reg (stratAV p) (popObj s).toV (popObj (closeSpec p.1 (aggStep p.2 s))).toV K ∧
      K ≤ stratCost ps p s := by
  obtain ⟨Rk, Ak⟩ := p
  cases Ak with
  | nil =>
    simp only [stratAV, stratCost, List.isEmpty_nil, ↓reduceIte, aggStep_nil]
    exact closeV_steps hd hps hds Rk _ s (close_closed Rk s)
  | cons a A =>
    have hb := hd.base
    simp only [stratAV, stratCost, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c, hc, hlc⟩ := counted_aggStepF hd hps hds (a :: A) _ _ (aggStepF_correct (a :: A) s hw ha)
    obtain ⟨K, hK, hlK⟩ := closeV_steps hd hps hds Rk _ _ (close_closed Rk (aggStep (a :: A) s))
    exact ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hc, hK, rfl⟩, by omega⟩

/-- The mu builds the strata's model of s, their aggregates answering, in at most strataCost steps. -/
theorem closeStrataAV_steps : ∀ (qs : List (List Join.JRule × List Agg.ARule)) (s : List Fact),
    (∀ p ∈ qs, ∀ a ∈ p.2, a.WF) → answersA qs s = true →
    ∃ K, Steps.Steps defs reg (closeStrataAV qs) (popObj s).toV (popObj (closeStrataA qs s)).toV K ∧
      K ≤ strataCost ps qs s
  | [], s, _, _ => ⟨1, steps_id hd (popObj s).toV, Nat.le_refl _⟩
  | [(Rk, Ak)], s, hw, ha => by
    simp only [answersA, Bool.and_eq_true] at ha
    exact stratAV_steps hd hps hds (Rk, Ak) s (hw _ List.mem_cons_self) ha.1
  | (Rk, Ak) :: q :: rest, s, hw, ha => by
    have hb := hd.base
    rw [answersA, Bool.and_eq_true] at ha
    obtain ⟨c, hc, hlc⟩ := stratAV_steps hd hps hds (Rk, Ak) s (hw _ List.mem_cons_self) ha.1
    obtain ⟨K, hK, hlK⟩ := closeStrataAV_steps (q :: rest) _ (fun p hp => hw p (List.mem_cons_of_mem _ hp)) ha.2
    exact ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hc, hK, rfl⟩, by simp only [strataCost]; omega⟩

end steps

end Core
