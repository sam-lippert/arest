import LambdaHost.Core.Close
import LambdaHost.Core.MuCost
/-
WHAT BUILDING AN APP'S MODEL TAKES IN STEPS OF THE MU. The model is the population closed stratum by stratum, each
stratum's aggregates and then its rules by lambda's WHILE (Core.Close: closeStrataAV). Its forms are counted by the
mu's charges (Core.MuCost: muK), kc being that count at an operand, and the WHILE loops by their rounds: where the mu
takes at most ps steps for each primitive the core names but dedup (PrimSteps), it keeps a round's pending facts once in
at most keepCost steps (keepV_steps), grows a population by them in at most addCost (addV_steps), takes a closing round
in at most roundCost (roundV_steps) and the rounds k closing takes in at most roundsCost (roundsV_steps), so closes a
population in at most closeCost (closeV_steps), and builds the model of every population whose aggregates answer in at
most strataCost (closeStrataAV_steps): the count of each form the build applies, at the population it applies it to,
summed over the strata and their rounds, with the loops' own steps.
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

/-- What the mu's WHILE over keepF takes from kept facts acc and pending facts ds. -/
def keepCost (ps : String → Obj → Nat) : List Fact → List Fact → Nat
  | acc, [] => 1 + kc ps pendingF (.q [popObj acc, popObj []])
  | acc, d :: ds => kc ps pendingF (.q [popObj acc, popObj (d :: ds)]) +
      kc ps keepF (.q [popObj acc, popObj (d :: ds)]) + keepCost ps (if d ∈ acc then acc else d :: acc) ds

/-- What growing s by the pending facts ds takes: keeping them once, then concatenating. -/
def addCost (ps : String → Obj → Nat) (s ds : List Fact) : Nat :=
  1 + (8 + 1 + (1 + kc ps (.pair (.const (.q [])) (.sel 2)) (.q [popObj s, popObj ds]) + keepCost ps [] ds + 1)) +
    kc ps (.prim "concat") (.q [popObj s, popObj (nubSpec [] ds)])

/-- What a closing round takes over s: growing it by the derived facts it lacks, then finding those the grown
population lacks. -/
def roundCost (ps : String → Obj → Nat) (R : List Join.JRule) (s : List Fact) : Nat :=
  1 + (8 + addCost ps s (freshSpec R s) + 1) +
    kc ps (.pair (.sel 1) (freshQF R)) (.q [popObj (growSpec R s), popObj (freshSpec R s)])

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

/-- COMP of three: their steps, last first, and one. -/
theorem steps_comp3 (hc : defs["COMP"]? = none) {f g h x y w z : V} {a b c : Nat}
    (hh : Steps.Steps defs reg h x y a) (hg : Steps.Steps defs reg g y w b) (hf : Steps.Steps defs reg f w z c) :
    Steps.Steps defs reg (form "COMP" [f, g, h]) x z (1 + a + b + c) := by
  obtain ⟨n₁, h₁⟩ := hh.mono
  obtain ⟨n₂, h₂⟩ := hg.mono
  obtain ⟨n₃, h₃⟩ := hf.mono
  refine ⟨max n₁ (max n₂ n₃) + 1, ?_⟩
  rw [Steps.run_comp defs reg hc]
  simp only [Steps.compR, Option.bind_some, h₁ (max n₁ (max n₂ n₃)) (by omega),
    h₂ (max n₁ (max n₂ n₃)) (by omega), h₃ (max n₁ (max n₂ n₃)) (by omega), Option.map_some]
  congr 2
  omega

variable (hd : BaseDefs defs) (hps : PrimSteps defs reg ps)
include hd hps

/-- The mu keeps pending facts once, in front of the kept ones, in at most keepCost steps. -/
theorem keepV_steps : ∀ (ds acc : List Fact), ∃ k, Steps.Steps defs reg keepV (Obj.q [popObj acc, popObj ds]).toV
    (Obj.q [popObj (nubSpec acc ds), popObj []]).toV k ∧ k ≤ keepCost ps acc ds
  | [], acc => by
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (f := pendingF) rfl (pendingF_correct acc [])
    refine ⟨1 + a, steps_while_stop hd.while_ ha (by simp only [isT_tv, List.isEmpty_nil, Bool.not_true]), ?_⟩
    simp only [keepCost]
    omega
  | d :: ds, acc => by
    obtain ⟨a, ha, hla⟩ := steps_form hd hps (f := pendingF) rfl (pendingF_correct acc (d :: ds))
    obtain ⟨c, hc, hlc⟩ := steps_form hd hps (f := keepF) rfl (keepF_correct acc d ds)
    obtain ⟨k, hk, hlk⟩ := keepV_steps ds (if d ∈ acc then acc else d :: acc)
    refine ⟨a + c + k, steps_while_step hd.while_ ha
      (by simp only [isT_tv, List.isEmpty_cons, Bool.not_false]) hc hk, ?_⟩
    simp only [keepCost]
    omega

/-- The mu grows s by the pending facts, each once, in at most addCost steps. -/
theorem addV_steps (s ds : List Fact) : ∃ k, Steps.Steps defs reg addV (Obj.q [popObj s, popObj ds]).toV
    (popObj (s ++ nubSpec [] ds)).toV k ∧ k ≤ addCost ps s ds := by
  have hb := hd.base
  obtain ⟨c1, h1, hl1⟩ := steps_form hd hps (f := .pair (.const (.q [])) (.sel 2)) rfl
    (x := .q [popObj s, popObj ds]) (v := .q [popObj [], popObj ds]) (by rw [evF_pair, evF_const, evF_sel]; rfl)
  obtain ⟨kk, hk, hlk⟩ := keepV_steps hd hps ds []
  have h3 : Steps.Steps defs reg (Form.sel 1).toV (Obj.q [popObj (nubSpec [] ds), popObj []]).toV
      (popObj (nubSpec [] ds)).toV 1 := by
    rw [toV_pair]; exact steps_sel1 _ _
  have hs1 : Steps.Steps defs reg (Form.sel 1).toV (Obj.q [popObj s, popObj ds]).toV (popObj s).toV 1 := by
    rw [toV_pair]; exact steps_sel1 _ _
  have hcons : Steps.Steps defs reg (form "CONS" [(Form.sel 1).toV, form "COMP" [(Form.sel 1).toV, keepV,
      (Form.pair (.const (.q [])) (.sel 2)).toV]]) (Obj.q [popObj s, popObj ds]).toV
      (Obj.q [popObj s, popObj (nubSpec [] ds)]).toV (8 + 1 + (1 + c1 + kk + 1)) := by
    rw [toV_pair (popObj s)]; exact steps_cons2 hb hs1 (steps_comp3 hb.comp h1 hk h3)
  obtain ⟨c2, h2, hl2⟩ := steps_form hd hps (f := .prim "concat") rfl
    (x := .q [popObj s, popObj (nubSpec [] ds)]) (v := popObj (s ++ nubSpec [] ds)) (by
      rw [evF_prim, show popObj s = Obj.q (s.map Fact.obj) from rfl,
        show popObj (nubSpec [] ds) = Obj.q ((nubSpec [] ds).map Fact.obj) from rfl, prim_concat2, ← List.map_append]
      rfl)
  refine ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hcons, h2, rfl⟩, ?_⟩
  simp only [addCost]
  omega

/-- The mu takes a closing round in at most roundCost steps. -/
theorem roundV_steps (R : List Join.JRule) (s : List Fact) : ∃ k, Steps.Steps defs reg (roundV R)
    (Obj.q [popObj s, popObj (freshSpec R s)]).toV
    (Obj.q [popObj (growSpec R s), popObj (freshSpec R (growSpec R s))]).toV k ∧ k ≤ roundCost ps R s := by
  have hb := hd.base
  obtain ⟨ka, hka, hla⟩ := addV_steps hd hps s (freshSpec R s)
  have hs2 : Steps.Steps defs reg (Form.sel 2).toV (Obj.q [popObj s, popObj (freshSpec R s)]).toV
      (popObj (freshSpec R s)).toV 1 := by
    rw [toV_pair]; exact steps_sel2 _ _
  have hcons : Steps.Steps defs reg (form "CONS" [addV, (Form.sel 2).toV])
      (Obj.q [popObj s, popObj (freshSpec R s)]).toV
      (Obj.q [popObj (growSpec R s), popObj (freshSpec R s)]).toV (8 + ka + 1) := by
    rw [toV_pair (popObj (growSpec R s))]; exact steps_cons2 hb hka hs2
  obtain ⟨kp, hkp, hlp⟩ := steps_form hd hps (freshQF_noDedup R)
    (x := .q [popObj (growSpec R s), popObj (freshSpec R s)])
    (v := .q [popObj (growSpec R s), popObj (freshSpec R (growSpec R s))]) (by
      rw [evF_pair, show evF (.sel 1) (.q [popObj (growSpec R s), popObj (freshSpec R s)]) =
        some (popObj (growSpec R s)) from rfl, freshQF_correct, freshQ_eq]
      rfl)
  refine ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hcons, hkp, rfl⟩, ?_⟩
  simp only [roundCost]
  omega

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
      obtain ⟨c, hc', hlc⟩ := roundV_steps hd hps R s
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
  obtain ⟨b, hb', hlb⟩ := roundsV_steps hd hps R k s h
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
    exact closeV_steps hd hps Rk _ s (close_closed Rk s)
  | cons a A =>
    have hb := hd.base
    simp only [stratAV, stratCost, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c, hc, hlc⟩ := steps_form hd hps (aggStepF_noDedup (a :: A)) (aggStepF_correct (a :: A) s hw ha)
    obtain ⟨K, hK, hlK⟩ := closeV_steps hd hps Rk _ _ (close_closed Rk (aggStep (a :: A) s))
    exact ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hc, hK, rfl⟩, by omega⟩

/-- The mu builds the strata's model of s, their aggregates answering, in at most strataCost steps. -/
theorem closeStrataAV_steps : ∀ (qs : List (List Join.JRule × List Agg.ARule)) (s : List Fact),
    (∀ p ∈ qs, ∀ a ∈ p.2, a.WF) → answersA qs s = true →
    ∃ K, Steps.Steps defs reg (closeStrataAV qs) (popObj s).toV (popObj (closeStrataA qs s)).toV K ∧
      K ≤ strataCost ps qs s
  | [], s, _, _ => ⟨1, steps_id hd (popObj s).toV, Nat.le_refl _⟩
  | [(Rk, Ak)], s, hw, ha => by
    simp only [answersA, Bool.and_eq_true] at ha
    exact stratAV_steps hd hps (Rk, Ak) s (hw _ List.mem_cons_self) ha.1
  | (Rk, Ak) :: q :: rest, s, hw, ha => by
    have hb := hd.base
    rw [answersA, Bool.and_eq_true] at ha
    obtain ⟨c, hc, hlc⟩ := stratAV_steps hd hps (Rk, Ak) s (hw _ List.mem_cons_self) ha.1
    obtain ⟨K, hK, hlK⟩ := closeStrataAV_steps (q :: rest) _ (fun p hp => hw p (List.mem_cons_of_mem _ hp)) ha.2
    exact ⟨_, (Steps.steps_comp2 hb.comp).mpr ⟨_, _, _, hc, hK, rfl⟩, by simp only [strataCost]; omega⟩

end steps

end Core
