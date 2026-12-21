import LambdaHost.Steps

/- A certificate is checked by running the same Mu.ev as Steps.evB, with
an extra charge when a registration answers. The check is offline and
uses pure registrations. Failed evaluations cannot certify completion. -/
namespace Deadline
open Mu Algebra

/-- Worst-case nanoseconds for one evaluator application, including
built-ins at the admitted operand sizes, and extra time spent inside
registrations. An unknown registration charge rejects the run. -/
structure Rates where
  stepNs : Nat
  extraNs : String → V → V → Option Nat

structure Limit where
  depth : Nat
  steps : Nat
  deadlineNs : Nat

structure Meter where
  steps : Nat
  ns : Nat
deriving Repr, DecidableEq

abbrev M := StateT Meter (Except String)

def tick (p : Rates) (cap : Nat) : M Unit := fun s =>
  if s.steps < cap then .ok ((), ⟨s.steps+1, s.ns+p.stepNs⟩) else .error "step budget exhausted"

def invoke (p : Rates) (name : String) (g : V → Except String V) (x : V) : M V := fun s =>
  match g x with
  | .error e => .error e
  | .ok y => match p.extraNs name x y with
    | none => .error ("no time bound for " ++ name)
    | some t => .ok (y, ⟨s.steps, s.ns+t⟩)

def priced (p : Rates) (reg : Reg) (name : String) : Option (V → M V) :=
  (reg name).map (invoke p name)

def run (defs : Defs) (reg : Reg) (p : Rates) (l : Limit) (f x : V) : Except String (V × Meter) :=
  Mu.ev defs (priced p reg) (tick p l.steps) l.depth f x ⟨0, 0⟩

/-- For every charge used in a certificate, a target implementation
returns a known charge at most that large. -/
structure Dominates (p q : Rates) : Prop where
  step : q.stepNs ≤ p.stepNs
  extra : ∀ n x y t, p.extraNs n x y = some t → ∃ u, q.extraNs n x y = some u ∧ u ≤ t

theorem Dominates.refl (p : Rates) : Dominates p p :=
  ⟨Nat.le_refl _, fun _ _ _ t h => ⟨t, h, Nat.le_refl _⟩⟩

private abbrev ST (σ : Type) := StateT σ (Except String)

private def Preserves {σ τ α : Type} (R : σ → τ → Prop) (a : ST σ α) (b : ST τ α) : Prop :=
  ∀ s t, R s t → ∀ v s', a s = .ok (v, s') → ∃ t', b t = .ok (v,t') ∧ R s' t'

private theorem simulate {σ τ : Type} (R : σ → τ → Prop) :
    Steps.Sim (ST σ) (ST τ) (fun a b => Preserves R a b) where
  rpure _ s t h _ _ ha := by cases ha; exact ⟨t, rfl, h⟩
  rbind {α β a b f g} h k s t hr w s' e := by
    change (a s).bind (fun z => f z.1 z.2) = .ok (w,s') at e
    cases ha : a s with
    | error _ => rw [ha] at e; exact nomatch e
    | ok z =>
      obtain ⟨v,u⟩ := z
      rw [ha] at e
      obtain ⟨u',hb,hu⟩ := h _ _ hr _ _ ha
      obtain ⟨t',hg,ht⟩ := k v u u' hu w s' e
      refine ⟨t',?_,ht⟩
      change (b t).bind (fun z => g z.1 z.2) = _
      rw [hb]
      exact hg
  rthrow _ _ _ _ _ _ h := nomatch h
  rethrow {α a b} name h s t hr v s' e := by
    change tryCatch (a s) (fun e => (throw (traced e name) : ST σ α) s) = _ at e
    cases ha : a s with
    | error _ => rw [ha] at e; exact nomatch e
    | ok z =>
      rw [ha] at e
      cases e
      obtain ⟨t',hb,ht⟩ := h _ _ hr _ _ ha
      refine ⟨t',?_,ht⟩
      change tryCatch (b t) _ = _
      rw [hb]
      rfl

/-- Erasing time leaves the actual budgeted evaluator with exactly the
same answer and step count, including calls through DEFS and WHILE. -/
theorem run_budget {defs : Defs} {reg : Reg} {p : Rates} {l : Limit} {f x v : V} {c : Meter}
    (h : run defs reg p l f x = .ok (v,c)) :
    Steps.evB defs reg l.steps l.depth f x 0 = .ok (v,c.steps) := by
  have rel : Preserves (fun s k => s.steps = k)
      (Mu.ev defs (priced p reg) (tick p l.steps) l.depth f x)
      (Steps.evB defs reg l.steps l.depth f x) := by
    apply Steps.ev_sim (simulate (fun (s : Meter) k => s.steps = k))
    · intro s k hs w u e
      subst k
      simp only [tick] at e
      split at e
      · next hc => cases e; exact ⟨_, by simp [Steps.budget, hc], rfl⟩
      · exact nomatch e
    · intro name y
      refine ⟨by simp [priced, Steps.regC], ?_⟩
      intro i j hi hj s k hs w u e
      obtain ⟨g,hg,hj'⟩ := Steps.regC_some hj
      simp only [priced, hg, Option.map_some, Option.some.injEq] at hi
      subst i
      simp only [invoke] at e
      cases he : g y with
      | error _ => rw [he] at e; exact nomatch e
      | ok z =>
        rw [he] at e
        cases ht : p.extraNs name y z with
        | none => simp [ht] at e
        | some b =>
          simp only [ht, Except.ok.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨k, by rw [hj', he]; rfl, hs⟩
  obtain ⟨k,hk,eq⟩ := rel ⟨0,0⟩ 0 rfl _ _ h
  exact eq.symm ▸ hk

/-- Decreasing any per-application or registration cost preserves the
answer, the exact count, and the upper bound on time. -/
theorem run_le {defs : Defs} {reg : Reg} {p q : Rates} {l : Limit} {f x v : V} {c : Meter}
    (rates : Dominates p q) (h : run defs reg p l f x = .ok (v,c)) :
    ∃ d, run defs reg q l f x = .ok (v,d) ∧ c.steps = d.steps ∧ d.ns ≤ c.ns := by
  let R := fun (s t : Meter) => s.steps = t.steps ∧ t.ns ≤ s.ns
  have rel : Preserves R (Mu.ev defs (priced p reg) (tick p l.steps) l.depth f x)
      (Mu.ev defs (priced q reg) (tick q l.steps) l.depth f x) := by
    apply Steps.ev_sim (simulate R)
    · intro s t hr w u e
      obtain ⟨hs, ht⟩ := hr
      simp only [tick] at e
      split at e
      · next hc =>
        cases e
        refine ⟨⟨t.steps+1, t.ns+q.stepNs⟩, ?_, congrArg (·+1) hs, Nat.add_le_add ht rates.step⟩
        simp [tick, ← hs, hc]
      · exact nomatch e
    · intro name y
      refine ⟨by simp [priced], ?_⟩
      intro i j hi hj s t hr w u e
      cases hg : reg name with
      | none => simp [priced,hg] at hi
      | some g =>
        simp only [priced, hg, Option.map_some, Option.some.injEq] at hi hj
        subst i; subst j
        simp only [invoke] at e
        cases he : g y with
        | error _ => rw [he] at e; exact nomatch e
        | ok z =>
          rw [he] at e
          cases ht : p.extraNs name y z with
          | none => simp [ht] at e
          | some b =>
            simp only [ht, Except.ok.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨a, ha, hab⟩ := rates.extra name y z b ht
            exact ⟨⟨t.steps, t.ns+a⟩, by simp [invoke, he, ha], hr.1, Nat.add_le_add hr.2 hab⟩
  exact rel ⟨0,0⟩ ⟨0,0⟩ ⟨rfl, Nat.le_refl _⟩ _ _ h

end Deadline
