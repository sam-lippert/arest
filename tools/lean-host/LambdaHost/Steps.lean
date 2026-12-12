import LambdaHost.Algebra

/-
STEPS: FUEL AS AN EXECUTION BOUND, AND WHAT EACH OF BACKUS'S FORMS COSTS.

The mu ticks once at every application (Mu.ev's `tick`), a step. Over Except with a tick that does nothing it is den
(LambdaHost.Algebra). Over a state of steps taken it counts them (`evC`, tick = one more), and with a budget B it stops
one past it (`evB`, tick = ⊥ "out of steps" once B are taken), as the runners do over IO (Platform.evalSteps, an IO.Ref
for the state, AREST_STEPS for B).

The simulation (ev_sim): any relation between two monads that holds of their pure, bind, throw, a definition's
rethrow and their ticks, and of the registrations, holds of the whole mu at every fuel, by induction on fuel through its
every branch (ev_sim_mono: from a fuel to any larger one, where ⊥ is below everything). Its instances are the theorems.

  count_agrees: the counting mu answers what den answers, and nothing where den is ⊥; its count only rises.
  budget_sound: a run with budget B that answers has taken at most B steps, answers what den answers, with the count
    the counting mu gives; a run that does not answer is ⊥ (out of steps, or ⊥ in den).
  budget_complete: a value den reaches in k steps, k ≤ B, a run with budget B answers, in those k steps.
  budget_bounded: so every run with budget B either answers den's value having taken at most B steps, or is ⊥.
  runs_of_Den: what the mu answers (Den), runs with a budget answer (Runs): every run with enough budget and depth
    answers it in the same steps, and no run answers anything else.
  run_mono: more fuel takes the same steps to the same answer.
  count_shift: the steps a run takes do not depend on the count it starts from, so steps add (cost identities).

With den_le (fuel: an answer reached at n is the answer at every m ≥ n), a run of the host with fuel n and budget B is
an execution bound: it answers den's value or stops, after at most B steps and at depth at most n.

The cost identities, over `Steps f x v k` (f takes k steps at x to v, at some fuel and so at every larger one: run_mono,
Steps.mono; the same k at every fuel that answers: Steps.unique; steps exist exactly where den answers: Steps.den_iff).
A defined atom is one more than its body (steps_def), a primitive and a selector one (steps_prim, steps_sel). COMP adds:
f∘g takes 1 + g's + f's (steps_comp2, an iff; run_comp for any number of stages). CONS sums: [f1..fk], through lambda's
own DEF α apply ∘ tl ∘ distr, takes 6 + k + Σ fi's (run_cons, steps_cons). The constant takes 5 (steps_const). COND is
the test and the branch taken, 1 + p's + the branch's (steps_cond, an iff), so at most the larger branch (cond_steps_le).
ALPHA f over n members is 1 + their sum (steps_alpha), at most 1 + n·M (alpha_steps_le). INSERT /f over n members is
1 + the applications' (run_insert), at most 1 + (n - 1)·M (insert_steps_le). WHILE p g, where a measure μ falls at
every body and tests take at most P and bodies G, answers in at most 1 + (μ x + 1)·P + μ x·G (while_steps_le).
On LambdaHost.AlgebraLambda's DEFs: fp:swap takes 11 steps on a pair (swap_steps), and 11 wherever it answers, whatever
the size of its argument (swap_steps_const); compile:path, n singletons down, takes 21 + 7·n (compile_path_steps).
-/

namespace Steps
open Mu Algebra

set_option linter.unusedSectionVars false

/-! ## The generic simulation -/

/-- What a relation between two monads must keep for the mu to keep it. -/
structure Sim (m₁ m₂ : Type → Type) [Monad m₁] [MonadExcept String m₁] [Monad m₂] [MonadExcept String m₂]
    (R : ∀ {α : Type}, m₁ α → m₂ α → Prop) : Prop where
  rpure : ∀ {α : Type} (a : α), R (pure a) (pure a)
  rbind : ∀ {α β : Type} {a : m₁ α} {b : m₂ α} {f : α → m₁ β} {g : α → m₂ β},
    R a b → (∀ v, R (f v) (g v)) → R (a >>= f) (b >>= g)
  rthrow : ∀ {α : Type} (e : String), R (throw e : m₁ α) (throw e)
  rethrow : ∀ {α : Type} {a : m₁ α} {b : m₂ α} (name : String),
    R a b → R (tryCatch a fun e => throw (traced e name)) (tryCatch b fun e => throw (traced e name))

section sim
variable {m₁ m₂ : Type → Type} [Monad m₁] [MonadExcept String m₁] [LawfulMonad m₁]
  [Monad m₂] [MonadExcept String m₂] [LawfulMonad m₂] {R : ∀ {α : Type}, m₁ α → m₂ α → Prop} (S : Sim m₁ m₂ R)
include S

theorem Sim.ite {α : Type} (c : Prop) [Decidable c] {a b : m₁ α} {a' b' : m₂ α} (h₁ : R a a') (h₂ : R b b') :
    R (if c then a else b) (if c then a' else b') := by
  by_cases hc : c <;> simp [hc, h₁, h₂]

theorem Sim.ofExcept {α : Type} (r : Except String α) :
    R (MonadExcept.ofExcept r : m₁ α) (MonadExcept.ofExcept r) := by
  cases r with
  | error e => exact S.rthrow e
  | ok a => exact S.rpure a

theorem Sim.map {α β : Type} (g : α → β) {a : m₁ α} {b : m₂ α} (h : R a b) : R (g <$> a) (g <$> b) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact S.rbind h fun v => S.rpure _

theorem Sim.mapM_list {α β : Type} {f : α → m₁ β} {g : α → m₂ β} (h : ∀ a, R (f a) (g a)) :
    ∀ l : List α, R (l.mapM f) (l.mapM g)
  | [] => S.rpure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact S.rbind (h a) fun _ => S.rbind (Sim.mapM_list h l) fun _ => S.rpure _

theorem Sim.mapM_array {α β : Type} {f : α → m₁ β} {g : α → m₂ β} (h : ∀ a, R (f a) (g a)) (xs : Array α) :
    R (xs.mapM f) (xs.mapM g) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact S.map _ (S.mapM_list h _)

theorem Sim.seq (x : V) : R (Mu.seq x : m₁ (Array V)) (Mu.seq x) := by
  cases x with
  | q xs => exact S.rpure xs
  | s _ => exact S.rthrow _
  | n _ => exact S.rthrow _

theorem Sim.pair (x : V) : R (Mu.pair x : m₁ (V × V)) (Mu.pair x) := by
  unfold Mu.pair
  refine S.rbind (S.seq x) fun p => ?_
  split <;> first
    | exact S.rbind (S.rthrow _) fun _ => S.rpure _
    | exact S.rpure _
    | exact S.rthrow _

theorem Sim.select (i : Int) (x : V) : R (Mu.select i x : m₁ V) (Mu.select i x) := by
  unfold Mu.select
  refine S.rbind ?_ fun xs => ?_
  · cases x with
    | q xs => exact S.rpure xs
    | s _ => exact S.rthrow _
    | n _ => exact S.rthrow _
  · split <;> first
      | exact S.rbind (S.rthrow _) fun _ => S.rpure _
      | exact S.rpure _
      | exact S.map _ (S.rthrow _)
      | exact S.rthrow _

variable {ap₁ : V → V → m₁ V} {ap₂ : V → V → m₂ V}

theorem Sim.compose (h : ∀ f x, R (ap₁ f x) (ap₂ f x)) (form : Array V) :
    ∀ k v, R (Mu.compose ap₁ form k v) (Mu.compose ap₂ form k v)
  | 0, _ => S.rpure _
  | k + 1, v => by
    simp only [Mu.compose]
    exact S.rbind (h _ _) fun w => Sim.compose h form k w

theorem Sim.fold (h : ∀ f x, R (ap₁ f x) (ap₂ f x)) (f : V) (xs : Array V) :
    ∀ k v, R (Mu.fold ap₁ f xs k v) (Mu.fold ap₂ f xs k v)
  | 0, _ => S.rpure _
  | k + 1, v => by
    simp only [Mu.fold]
    exact S.rbind (h _ _) fun w => Sim.fold h f xs k w

theorem Sim.iterate (h : ∀ f x, R (ap₁ f x) (ap₂ f x)) (p g : V) :
    ∀ k v, R (Mu.iterate ap₁ p g k v) (Mu.iterate ap₂ p g k v)
  | 0, _ => S.rthrow _
  | k + 1, v => by
    rw [iterate.eq_2, iterate.eq_2]
    refine S.rbind (h _ _) fun b => ?_
    exact S.ite _ (S.rpure _) (S.rbind (h _ _) fun w => Sim.iterate h p g k w)

/-- The mu keeps any relation its parts keep: at every fuel, on every term and object. -/
theorem ev_sim (defs : Defs) {reg₁ : String → Option (V → m₁ V)} {reg₂ : String → Option (V → m₂ V)}
    {tick₁ : m₁ Unit} {tick₂ : m₂ Unit} (ht : R tick₁ tick₂)
    (hreg : ∀ name x, (reg₁ name).isSome = (reg₂ name).isSome ∧
      ∀ i₁ i₂, reg₁ name = some i₁ → reg₂ name = some i₂ → R (i₁ x) (i₂ x)) :
    ∀ n f x, R (ev defs reg₁ tick₁ n f x) (ev defs reg₂ tick₂ n f x)
  | 0, _, _ => by
    rw [ev.eq_1, ev.eq_1]
    exact S.rthrow _
  | n + 1, f, x => by
    have ih : ∀ f x, R (ev defs reg₁ tick₁ n f x) (ev defs reg₂ tick₂ n f x) := ev_sim defs ht hreg n
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact S.rbind ht fun _ => S.select i x
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine S.rbind ht fun _ => ?_
      split
      · exact S.rethrow name (ih _ _)
      · split
        · exact S.rbind (S.pair x) fun p => by cases p; exact ih _ _
        · split
          · exact S.ofExcept _
          · obtain ⟨hs, hi⟩ := hreg name x
            cases h₁ : reg₁ name with
            | none =>
              cases h₂ : reg₂ name with
              | none => exact S.rthrow _
              | some i₂ => rw [h₁, h₂] at hs; exact absurd hs (by simp)
            | some i₁ =>
              cases h₂ : reg₂ name with
              | none => rw [h₁, h₂] at hs; exact absurd hs (by simp)
              | some i₂ => exact hi i₁ i₂ h₁ h₂
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine S.rbind ht fun _ => ?_
      split
      · exact S.rbind (S.rthrow _) fun _ => by
          dsimp only
          split
          · split
            · exact ih _ _
            · split
              · exact S.compose ih _ _ _
              · exact S.rbind (ih _ _) fun _ => S.ite _ (ih _ _) (ih _ _)
              · exact S.rbind (S.seq x) fun _ => S.rbind (S.mapM_array (fun _ => ih _ _) _) fun _ => S.rpure _
              · refine S.rbind (S.seq x) fun _ => ?_
                exact S.ite _ (S.rbind (S.rthrow _) fun _ => S.fold ih _ _ _ _) (S.fold ih _ _ _ _)
              · exact S.iterate ih _ _ _ _
              · exact S.rthrow _
          · exact ih _ _
      · dsimp only
        split
        · split
          · exact ih _ _
          · split
            · exact S.compose ih _ _ _
            · exact S.rbind (ih _ _) fun _ => S.ite _ (ih _ _) (ih _ _)
            · exact S.rbind (S.seq x) fun _ => S.rbind (S.mapM_array (fun _ => ih _ _) _) fun _ => S.rpure _
            · refine S.rbind (S.seq x) fun _ => ?_
              exact S.ite _ (S.rbind (S.rthrow _) fun _ => S.fold ih _ _ _ _) (S.fold ih _ _ _ _)
            · exact S.iterate ih _ _ _ _
            · exact S.rthrow _
        · exact ih _ _

theorem Sim.iterate_mono (bot : ∀ {α : Type} (e : String) (b : m₂ α), R (throw e : m₁ α) b)
    (h : ∀ f x, R (ap₁ f x) (ap₂ f x)) (p g : V) :
    ∀ k k', k ≤ k' → ∀ v, R (Mu.iterate ap₁ p g k v) (Mu.iterate ap₂ p g k' v)
  | 0, _, _, _ => by rw [iterate.eq_1]; exact bot _ _
  | k + 1, 0, hk, _ => absurd hk (by omega)
  | k + 1, k' + 1, hk, v => by
    rw [iterate.eq_2, iterate.eq_2]
    refine S.rbind (h _ _) fun b => ?_
    exact S.ite _ (S.rpure _) (S.rbind (h _ _) fun w => Sim.iterate_mono bot h p g k k' (by omega) w)

/-- With ⊥ below everything, the mu keeps the relation from a fuel to any larger one. -/
theorem ev_sim_mono (defs : Defs) (bot : ∀ {α : Type} (e : String) (b : m₂ α), R (throw e : m₁ α) b)
    {reg₁ : String → Option (V → m₁ V)} {reg₂ : String → Option (V → m₂ V)}
    {tick₁ : m₁ Unit} {tick₂ : m₂ Unit} (ht : R tick₁ tick₂)
    (hreg : ∀ name x, (reg₁ name).isSome = (reg₂ name).isSome ∧
      ∀ i₁ i₂, reg₁ name = some i₁ → reg₂ name = some i₂ → R (i₁ x) (i₂ x)) :
    ∀ n n', n ≤ n' → ∀ f x, R (ev defs reg₁ tick₁ n f x) (ev defs reg₂ tick₂ n' f x)
  | 0, _, _, _, _ => by rw [ev.eq_1]; exact bot _ _
  | n + 1, 0, h, _, _ => absurd h (by omega)
  | n + 1, n' + 1, hle, f, x => by
    have ih : ∀ f x, R (ev defs reg₁ tick₁ n f x) (ev defs reg₂ tick₂ n' f x) :=
      ev_sim_mono defs bot ht hreg n n' (by omega)
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact S.rbind ht fun _ => S.select i x
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine S.rbind ht fun _ => ?_
      split
      · exact S.rethrow name (ih _ _)
      · split
        · exact S.rbind (S.pair x) fun p => by cases p; exact ih _ _
        · split
          · exact S.ofExcept _
          · obtain ⟨hs, hi⟩ := hreg name x
            cases h₁ : reg₁ name with
            | none =>
              cases h₂ : reg₂ name with
              | none => exact S.rthrow _
              | some i₂ => rw [h₁, h₂] at hs; exact absurd hs (by simp)
            | some i₁ =>
              cases h₂ : reg₂ name with
              | none => rw [h₁, h₂] at hs; exact absurd hs (by simp)
              | some i₂ => exact hi i₁ i₂ h₁ h₂
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine S.rbind ht fun _ => ?_
      split
      · exact S.rbind (S.rthrow _) fun _ => by
          dsimp only
          split
          · split
            · exact ih _ _
            · split
              · exact S.compose ih _ _ _
              · exact S.rbind (ih _ _) fun _ => S.ite _ (ih _ _) (ih _ _)
              · exact S.rbind (S.seq x) fun _ => S.rbind (S.mapM_array (fun _ => ih _ _) _) fun _ => S.rpure _
              · refine S.rbind (S.seq x) fun _ => ?_
                exact S.ite _ (S.rbind (S.rthrow _) fun _ => S.fold ih _ _ _ _) (S.fold ih _ _ _ _)
              · exact S.iterate_mono bot ih _ _ _ _ (by omega) _
              · exact S.rthrow _
          · exact ih _ _
      · dsimp only
        split
        · split
          · exact ih _ _
          · split
            · exact S.compose ih _ _ _
            · exact S.rbind (ih _ _) fun _ => S.ite _ (ih _ _) (ih _ _)
            · exact S.rbind (S.seq x) fun _ => S.rbind (S.mapM_array (fun _ => ih _ _) _) fun _ => S.rpure _
            · refine S.rbind (S.seq x) fun _ => ?_
              exact S.ite _ (S.rbind (S.rthrow _) fun _ => S.fold ih _ _ _ _) (S.fold ih _ _ _ _)
            · exact S.iterate_mono bot ih _ _ _ _ (by omega) _
            · exact S.rthrow _
        · exact ih _ _

end sim

end Steps

namespace Steps
open Mu Algebra

/-! ## Counting, and a budget -/

/-- The mu over a count of steps taken. -/
abbrev CM := StateT Nat (Except String)

/-- One step more. -/
def count : CM Unit := fun s => .ok ((), s + 1)

/-- One step more, ⊥ once B steps are taken. -/
def budget (B : Nat) : CM Unit := fun s => if s < B then .ok ((), s + 1) else .error s!"out of steps: {B}"

/-- Registrations without effects, over the count: they take no step of their own. -/
def regC (reg : Reg) : String → Option (V → CM V) := fun n => (reg n).map fun g x => MonadExcept.ofExcept (g x)

/-- The counting mu. -/
abbrev evC (defs : Defs) (reg : Reg) : Nat → V → V → CM V := ev (m := CM) defs (regC reg) count

/-- The mu within a budget of B steps. -/
abbrev evB (defs : Defs) (reg : Reg) (B : Nat) : Nat → V → V → CM V := ev (m := CM) defs (regC reg) (budget B)

/-! ## The counting mu is den, counted -/

/-- A counted result agrees with den's: the same answer, the count only risen, or both ⊥. -/
def Agree {α : Type} (r : Except String (α × Nat)) (e : Except String α) (s : Nat) : Prop :=
  match r, e with
  | .ok (v, s'), .ok w => v = w ∧ s ≤ s'
  | .error _, .error _ => True
  | _, _ => False

theorem sim_count : Sim CM (Except String) (fun a b => ∀ s, Agree (a s) b s) where
  rpure a s := ⟨rfl, Nat.le_refl s⟩
  rbind {α β a b f g} hab hfg s := by
    have h := hab s
    show Agree ((a s).bind fun p => f p.1 p.2) (b.bind g) s
    revert h
    cases a s with
    | error e₁ => cases b with
      | error e₂ => intro _; trivial
      | ok w => intro h; exact h.elim
    | ok p =>
      obtain ⟨v, s₁⟩ := p
      cases b with
      | error e₂ => intro h; exact h.elim
      | ok w =>
        rintro ⟨rfl, h₁⟩
        have h₂ := hfg v s₁
        show Agree (f v s₁) (g v) s
        revert h₂
        cases f v s₁ with
        | error _ => cases g v <;> simp [Agree]
        | ok q =>
          obtain ⟨u, s₂⟩ := q
          cases g v with
          | error _ => simp [Agree]
          | ok w' => rintro ⟨rfl, h₂⟩; exact ⟨rfl, Nat.le_trans h₁ h₂⟩
  rthrow e s := trivial
  rethrow {α a b} name hab s := by
    have h := hab s
    show Agree (tryCatch (a s) fun e => (throw (traced e name) : CM α) s) (tryCatch b fun e => throw (traced e name)) s
    revert h
    cases a s <;> cases b <;> simp [Agree, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      Except.tryCatch, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind]

/-- A registration over the count is the registration, the count kept. -/
theorem regC_some {reg : Reg} {name : String} {i : V → CM V} (h : regC reg name = some i) :
    ∃ g, reg name = some g ∧ ∀ x s, i x s = (g x).map (·, s) := by
  simp only [regC] at h
  cases hg : reg name with
  | none => rw [hg] at h; exact nomatch h
  | some g =>
    rw [hg] at h
    cases h
    refine ⟨g, rfl, fun x s => ?_⟩
    show (MonadExcept.ofExcept (g x) : CM V) s = _
    cases g x <;> rfl

section counted
variable (defs : Defs) (reg : Reg)

/-- The counting mu answers what den answers and nothing where den is ⊥, its count only rising. -/
theorem count_agrees : ∀ n f x s, Agree (evC defs reg n f x s) (evE defs reg n f x) s :=
  ev_sim sim_count defs (fun s => ⟨rfl, Nat.le_succ s⟩) fun name x => by
    refine ⟨by simp [regC], fun i₁ i₂ h₁ h₂ s => ?_⟩
    obtain ⟨g, hg, hi⟩ := regC_some h₁
    rw [h₂] at hg
    cases hg
    rw [hi]
    cases i₂ x with
    | ok w => exact And.intro rfl (Nat.le_refl s)
    | error _ => trivial

/-- den reaches v at fuel n exactly where the counting mu answers v, in some number of steps. -/
theorem den_iff_count {n : Nat} {f x v : V} :
    den defs reg n f x = some v ↔ ∃ k, evC defs reg n f x 0 = .ok (v, k) := by
  have h := count_agrees defs reg n f x 0
  constructor
  · intro hd
    have he : evE defs reg n f x = .ok v := toOption_eq_some.mp hd
    rw [he] at h
    revert h
    cases evC defs reg n f x 0 with
    | error _ => simp [Agree]
    | ok p => obtain ⟨u, k⟩ := p; rintro ⟨rfl, -⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, hk⟩
    rw [hk] at h
    revert h
    simp only [den]
    cases evE defs reg n f x with
    | error _ => simp [Agree]
    | ok w => rintro ⟨rfl, -⟩; rfl

end counted

/-! ## A budget of steps -/

theorem sim_budget_sound (B : Nat) :
    Sim CM CM (fun a b => ∀ s, s ≤ B → ∀ v s', a s = .ok (v, s') → b s = .ok (v, s') ∧ s' ≤ B) where
  rpure a s hs v s' h := by cases h; exact ⟨rfl, hs⟩
  rbind {α β a b f g} hab hfg s hs w s₂ h := by
    change (a s).bind (fun p => f p.1 p.2) = .ok (w, s₂) at h
    cases ha : a s with
    | error _ => rw [ha] at h; exact nomatch h
    | ok p =>
      obtain ⟨v, s₁⟩ := p
      rw [ha] at h
      obtain ⟨hb, h₁⟩ := hab s hs v s₁ ha
      obtain ⟨hg, h₂⟩ := hfg v s₁ h₁ w s₂ h
      refine ⟨?_, h₂⟩
      change (b s).bind (fun p => g p.1 p.2) = _
      rw [hb]
      exact hg
  rthrow e s hs v s' h := nomatch h
  rethrow {α a b} name hab s hs v s' h := by
    change tryCatch (a s) (fun e => (throw (traced e name) : CM α) s) = _ at h
    cases ha : a s with
    | error _ => rw [ha] at h; exact nomatch h
    | ok p =>
      rw [ha] at h
      cases h
      obtain ⟨hb, h₁⟩ := hab s hs v s' ha
      refine ⟨?_, h₁⟩
      change tryCatch (b s) _ = _
      rw [hb]
      rfl

theorem sim_budget_complete (B : Nat) :
    Sim CM CM (fun a b => ∀ s v s', b s = .ok (v, s') → s ≤ s' ∧ (s' ≤ B → a s = .ok (v, s'))) where
  rpure a s v s' h := by cases h; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  rbind {α β a b f g} hab hfg s w s₂ h := by
    change (b s).bind (fun p => g p.1 p.2) = .ok (w, s₂) at h
    cases hb : b s with
    | error _ => rw [hb] at h; exact nomatch h
    | ok p =>
      obtain ⟨v, s₁⟩ := p
      rw [hb] at h
      obtain ⟨h₁, ha⟩ := hab s v s₁ hb
      obtain ⟨h₂, hf⟩ := hfg v s₁ w s₂ h
      refine ⟨Nat.le_trans h₁ h₂, fun hB => ?_⟩
      change (a s).bind (fun p => f p.1 p.2) = _
      rw [ha (Nat.le_trans h₂ hB)]
      exact hf hB
  rthrow e s v s' h := nomatch h
  rethrow {α a b} name hab s v s' h := by
    change tryCatch (b s) (fun e => (throw (traced e name) : CM α) s) = _ at h
    cases hb : b s with
    | error _ => rw [hb] at h; exact nomatch h
    | ok p =>
      rw [hb] at h
      cases h
      obtain ⟨h₁, ha⟩ := hab s v s' hb
      refine ⟨h₁, fun hB => ?_⟩
      change tryCatch (a s) _ = _
      rw [ha hB]
      rfl

section budgeted
variable (defs : Defs) (reg : Reg)

theorem regC_rel {R : ∀ {α : Type}, CM α → CM α → Prop}
    (hkeep : ∀ (a : CM V), (∃ r : Except String V, ∀ s, a s = r.map (·, s)) → R a a) :
    ∀ name x, ((regC reg) name).isSome = ((regC reg) name).isSome ∧
      ∀ i₁ i₂, regC reg name = some i₁ → regC reg name = some i₂ → R (i₁ x) (i₂ x) := fun name x =>
  ⟨rfl, fun i₁ i₂ h₁ h₂ => by
    rw [h₁] at h₂
    cases h₂
    obtain ⟨g, _, hi⟩ := regC_some h₁
    exact hkeep _ ⟨g x, fun s => hi x s⟩⟩

/-- A run with a budget of B steps that answers has taken at most B steps and answers what the counting mu answers,
in the same steps: den's value (count_agrees). -/
theorem budget_sound (B n : Nat) (f x v : V) (k : Nat) (h : evB defs reg B n f x 0 = .ok (v, k)) :
    k ≤ B ∧ evC defs reg n f x 0 = .ok (v, k) ∧ den defs reg n f x = some v := by
  have := ev_sim (sim_budget_sound B) defs (reg₁ := regC reg) (reg₂ := regC reg)
    (tick₁ := budget B) (tick₂ := count)
    (fun s hs v s' h => by
      simp only [budget] at h
      split at h
      · cases h; exact ⟨rfl, by omega⟩
      · exact nomatch h)
    (regC_rel (R := @fun _ a b => ∀ s, s ≤ B → ∀ v s', a s = .ok (v, s') → b s = .ok (v, s') ∧ s' ≤ B) reg
      fun a ha s hs v s' h => by
      obtain ⟨r, hr'⟩ := ha
      have hr := hr' s
      rw [hr] at h
      cases r with
      | error _ => exact nomatch h
      | ok w => cases h; exact ⟨hr, hs⟩) n f x 0 (Nat.zero_le _) v k h
  exact ⟨this.2, this.1, (den_iff_count defs reg).mpr ⟨k, this.1⟩⟩

end budgeted

section budgeted2
variable (defs : Defs) (reg : Reg)

/-- What den answers in k steps, k ≤ B, a run with a budget of B steps answers, in those k steps. -/
theorem budget_complete (B n : Nat) (f x v : V) (k : Nat) (h : evC defs reg n f x 0 = .ok (v, k)) (hk : k ≤ B) :
    evB defs reg B n f x 0 = .ok (v, k) := by
  have := ev_sim (sim_budget_complete B) defs (reg₁ := regC reg) (reg₂ := regC reg)
    (tick₁ := budget B) (tick₂ := count)
    (fun s v s' h => by
      simp only [count] at h
      cases h
      refine ⟨Nat.le_succ s, fun hB => ?_⟩
      simp only [budget]
      rw [ite_eq_left (by omega)])
    (regC_rel (R := @fun _ a b => ∀ s v s', b s = .ok (v, s') → s ≤ s' ∧ (s' ≤ B → a s = .ok (v, s'))) reg
      fun a ha s v s' h => by
        obtain ⟨r, hr'⟩ := ha
        have hr := hr' s
        rw [hr] at h
        cases r with
        | error _ => exact nomatch h
        | ok w => cases h; exact ⟨Nat.le_refl _, fun _ => hr⟩) n f x 0 v k h
  exact this.2 hk

/-- Every run with a budget of B steps, from none taken, either answers den's value having taken at most B steps,
or is ⊥ (out of steps, or ⊥ in den). -/
theorem budget_bounded (B n : Nat) (f x : V) :
    (∃ v k, evB defs reg B n f x 0 = .ok (v, k) ∧ k ≤ B ∧ den defs reg n f x = some v) ∨
      ∃ e, evB defs reg B n f x 0 = .error e := by
  cases h : evB defs reg B n f x 0 with
  | error e => exact Or.inr ⟨e, rfl⟩
  | ok p =>
    obtain ⟨v, k⟩ := p
    obtain ⟨hk, -, hd⟩ := budget_sound defs reg B n f x v k h
    exact Or.inl ⟨v, k, rfl, hk, hd⟩

end budgeted2

/-! ## Steps add: the count a run takes does not depend on the count it starts from -/

/-- A run shifts: from s steps taken it ends s steps later than from none. -/
def Shifts {α : Type} (a : CM α) : Prop := ∀ s, a s = (a 0).map fun p => (p.1, s + p.2)

theorem sim_shift : Sim CM CM (fun a b => a = b ∧ Shifts b) where
  rpure a := ⟨rfl, fun s => rfl⟩
  rbind {α β a b f g} hab hfg := by
    obtain ⟨rfl, ha⟩ := hab
    refine ⟨by congr; funext v; exact (hfg v).1, fun s => ?_⟩
    change (a s).bind (fun p => g p.1 p.2) = ((a 0).bind fun p => g p.1 p.2).map _
    rw [ha s]
    cases a 0 with
    | error _ => rfl
    | ok p =>
      obtain ⟨v, k⟩ := p
      show g v (s + k) = (g v k).map _
      rw [(hfg v).2 (s + k), (hfg v).2 k]
      cases g v 0 with
      | error _ => rfl
      | ok q => simp [Except.map, Nat.add_assoc]
  rthrow e := ⟨rfl, fun s => rfl⟩
  rethrow {α a b} name hab := by
    obtain ⟨rfl, ha⟩ := hab
    refine ⟨rfl, fun s => ?_⟩
    change tryCatch (a s) (fun e => (throw (traced e name) : CM α) s) =
      (tryCatch (a 0) fun e => (throw (traced e name) : CM α) 0).map _
    rw [ha s]
    cases a 0 <;> rfl

section shift
variable (defs : Defs) (reg : Reg)

/-- The counting mu from no steps taken: its answer and the steps it took. -/
abbrev run (n : Nat) (f x : V) : Except String (V × Nat) := evC defs reg n f x 0

/-- Steps add: from s steps taken, a run ends s + k steps in, k what it takes from none. -/
theorem count_shift (n : Nat) (f x : V) (s : Nat) :
    evC defs reg n f x s = (run defs reg n f x).map fun p => (p.1, s + p.2) :=
  (ev_sim sim_shift defs (tick₁ := count) (tick₂ := count) ⟨rfl, fun s => rfl⟩
    (regC_rel (R := @fun _ a b => a = b ∧ Shifts b) reg fun a ha => by
      obtain ⟨r, hr⟩ := ha
      refine ⟨rfl, fun s => ?_⟩
      rw [hr s, hr 0]
      cases r <;> rfl) n f x).2 s

end shift

/-! ## The count, fuel aside -/

theorem sim_count_mono : Sim CM CM (fun a b => ∀ s v s', a s = .ok (v, s') → b s = .ok (v, s')) where
  rpure a s v s' h := h
  rbind {α β a b f g} hab hfg s w s₂ h := by
    change (a s).bind (fun p => f p.1 p.2) = .ok (w, s₂) at h
    change (b s).bind (fun p => g p.1 p.2) = _
    cases ha : a s with
    | error _ => rw [ha] at h; exact nomatch h
    | ok p =>
      obtain ⟨v, s₁⟩ := p
      rw [ha] at h
      rw [hab s v s₁ ha]
      exact hfg v s₁ w s₂ h
  rthrow e s v s' h := nomatch h
  rethrow {α a b} name hab s v s' h := by
    change tryCatch (a s) (fun e => (throw (traced e name) : CM α) s) = _ at h
    change tryCatch (b s) _ = _
    cases ha : a s with
    | error _ => rw [ha] at h; exact nomatch h
    | ok p => rw [ha] at h; rw [hab s _ _ ha]; exact h

section fuel
variable (defs : Defs) (reg : Reg)

/-- More fuel takes the same steps to the same answer: a run's count is the evaluation's, not the fuel's. -/
theorem run_mono {n n' : Nat} (hn : n ≤ n') {f x v : V} {k : Nat} (h : run defs reg n f x = .ok (v, k)) :
    run defs reg n' f x = .ok (v, k) :=
  ev_sim_mono sim_count_mono defs (fun _ _ _ _ _ h => nomatch h) (tick₁ := count) (tick₂ := count)
    (fun _ _ _ h => h)
    (regC_rel (R := @fun _ a b => ∀ s v s', a s = .ok (v, s') → b s = .ok (v, s')) reg fun _ _ _ _ _ h => h)
    n n' hn f x 0 v k h

/-- The steps f takes at x: those of any fuel at which it answers (run_mono), none where den is ⊥. -/
theorem steps_unique {n n' : Nat} {f x v v' : V} {k k' : Nat} (h : run defs reg n f x = .ok (v, k))
    (h' : run defs reg n' f x = .ok (v', k')) : v = v' ∧ k = k' := by
  have h₁ := run_mono defs reg (Nat.le_max_left n n') h
  have h₂ := run_mono defs reg (Nat.le_max_right n n') h'
  rw [h₁] at h₂
  cases h₂
  exact ⟨rfl, rfl⟩

end fuel

/-! ## Each form's steps, at fuel n + 1 over its parts at fuel n -/

/-- A run's answer and steps, an error read as ⊥. -/
abbrev runO (defs : Defs) (reg : Reg) (n : Nat) (f x : V) : Option (V × Nat) := (run defs reg n f x).toOption

/-- The composition of stages under a run: fk first, f1 last, their steps added. -/
def compR (g : V → V → Option (V × Nat)) : List V → V → Option (V × Nat)
  | [], v => some (v, 0)
  | f :: fs, v => (compR g fs v).bind fun p => (g f p.1).bind fun q => some (q.1, p.2 + q.2)

theorem ofExcept_CM {α : Type} (r : Except String α) (s : Nat) :
    (MonadExcept.ofExcept r : CM α) s = r.map (·, s) := by
  cases r <;> rfl

theorem select_CM (i : Int) (x : V) (s : Nat) :
    (Mu.select i x : CM V) s = (Mu.select (m := Except String) i x).map (·, s) := by
  cases x with
  | q xs =>
    unfold Mu.select
    simp only [pure_bind]
    split <;> rfl
  | s _ => rfl
  | n _ => rfl

section runs
variable (defs : Defs) (reg : Reg)

theorem shift_toOption (n : Nat) (f x : V) (s : Nat) :
    (evC defs reg n f x s).toOption = (runO defs reg n f x).map fun p => (p.1, s + p.2) := by
  rw [count_shift]
  simp only [runO]
  cases run defs reg n f x <;> rfl

theorem run_sel (n : Nat) (i : Int) (x : V) :
    runO defs reg (n + 1) (.n i) x = ((Mu.select (m := Except String) i x).map (·, 1)).toOption := by
  simp only [runO, run, evC]
  rw [ev.eq_2]
  show ((Mu.select i x : CM V) 1).toOption = _
  rw [select_CM]

theorem run_def {n : Nat} {name : String} {body : V} (h : defs[name]? = some body) (x : V) :
    runO defs reg (n + 1) (.s name) x = (runO defs reg n body x).map fun p => (p.1, 1 + p.2) := by
  simp only [runO, run, evC]
  rw [ev.eq_3]
  split
  · rename_i body' hb
    rw [h] at hb
    cases hb
    show (tryCatch (evC defs reg n body x 1) fun e => (throw (traced e name) : CM V) 1).toOption = _
    rw [count_shift]
    have key : ∀ r : Except String (V × Nat), (tryCatch (r.map fun p => (p.1, 1 + p.2))
        fun e => (throw (traced e name) : CM V) 1).toOption = r.toOption.map fun p => (p.1, 1 + p.2) := by
      intro r
      cases r <;> rfl
    exact key _
  · rename_i hb
    rw [h] at hb
    exact nomatch hb

theorem run_prim {n : Nat} {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") {x : V}
    {r : Except String V} (hp : prim name x = some r) :
    runO defs reg (n + 1) (.s name) x = r.toOption.map (·, 1) := by
  simp only [runO, run, evC]
  rw [ev.eq_3]
  split
  · rename_i hb
    rw [h] at hb
    exact nomatch hb
  · have hne : (name == "apply") = false := by simpa using ha
    show ((if (name == "apply") = true then _ else _ : CM V) 1).toOption = _
    rw [hne]
    show ((match prim name x with | some r => (MonadExcept.ofExcept r : CM V) | none => _) 1).toOption = _
    rw [hp]
    show ((MonadExcept.ofExcept r : CM V) 1).toOption = _
    rw [ofExcept_CM]
    cases r <;> rfl

theorem run_apply {n : Nat} (h : defs["apply"]? = none) (g y : V) :
    runO defs reg (n + 1) (.s "apply") (.q #[g, y]) = (runO defs reg n g y).map fun p => (p.1, 1 + p.2) := by
  simp only [runO, run, evC]
  rw [ev.eq_3]
  split
  · rename_i hb
    rw [h] at hb
    exact nomatch hb
  · show ((ev (m := CM) defs (regC reg) count n g y) 1).toOption = _
    exact shift_toOption defs reg n g y 1

theorem run_metac {n : Nat} {h : String} (hh : defs.contains h = true) (args : List V) (x : V) :
    runO defs reg (n + 1) (form h args) x =
      (runO defs reg n (.s h) (.q #[form h args, x])).map fun p => (p.1, 1 + p.2) := by
  simp only [runO, run, evC, form]
  rw [ev.eq_4]
  simp [hh]
  exact shift_toOption defs reg n (.s h) _ 1

theorem compR_append (g : V → V → Option (V × Nat)) (l : List V) (f v : V) :
    compR g (l ++ [f]) v = (g f v).bind fun q => (compR g l q.1).map fun p => (p.1, q.2 + p.2) := by
  induction l generalizing v with
  | nil =>
    simp only [List.nil_append, compR, Option.bind_some]
    cases g f v <;> simp
  | cons a l ih =>
    simp only [List.cons_append, compR, ih]
    cases g f v with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      cases compR g l q.1 with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.bind_some]
        cases g a p.1 with
        | none => rfl
        | some r => simp [Nat.add_assoc]

theorem compose_CM (n : Nat) (h : V) (fs : List V) :
    ∀ k, k ≤ fs.length → ∀ v s,
      (Mu.compose (evC defs reg n) (h :: fs).toArray k v s).toOption =
        (compR (runO defs reg n) (fs.take k) v).map fun p => (p.1, s + p.2)
  | 0, _, v, s => rfl
  | k + 1, hk, v, s => by
    simp only [Mu.compose]
    have hidx : (h :: fs).toArray[k + 1]! = fs[k] := by
      simp [List.getElem?_eq_getElem (show k < fs.length by omega)]
    rw [hidx, List.take_succ_eq_append_getElem (by omega)]
    show ((evC defs reg n fs[k] v s).bind fun p => Mu.compose (evC defs reg n) (h :: fs).toArray k p.1 p.2).toOption = _
    rw [count_shift, compR_append]
    simp only [runO]
    cases run defs reg n fs[k] v with
    | error _ => rfl
    | ok q =>
      show (Mu.compose (evC defs reg n) (h :: fs).toArray k q.1 (s + q.2)).toOption = _
      rw [compose_CM n h fs k (by omega) q.1 (s + q.2)]
      show _ = Option.map _ (Option.map (fun p => (p.1, q.2 + p.2)) (compR (runO defs reg n) (List.take k fs) q.1))
      cases compR (runO defs reg n) (List.take k fs) q.1 with
      | none => rfl
      | some p => simp [Nat.add_assoc]

theorem run_comp {n : Nat} (hc : defs["COMP"]? = none) (fs : List V) (x : V) :
    runO defs reg (n + 1) (form "COMP" fs) x = (compR (runO defs reg n) fs x).map fun p => (p.1, 1 + p.2) := by
  simp only [runO, run, evC, form]
  rw [ev.eq_4]
  simp [not_contains hc]
  show (Mu.compose (evC defs reg n) (.s "COMP" :: fs).toArray fs.length x 1).toOption = _
  rw [compose_CM defs reg n _ fs fs.length (Nat.le_refl _) x 1, List.take_length]

theorem run_cond {n : Nat} (hc : defs["COND"]? = none) (p f g x : V) :
    runO defs reg (n + 1) (form "COND" [p, f, g]) x = (runO defs reg n p x).bind fun q =>
      (if isT q.1 then runO defs reg n f x else runO defs reg n g x).map fun r => (r.1, 1 + q.2 + r.2) := by
  change (ev (m := CM) defs (regC reg) count (n + 1) (.q #[.s "COND", p, f, g]) x 0).toOption = _
  rw [ev.eq_4]
  simp [not_contains hc]
  show ((evC defs reg n p x 1).bind fun q => (if isT q.1 = true then evC defs reg n f x else evC defs reg n g x) q.2
    ).toOption = _
  rw [count_shift]
  show _ = (run defs reg n p x).toOption.bind _
  cases run defs reg n p x with
  | error _ => rfl
  | ok q =>
    show ((if isT q.1 = true then evC defs reg n f x else evC defs reg n g x) (1 + q.2)).toOption =
      (some q).bind fun q => (if isT q.1 then runO defs reg n f x else runO defs reg n g x).map
        fun r => (r.1, 1 + q.2 + r.2)
    rw [Option.bind_some]
    by_cases hb : isT q.1 = true
    · rw [ite_eq_left hb, ite_eq_left hb, shift_toOption]
    · rw [ite_eq_right hb, ite_eq_right hb, shift_toOption]

theorem mapM_CM (n : Nat) (f : V) :
    ∀ (l : List V) (s : Nat), ((l.mapM (evC defs reg n f)) s).toOption =
      (l.mapM (runO defs reg n f)).map fun rs => (rs.map Prod.fst, s + (rs.map Prod.snd).sum)
  | [], s => rfl
  | a :: l, s => by
    simp only [List.mapM_cons]
    show ((evC defs reg n f a s).bind fun p => ((l.mapM (evC defs reg n f)) >>= fun bs => pure (p.1 :: bs)) p.2
      ).toOption = _
    rw [count_shift]
    simp only [runO]
    cases run defs reg n f a with
    | error _ => rfl
    | ok q =>
      show (((l.mapM (evC defs reg n f)) (s + q.2)).bind fun r => .ok (q.1 :: r.1, r.2)).toOption = _
      have ih := mapM_CM n f l (s + q.2)
      revert ih
      cases (l.mapM (evC defs reg n f)) (s + q.2) with
      | error _ =>
        intro ih
        show none = _
        cases hl : l.mapM (runO defs reg n f) with
        | none => simp
        | some rs => rw [hl] at ih; exact nomatch ih
      | ok r =>
        intro ih
        cases hl : l.mapM (runO defs reg n f) with
        | none => rw [hl] at ih; exact nomatch ih
        | some rs =>
          rw [hl] at ih
          simp only [Except.toOption, Option.map_some, Option.some.injEq] at ih
          subst ih
          simp [Except.toOption, Except.bind, Nat.add_assoc]

theorem run_alpha {n : Nat} (ha : defs["ALPHA"]? = none) (f : V) (xs : Array V) :
    runO defs reg (n + 1) (form "ALPHA" [f]) (.q xs) = (xs.toList.mapM (runO defs reg n f)).map fun rs =>
      (V.q (rs.map Prod.fst).toArray, 1 + (rs.map Prod.snd).sum) := by
  change (ev (m := CM) defs (regC reg) count (n + 1) (.q #[.s "ALPHA", f]) (.q xs) 0).toOption = _
  rw [ev.eq_4]
  simp [not_contains ha, seq]
  show ((V.q <$> Array.mapM (evC defs reg n f) xs) 1).toOption = _
  rw [Array.mapM_eq_mapM_toList]
  show ((((List.mapM (evC defs reg n f) xs.toList) 1).bind fun p => Except.ok (p.1.toArray, p.2)).bind
    fun p => Except.ok (V.q p.1, p.2)).toOption = _
  have h := mapM_CM defs reg n f xs.toList 1
  revert h
  cases (List.mapM (evC defs reg n f) xs.toList) 1 with
  | error _ =>
    intro h
    cases hl : xs.toList.mapM (runO defs reg n f) with
    | none => rfl
    | some rs => rw [hl] at h; exact nomatch h
  | ok r =>
    intro h
    cases hl : xs.toList.mapM (runO defs reg n f) with
    | none => rw [hl] at h; exact nomatch h
    | some rs =>
      rw [hl] at h
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at h
      subst h
      simp [Except.bind, Except.toOption]

end runs

/-! ## The cost identities, fuel aside -/

/-- f takes k steps at x to v: at some fuel, so at every larger one (run_mono), with those k steps (steps_unique). -/
def Steps (defs : Defs) (reg : Reg) (f x v : V) (k : Nat) : Prop := ∃ n, runO defs reg n f x = some (v, k)

section identities
variable {defs : Defs} {reg : Reg}

theorem Steps.mono {f x v : V} {k : Nat} (h : Steps defs reg f x v k) : ∃ n, ∀ m, n ≤ m → runO defs reg m f x = some (v, k) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun m hm => ?_⟩
  simp only [runO] at hn ⊢
  cases hr : run defs reg n f x with
  | error _ => rw [hr] at hn; exact nomatch hn
  | ok p =>
    rw [hr] at hn
    cases hn
    rw [run_mono defs reg hm hr]
    rfl

theorem Steps.unique {f x v v' : V} {k k' : Nat} (h : Steps defs reg f x v k) (h' : Steps defs reg f x v' k') :
    v = v' ∧ k = k' := by
  obtain ⟨n, hn⟩ := h.mono
  obtain ⟨n', hn'⟩ := h'.mono
  have := (hn (max n n') (Nat.le_max_left _ _)).symm.trans (hn' (max n n') (Nat.le_max_right _ _))
  cases this
  exact ⟨rfl, rfl⟩

/-- Steps are den's: f takes some number of steps to v at x exactly where its meaning at x is v. -/
theorem Steps.den_iff {f x v : V} : (∃ k, Steps defs reg f x v k) ↔ Den defs reg f x = some v := by
  rw [Den_eq_some]
  constructor
  · rintro ⟨k, n, hn⟩
    refine ⟨n, (den_iff_count defs reg).mpr ⟨k, ?_⟩⟩
    simp only [runO, run] at hn
    cases hr : evC defs reg n f x 0 with
    | error _ => rw [hr] at hn; exact nomatch hn
    | ok p => rw [hr] at hn; cases hn; rfl
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := (den_iff_count defs reg).mp hn
    exact ⟨k, n, by simp only [runO, run]; rw [hk]; rfl⟩

/-- Runs with a budget answer v of f at x: there are a number of steps k and a depth d such that every run with a budget
of at least k steps and a depth of at least d answers v, in k steps; and every run, whatever its budget and depth,
answers v within its budget or is ⊥ (out of steps, or ⊥ in den), never another value. -/
def Runs (defs : Defs) (reg : Reg) (f x v : V) : Prop :=
  (∃ k d, ∀ B d', k ≤ B → d ≤ d' → evB defs reg B d' f x 0 = .ok (v, k)) ∧
    ∀ B d, (∃ k, evB defs reg B d f x 0 = .ok (v, k) ∧ k ≤ B) ∨
      ∃ e, evB defs reg B d f x 0 = .error e

/-- What the mu answers, runs with a budget answer. -/
theorem runs_of_Den {f x v : V} (h : Den defs reg f x = some v) : Runs defs reg f x v := by
  obtain ⟨k, hk⟩ := (Steps.den_iff (defs := defs) (reg := reg)).mpr h
  obtain ⟨d, hd⟩ := hk.mono
  refine ⟨⟨k, d, fun B d' hB hd' => budget_complete defs reg B d' f x v k ?_ hB⟩, fun B d => ?_⟩
  · have := hd d' hd'
    simp only [runO, run] at this
    exact toOption_eq_some.mp this
  · rcases budget_bounded defs reg B d f x with ⟨v', k', hv, hk', hden⟩ | he
    · have := den_le_Den defs reg d f x v' hden
      rw [h] at this
      cases this
      exact Or.inl ⟨k', hv, hk'⟩
    · exact Or.inr he

/-- COMP adds: f∘g takes 1 + (g's steps) + (f's steps). -/
theorem steps_comp2 (hc : defs["COMP"]? = none) {f g x z : V} {k : Nat} :
    Steps defs reg (form "COMP" [f, g]) x z k ↔
      ∃ y a b, Steps defs reg g x y a ∧ Steps defs reg f y z b ∧ k = 1 + a + b := by
  constructor
  · rintro ⟨N, hN⟩
    cases N with
    | zero => exact nomatch hN
    | succ n =>
      rw [run_comp defs reg hc] at hN
      simp only [compR, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff,
        Option.some.injEq] at hN
      obtain ⟨w, ⟨p, ⟨q, hq, hqp⟩, ⟨r, hr, hrw⟩⟩, h⟩ := hN
      subst hqp
      subst hrw
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨q.1, q.2, r.2, ⟨n, hq⟩, ⟨n, hr⟩, by simp; omega⟩
  · rintro ⟨y, a, b, hg, hf, rfl⟩
    obtain ⟨n₁, h₁⟩ := hg.mono
    obtain ⟨n₂, h₂⟩ := hf.mono
    refine ⟨max n₁ n₂ + 1, ?_⟩
    rw [run_comp defs reg hc]
    simp only [compR, Option.bind_some, h₁ _ (Nat.le_max_left _ _), h₂ _ (Nat.le_max_right _ _), Option.map_some]
    congr 2
    omega

/-- COND is its test and the branch it takes: 1 + (p's steps) + (the branch's steps). -/
theorem steps_cond (hd : defs["COND"]? = none) {p f g x z : V} {k : Nat} :
    Steps defs reg (form "COND" [p, f, g]) x z k ↔
      ∃ b a c, Steps defs reg p x b a ∧ Steps defs reg (if isT b then f else g) x z c ∧ k = 1 + a + c := by
  constructor
  · rintro ⟨N, hN⟩
    cases N with
    | zero => exact nomatch hN
    | succ n =>
      rw [run_cond defs reg hd] at hN
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hN
      obtain ⟨q, hq, r, hr, h⟩ := hN
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨q.1, q.2, r.2, ⟨n, hq⟩, ⟨n, ?_⟩, rfl⟩
      split at hr <;> simp_all
  · rintro ⟨b, a, c, hp, hb, rfl⟩
    obtain ⟨n₁, h₁⟩ := hp.mono
    obtain ⟨n₂, h₂⟩ := hb.mono
    refine ⟨max n₁ n₂ + 1, ?_⟩
    rw [run_cond defs reg hd, h₁ _ (Nat.le_max_left _ _)]
    simp only [Option.bind_some]
    have h₂' := h₂ _ (Nat.le_max_right n₁ n₂)
    split <;> simp_all

/-- COND's steps are at most the test's and the larger branch's. -/
theorem cond_steps_le (hd : defs["COND"]? = none) {p f g x z : V} {k : Nat}
    (h : Steps defs reg (form "COND" [p, f, g]) x z k) {M : Nat}
    (hf : ∀ v c, Steps defs reg f x v c → c ≤ M) (hg : ∀ v c, Steps defs reg g x v c → c ≤ M) :
    ∃ b a, Steps defs reg p x b a ∧ k ≤ 1 + a + M := by
  obtain ⟨b, a, c, hp, hb, rfl⟩ := (steps_cond hd).mp h
  refine ⟨b, a, hp, ?_⟩
  split at hb
  · have := hf _ _ hb; omega
  · have := hg _ _ hb; omega

/-- ALPHA f over n members is 1 + the sum of f's steps at each. -/
theorem steps_alpha (ha : defs["ALPHA"]? = none) {f : V} {xs : Array V} {z : V} {k : Nat}
    (h : Steps defs reg (form "ALPHA" [f]) (.q xs) z k) :
    ∃ rs : List (V × Nat), rs.length = xs.size ∧
      (∀ i (hi : i < xs.size) (hr : i < rs.length), Steps defs reg f xs[i] rs[i].1 rs[i].2) ∧
      k = 1 + (rs.map Prod.snd).sum := by
  obtain ⟨N, hN⟩ := h
  cases N with
  | zero => exact nomatch hN
  | succ n =>
    rw [run_alpha defs reg ha] at hN
    simp only [Option.map_eq_some_iff] at hN
    obtain ⟨rs, hrs, h⟩ := hN
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := mapM_eq_some hrs
    refine ⟨rs, by simpa using hlen, fun i hi hr => ?_, rfl⟩
    obtain ⟨_, hk⟩ := hall i (by simpa using hi)
    exact ⟨n, by simpa using hk⟩

theorem sum_le_mul (l : List Nat) (M : Nat) (h : ∀ c ∈ l, c ≤ M) : l.sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [Nat.succ_mul]
    omega

/-- ALPHA f over n members takes at most 1 + n · M steps where f takes at most M at each. -/
theorem alpha_steps_le (ha : defs["ALPHA"]? = none) {f : V} {xs : Array V} {z : V} {k : Nat}
    (h : Steps defs reg (form "ALPHA" [f]) (.q xs) z k) {M : Nat}
    (hM : ∀ i (hi : i < xs.size) v c, Steps defs reg f xs[i] v c → c ≤ M) :
    k ≤ 1 + xs.size * M := by
  obtain ⟨rs, hlen, hall, rfl⟩ := steps_alpha ha h
  have : (rs.map Prod.snd).sum ≤ (rs.map Prod.snd).length * M := by
    apply sum_le_mul
    intro c hc
    obtain ⟨⟨v, c'⟩, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have := hall i (by omega) hi
    rw [he] at this
    exact hM i (by omega) v c' this
  simp only [List.length_map] at this
  rw [hlen] at this
  omega

end identities

/-! ## CONS and CONST, through lambda's own DEFs -/

theorem prim_distr (l : List V) (b : V) :
    prim "distr" (.q #[.q l.toArray, b]) = some (.ok (.q (l.map fun e => .q #[e, b]).toArray)) := by
  simp [prim, seq, pair]
  rfl

theorem prim_tl (a : V) (l : List V) : prim "tl" (.q (a :: l).toArray) = some (.ok (.q l.toArray)) := by
  simp [prim, seq]
  rfl

theorem mapM_shift1 (g : V → Option (V × Nat)) :
    ∀ l : List V, (l.mapM fun a => (g a).map fun p => (p.1, 1 + p.2)) =
      (l.mapM g).map fun rs => rs.map fun p => (p.1, 1 + p.2)
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, mapM_shift1 g l]
    cases g a with
    | none => rfl
    | some p => cases l.mapM g <;> rfl

theorem sum_shift1 (rs : List (V × Nat)) :
    ((rs.map fun p => (p.1, 1 + p.2)).map Prod.snd).sum = rs.length + (rs.map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons p rs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

section cons
variable {defs : Defs} (reg : Reg) (hb : Base defs)
include hb

/-- CONS sums: <CONS, f1..fk>, through lambda's DEF α apply ∘ tl ∘ distr, takes 6 + k + Σ (fi's steps). -/
theorem run_cons (n : Nat) (fs : List V) (x : V) :
    runO defs reg (n + 5) (form "CONS" fs) x = (fs.mapM fun f => runO defs reg n f x).map fun rs =>
      (V.q (rs.map Prod.fst).toArray, 6 + fs.length + (rs.map Prod.snd).sum) := by
  rw [run_metac defs reg (contains_of_some hb.cons), run_def defs reg hb.cons]
  show Option.map _ (Option.map _ (runO defs reg (n + 2 + 1) (form "COMP" [form "ALPHA" [.s "apply"], .s "tl", .s "distr"]) _)) = _
  rw [run_comp defs reg hb.comp]
  simp only [compR, Option.bind_some]
  rw [run_prim defs reg hb.distr (by decide) (prim_distr _ _)]
  simp only [Except.toOption, Option.map_some, Option.bind_some, List.map_cons]
  rw [run_prim defs reg hb.tl (by decide) (prim_tl _ _)]
  simp only [Except.toOption, Option.map_some, Option.bind_some]
  rw [run_alpha defs reg hb.alpha]
  simp only [mapM_map]
  rw [mapM_congr fs fun f _ => run_apply defs reg hb.apply f x, mapM_shift1]
  cases hm : fs.mapM fun f => runO defs reg n f x with
  | none => rfl
  | some rs =>
    obtain ⟨hlen, -⟩ := mapM_eq_some hm
    simp only [Option.map_some, Option.bind_some]
    rw [sum_shift1, List.map_map]
    simp only [Function.comp_def, Option.some.injEq, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩

end cons

section fuelfree
variable {defs : Defs} {reg : Reg}

theorem Steps.of_mono {f x v : V} {k : Nat} {n : Nat} (h : ∀ m, n ≤ m → runO defs reg m f x = some (v, k)) :
    Steps defs reg f x v k := ⟨n, h n (Nat.le_refl _)⟩

/-- A defined atom is one step more than its definition. -/
theorem steps_def {name : String} {body : V} (h : defs[name]? = some body) {x v : V} {k : Nat}
    (hb : Steps defs reg body x v k) : Steps defs reg (.s name) x v (1 + k) := by
  obtain ⟨n, hn⟩ := hb
  exact ⟨n + 1, by rw [run_def defs reg h, hn]; rfl⟩

/-- A primitive is one step. -/
theorem steps_prim {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") {x v : V}
    (hp : prim name x = some (.ok v)) : Steps defs reg (.s name) x v 1 :=
  ⟨1, by rw [run_prim defs reg h ha hp]; rfl⟩

/-- A selector is one step. -/
theorem steps_sel (i : Int) (s : Nat) (hi : i = s + 1) (l : List V) (hs : s < l.length) :
    Steps defs reg (.n i) (.q l.toArray) l[s] 1 := by
  subst hi
  exact ⟨1, by rw [run_sel]; have := select_list l s hs; revert this; cases select (m := Except String) _ _ <;>
    simp_all [Except.toOption, Except.map]⟩

theorem steps_list {x : V} : ∀ {fs : List V} {rs : List (V × Nat)}, rs.length = fs.length →
    (∀ i (hi : i < fs.length) (hr : i < rs.length), Steps defs reg fs[i] x rs[i].1 rs[i].2) →
    ∃ n, ∀ m, n ≤ m → fs.mapM (fun f => runO defs reg m f x) = some rs
  | [], [], _, _ => ⟨0, fun _ _ => rfl⟩
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen
  | f :: fs, r :: rs, hlen, h => by
    obtain ⟨n₁, h₁⟩ := (h 0 (by simp) (by simp)).mono
    obtain ⟨n₂, h₂⟩ := steps_list (fs := fs) (rs := rs) (by simpa using hlen)
      (fun i hi hr => h (i + 1) (by simpa using hi) (by simpa using hr))
    refine ⟨max n₁ n₂, fun m hm => ?_⟩
    have h₁' : runO defs reg m f x = some r := by simpa using h₁ m (by omega)
    simp only [List.mapM_cons]
    rw [h₁', h₂ m (by omega)]
    rfl

/-- CONS sums: k members, each fi taking ci steps, take 6 + k + Σ ci together. -/
theorem steps_cons (hb : Base defs) {fs : List V} {x : V} {rs : List (V × Nat)} (hlen : rs.length = fs.length)
    (h : ∀ i (hi : i < fs.length) (hr : i < rs.length), Steps defs reg fs[i] x rs[i].1 rs[i].2) :
    Steps defs reg (form "CONS" fs) x (.q (rs.map Prod.fst).toArray) (6 + fs.length + (rs.map Prod.snd).sum) := by
  obtain ⟨n, hn⟩ := steps_list hlen h
  exact ⟨n + 5, by rw [run_cons reg hb, hn n (Nat.le_refl _)]; rfl⟩

/-- The constant takes 5 steps: its form, CONST, COMP, and two selectors. -/
theorem steps_const (hb : Base defs) (c x : V) : Steps defs reg (form "CONST" [c]) x c 5 := by
  refine ⟨4, ?_⟩
  rw [run_metac defs reg (contains_of_some hb.const), run_def defs reg hb.const]
  show Option.map _ (Option.map _ (runO defs reg (1 + 1) (form "COMP" [.n 2, .n 1]) _)) = _
  rw [run_comp defs reg hb.comp]
  simp only [compR, Option.bind_some]
  have h1 := run_sel defs reg 0 1 (.q #[form "CONST" [c], x])
  have h2 := run_sel defs reg 0 2 (form "CONST" [c])
  simp only [Nat.zero_add] at h1 h2
  have h1' : runO defs reg 1 (.n 1) (.q #[form "CONST" [c], x]) = some (form "CONST" [c], 1) := by rw [h1]; rfl
  have h2' : runO defs reg 1 (.n 2) (form "CONST" [c]) = some (c, 1) := by rw [h2]; rfl
  rw [h1']
  simp only [Option.bind_some]
  rw [h2']
  rfl

end fuelfree

/-! ## WHILE, by a measure -/

/-- WHILE's loop under a run, at most k tests: its answer and the steps of its tests and bodies. -/
def itR (r : V → V → Option (V × Nat)) (p g : V) : Nat → V → Option (V × Nat)
  | 0, _ => none
  | k + 1, v => (r p v).bind fun q =>
      if isT q.1 then (r g v).bind fun w => (itR r p g k w.1).map fun z => (z.1, q.2 + w.2 + z.2)
      else some (v, q.2)

section whiles
variable (defs : Defs) (reg : Reg)

theorem iterate_CM (n : Nat) (p g : V) :
    ∀ k v s, (Mu.iterate (evC defs reg n) p g k v s).toOption =
      (itR (runO defs reg n) p g k v).map fun z => (z.1, s + z.2)
  | 0, _, _ => rfl
  | k + 1, v, s => by
    rw [iterate.eq_2]
    show ((evC defs reg n p v s).bind fun q =>
      (if (!isT q.1) = true then pure v else evC defs reg n g v >>= fun w => Mu.iterate (evC defs reg n) p g k w)
        q.2).toOption = _
    rw [count_shift]
    simp only [itR, runO]
    cases run defs reg n p v with
    | error _ => rfl
    | ok q =>
      show ((if (!isT q.1) = true then pure v else evC defs reg n g v >>= fun w =>
        Mu.iterate (evC defs reg n) p g k w) (s + q.2)).toOption = Option.map _ ((some q).bind _)
      rw [Option.bind_some]
      by_cases hb : isT q.1 = true
      · rw [ite_eq_right (by simp [hb]), ite_eq_left hb]
        show ((evC defs reg n g v (s + q.2)).bind fun w => Mu.iterate (evC defs reg n) p g k w.1 w.2).toOption = _
        rw [count_shift]
        cases run defs reg n g v with
        | error _ => rfl
        | ok w =>
          show (Mu.iterate (evC defs reg n) p g k w.1 (s + q.2 + w.2)).toOption = _
          rw [iterate_CM n p g k w.1 (s + q.2 + w.2)]
          show _ = Option.map _ (Option.map _ (itR (runO defs reg n) p g k w.1))
          cases itR (runO defs reg n) p g k w.1 with
          | none => rfl
          | some z => simp [Nat.add_assoc]
      · rw [ite_eq_left (by simp at hb; simp [hb]), ite_eq_right hb]
        rfl

theorem run_while {n : Nat} (hw : defs["WHILE"]? = none) (p g x : V) :
    runO defs reg (n + 1) (form "WHILE" [p, g]) x = (itR (runO defs reg n) p g n x).map fun z => (z.1, 1 + z.2) := by
  change (ev (m := CM) defs (regC reg) count (n + 1) (.q #[.s "WHILE", p, g]) x 0).toOption = _
  rw [ev.eq_4]
  simp [not_contains hw]
  exact iterate_CM defs reg n p g n x 1

end whiles

section whilebound
variable {defs : Defs} {reg : Reg} {p g : V} {μ : V → Nat} {P G : Nat}

/-- The loop with a measure that each step lowers: from v, every count above μ v and fuel enough, it answers in at
most (μ v + 1)·P + μ v·G steps, P bounding each test's and G each body's. -/
theorem itR_bound
    (hstep : ∀ v, ∃ b a, Steps defs reg p v b a ∧ a ≤ P ∧
      (isT b = true → ∃ w c, Steps defs reg g v w c ∧ c ≤ G ∧ μ w < μ v)) (v : V) :
    ∃ z k N, k ≤ (μ v + 1) * P + μ v * G ∧ ∀ n, N ≤ n → ∀ j, μ v < j → itR (runO defs reg n) p g j v = some (z, k) := by
  obtain ⟨b, a, hp, ha, hT⟩ := hstep v
  obtain ⟨Np, hNp⟩ := hp.mono
  by_cases hb : isT b = true
  · obtain ⟨w, c, hg, hc, hμ⟩ := hT hb
    obtain ⟨Ng, hNg⟩ := hg.mono
    obtain ⟨z, k, Nw, hk, hNw⟩ := itR_bound hstep w
    refine ⟨z, a + c + k, max Np (max Ng Nw), ?_, fun n hn j hj => ?_⟩
    · have : (μ w + 1) * P + μ w * G ≤ μ v * P + (μ v - 1) * G := by
        have h1 : μ w + 1 ≤ μ v := hμ
        have h2 : μ w ≤ μ v - 1 := by omega
        exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
      have h3 : (μ v - 1) * G + G = μ v * G := by
        cases hv : μ v with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      have h4 : (μ v + 1) * P = μ v * P + P := Nat.succ_mul _ _
      omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [itR]
      rw [hNp n (by omega), Option.bind_some, ite_eq_left hb, hNg n (by omega), Option.bind_some,
        hNw n (by omega) j' (by omega)]
      rfl
  · refine ⟨v, a, Np, ?_, fun n hn j hj => ?_⟩
    · calc a ≤ P := ha
        _ ≤ (μ v + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
        _ ≤ _ := Nat.le_add_right _ _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [itR]
      rw [hNp n (by omega), Option.bind_some, ite_eq_right hb]
termination_by μ v
decreasing_by exact hμ

/-- WHILE by a measure: where each test takes at most P steps and each body at most G and lowers μ, WHILE p g answers
at x in at most 1 + (μ x + 1)·P + μ x·G steps. -/
theorem while_steps_le (hw : defs["WHILE"]? = none)
    (hstep : ∀ v, ∃ b a, Steps defs reg p v b a ∧ a ≤ P ∧
      (isT b = true → ∃ w c, Steps defs reg g v w c ∧ c ≤ G ∧ μ w < μ v)) (x : V) :
    ∃ z k, Steps defs reg (form "WHILE" [p, g]) x z k ∧ k ≤ 1 + (μ x + 1) * P + μ x * G := by
  obtain ⟨z, k, N, hk, hN⟩ := itR_bound hstep x
  refine ⟨z, 1 + k, ⟨max N (μ x + 1) + 1, ?_⟩, by omega⟩
  rw [run_while defs reg hw, hN _ (Nat.le_max_left _ _) _ (by omega)]
  rfl

end whilebound

/-! ## INSERT -/

/-- INSERT's fold from the right under a run: f applied to <x, acc> from the last member before the accumulator
back, the steps of each application added. -/
def foldR (r : V → V → Option (V × Nat)) (f : V) (l : List V) (acc : V) : Option (V × Nat) :=
  l.foldr (fun x o => o.bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)) (some (acc, 0))

theorem foldr_bind_init' {β : Type} (G : V → β → Option β) :
    ∀ (l : List V) (o : Option β),
      l.foldr (fun x o => o.bind (G x)) o = o.bind fun w => l.foldr (fun x o => o.bind (G x)) (some w)
  | [], o => by cases o <;> rfl
  | x :: l, o => by
    simp only [List.foldr_cons]
    rw [foldr_bind_init' G l o, Option.bind_assoc]

theorem foldR_acc (r : V → V → Option (V × Nat)) (f : V) :
    ∀ (l : List V) (a : V) (c : Nat),
      l.foldr (fun x o => o.bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)) (some (a, c)) =
        (foldR r f l a).map fun q => (q.1, c + q.2)
  | [], a, c => by simp [foldR]
  | x :: l, a, c => by
    show ((l.foldr (fun x o => o.bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2))
      (some (a, c))).bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)) =
      ((foldR r f l a).bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)).map
        fun q => (q.1, c + q.2)
    rw [foldR_acc r f l a c]
    cases foldR r f l a with
    | none => rfl
    | some w =>
      simp only [Option.map_some, Option.bind_some]
      cases r f (.q #[x, w.1]) with
      | none => rfl
      | some q => simp [Nat.add_assoc]

theorem foldR_init (r : V → V → Option (V × Nat)) (f : V) (l : List V) (o : Option (V × Nat)) :
    l.foldr (fun x o => o.bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)) o =
      o.bind fun p => (foldR r f l p.1).map fun q => (q.1, p.2 + q.2) := by
  rw [foldr_bind_init' (fun x p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)) l o]
  congr 1
  funext p
  exact foldR_acc r f l p.1 p.2

section inserts
variable (defs : Defs) (reg : Reg)

theorem fold_CM (n : Nat) (f : V) (xs : Array V) :
    ∀ k, k ≤ xs.size → ∀ acc s, (Mu.fold (evC defs reg n) f xs k acc s).toOption =
      (foldR (runO defs reg n) f (xs.toList.take k) acc).map fun q => (q.1, s + q.2)
  | 0, _, acc, s => rfl
  | k + 1, hk, acc, s => by
    simp only [Mu.fold]
    have hk' : k < xs.toList.length := by simp; omega
    have hidx : xs[k]! = xs.toList[k] := by simp [getElem!_pos, show k < xs.size by omega]
    rw [hidx, List.take_succ_eq_append_getElem hk']
    show ((evC defs reg n f (.q #[xs.toList[k], acc]) s).bind fun p => Mu.fold (evC defs reg n) f xs k p.1 p.2
      ).toOption = _
    rw [count_shift]
    simp only [foldR, List.foldr_append, List.foldr_cons, List.foldr_nil, Option.bind_some]
    rw [foldR_init]
    simp only [runO]
    cases run defs reg n f (.q #[xs.toList[k], acc]) with
    | error _ => rfl
    | ok q =>
      show (Mu.fold (evC defs reg n) f xs k q.1 (s + q.2)).toOption = _
      rw [fold_CM n f xs k (by omega) q.1 (s + q.2)]
      show _ = Option.map _ ((some (q.1, 0 + q.2)).bind _)
      rw [Option.bind_some]
      cases foldR (runO defs reg n) f (List.take k xs.toList) q.1 with
      | none => rfl
      | some w => simp [Nat.add_assoc]

/-- INSERT over a sequence of members: 1 step, then f at each member but the last, from the right. -/
theorem run_insert {n : Nat} (hi : defs["INSERT"]? = none) (f : V) (x : V) (l : List V) :
    runO defs reg (n + 1) (form "INSERT" [f]) (.q (x :: l).toArray) =
      (foldR (runO defs reg n) f (x :: l).dropLast ((x :: l).getLast (List.cons_ne_nil x l))).map
        fun q => (q.1, 1 + q.2) := by
  change (ev (m := CM) defs (regC reg) count (n + 1) (.q #[.s "INSERT", f]) (.q (x :: l).toArray) 0).toOption = _
  rw [ev.eq_4]
  simp [not_contains hi, seq]
  show (Mu.fold (evC defs reg n) f (x :: l).toArray l.length (x :: l)[l.length] 1).toOption = _
  rw [fold_CM defs reg n f _ l.length (by simp)]
  have hd : ((x :: l).toArray.toList).take l.length = (x :: l).dropLast := by
    rw [List.toList_toArray, List.dropLast_eq_take]
    simp
  have hl : (x :: l)[l.length] = (x :: l).getLast (List.cons_ne_nil x l) := by
    rw [List.getLast_eq_getElem]
    simp
  rw [hd, hl]

/-- INSERT's steps: 1, and f's at each of the n - 1 applications; at most 1 + (n - 1)·M where each takes at most M. -/
theorem foldR_le (r : V → V → Option (V × Nat)) (f : V) {M : Nat}
    (hM : ∀ y z c, r f y = some (z, c) → c ≤ M) :
    ∀ (l : List V) (acc z : V) (c : Nat), foldR r f l acc = some (z, c) → c ≤ l.length * M
  | [], acc, z, c, h => by simp [foldR] at h; omega
  | x :: l, acc, z, c, h => by
    change ((foldR r f l acc).bind fun p => (r f (.q #[x, p.1])).map fun q => (q.1, p.2 + q.2)) = _ at h
    cases hf : foldR r f l acc with
    | none => rw [hf] at h; exact nomatch h
    | some p =>
      rw [hf] at h
      simp only [Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, hqe⟩ := h
      simp only [Prod.mk.injEq] at hqe
      have h1 := foldR_le r f hM l acc p.1 p.2 hf
      have h2 := hM _ _ _ hq
      simp only [List.length_cons, Nat.succ_mul]
      omega

end inserts

/-- INSERT /f over n members takes at most 1 + (n - 1)·M steps, where f takes at most M at each application. -/
theorem insert_steps_le {defs : Defs} {reg : Reg} (hi : defs["INSERT"]? = none) {f x z : V} {l : List V} {k : Nat}
    (h : Steps defs reg (form "INSERT" [f]) (.q (x :: l).toArray) z k) {M : Nat}
    (hM : ∀ y w c, Steps defs reg f y w c → c ≤ M) : k ≤ 1 + l.length * M := by
  obtain ⟨N, hN⟩ := h
  cases N with
  | zero => exact nomatch hN
  | succ n =>
    rw [run_insert defs reg hi] at hN
    simp only [Option.map_eq_some_iff] at hN
    obtain ⟨q, hq, hqe⟩ := hN
    simp only [Prod.mk.injEq] at hqe
    have := foldR_le (runO defs reg n) f (fun y w c hy => hM y w c ⟨n, hy⟩) _ _ _ _ hq
    simp only [List.length_dropLast, List.length_cons, Nat.add_sub_cancel] at this
    omega

end Steps
