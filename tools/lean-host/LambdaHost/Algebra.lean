import LambdaHost.Mu

/-
THE ALGEBRA OF PROGRAMS OVER LAMBDA'S OWN MU (Backus 1978, sections 11 to 13).

The meaning. `den n f x` is the runner's own evaluator, `Mu.ev`, at fuel n over Except String, its tick a step that
counts nothing (LambdaHost.Steps counts them), an error (bottom with its reason) read as ⊥: the n-th approximation of
Backus 12.8, total because fuel bounds every application and every WHILE. It is not a model of the mu; it is the mu, the
same Lean definition the hosts' test runs apply (over ExceptT String IO, with the platform's registrations, there), here
with registrations that answer without effects (`Reg`). More fuel never takes an answer away nor changes it (ev_mono,
over the mu's every branch: its primitives, its loops compose, fold and iterate, ALPHA's mapM, a definition's tryCatch);
so the approximations rise in Backus's ordering (`Le`: ⊥, or the same answer; den_mono, den_le), the limit is well
defined (den_unique), and it is the meaning: `Den f x = some v` exactly where some fuel reaches v (Den_eq_some), ⊥
exactly where none does (Den_eq_none). The host's registered functions are consulted only at an atom that neither DEFS,
apply nor a primitive resolves, so what the mu answers without them it answers under every table of them (ev_reg,
Den_reg).

Its forms, at the limit, each from the mu's own code: a number selects (Den_sel, select_defined), a defined atom is
its definition (Den_def), any other atom is Backus's primitive as Mu.prim writes it (Den_prim), apply applies
(Den_apply), a sequence headed by a defined atom is metacomposed, (ρ<f, x1..xn>):y = (ρf):<<f, x1..xn>, y> (Den_meta,
13.3.2), COMP composes, the last stage first (Den_comp), COND is p → f; g (Den_cond), ALPHA applies to all (Den_alpha,
Den_alpha_atom), INSERT folds from the right (Den_insert: /f:<x> = x, /f:<x1, x2..xn> = f:<x1, /f:<x2..xn>>, ⊥ at <>).
WHILE is Backus's while (Den_while: (while p g):x is (while p g):(g:x) where p:x = T, x where p:x is any other answer,
⊥ where p:x is). CONS and CONST are not the mu's forms: they are lambda's DEFs (lambda/base, kernel.forms), and their
meaning is derived from those DEFs by the forms above, as Backus derives them in 13.3.2: CONS is construction
(Den_cons), CONST the constant (Den_const). `Base` is the environment that lets a law say so: the forms and the
primitives a law names (COMP, COND, ALPHA, apply, id, tl, distr) are not redefined, and CONS and CONST are bound to
lambda's own bodies; LambdaHost.AlgebraLambda reads those bodies from lambda/base with the host's parser and finds
them equal to consBody and constBody.

The identities (12.2), as equations between lambda's terms, in lambda's notation (`lam% S(A("COMP"), f, g)`, a Lean variable
standing for a term), over any `Base` table and any registrations. Composition and construction: I.1 (law_I1,
law_I1_pair; a construction of at least one member), I.2 (law_I2), I.3 (law_I3 for n ≥ 2, law_I3_one), I.4 (law_I4,
over lambda's BU), I.5 (law_I5_le; law_I5 where every other member is defined). Composition and condition, II in
Backus's numbering: II.1 (law_II1), II.2 (law_II2), II.3 (law_II3, where q is defined, with and and not not
redefined), II.3.1 (law_II31). Composition and miscellaneous: III.1, the constant law (law_III1_le; law_III1 where f
is defined), III.1.1 (law_III11), III.2 (law_III2), III.4 (law_III4). Condition and construction: IV.1 (law_IV1). The
ordering of 12.2 is `Below`, equivalence `Equiv`, and Backus's qualified equation p →→ f ≡ g is a hypothesis on the
argument.

Where lambda is not Backus. (1) COND takes any answer but T to its else branch: p:x = 7 or <> selects g, where
Backus's condition is ⊥ (cond_not_bottom). The identities of II hold as Backus states them all the same; the expansion
theorem reads "p:x is defined and not T" for his "p:x = F". (2) A construction of no members, S(A("CONS")), is the
constant <> (its DEF applies ALPHA to an empty sequence), so I.1 with n = 0 fails where g is ⊥: [ ]∘1 is ⊥ at an atom
and [ ] is <> there (law_I1_empty_fails). (3) not is total, T at everything but T, so Backus's qualification or∘[q,
not∘q] of II.3 holds exactly where q is defined.

The expansion (12.4 to 12.6): a definition f ≡ p → g; h∘f∘k, its body COND(p, g, COMP(h1..hm, f, k1..kj)) as lambda
writes it, is its infinite expansion p → g; p∘k → h∘g∘k; ...; p∘kⁿ → hⁿ∘g∘kⁿ; ... (expansion_iterate): f:x is v
exactly where some n has p∘kⁱ:x defined and not T for every i < n, p∘kⁿ:x = T, and hⁿ∘g∘kⁿ:x = v. One direction is the
least fixed point, by fuel: an answer is reached in finitely many unfoldings (expansion_of_den); the other is the
unfolding at the limit (Den_unfold), n times.

Gathered, the identities, the expansion and the two places lambda is not Backus are one statement of a table
(AlgebraHolds), which holds of every Base table that leaves INSERT, and and not to the mu (algebraHolds); Core.App
claims it of the definitions every app's state holds (ProgramsAlgebra).

DEFS_OF("path", "name", ...) reads the named DEFs of a lambda file with the host's parser and DEF's elaborator,
nothing else of it, for the proofs about them.
-/

namespace Algebra
open Mu

/-- In a law, a Lean variable stands for a lambda term: `lam% S(A("COMP"), f, g)` is lambda's COMP of the terms f, g. -/
scoped syntax ident : lam
macro_rules
  | `(lam% $x:ident) => `($x)

set_option linter.unusedSectionVars false

/-! ## Backus's ordering -/

/-- Backus's ordering on results (12.2): `Le a b` when a is ⊥ or a is b. -/
def Le {α : Type} (a b : Option α) : Prop := ∀ v, a = some v → b = some v

theorem Le.refl {α : Type} (a : Option α) : Le a a := fun _ h => h

theorem Le.trans {α : Type} {a b c : Option α} (h₁ : Le a b) (h₂ : Le b c) : Le a c := fun v h => h₂ v (h₁ v h)

theorem Le.bot {α : Type} (b : Option α) : Le none b := fun _ h => nomatch h

theorem Le.antisymm {α : Type} {a b : Option α} (h₁ : Le a b) (h₂ : Le b a) : a = b := by
  cases a with
  | some x => exact (h₁ x rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact h₂ y rfl

/-- The runner's results, ordered alike: an error, ⊥ with its reason, is below every result. -/
def ELe {α : Type} (a b : Except String α) : Prop := ∀ v, a = .ok v → b = .ok v

theorem ELe.refl {α : Type} (a : Except String α) : ELe a a := fun _ h => h

theorem ELe.error {α : Type} (e : String) (b : Except String α) : ELe (.error e) b := fun _ h => nomatch h

theorem ELe.bind {α β : Type} {a a' : Except String α} {f f' : α → Except String β}
    (h : ELe a a') (hf : ∀ v, ELe (f v) (f' v)) : ELe (a >>= f) (a' >>= f') := by
  intro w hw
  cases a with
  | error e => exact nomatch hw
  | ok v =>
    rw [h v rfl]
    exact hf v w hw

theorem ELe.map {α β : Type} {a a' : Except String α} (g : α → β) (h : ELe a a') : ELe (g <$> a) (g <$> a') := by
  intro w hw
  cases a with
  | error e => exact nomatch hw
  | ok v =>
    rw [h v rfl]
    exact hw

theorem ELe.tryCatch {α : Type} {a a' : Except String α} {h : String → Except String α}
    (ha : ELe a a') (hh : ∀ e v, h e ≠ .ok v) : ELe (tryCatch a h) (tryCatch a' h) := by
  intro w hw
  cases a with
  | error e => exact absurd hw (hh e w)
  | ok v =>
    rw [ha v rfl]
    exact hw

theorem ELe.mapM_list {α β : Type} {f f' : α → Except String β} (h : ∀ a, ELe (f a) (f' a)) :
    ∀ l : List α, ELe (l.mapM f) (l.mapM f')
  | [] => ELe.refl _
  | a :: l => by
    simp only [List.mapM_cons]
    exact ELe.bind (h a) fun _ => ELe.bind (ELe.mapM_list h l) fun _ => ELe.refl _

theorem ELe.mapM_array {α β : Type} {f f' : α → Except String β} (h : ∀ a, ELe (f a) (f' a)) (xs : Array α) :
    ELe (xs.mapM f) (xs.mapM f') := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  exact ELe.map _ (ELe.mapM_list h _)

/-! ## The mu's loops, monotone in the application -/

section loops
variable {ap ap' : V → V → Except String V}

theorem compose_mono (h : ∀ f x, ELe (ap f x) (ap' f x)) (form : Array V) :
    ∀ k v, ELe (compose ap form k v) (compose ap' form k v)
  | 0, _ => ELe.refl _
  | k + 1, v => by
    simp only [compose]
    exact ELe.bind (h _ _) fun w => compose_mono h form k w

theorem fold_mono (h : ∀ f x, ELe (ap f x) (ap' f x)) (f : V) (xs : Array V) :
    ∀ k v, ELe (fold ap f xs k v) (fold ap' f xs k v)
  | 0, _ => ELe.refl _
  | k + 1, v => by
    simp only [fold]
    exact ELe.bind (h _ _) fun w => fold_mono h f xs k w

theorem iterate_mono (h : ∀ f x, ELe (ap f x) (ap' f x)) (p g : V) :
    ∀ k k', k ≤ k' → ∀ v, ELe (iterate ap p g k v) (iterate ap' p g k' v)
  | 0, _, _, _ => ELe.error _ _
  | k + 1, 0, hk, _ => absurd hk (by omega)
  | k + 1, k' + 1, hk, v => by
    simp only [iterate]
    refine ELe.bind (h _ _) fun b => ?_
    split
    · exact ELe.refl _
    · exact ELe.bind (h _ _) fun w => iterate_mono h p g k k' (by omega) w

end loops

/-! ## The approximations -/

/-- Registrations that answer without effects. -/
abbrev Reg := String → Option (V → Except String V)

section den
variable (defs : Defs) (reg : Reg)

/-- The runner's mu at fuel n over Except: ⊥ (an error) or an answer. -/
abbrev evE (n : Nat) (f x : V) : Except String V := ev (m := Except String) defs reg (pure ()) n f x

theorem traced_error (name : String) : ∀ (e : String) (v : V),
    (fun e => (throw (traced e name) : Except String V)) e ≠ .ok v := fun _ _ h => nomatch h

/-- More fuel never takes an answer away nor changes it. -/
theorem ev_mono : ∀ n f x, ELe (evE defs reg n f x) (evE defs reg (n + 1) f x)
  | 0, _, _ => ELe.error _ _
  | n + 1, f, x => by
    have ih : ∀ f x, ELe (evE defs reg n f x) (evE defs reg (n + 1) f x) := ev_mono n
    unfold evE
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact ELe.refl _
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      split
      · exact ELe.tryCatch (ih _ _) (traced_error _)
      · split
        · exact ELe.bind (ELe.refl _) fun p => by cases p; exact ih _ _
        · exact ELe.refl _
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      split
      · intro v hv
        exact nomatch hv
      · dsimp only
        split
        · split
          · exact ih _ _
          · split
            · exact compose_mono ih _ _ _
            · exact ELe.bind (ih _ _) fun _ => by split <;> exact ih _ _
            · exact ELe.bind (ELe.refl _) fun _ =>
                ELe.bind (ELe.mapM_array (fun _ => ih _ _) _) fun _ => ELe.refl _
            · refine ELe.bind (ELe.refl _) fun _ => ?_
              split
              · intro v hv
                exact nomatch hv
              · exact fold_mono ih _ _ _ _
            · exact iterate_mono ih _ _ _ _ (by omega) _
            · exact ELe.refl _
        · exact ih _ _

/-- What the mu answers without registered functions it answers under every table of them: an atom resolves through
DEFS, then apply, then Backus's primitives, and only then the host's table, so the host's functions are consulted only
at an atom none of those resolves, where the mu without them fails. -/
theorem ev_reg : ∀ n f x, ELe (evE defs (fun _ => none) n f x) (evE defs reg n f x)
  | 0, _, _ => ELe.error _ _
  | n + 1, f, x => by
    have ih : ∀ f x, ELe (evE defs (fun _ => none) n f x) (evE defs reg n f x) := ev_reg n
    unfold evE
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact ELe.refl _
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      split
      · exact ELe.tryCatch (ih _ _) (traced_error _)
      · split
        · exact ELe.bind (ELe.refl _) fun p => by cases p; exact ih _ _
        · split
          · exact ELe.refl _
          · intro v hv
            exact nomatch hv
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      split
      · intro v hv
        exact nomatch hv
      · dsimp only
        split
        · split
          · exact ih _ _
          · split
            · exact compose_mono ih _ _ _
            · exact ELe.bind (ih _ _) fun _ => by split <;> exact ih _ _
            · exact ELe.bind (ELe.refl _) fun _ =>
                ELe.bind (ELe.mapM_array (fun _ => ih _ _) _) fun _ => ELe.refl _
            · refine ELe.bind (ELe.refl _) fun _ => ?_
              split
              · intro v hv
                exact nomatch hv
              · exact fold_mono ih _ _ _ _
            · exact iterate_mono ih _ _ _ _ (Nat.le_refl _) _
            · exact ELe.refl _
        · exact ih _ _

/-! ## Results as Backus's: an error is ⊥ -/

theorem toOption_eq_some {α : Type} {a : Except String α} {v : α} : a.toOption = some v ↔ a = .ok v := by
  cases a <;> simp [Except.toOption]

theorem toOption_bind {α β : Type} (a : Except String α) (f : α → Except String β) :
    (a >>= f).toOption = a.toOption >>= fun v => (f v).toOption := by
  cases a <;> rfl

@[simp] theorem toOption_pure {α : Type} (v : α) : (pure v : Except String α).toOption = some v := rfl

@[simp] theorem toOption_throw {α : Type} (e : String) : (throw e : Except String α).toOption = none := rfl

theorem toOption_map {α β : Type} (a : Except String α) (g : α → β) : (g <$> a).toOption = a.toOption.map g := by
  cases a <;> rfl

theorem toOption_mapM {α β : Type} (f : α → Except String β) :
    ∀ l : List α, (l.mapM f).toOption = l.mapM fun a => (f a).toOption
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, toOption_bind, toOption_mapM f l]
    rfl

/-- The n-th approximation of f at x (Backus 12.8): the mu at fuel n, an error read as ⊥. -/
def den (n : Nat) (f x : V) : Option V := (evE defs reg n f x).toOption

/-- den is the runner's mu, not a model of it: by definition, Mu.ev over Except with an error read as ⊥. -/
theorem den_is_ev (n : Nat) (f x : V) : den defs reg n f x = (ev (m := Except String) defs reg (pure ()) n f x).toOption := rfl

/-- With no registrations, den is Mu.evPure, the pure mu, which the runners' fuel (10⁹) applies. -/
theorem den_is_evPure (defs : Defs) (n : Nat) (f x : V) : den defs (fun _ => none) n f x = (evPure defs n f x).toOption :=
  rfl

theorem den_step {n : Nat} {f x v : V} (h : den defs reg n f x = some v) : den defs reg (n + 1) f x = some v :=
  toOption_eq_some.mpr (ev_mono defs reg n f x v (toOption_eq_some.mp h))

theorem den_zero (f x : V) : den defs reg 0 f x = none := rfl

end den

/-! ## Rising sequences and their limits (Backus 12.8) -/

/-- A sequence of approximations rising in Backus's ordering: each is ⊥ or the value of every later one. -/
def Rising {α : Type} (s : Nat → Option α) : Prop := ∀ n v, s n = some v → s (n + 1) = some v

theorem Rising.le {α : Type} {s : Nat → Option α} (h : Rising s) {n m : Nat} (hnm : n ≤ m) {v : α}
    (hv : s n = some v) : s m = some v := by
  induction hnm with
  | refl => exact hv
  | step _ ih => exact h _ _ ih

theorem Rising.unique {α : Type} {s : Nat → Option α} (h : Rising s) {n m : Nat} {v w : α}
    (hv : s n = some v) (hw : s m = some w) : v = w := by
  have h1 := h.le (Nat.le_max_left n m) hv
  have h2 := h.le (Nat.le_max_right n m) hw
  rw [h1] at h2
  exact Option.some.inj h2

theorem Rising.const {α : Type} (a : Option α) : Rising fun _ => a := fun _ _ h => h

theorem Rising.shift {α : Type} {s : Nat → Option α} (h : Rising s) (k : Nat) : Rising fun n => s (n + k) :=
  fun n v hv => by
    have := h _ _ hv
    rwa [Nat.add_right_comm] at this

theorem Rising.bind {α β : Type} {a : Nat → Option α} {b : Nat → α → Option β} (ha : Rising a)
    (hb : ∀ v, Rising fun n => b n v) : Rising fun n => a n >>= b n := by
  intro n w hw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw ⊢
  obtain ⟨v, hv, hbv⟩ := hw
  exact ⟨v, ha _ _ hv, hb v _ _ hbv⟩

theorem Rising.map {α β : Type} {a : Nat → Option α} (ha : Rising a) (g : α → β) : Rising fun n => (a n).map g := by
  intro n w hw
  simp only [Option.map_eq_some_iff] at hw ⊢
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨v, ha _ _ hv, rfl⟩

theorem Rising.ite {α : Type} (c : Prop) [Decidable c] {s t : Nat → Option α} (hs : Rising s) (ht : Rising t) :
    Rising fun n => if c then s n else t n := by
  by_cases hc : c
  · simpa [hc] using hs
  · simpa [hc] using ht

theorem Rising.mapM {α β : Type} {s : Nat → α → Option β} (hs : ∀ a, Rising fun n => s n a) :
    ∀ l : List α, Rising fun n => l.mapM (s n)
  | [] => Rising.const _
  | a :: l => by
    simp only [List.mapM_cons]
    exact Rising.bind (hs a) fun _ => Rising.bind (Rising.mapM hs l) fun _ => Rising.const _

/-- The limit of a sequence: the value some member reaches, ⊥ where none does. -/
noncomputable def lim {α : Type} (s : Nat → Option α) : Option α :=
  open Classical in if h : ∃ n, (s n).isSome then s (Classical.choose h) else none

theorem lim_eq_some {α : Type} {s : Nat → Option α} (h : Rising s) {v : α} : lim s = some v ↔ ∃ n, s n = some v := by
  unfold lim
  split
  · rename_i hex
    constructor
    · intro hv
      exact ⟨_, hv⟩
    · rintro ⟨n, hn⟩
      have hc := Classical.choose_spec hex
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hc
      rw [hw, h.unique hw hn]
  · rename_i hex
    constructor
    · intro hv
      exact absurd hv (by simp)
    · rintro ⟨n, hn⟩
      exact absurd ⟨n, by simp [hn]⟩ hex

theorem opt_ext {α : Type} {a b : Option α} (h : ∀ v, a = some v ↔ b = some v) : a = b := by
  cases a with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact absurd ((h y).mpr rfl) (by simp)

theorem lim_const {α : Type} (a : Option α) : lim (fun _ => a) = a :=
  opt_ext fun v => by rw [lim_eq_some (Rising.const a)]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem lim_shift {α : Type} {s : Nat → Option α} (h : Rising s) (k : Nat) : lim (fun n => s (n + k)) = lim s := by
  apply opt_ext
  intro v
  rw [lim_eq_some (h.shift k), lim_eq_some h]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨_, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, h.le (Nat.le_add_right n k) hn⟩

theorem lim_congr {α : Type} {s t : Nat → Option α} (h : ∀ n, s n = t n) : lim s = lim t := by
  rw [funext h]

theorem lim_bind {α β : Type} {a : Nat → Option α} {b : Nat → α → Option β} (ha : Rising a)
    (hb : ∀ v, Rising fun n => b n v) : lim (fun n => a n >>= b n) = lim a >>= fun v => lim fun n => b n v := by
  apply opt_ext
  intro w
  rw [lim_eq_some (ha.bind hb)]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨n, v, hv, hw⟩
    exact ⟨v, (lim_eq_some ha).mpr ⟨n, hv⟩, (lim_eq_some (hb v)).mpr ⟨n, hw⟩⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨n₁, h₁⟩ := (lim_eq_some ha).mp hv
    obtain ⟨n₂, h₂⟩ := (lim_eq_some (hb v)).mp hw
    exact ⟨max n₁ n₂, v, ha.le (Nat.le_max_left _ _) h₁, (hb v).le (Nat.le_max_right _ _) h₂⟩

theorem lim_map {α β : Type} {a : Nat → Option α} (ha : Rising a) (g : α → β) :
    lim (fun n => (a n).map g) = (lim a).map g := by
  apply opt_ext
  intro w
  rw [lim_eq_some (ha.map g)]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, v, hv, rfl⟩
    exact ⟨v, (lim_eq_some ha).mpr ⟨n, hv⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨n, hn⟩ := (lim_eq_some ha).mp hv
    exact ⟨n, v, hn, rfl⟩

theorem lim_ite {α : Type} (c : Prop) [Decidable c] (s t : Nat → Option α) :
    lim (fun n => if c then s n else t n) = if c then lim s else lim t := by
  by_cases hc : c <;> simp [hc]

theorem lim_mapM {α β : Type} {s : Nat → α → Option β} (hs : ∀ a, Rising fun n => s n a) :
    ∀ l : List α, lim (fun n => l.mapM (s n)) = l.mapM fun a => lim fun n => s n a
  | [] => lim_const _
  | a :: l => by
    have h1 := lim_bind (a := fun n => s n a) (b := fun n v => l.mapM (s n) >>= fun bs => pure (v :: bs))
      (hs a) (fun _ => Rising.bind (Rising.mapM hs l) fun _ => Rising.const _)
    have h2 : ∀ v, lim (fun n => l.mapM (s n) >>= fun bs => pure (v :: bs)) =
        (l.mapM fun a => lim fun n => s n a) >>= fun bs => pure (v :: bs) := fun v => by
      have := lim_bind (a := fun n => l.mapM (s n)) (b := fun _ bs => pure (v :: bs)) (Rising.mapM hs l)
        (fun _ => Rising.const _)
      rw [this, lim_mapM hs l]
      simp only [lim_const]
    simp only [List.mapM_cons]
    rw [h1]
    simp only [h2]

/-! ## Composition of a list of meanings: f1∘...∘fk, the last applied first -/

/-- Backus's composition of the stages fs under the meaning g: fk applied first, f1 last. -/
def compL (g : V → V → Option V) : List V → V → Option V
  | [], v => some v
  | f :: fs, v => compL g fs v >>= g f

theorem compL_append (g : V → V → Option V) (l : List V) (f : V) (v : V) :
    compL g (l ++ [f]) v = g f v >>= compL g l := by
  induction l with
  | nil => simp [compL]
  | cons a l ih => simp [compL, ih, Option.bind_assoc]

theorem compL_append' (g : V → V → Option V) (l₁ l₂ : List V) (v : V) :
    compL g (l₁ ++ l₂) v = compL g l₂ v >>= compL g l₁ := by
  induction l₁ with
  | nil => simp [compL]
  | cons a l ih => simp [compL, ih, Option.bind_assoc]

theorem compose_toOption (ap : V → V → Except String V) (h : V) (fs : List V) :
    ∀ k, k ≤ fs.length → ∀ v,
      (compose ap (h :: fs).toArray k v).toOption = compL (fun f y => (ap f y).toOption) (fs.take k) v
  | 0, _, v => rfl
  | k + 1, hk, v => by
    simp only [compose]
    rw [toOption_bind]
    have hidx : (h :: fs).toArray[k + 1]! = fs[k] := by
      simp [List.getElem?_eq_getElem (show k < fs.length by omega)]
    rw [hidx, List.take_succ_eq_append_getElem (by omega), compL_append]
    congr 1
    funext w
    exact compose_toOption ap h fs k (by omega) w

theorem Rising.compL {g : Nat → V → V → Option V} (hg : ∀ f x, Rising fun n => g n f x) :
    ∀ (l : List V) (x : V), Rising fun n => Algebra.compL (g n) l x
  | [], _ => Rising.const _
  | f :: l, x => by
    simp only [Algebra.compL]
    exact Rising.bind (Rising.compL hg l x) fun v => hg f v

theorem lim_compL {g : Nat → V → V → Option V} (hg : ∀ f x, Rising fun n => g n f x) :
    ∀ (l : List V) (x : V), lim (fun n => compL (g n) l x) = compL (fun f y => lim fun n => g n f y) l x
  | [], _ => lim_const _
  | f :: l, x => by
    simp only [compL]
    rw [lim_bind (Rising.compL hg l x) fun v => hg f v, lim_compL hg l x]

theorem compL_le {g g' : V → V → Option V} (h : ∀ f x, Le (g f x) (g' f x)) :
    ∀ (l : List V) (x : V), Le (compL g l x) (compL g' l x)
  | [], _ => Le.refl _
  | f :: l, x => by
    intro w hw
    simp only [compL, Option.bind_eq_bind, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨v, hv, hw⟩ := hw
    exact ⟨v, compL_le h l x v hv, h f v w hw⟩

/-! ## Insert of a list of meanings: /f, the fold from the right -/

/-- Backus's insert under the meaning g: /f:<x> = x, /f:<x1, x2..xn> = f:<x1, /f:<x2..xn>>, ⊥ on <>. -/
def insL (g : V → V → Option V) (f : V) : List V → Option V
  | [] => none
  | [x] => some x
  | x :: y :: l => (insL g f (y :: l)).bind fun acc => g f (.q #[x, acc])

/-- The mu's fold from the right over a list, from an accumulator. -/
def foldO (g : V → V → Option V) (f : V) (l : List V) (acc : V) : Option V :=
  l.foldr (fun x o => o.bind fun a => g f (.q #[x, a])) (some acc)

theorem foldr_bind_init (G : V → V → Option V) :
    ∀ (l : List V) (o : Option V),
      l.foldr (fun x o => o.bind (G x)) o = o.bind fun w => l.foldr (fun x o => o.bind (G x)) (some w)
  | [], o => by cases o <;> rfl
  | x :: l, o => by
    simp only [List.foldr_cons]
    rw [foldr_bind_init G l o, Option.bind_assoc]

theorem fold_toOption (ap : V → V → Except String V) (f : V) (xs : Array V) :
    ∀ k, k ≤ xs.size → ∀ acc,
      (fold ap f xs k acc).toOption = foldO (fun f y => (ap f y).toOption) f (xs.toList.take k) acc
  | 0, _, _ => rfl
  | k + 1, hk, acc => by
    simp only [fold]
    rw [toOption_bind]
    have hk' : k < xs.toList.length := by simp; omega
    rw [List.take_succ_eq_append_getElem hk']
    unfold foldO
    rw [List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Option.bind_some]
    rw [foldr_bind_init (fun x a => (ap f (.q #[x, a])).toOption)]
    have hidx : xs[k]! = xs.toList[k] := by simp [getElem!_pos, show k < xs.size by omega]
    rw [hidx]
    congr 1
    funext w
    exact fold_toOption ap f xs k (by omega) w

theorem insL_foldO (g : V → V → Option V) (f : V) :
    ∀ (l : List V) (h : l ≠ []), insL g f l = foldO g f l.dropLast (l.getLast h)
  | [x], _ => rfl
  | x :: y :: l, _ => by
    rw [insL, insL_foldO g f (y :: l) (by simp)]
    simp [foldO]

theorem Rising.insL {g : Nat → V → V → Option V} (hg : ∀ f x, Rising fun n => g n f x) (f : V) :
    ∀ l : List V, Rising fun n => Algebra.insL (g n) f l
  | [] => Rising.const _
  | [_] => Rising.const _
  | x :: y :: l => by
    simp only [Algebra.insL]
    exact Rising.bind (Rising.insL hg f (y :: l)) fun acc => hg f _

theorem lim_insL {g : Nat → V → V → Option V} (hg : ∀ f x, Rising fun n => g n f x) (f : V) :
    ∀ l : List V, lim (fun n => insL (g n) f l) = insL (fun f y => lim fun n => g n f y) f l
  | [] => lim_const _
  | [_] => lim_const _
  | x :: y :: l => by
    show lim (fun n => insL (g n) f (y :: l) >>= fun acc => g n f (.q #[x, acc])) = _
    rw [lim_bind (a := fun n => insL (g n) f (y :: l)) (b := fun n acc => g n f (.q #[x, acc]))
      (Rising.insL hg f (y :: l)) (fun acc => hg f _), lim_insL hg f (y :: l)]
    rfl

/-- An atom no definition names: Backus's primitive as Mu.prim writes it, else the registration, else ⊥. -/
def primOr (reg : Reg) (name : String) (x : V) : Except String V :=
  match prim name x with
  | some r => r
  | none => match reg name with
    | some impl => impl x
    | none => throw s!"unresolved atom: {name}"

/-! ## The terms -/

/-- A form of lambda: a sequence headed by an atom, S(A(h), args...). -/
abbrev form (h : String) (args : List V) : V := .q (.s h :: args).toArray

/-! ## The mu's forms at each fuel -/

section unfold
variable (defs : Defs) (reg : Reg)

theorem not_contains {defs : Defs} {h : String} (hn : defs[h]? = none) : defs.contains h = false := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, hn]
  rfl

theorem den_sel (n : Nat) (i : Int) (x : V) :
    den defs reg (n + 1) (.n i) x = (select (m := Except String) i x).toOption := by
  simp only [den, evE]
  rw [ev.eq_2]
  simp only [pure_bind]

theorem den_def {n : Nat} {name : String} {body : V} (h : defs[name]? = some body) (x : V) :
    den defs reg (n + 1) (.s name) x = den defs reg n body x := by
  simp only [den, evE]
  rw [ev.eq_3]
  simp only [pure_bind]
  simp only [h]
  cases ev (m := Except String) defs reg (pure ()) n body x <;> rfl

theorem den_prim {n : Nat} {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") (x : V) :
    den defs reg (n + 1) (.s name) x = (primOr reg name x).toOption := by
  simp only [den, evE]
  rw [ev.eq_3]
  simp only [pure_bind, h]
  have hne : (name == "apply") = false := by simpa using ha
  simp only [hne, Bool.false_eq_true, ↓reduceIte, primOr]
  cases prim name x with
  | some r => cases r <;> rfl
  | none =>
    simp only []
    cases reg name <;> rfl

theorem den_apply {n : Nat} (h : defs["apply"]? = none) (g y : V) :
    den defs reg (n + 1) (.s "apply") (.q #[g, y]) = den defs reg n g y := by
  simp only [den, evE]
  rw [ev.eq_3]
  simp only [pure_bind]
  simp [h, pair, seq]

theorem den_meta {n : Nat} {h : String} (hh : defs.contains h = true) (args : List V) (x : V) :
    den defs reg (n + 1) (form h args) x = den defs reg n (.s h) (.q #[form h args, x]) := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [hh]

theorem den_comp {n : Nat} (hc : defs["COMP"]? = none) (fs : List V) (x : V) :
    den defs reg (n + 1) (form "COMP" fs) x = compL (den defs reg n) fs x := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hc]
  have := compose_toOption (ev (m := Except String) defs reg (pure ()) n) (.s "COMP") fs fs.length (Nat.le_refl _) x
  rw [List.take_length] at this
  exact this

theorem den_cond {n : Nat} (hc : defs["COND"]? = none) (p f g x : V) :
    den defs reg (n + 1) (form "COND" [p, f, g]) x =
      den defs reg n p x >>= fun b => if isT b then den defs reg n f x else den defs reg n g x := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hc]
  rw [toOption_bind]
  congr 1
  funext b
  split <;> rfl

theorem den_alpha {n : Nat} (ha : defs["ALPHA"]? = none) (f : V) (xs : Array V) :
    den defs reg (n + 1) (form "ALPHA" [f]) (.q xs) =
      (xs.toList.mapM (den defs reg n f)).map fun l => V.q l.toArray := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains ha, seq, toOption_map]
  rw [Array.mapM_eq_mapM_toList, toOption_map, toOption_mapM, Option.map_map]
  rfl

theorem den_alpha_atom {n : Nat} (ha : defs["ALPHA"]? = none) (f x : V) (hx : ∀ xs, x ≠ .q xs) :
    den defs reg (n + 1) (form "ALPHA" [f]) x = none := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  cases x with
  | q xs => exact absurd rfl (hx xs)
  | s _ => simp [not_contains ha, seq]; rfl
  | n _ => simp [not_contains ha, seq]; rfl

theorem den_insert {n : Nat} (hi : defs["INSERT"]? = none) (f : V) (l : List V) :
    den defs reg (n + 1) (form "INSERT" [f]) (.q l.toArray) = insL (den defs reg n) f l := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hi, seq]
  cases l with
  | nil => rfl
  | cons x rest =>
    rw [ite_eq_right (List.cons_ne_nil x rest), fold_toOption _ _ _ _ (by simp),
      insL_foldO _ _ _ (List.cons_ne_nil x rest)]
    have hd : ((x :: rest).toArray.toList).take ((x :: rest).length - 1) = (x :: rest).dropLast := by
      rw [List.toList_toArray, List.dropLast_eq_take]
    have hl : (x :: rest)[(x :: rest).length - 1]?.getD default =
        (x :: rest).getLast (List.cons_ne_nil x rest) := by
      rw [List.getLast_eq_getElem]
      simp
    rw [hd, hl]
    rfl

end unfold

/-! ## The meaning: the limit of the approximations -/

section meaning
variable (defs : Defs) (reg : Reg)

theorem den_rising (f x : V) : Rising fun n => den defs reg n f x := fun _ _ h => den_step defs reg h

/-- Fuel monotonicity in Backus's ordering: each approximation is below the next. -/
theorem den_mono (n : Nat) (f x : V) : Le (den defs reg n f x) (den defs reg (n + 1) f x) :=
  fun _ h => den_step defs reg h

/-- A value once reached stays at every larger fuel. -/
theorem den_le {n m : Nat} (hnm : n ≤ m) {f x v : V} (h : den defs reg n f x = some v) : den defs reg m f x = some v :=
  (den_rising defs reg f x).le hnm h

/-- Two fuels that reach values reach the same one: the limit is well defined. -/
theorem den_unique {n m : Nat} {f x v w : V} (hv : den defs reg n f x = some v) (hw : den defs reg m f x = some w) :
    v = w :=
  (den_rising defs reg f x).unique hv hw

/-- The meaning of f at x (Backus 12.8): the value its approximations reach, ⊥ where none does. -/
noncomputable def Den (f x : V) : Option V := lim fun n => den defs reg n f x

theorem Den_eq_some {f x v : V} : Den defs reg f x = some v ↔ ∃ n, den defs reg n f x = some v :=
  lim_eq_some (den_rising defs reg f x)

theorem Den_eq_none {f x : V} : Den defs reg f x = none ↔ ∀ n, den defs reg n f x = none := by
  constructor
  · intro h n
    cases hn : den defs reg n f x with
    | none => rfl
    | some v => rw [(Den_eq_some defs reg).mpr ⟨n, hn⟩] at h; exact nomatch h
  · intro h
    cases hd : Den defs reg f x with
    | none => rfl
    | some v =>
      obtain ⟨n, hn⟩ := (Den_eq_some defs reg).mp hd
      rw [h n] at hn
      exact nomatch hn

/-- The host's functions bear only where DEFS, apply and Backus's primitives leave f at x without a meaning: a meaning f
has at x without registered functions is its meaning under every table of them (ev_reg). -/
theorem Den_reg {f x v : V} (h : Den defs (fun _ => none) f x = some v) : Den defs reg f x = some v := by
  obtain ⟨n, hn⟩ := (Den_eq_some defs _).mp h
  exact (Den_eq_some defs reg).mpr ⟨n, toOption_eq_some.mpr (ev_reg defs reg n f x v (toOption_eq_some.mp hn))⟩

theorem den_le_Den (n : Nat) (f x : V) : Le (den defs reg n f x) (Den defs reg f x) :=
  fun _ h => (Den_eq_some defs reg).mpr ⟨n, h⟩

theorem Den_succ (f x : V) : Den defs reg f x = lim fun n => den defs reg (n + 1) f x :=
  (lim_shift (den_rising defs reg f x) 1).symm

theorem Den_sel (i : Int) (x : V) : Den defs reg (.n i) x = (select (m := Except String) i x).toOption := by
  rw [Den_succ]
  simp only [den_sel]
  exact lim_const _

theorem Den_def {name : String} {body : V} (h : defs[name]? = some body) : Den defs reg (.s name) = Den defs reg body := by
  funext x
  rw [Den_succ]
  simp only [den_def defs reg h]
  rfl

theorem Den_prim {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") (x : V) :
    Den defs reg (.s name) x = (primOr reg name x).toOption := by
  rw [Den_succ]
  simp only [den_prim defs reg h ha]
  exact lim_const _

theorem Den_apply (h : defs["apply"]? = none) (g y : V) : Den defs reg (.s "apply") (.q #[g, y]) = Den defs reg g y := by
  rw [Den_succ]
  simp only [den_apply defs reg h]
  rfl

/-- Metacomposition (13.3.2): a form headed by a defined atom is that atom's meaning at <form, x>. -/
theorem Den_meta {h : String} (hh : defs.contains h = true) (args : List V) (x : V) :
    Den defs reg (form h args) x = Den defs reg (.s h) (.q #[form h args, x]) := by
  rw [Den_succ]
  simp only [den_meta defs reg hh]
  rfl

theorem Den_comp (hc : defs["COMP"]? = none) (fs : List V) (x : V) :
    Den defs reg (form "COMP" fs) x = compL (Den defs reg) fs x := by
  rw [Den_succ]
  simp only [den_comp defs reg hc]
  exact lim_compL (fun f x => den_rising defs reg f x) fs x

theorem Den_cond (hc : defs["COND"]? = none) (p f g x : V) :
    Den defs reg (form "COND" [p, f, g]) x =
      Den defs reg p x >>= fun b => if isT b then Den defs reg f x else Den defs reg g x := by
  rw [Den_succ]
  simp only [den_cond defs reg hc]
  rw [lim_bind (a := fun n => den defs reg n p x)
    (b := fun n b => if isT b then den defs reg n f x else den defs reg n g x) (den_rising defs reg p x)
    (fun _ => Rising.ite _ (den_rising defs reg f x) (den_rising defs reg g x))]
  congr 1
  funext b
  exact lim_ite _ _ _

theorem Den_alpha (ha : defs["ALPHA"]? = none) (f : V) (xs : Array V) :
    Den defs reg (form "ALPHA" [f]) (.q xs) = (xs.toList.mapM (Den defs reg f)).map fun l => V.q l.toArray := by
  rw [Den_succ]
  simp only [den_alpha defs reg ha]
  rw [lim_map (Rising.mapM (fun a => den_rising defs reg f a) _), lim_mapM (fun a => den_rising defs reg f a)]
  rfl

theorem Den_alpha_atom (ha : defs["ALPHA"]? = none) (f x : V) (hx : ∀ xs, x ≠ .q xs) :
    Den defs reg (form "ALPHA" [f]) x = none := by
  rw [Den_succ]
  simp only [den_alpha_atom defs reg ha f x hx]
  exact lim_const _

theorem Den_insert (hi : defs["INSERT"]? = none) (f : V) (l : List V) :
    Den defs reg (form "INSERT" [f]) (.q l.toArray) = insL (Den defs reg) f l := by
  rw [Den_succ]
  simp only [den_insert defs reg hi]
  exact lim_insL (fun f x => den_rising defs reg f x) f l

end meaning

/-! ## WHILE at the limit: Backus's while (11.2.4), with lambda's reading of COND -/

/-- The mu's WHILE loop under the meaning g', at most k steps. -/
def itO (g' : V → V → Option V) (p g : V) : Nat → V → Option V
  | 0, _ => none
  | k + 1, v => (g' p v).bind fun b => if isT b then (g' g v).bind (itO g' p g k) else some v

theorem iterate_toOption (ap : V → V → Except String V) (p g : V) :
    ∀ k v, (iterate ap p g k v).toOption = itO (fun f y => (ap f y).toOption) p g k v
  | 0, _ => rfl
  | k + 1, v => by
    rw [iterate.eq_2, toOption_bind]
    simp only [itO]
    congr 1
    funext b
    cases hb : isT b
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, toOption_bind, iterate_toOption ap p g k]
      rfl

theorem itO_le {g₁ g₂ : V → V → Option V} (h : ∀ f x, Le (g₁ f x) (g₂ f x)) (p g : V) :
    ∀ k k', k ≤ k' → ∀ v, Le (itO g₁ p g k v) (itO g₂ p g k' v)
  | 0, _, _, _ => Le.bot _
  | k + 1, 0, hk, _ => absurd hk (by omega)
  | k + 1, k' + 1, hk, v => by
    intro w hw
    simp only [itO, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨b, hb, hw⟩ := hw
    refine ⟨b, h _ _ _ hb, ?_⟩
    split
    · rename_i hT
      rw [ite_eq_left hT] at hw
      obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.mp hw
      exact Option.bind_eq_some_iff.mpr ⟨y, h _ _ _ hy, itO_le h p g k k' (by omega) y w hw⟩
    · rename_i hT
      rw [ite_eq_right hT] at hw
      exact hw

section while_
variable (defs : Defs) (reg : Reg)

theorem den_while {n : Nat} (hw : defs["WHILE"]? = none) (p g x : V) :
    den defs reg (n + 1) (form "WHILE" [p, g]) x = itO (den defs reg n) p g n x := by
  simp only [den, evE, form]
  rw [ev.eq_4]
  simp only [pure_bind]
  simp [not_contains hw]
  exact iterate_toOption _ p g n x

/-- WHILE at the limit is Backus's while: (while p g):x is (while p g):(g:x) where p:x = T, x where p:x is any other
answer (lambda's COND reading; Backus has x only at F), ⊥ where p:x is. -/
theorem Den_while (hw : defs["WHILE"]? = none) (p g x : V) :
    Den defs reg (form "WHILE" [p, g]) x = (Den defs reg p x).bind fun b =>
      if isT b then (Den defs reg g x).bind (Den defs reg (form "WHILE" [p, g])) else some x := by
  apply opt_ext
  intro w
  constructor
  · intro h
    obtain ⟨N, hN⟩ := (Den_eq_some defs reg).mp h
    cases N with
    | zero => exact nomatch hN
    | succ n =>
      rw [den_while defs reg hw] at hN
      cases n with
      | zero => exact nomatch hN
      | succ k =>
        simp only [itO, Option.bind_eq_some_iff] at hN
        obtain ⟨b, hb, hw'⟩ := hN
        refine Option.bind_eq_some_iff.mpr ⟨b, (Den_eq_some defs reg).mpr ⟨_, hb⟩, ?_⟩
        split
        · rename_i hT
          rw [ite_eq_left hT] at hw'
          obtain ⟨y, hy, hw'⟩ := Option.bind_eq_some_iff.mp hw'
          refine Option.bind_eq_some_iff.mpr ⟨y, (Den_eq_some defs reg).mpr ⟨_, hy⟩, ?_⟩
          refine (Den_eq_some defs reg).mpr ⟨k + 1 + 1 + 1, ?_⟩
          rw [den_while defs reg hw]
          exact itO_le (fun f x => den_mono defs reg (k + 1) f x) p g k (k + 1 + 1) (by omega) y w hw'
        · rename_i hT
          rw [ite_eq_right hT] at hw'
          exact hw'
  · intro h
    obtain ⟨b, hb, hw'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n₁, h₁⟩ := (Den_eq_some defs reg).mp hb
    split at hw'
    · rename_i hT
      obtain ⟨y, hy, hw'⟩ := Option.bind_eq_some_iff.mp hw'
      obtain ⟨n₂, h₂⟩ := (Den_eq_some defs reg).mp hy
      obtain ⟨n₃, h₃⟩ := (Den_eq_some defs reg).mp hw'
      cases n₃ with
      | zero => exact nomatch h₃
      | succ m =>
        rw [den_while defs reg hw] at h₃
        let N := max n₁ (max n₂ m) + 1
        refine (Den_eq_some defs reg).mpr ⟨N + 1, ?_⟩
        rw [den_while defs reg hw]
        show itO (den defs reg N) p g (max n₁ (max n₂ m) + 1) x = some w
        simp only [itO, Option.bind_eq_some_iff]
        refine ⟨b, den_le defs reg (by omega) h₁, ?_⟩
        rw [ite_eq_left hT]
        refine Option.bind_eq_some_iff.mpr ⟨y, den_le defs reg (by omega) h₂, ?_⟩
        exact itO_le (fun f x v hv => den_le defs reg (by omega) hv) p g m _ (by omega) y w h₃
    · rename_i hT
      refine (Den_eq_some defs reg).mpr ⟨n₁ + 1 + 1, ?_⟩
      rw [den_while defs reg hw]
      simp only [itO, Option.bind_eq_some_iff]
      refine ⟨b, den_le defs reg (by omega) h₁, ?_⟩
      rw [ite_eq_right hT]
      exact hw'

end while_

/-! ## Lists of meanings -/

theorem mapM_map {α β γ : Type} (h : α → β) (k : β → Option γ) :
    ∀ l : List α, (l.map h).mapM k = l.mapM fun a => k (h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.mapM_cons, mapM_map h k l]

theorem mapM_congr {α β : Type} {k k' : α → Option β} :
    ∀ l : List α, (∀ a ∈ l, k a = k' a) → l.mapM k = l.mapM k'
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons]
    rw [h a (List.mem_cons_self ..), mapM_congr l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem mapM_none {α β : Type} {k : α → Option β} {a : α} :
    ∀ {l : List α}, a ∈ l → k a = none → l.mapM k = none
  | b :: l, hm, hk => by
    simp only [List.mapM_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [hk]
    · cases k b <;> simp [mapM_none hm hk]

theorem mapM_eq_some {α β : Type} {k : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.mapM k = some vs → vs.length = l.length ∧ ∀ i (hi : i < l.length),
      ∃ hv : i < vs.length, k l[i] = some vs[i]
  | [], vs, h => by
    simp at h
    subst h
    simp
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨hlen, hall⟩ := mapM_eq_some hbs
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨by simp, hb⟩
    | succ i =>
      obtain ⟨hv, hk⟩ := hall i (by simpa using hi)
      exact ⟨by simpa using hv, hk⟩

theorem mapM_bind {α : Type} (l : List α) (k : α → Option V) (f : V → Option V) :
    (l.mapM fun a => (k a).bind f) = (l.mapM k).bind fun vs => vs.mapM f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, ih]
    cases k a with
    | none => rfl
    | some v =>
      cases hl : l.mapM k with
      | none =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none]
        cases f v <;> rfl
      | some vs => simp [List.mapM_cons]

/-! ## Lambda's CONS and CONST, derived (13.3.2) -/

/-- CONS as lambda defines it (lambda/base, kernel.forms): Backus's ρCONS ≡ α apply ∘ tl ∘ distr. -/
def consBody : V := lam% S(A("COMP"), S(A("ALPHA"), A("apply")), A("tl"), A("distr"))

/-- CONST as lambda defines it: Backus's ρCONST ≡ 2∘1. -/
def constBody : V := lam% S(A("COMP"), N(2), N(1))

/-- BU as lambda defines it (lambda/base): (bu f x):y = f:<x, y>, read off <<BU, f, x>, y> as apply∘[2∘1, [3∘1, 2]]. -/
def buBody : V :=
  lam% S(A("COMP"), A("apply"), S(A("CONS"), S(A("COMP"), N(2), N(1)), S(A("CONS"), S(A("COMP"), N(3), N(1)), N(2))))

/-- The environment a law is stated in: the mu's forms and the primitives the identities name are not redefined, and CONS and
CONST are lambda's own DEFs. -/
structure Base (defs : Defs) : Prop where
  comp : defs["COMP"]? = none
  cond : defs["COND"]? = none
  alpha : defs["ALPHA"]? = none
  apply : defs["apply"]? = none
  id : defs["id"]? = none
  tl : defs["tl"]? = none
  distr : defs["distr"]? = none
  cons : defs["CONS"]? = some consBody
  const : defs["CONST"]? = some constBody

theorem contains_of_some {defs : Defs} {h : String} {b : V} (hh : defs[h]? = some b) : defs.contains h = true := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, hh]
  rfl

section derived
variable {defs : Defs} (reg : Reg) (hb : Base defs)
include hb

/-- Construction is a theorem of the base (Backus 13.3.2): <CONS, f1..fn> is [f1, ..., fn]. -/
theorem Den_cons (fs : List V) (x : V) :
    Den defs reg (form "CONS" fs) x = (fs.mapM fun f => Den defs reg f x).map fun l => V.q l.toArray := by
  rw [Den_meta defs reg (contains_of_some hb.cons), Den_def defs reg hb.cons]
  show Den defs reg (form "COMP" [form "ALPHA" [.s "apply"], .s "tl", .s "distr"]) _ = _
  rw [Den_comp defs reg hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_prim defs reg hb.distr (by decide)]
  simp [primOr, prim, seq, pair, form]
  rw [Den_prim defs reg hb.tl (by decide)]
  simp [primOr, prim, seq]
  rw [Den_alpha defs reg hb.alpha]
  rw [List.take_of_length_le (by simp), mapM_map, mapM_congr fs fun f _ => Den_apply defs reg hb.apply f x]

/-- The constant is a theorem of the base: <CONST, c> is c̄. -/
theorem Den_const (c x : V) : Den defs reg (form "CONST" [c]) x = some c := by
  rw [Den_meta defs reg (contains_of_some hb.const), Den_def defs reg hb.const]
  show Den defs reg (form "COMP" [.n 2, .n 1]) _ = _
  rw [Den_comp defs reg hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some]
  rw [Den_sel]
  simp [select]
  rw [Den_sel]
  simp [select]

theorem Den_id (x : V) : Den defs reg (.s "id") x = some x := by
  rw [Den_prim defs reg hb.id (by decide)]
  simp [primOr, prim]

end derived

theorem isT_tv (b : Bool) : isT (tv b) = b := by cases b <;> rfl

theorem select_list (l : List V) (s : Nat) (hs : s < l.length) :
    (select (m := Except String) ((s : Int) + 1) (.q l.toArray)).toOption = some l[s] := by
  simp [select]
  rw [ite_eq_right (by omega)]
  simp [List.getElem?_eq_getElem hs]

/-- A selector is defined exactly on a sequence long enough. -/
theorem select_defined (i : Int) (x : V) :
    (select (m := Except String) i x).toOption ≠ none ↔ ∃ xs, x = .q xs ∧ 1 ≤ i ∧ i ≤ xs.size := by
  cases x with
  | q xs =>
    simp only [select]
    by_cases h : i < 1 ∨ (xs.size : Int) < i
    · have : (decide (i < 1) || decide (i > (xs.size : Int))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      simp only [this, ↓reduceIte, toOption_bind, toOption_pure, Option.bind_eq_bind, Option.bind_some]
      constructor
      · intro hne; exact absurd rfl hne
      · rintro ⟨ys, hys, h1, h2⟩; cases hys; omega
    · have : (decide (i < 1) || decide (i > (xs.size : Int))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [this, Bool.false_eq_true, ↓reduceIte, toOption_bind, toOption_pure, Option.bind_eq_bind,
        Option.bind_some]
      exact ⟨fun _ => ⟨xs, rfl, by omega, by omega⟩, fun _ => by simp⟩
  | s a => simp [select, toOption_bind]
  | n a => simp [select, toOption_bind]

theorem mapM_eq_none {α β : Type} {k : α → Option β} :
    ∀ {l : List α}, l.mapM k = none → ∃ i, ∃ hi : i < l.length, k l[i] = none
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases ha : k a with
    | none => exact ⟨0, by simp, ha⟩
    | some b =>
      rw [ha] at h
      cases hl : l.mapM k with
      | none =>
        obtain ⟨i, hi, hk⟩ := mapM_eq_none hl
        exact ⟨i + 1, by simpa using hi, hk⟩
      | some bs => rw [hl] at h; exact nomatch h

/-! ## The identities of the algebra of programs (12.2) -/

/-- f ≡ g (12.2): the same meaning at every object. -/
def Equiv (defs : Defs) (reg : Reg) (f g : V) : Prop := ∀ x, Den defs reg f x = Den defs reg g x

/-- f ≤ g (12.2): at every object f is ⊥ or what g is. -/
def Below (defs : Defs) (reg : Reg) (f g : V) : Prop := ∀ x, Le (Den defs reg f x) (Den defs reg g x)

theorem Equiv.below {defs : Defs} {reg : Reg} {f g : V} (h : Equiv defs reg f g) : Below defs reg f g :=
  fun x => by rw [h x]; exact Le.refl _

section identities
variable {defs : Defs} {reg : Reg} (hb : Base defs)
include hb

theorem Den_comp2 (f g x : V) :
    Den defs reg (lam% S(A("COMP"), f, g)) x = (Den defs reg g x).bind (Den defs reg f) := by
  show Den defs reg (form "COMP" [f, g]) x = _
  rw [Den_comp _ _ hb.comp]
  rfl

theorem Den_cond' (p f g x : V) :
    Den defs reg (lam% S(A("COND"), p, f, g)) x =
      (Den defs reg p x).bind fun b => if isT b then Den defs reg f x else Den defs reg g x :=
  Den_cond defs reg hb.cond p f g x

/-- I.1: [f1, ..., fn]∘g ≡ [f1∘g, ..., fn∘g], for a construction of at least one member. -/
theorem law_I1 (fs : List V) (hne : fs ≠ []) (g : V) :
    Equiv defs reg (form "COMP" [form "CONS" fs, g]) (form "CONS" (fs.map fun f => form "COMP" [f, g])) := by
  intro x
  rw [Den_comp _ _ hb.comp, Den_cons reg hb, mapM_map]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_comp _ _ hb.comp]
  cases hg : Den defs reg g x with
  | none =>
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil fs hne
    rw [mapM_none hf (by simp)]
    rfl
  | some y => simp [Den_cons reg hb]

/-- I.1 as lambda writes it: S(A("COMP"), S(A("CONS"), f, g), h) ≡ S(A("CONS"), S(A("COMP"), f, h), S(A("COMP"), g, h)). -/
theorem law_I1_pair (f g h : V) :
    Equiv defs reg (lam% S(A("COMP"), S(A("CONS"), f, g), h)) (lam% S(A("CONS"), S(A("COMP"), f, h), S(A("COMP"), g, h))) :=
  law_I1 hb [f, g] (by simp) h

/-- I.2: αf∘[g1, ..., gn] ≡ [f∘g1, ..., f∘gn]. -/
theorem law_I2 (f : V) (gs : List V) :
    Equiv defs reg (form "COMP" [form "ALPHA" [f], form "CONS" gs]) (form "CONS" (gs.map fun g => form "COMP" [f, g])) := by
  intro x
  rw [Den_comp _ _ hb.comp, Den_cons reg hb, mapM_map]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_comp _ _ hb.comp, Den_cons reg hb]
  rw [mapM_bind]
  cases h : gs.mapM fun g => Den defs reg g x with
  | none => rfl
  | some vs => simp [Den_alpha _ _ hb.alpha]

/-- I.4: f∘[x̄, g] ≡ (bu f x)∘g, over lambda's BU. -/
theorem law_I4 (hbu : defs["BU"]? = some buBody) (f c g : V) :
    Equiv defs reg (lam% S(A("COMP"), f, S(A("CONS"), K(c), g))) (lam% S(A("COMP"), S(A("BU"), f, c), g)) := by
  intro x
  rw [Den_comp2 hb, Den_comp2 hb]
  show (Den defs reg (form "CONS" [form "CONST" [c], g]) x).bind _ = (Den defs reg g x).bind (Den defs reg (form "BU" [f, c]))
  rw [Den_cons reg hb]
  cases hg : Den defs reg g x with
  | none => simp [hg]
  | some y =>
    simp only [List.mapM_cons, Den_const reg hb, hg, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_some]
    rw [Den_meta defs reg (contains_of_some hbu), Den_def defs reg hbu]
    show _ = Den defs reg (lam% S(A("COMP"), A("apply"), S(A("CONS"), S(A("COMP"), N(2), N(1)),
      S(A("CONS"), S(A("COMP"), N(3), N(1)), N(2))))) _
    rw [Den_comp2 hb]
    show _ = (Den defs reg (form "CONS" [lam% S(A("COMP"), N(2), N(1)), form "CONS" [lam% S(A("COMP"), N(3), N(1)), .n 2]]) _).bind _
    simp only [Den_cons reg hb, Den_comp2 hb, List.mapM_cons, List.mapM_nil, Den_sel]
    simp [select, form, Den_sel, Den_apply defs reg hb.apply]

/-- I.5: s∘[f1, ..., fn] ≤ fs. -/
theorem law_I5_le (fs : List V) (s : Nat) (hs : s < fs.length) :
    Below defs reg (form "COMP" [.n ((s : Int) + 1), form "CONS" fs]) fs[s] := by
  intro x v hv
  rw [Den_comp _ _ hb.comp] at hv
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_cons reg hb] at hv
  cases hm : fs.mapM fun f => Den defs reg f x with
  | none => rw [hm] at hv; exact nomatch hv
  | some vs =>
    rw [hm] at hv
    obtain ⟨_, hall⟩ := mapM_eq_some hm
    obtain ⟨hv', hk⟩ := hall s hs
    simp only [Option.map_some, Option.bind_some, Den_sel, select_list vs s hv'] at hv
    rw [hk, hv]

/-- I.5, qualified: where every other member is defined, s∘[f1, ..., fn] is fs. -/
theorem law_I5 (fs : List V) (s : Nat) (hs : s < fs.length) (x : V)
    (hdef : ∀ i (hi : i < fs.length), i ≠ s → Den defs reg fs[i] x ≠ none) :
    Den defs reg (form "COMP" [.n ((s : Int) + 1), form "CONS" fs]) x = Den defs reg fs[s] x := by
  apply opt_ext
  intro v
  refine ⟨law_I5_le hb fs s hs x v, fun hv => ?_⟩
  rw [Den_comp _ _ hb.comp]
  simp only [compL, Option.bind_eq_bind, Option.bind_some, Den_cons reg hb]
  cases hm : fs.mapM fun f => Den defs reg f x with
  | none =>
    obtain ⟨i, hi, hk⟩ := mapM_eq_none hm
    by_cases his : i = s
    · subst his
      rw [hk] at hv
      exact nomatch hv
    · exact absurd hk (hdef i hi his)
  | some vs =>
    obtain ⟨_, hall⟩ := mapM_eq_some hm
    obtain ⟨hv', hk⟩ := hall s hs
    simp only [Option.map_some, Option.bind_some, Den_sel, select_list vs s hv']
    rw [← hk, hv]

/-- II.1: (p → f; g)∘h ≡ p∘h → f∘h; g∘h. -/
theorem law_II1 (p f g h : V) :
    Equiv defs reg (lam% S(A("COMP"), S(A("COND"), p, f, g), h))
      (lam% S(A("COND"), S(A("COMP"), p, h), S(A("COMP"), f, h), S(A("COMP"), g, h))) := by
  intro x
  rw [Den_comp2 hb, Den_cond' hb, Den_comp2 hb, Den_comp2 hb, Den_comp2 hb]
  cases Den defs reg h x with
  | none => rfl
  | some y => simp only [Option.bind_some, Den_cond' hb]

/-- II.2: h∘(p → f; g) ≡ p → h∘f; h∘g. -/
theorem law_II2 (p f g h : V) :
    Equiv defs reg (lam% S(A("COMP"), h, S(A("COND"), p, f, g)))
      (lam% S(A("COND"), p, S(A("COMP"), h, f), S(A("COMP"), h, g))) := by
  intro x
  rw [Den_comp2 hb, Den_cond' hb, Den_cond' hb, Den_comp2 hb, Den_comp2 hb]
  cases Den defs reg p x with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    split <;> rfl

/-- II.3.1: p → (p → f; g); h ≡ p → f; h. -/
theorem law_II31 (p f g h : V) :
    Equiv defs reg (lam% S(A("COND"), p, S(A("COND"), p, f, g), h)) (lam% S(A("COND"), p, f, h)) := by
  intro x
  rw [Den_cond' hb, Den_cond' hb, Den_cond' hb]
  cases hp : Den defs reg p x with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    split <;> simp_all

/-- II.3, its qualification or∘[q, not∘q] read for lambda's not (T at everything but T), so that it holds wherever q is
defined: and∘[p, q] → f; and∘[p, not∘q] → g; h ≡ p → (q → f; g); h. -/
theorem law_II3 (hand : defs["and"]? = none) (hnot : defs["not"]? = none) (p q f g h x : V)
    (hq : Den defs reg q x ≠ none) :
    Den defs reg (lam% S(A("COND"), S(A("COMP"), A("and"), S(A("CONS"), p, q)), f,
        S(A("COND"), S(A("COMP"), A("and"), S(A("CONS"), p, S(A("COMP"), A("not"), q))), g, h))) x =
      Den defs reg (lam% S(A("COND"), p, S(A("COND"), q, f, g), h)) x := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hq
  have hand' : ∀ u w, Den defs reg (.s "and") (.q #[u, w]) = some (tv (isT u && isT w)) := fun u w => by
    rw [Den_prim defs reg hand (by decide)]
    simp [primOr, prim, pair, seq]
  have hnot' : ∀ u, Den defs reg (.s "not") u = some (tv (!isT u)) := fun u => by
    rw [Den_prim defs reg hnot (by decide)]
    simp [primOr, prim]
  cases hp : Den defs reg p x with
  | none => simp [Den_cond' hb, Den_comp2 hb, Den_cons reg hb, hp]
  | some b =>
    simp [Den_cond' hb, Den_comp2 hb, Den_cons reg hb, hp, hc, hand', hnot', isT_tv]
    cases isT b <;> cases isT c <;> simp

/-- III.1: x̄∘f ≤ x̄, the constant law. -/
theorem law_III1_le (c f : V) : Below defs reg (lam% S(A("COMP"), K(c), f)) (lam% K(c)) := by
  intro x v hv
  rw [Den_comp2 hb] at hv
  show Den defs reg (form "CONST" [c]) x = some v
  rw [Den_const reg hb]
  cases hf : Den defs reg f x with
  | none => rw [hf] at hv; exact nomatch hv
  | some y =>
    rw [hf] at hv
    simp only [Option.bind_some] at hv
    exact (Den_const reg hb c y).symm.trans hv

/-- III.1, qualified: where f is defined, x̄∘f is x̄. -/
theorem law_III1 (c f x : V) (hf : Den defs reg f x ≠ none) :
    Den defs reg (lam% S(A("COMP"), K(c), f)) x = Den defs reg (lam% K(c)) x := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hf
  rw [Den_comp2 hb, hy, Option.bind_some]
  exact (Den_const reg hb c y).trans (Den_const reg hb c x).symm

/-- III.1.1: ⊥∘f ≡ f∘⊥ ≡ ⊥, for any term b that is ⊥ at every object. -/
theorem law_III11 (b f : V) (hbot : ∀ x, Den defs reg b x = none) (x : V) :
    Den defs reg (lam% S(A("COMP"), b, f)) x = none ∧ Den defs reg (lam% S(A("COMP"), f, b)) x = none := by
  rw [Den_comp2 hb, Den_comp2 hb, hbot]
  refine ⟨?_, rfl⟩
  cases Den defs reg f x with
  | none => rfl
  | some y => exact hbot y

/-- III.2: f∘id ≡ id∘f ≡ f. -/
theorem law_III2 (f : V) :
    Equiv defs reg (lam% S(A("COMP"), f, A("id"))) f ∧ Equiv defs reg (lam% S(A("COMP"), A("id"), f)) f := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [Den_comp2 hb, Den_id reg hb, Option.bind_some]
  · rw [Den_comp2 hb]
    cases Den defs reg f x with
    | none => rfl
    | some y => exact Den_id reg hb y

/-- III.4: α(f∘g) ≡ αf∘αg. -/
theorem law_III4 (f g : V) :
    Equiv defs reg (lam% S(A("ALPHA"), S(A("COMP"), f, g))) (lam% S(A("COMP"), S(A("ALPHA"), f), S(A("ALPHA"), g))) := by
  intro x
  rw [Den_comp2 hb]
  cases x with
  | q xs =>
    show Den defs reg (form "ALPHA" [_]) _ = (Den defs reg (form "ALPHA" [g]) _).bind (Den defs reg (form "ALPHA" [f]))
    rw [Den_alpha _ _ hb.alpha, Den_alpha _ _ hb.alpha]
    have hc : Den defs reg (lam% S(A("COMP"), f, g)) = fun e => (Den defs reg g e).bind (Den defs reg f) :=
      funext (Den_comp2 hb f g)
    rw [hc, mapM_bind]
    cases xs.toList.mapM (Den defs reg g) with
    | none => rfl
    | some vs => simp [Den_alpha _ _ hb.alpha]
  | s a =>
    show Den defs reg (form "ALPHA" [_]) _ = (Den defs reg (form "ALPHA" [g]) _).bind _
    rw [Den_alpha_atom _ _ hb.alpha _ _ (by intro _ h; cases h), Den_alpha_atom _ _ hb.alpha _ _ (by intro _ h; cases h)]
    rfl
  | n a =>
    show Den defs reg (form "ALPHA" [_]) _ = (Den defs reg (form "ALPHA" [g]) _).bind _
    rw [Den_alpha_atom _ _ hb.alpha _ _ (by intro _ h; cases h), Den_alpha_atom _ _ hb.alpha _ _ (by intro _ h; cases h)]
    rfl

/-- I.3: /f∘[g1, ..., gn] ≡ f∘[g1, /f∘[g2, ..., gn]] for n ≥ 2. -/
theorem law_I3 (hi : defs["INSERT"]? = none) (f g₁ g₂ : V) (gs : List V) :
    Equiv defs reg (form "COMP" [form "INSERT" [f], form "CONS" (g₁ :: g₂ :: gs)])
      (form "COMP" [f, form "CONS" [g₁, form "COMP" [form "INSERT" [f], form "CONS" (g₂ :: gs)]]]) := by
  intro x
  have hcomp : ∀ a b, Den defs reg (form "COMP" [a, b]) x = (Den defs reg b x).bind (Den defs reg a) := fun a b => by
    rw [Den_comp _ _ hb.comp]
    rfl
  rw [hcomp, hcomp, Den_cons reg hb, Den_cons reg hb]
  cases h₁ : Den defs reg g₁ x with
  | none => simp [List.mapM_cons, h₁]
  | some v₁ =>
    cases hr : List.mapM (fun g => Den defs reg g x) (g₂ :: gs) with
    | none =>
      have hn : Den defs reg (form "COMP" [form "INSERT" [f], form "CONS" (g₂ :: gs)]) x = none := by
        rw [hcomp, Den_cons reg hb, hr]
        rfl
      have hm : List.mapM (fun g => Den defs reg g x) (g₁ :: g₂ :: gs) = none := by
        rw [List.mapM_cons, h₁, hr]
        rfl
      rw [hm]
      simp [List.mapM_cons, h₁, hn]
    | some vs =>
      obtain ⟨hlen, _⟩ := mapM_eq_some hr
      cases vs with
      | nil => simp at hlen
      | cons v₂ vs' =>
        have hins : Den defs reg (form "COMP" [form "INSERT" [f], form "CONS" (g₂ :: gs)]) x =
            insL (Den defs reg) f (v₂ :: vs') := by
          rw [hcomp, Den_cons reg hb, hr]
          exact Den_insert defs reg hi f _
        have hm : List.mapM (fun g => Den defs reg g x) (g₁ :: g₂ :: gs) = some (v₁ :: v₂ :: vs') := by
          rw [List.mapM_cons, h₁, hr]
          rfl
        rw [hm]
        show Den defs reg (form "INSERT" [f]) (.q (v₁ :: v₂ :: vs').toArray) = _
        rw [Den_insert defs reg hi, insL]
        simp only [List.mapM_cons, List.mapM_nil, h₁, hins]
        cases insL (Den defs reg) f (v₂ :: vs') <;> rfl

/-- I.3 for one member: /f∘[g] ≡ g. -/
theorem law_I3_one (hi : defs["INSERT"]? = none) (f g : V) :
    Equiv defs reg (form "COMP" [form "INSERT" [f], form "CONS" [g]]) g := by
  intro x
  rw [Den_comp _ _ hb.comp]
  show (Den defs reg (form "CONS" [g]) x).bind (Den defs reg (form "INSERT" [f])) = _
  rw [Den_cons reg hb]
  cases h : Den defs reg g x with
  | none => simp [h]
  | some v =>
    have hm : List.mapM (fun g => Den defs reg g x) [g] = some [v] := by
      rw [List.mapM_cons, h]
      rfl
    rw [hm]
    show Den defs reg (form "INSERT" [f]) (.q [v].toArray) = _
    rw [Den_insert defs reg hi]
    rfl

/-- IV.1: [f1, ..., (p → g; h), ..., fn] ≡ p → [f1, ..., g, ..., fn]; [f1, ..., h, ..., fn]. -/
theorem law_IV1 (pre post : List V) (p g h : V) :
    Equiv defs reg (form "CONS" (pre ++ (lam% S(A("COND"), p, g, h)) :: post))
      (form "COND" [p, form "CONS" (pre ++ g :: post), form "CONS" (pre ++ h :: post)]) := by
  intro x
  rw [Den_cond defs reg hb.cond, Den_cons reg hb, Den_cons reg hb, Den_cons reg hb]
  simp only [List.mapM_append, List.mapM_cons, Den_cond' hb]
  cases Den defs reg p x with
  | none =>
    simp only [Option.bind_none]
    cases pre.mapM fun f => Den defs reg f x <;> rfl
  | some b =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split <;> rfl

end identities

/-! ## The expansion of a recursive definition (12.4 to 12.6) -/

/-- The stages l repeated n times, kⁿ as one composition: S(A("COMP"), l..., l...). -/
def pow (l : List V) : Nat → List V
  | 0 => []
  | n + 1 => pow l n ++ l

theorem pow_succ' (l : List V) : ∀ n, pow l (n + 1) = l ++ pow l n
  | 0 => by simp [pow]
  | n + 1 => by
    show pow l (n + 1) ++ l = l ++ (pow l n ++ l)
    rw [pow_succ' l n, List.append_assoc]

theorem isT_true {b : V} (h : isT b = true) : b = T := by
  unfold isT at h
  split at h
  · rfl
  · exact nomatch h

theorem isT_T : isT T = true := rfl

section expansion
variable {defs : Defs} {reg : Reg} (hc : defs["COMP"]? = none) (hd : defs["COND"]? = none)
include hc

theorem Den_comp_nil (x : V) : Den defs reg (form "COMP" []) x = some x := by
  rw [Den_comp defs reg hc]
  rfl

theorem Den_comp_cons (f : V) (l : List V) (x : V) :
    Den defs reg (form "COMP" (f :: l)) x = (Den defs reg (form "COMP" l) x).bind (Den defs reg f) := by
  rw [Den_comp defs reg hc, Den_comp defs reg hc]
  rfl

theorem Den_comp_append (l₁ l₂ : List V) (x : V) :
    Den defs reg (form "COMP" (l₁ ++ l₂)) x =
      (Den defs reg (form "COMP" l₂) x).bind (Den defs reg (form "COMP" l₁)) := by
  rw [Den_comp defs reg hc, Den_comp defs reg hc, compL_append']
  congr 1
  funext y
  rw [Den_comp defs reg hc]

/-- p∘kⁿ⁺¹ is p∘kⁿ after k. -/
theorem Den_pow_shift (p : V) (ks : List V) (j : Nat) (x : V) :
    Den defs reg (form "COMP" (p :: pow ks (j + 1))) x =
      (Den defs reg (form "COMP" ks) x).bind (Den defs reg (form "COMP" (p :: pow ks j))) := by
  show Den defs reg (form "COMP" (p :: (pow ks j ++ ks))) x = _
  rw [← List.cons_append, Den_comp_append hc]

/-- hⁿ⁺¹∘g∘kⁿ⁺¹ is h after hⁿ∘g∘kⁿ after k. -/
theorem Den_pow_value (g : V) (hs ks : List V) (n : Nat) (x : V) :
    Den defs reg (form "COMP" (pow hs (n + 1) ++ g :: pow ks (n + 1))) x =
      ((Den defs reg (form "COMP" ks) x).bind (Den defs reg (form "COMP" (pow hs n ++ g :: pow ks n)))).bind
        (Den defs reg (form "COMP" hs)) := by
  have : pow hs (n + 1) ++ g :: pow ks (n + 1) = hs ++ ((pow hs n ++ g :: pow ks n) ++ ks) := by
    rw [pow_succ', pow]
    simp [List.append_assoc]
  rw [this, Den_comp_append hc, Den_comp_append hc]

theorem Den_comp_single (f : V) : Den defs reg (form "COMP" [f]) = Den defs reg f := by
  funext x
  rw [Den_comp_cons hc, Den_comp_nil hc]
  rfl

variable {F : String} {p g : V} {hs ks : List V}
  (hF : defs[F]? = some (form "COND" [p, g, form "COMP" (hs ++ .s F :: ks)]))
include hd hF

/-- The definition unfolded once, at the limit: f ≡ p → g; h∘f∘k. -/
theorem Den_unfold (x : V) :
    Den defs reg (.s F) x = (Den defs reg p x).bind fun b =>
      if isT b then Den defs reg g x
      else ((Den defs reg (form "COMP" ks) x).bind (Den defs reg (.s F))).bind (Den defs reg (form "COMP" hs)) := by
  conv => lhs; rw [Den_def defs reg hF]
  rw [Den_cond defs reg hd]
  congr 1
  funext b
  split
  · rfl
  · rw [← List.singleton_append, Den_comp_append hc, Den_comp_append hc, Den_comp_single hc]

/-- The least fixed point, by fuel: an answer of f is reached in finitely many unfoldings. -/
theorem expansion_of_den : ∀ (N : Nat) (x v : V), den defs reg N (.s F) x = some v → ∃ n,
    (∀ i < n, ∃ b, Den defs reg (form "COMP" (p :: pow ks i)) x = some b ∧ isT b = false) ∧
    Den defs reg (form "COMP" (p :: pow ks n)) x = some T ∧
    Den defs reg (form "COMP" (pow hs n ++ g :: pow ks n)) x = some v
  | 0, _, _, h => nomatch h
  | N + 1, x, v, h => by
    rw [den_def defs reg hF] at h
    cases N with
    | zero => exact nomatch h
    | succ N₁ =>
      rw [den_cond defs reg hd] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨b, hb, hv⟩ := h
      have hP : Den defs reg p x = some b := den_le_Den defs reg _ _ _ b hb
      have hp0 : Den defs reg (form "COMP" [p]) x = some b := by
        rw [Den_comp_single hc]
        exact hP
      by_cases hT : isT b = true
      · rw [ite_eq_left hT] at hv
        refine ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), ?_, ?_⟩
        · rw [isT_true hT] at hp0
          exact hp0
        · show Den defs reg (form "COMP" [g]) x = some v
          rw [Den_comp_single hc]
          exact den_le_Den defs reg _ _ _ v hv
      · rw [ite_eq_right hT] at hv
        cases N₁ with
        | zero => exact nomatch hv
        | succ N₂ =>
          rw [den_comp defs reg hc, compL_append'] at hv
          simp only [compL, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨z, ⟨y, hy, hz⟩, hv⟩ := hv
          have hK : Den defs reg (form "COMP" ks) x = some y := by
            rw [Den_comp defs reg hc]
            exact compL_le (fun f x => den_le_Den defs reg N₂ f x) ks x y hy
          have hH : Den defs reg (form "COMP" hs) z = some v := by
            rw [Den_comp defs reg hc]
            exact compL_le (fun f x => den_le_Den defs reg N₂ f x) hs z v hv
          obtain ⟨n, hlt, hT', hval⟩ := expansion_of_den (N₂ + 1 + 1) y z (den_le defs reg (by omega) hz)
          refine ⟨n + 1, fun i hi => ?_, ?_, ?_⟩
          · cases i with
            | zero => exact ⟨b, hp0, by simpa using hT⟩
            | succ j =>
              rw [Den_pow_shift hc, hK, Option.bind_some]
              exact hlt j (by omega)
          · rw [Den_pow_shift hc, hK, Option.bind_some]
            exact hT'
          · rw [Den_pow_value hc, hK, Option.bind_some, hval, Option.bind_some]
            exact hH

/-- The expansion theorem for f ≡ p → g; h∘f∘k (Backus 12.5, 12.6), the body written as lambda writes it,
COND(p, g, COMP(h1..hm, f, k1..kj)): f ≡ p → g; p∘k → h∘g∘k; ...; p∘kⁿ → hⁿ∘g∘kⁿ; ..., that is, f:x is v exactly
where some n has p∘kⁱ:x defined and not T for every i < n, p∘kⁿ:x = T, and hⁿ∘g∘kⁿ:x = v. Lambda's COND reads
any answer but T as Backus's F. -/
theorem expansion_iterate (x v : V) :
    Den defs reg (.s F) x = some v ↔ ∃ n,
      (∀ i < n, ∃ b, Den defs reg (form "COMP" (p :: pow ks i)) x = some b ∧ isT b = false) ∧
      Den defs reg (form "COMP" (p :: pow ks n)) x = some T ∧
      Den defs reg (form "COMP" (pow hs n ++ g :: pow ks n)) x = some v := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := (Den_eq_some defs reg).mp h
    exact expansion_of_den hc hd hF N x v hN
  · rintro ⟨n, hlt, hT, hval⟩
    induction n generalizing x v with
    | zero =>
      have hp : Den defs reg p x = some T := by
        have := hT
        rw [show p :: pow ks 0 = [p] from rfl, Den_comp_single hc] at this
        exact this
      have hg : Den defs reg g x = some v := by
        have := hval
        rw [show pow hs 0 ++ g :: pow ks 0 = [g] from rfl, Den_comp_single hc] at this
        exact this
      rw [Den_unfold hc hd hF, hp, Option.bind_some, ite_eq_left isT_T]
      exact hg
    | succ n ih =>
      obtain ⟨b, hb, hbT⟩ := hlt 0 (Nat.zero_lt_succ _)
      have hp : Den defs reg p x = some b := by
        rw [show p :: pow ks 0 = [p] from rfl, Den_comp_single hc] at hb
        exact hb
      rw [Den_pow_shift hc] at hT
      cases hK : Den defs reg (form "COMP" ks) x with
      | none =>
        rw [hK] at hT
        exact nomatch hT
      | some y =>
        rw [hK, Option.bind_some] at hT
        rw [Den_pow_value hc, hK, Option.bind_some] at hval
        cases hz : Den defs reg (form "COMP" (pow hs n ++ g :: pow ks n)) y with
        | none =>
          rw [hz] at hval
          exact nomatch hval
        | some z =>
          rw [hz, Option.bind_some] at hval
          have hFy := ih y z (fun i hi => by
            have := hlt (i + 1) (by omega)
            rw [Den_pow_shift hc, hK, Option.bind_some] at this
            exact this) hT hz
          rw [Den_unfold hc hd hF, hp, Option.bind_some, ite_eq_right (by simp [hbT]), hK, Option.bind_some, hFy,
            Option.bind_some]
          exact hval

end expansion

/-! ## Where lambda is not Backus -/

section differ
variable {defs : Defs} {reg : Reg} (hb : Base defs)
include hb

/-- A construction of no members is the constant <>, so I.1 with n = 0 fails where g is ⊥: [ ]∘1 is ⊥ at an atom,
[ ] is <> there. -/
theorem law_I1_empty_fails :
    ¬ Equiv defs reg (lam% S(A("COMP"), S(A("CONS")), N(1))) (lam% S(A("CONS"))) := by
  intro h
  have := h (.s "a")
  rw [Den_comp2 hb, Den_sel] at this
  simp [select] at this
  have h2 := Den_cons reg hb [] (.s "a")
  simp at h2
  rw [h2] at this
  exact nomatch this

/-- COND takes any answer but T to its else branch: a predicate answering 7 selects g, where Backus's condition is ⊥. -/
theorem cond_not_bottom (f g x : V) :
    Den defs reg (lam% S(A("COND"), K(N(7)), f, g)) x = Den defs reg g x := by
  rw [Den_cond' hb]
  show (Den defs reg (form "CONST" [.n 7]) x).bind _ = _
  rw [Den_const reg hb]
  rfl

end differ

/-! ## The algebra, gathered -/

/-- Backus's algebra of programs (12.2 to 12.6) holds over a table of definitions: the identities of composition and
construction (I.1, I.2, I.3, I.4 where lambda's BU is defined, I.5), of composition and condition (II.1, II.2, II.3,
II.3.1), the miscellaneous ones (III.1, III.1.1, III.2, III.4) and of condition and construction (IV.1), each as the
section above states it; the expansion of a definition f ≡ p → g; h∘f∘k into its infinite expansion; and the two places
lambda's mu is not Backus's, its condition taking any answer but T to the else branch and its construction of no members
being the constant <>. -/
def AlgebraHolds (defs : Defs) (reg : Reg) : Prop :=
  (∀ (fs : List V) (g : V), fs ≠ [] →
    Equiv defs reg (form "COMP" [form "CONS" fs, g]) (form "CONS" (fs.map fun f => form "COMP" [f, g]))) ∧
  (∀ (f : V) (gs : List V), Equiv defs reg (form "COMP" [form "ALPHA" [f], form "CONS" gs])
    (form "CONS" (gs.map fun g => form "COMP" [f, g]))) ∧
  (∀ (f g₁ g₂ : V) (gs : List V), Equiv defs reg (form "COMP" [form "INSERT" [f], form "CONS" (g₁ :: g₂ :: gs)])
    (form "COMP" [f, form "CONS" [g₁, form "COMP" [form "INSERT" [f], form "CONS" (g₂ :: gs)]]])) ∧
  (∀ f g : V, Equiv defs reg (form "COMP" [form "INSERT" [f], form "CONS" [g]]) g) ∧
  (defs["BU"]? = some buBody → ∀ f c g : V,
    Equiv defs reg (lam% S(A("COMP"), f, S(A("CONS"), K(c), g))) (lam% S(A("COMP"), S(A("BU"), f, c), g))) ∧
  (∀ (fs : List V) (s : Nat) (hs : s < fs.length),
    Below defs reg (form "COMP" [.n ((s : Int) + 1), form "CONS" fs]) fs[s]) ∧
  (∀ (fs : List V) (s : Nat) (hs : s < fs.length) (x : V),
    (∀ i (hi : i < fs.length), i ≠ s → Den defs reg fs[i] x ≠ none) →
      Den defs reg (form "COMP" [.n ((s : Int) + 1), form "CONS" fs]) x = Den defs reg fs[s] x) ∧
  (∀ p f g h : V, Equiv defs reg (lam% S(A("COMP"), S(A("COND"), p, f, g), h))
    (lam% S(A("COND"), S(A("COMP"), p, h), S(A("COMP"), f, h), S(A("COMP"), g, h)))) ∧
  (∀ p f g h : V, Equiv defs reg (lam% S(A("COMP"), h, S(A("COND"), p, f, g)))
    (lam% S(A("COND"), p, S(A("COMP"), h, f), S(A("COMP"), h, g)))) ∧
  (∀ p q f g h x : V, Den defs reg q x ≠ none →
    Den defs reg (lam% S(A("COND"), S(A("COMP"), A("and"), S(A("CONS"), p, q)), f,
        S(A("COND"), S(A("COMP"), A("and"), S(A("CONS"), p, S(A("COMP"), A("not"), q))), g, h))) x =
      Den defs reg (lam% S(A("COND"), p, S(A("COND"), q, f, g), h)) x) ∧
  (∀ p f g h : V, Equiv defs reg (lam% S(A("COND"), p, S(A("COND"), p, f, g), h)) (lam% S(A("COND"), p, f, h))) ∧
  (∀ c f : V, Below defs reg (lam% S(A("COMP"), K(c), f)) (lam% K(c))) ∧
  (∀ c f x : V, Den defs reg f x ≠ none → Den defs reg (lam% S(A("COMP"), K(c), f)) x = Den defs reg (lam% K(c)) x) ∧
  (∀ b f : V, (∀ x, Den defs reg b x = none) → ∀ x,
    Den defs reg (lam% S(A("COMP"), b, f)) x = none ∧ Den defs reg (lam% S(A("COMP"), f, b)) x = none) ∧
  (∀ f : V, Equiv defs reg (lam% S(A("COMP"), f, A("id"))) f ∧ Equiv defs reg (lam% S(A("COMP"), A("id"), f)) f) ∧
  (∀ f g : V,
    Equiv defs reg (lam% S(A("ALPHA"), S(A("COMP"), f, g))) (lam% S(A("COMP"), S(A("ALPHA"), f), S(A("ALPHA"), g)))) ∧
  (∀ (pre post : List V) (p g h : V), Equiv defs reg (form "CONS" (pre ++ (lam% S(A("COND"), p, g, h)) :: post))
    (form "COND" [p, form "CONS" (pre ++ g :: post), form "CONS" (pre ++ h :: post)])) ∧
  (∀ (F : String) (p g : V) (hs ks : List V), defs[F]? = some (form "COND" [p, g, form "COMP" (hs ++ .s F :: ks)]) →
    ∀ x v : V, Den defs reg (.s F) x = some v ↔ ∃ n,
      (∀ i < n, ∃ b, Den defs reg (form "COMP" (p :: pow ks i)) x = some b ∧ isT b = false) ∧
      Den defs reg (form "COMP" (p :: pow ks n)) x = some T ∧
      Den defs reg (form "COMP" (pow hs n ++ g :: pow ks n)) x = some v) ∧
  (∀ f g x : V, Den defs reg (lam% S(A("COND"), K(N(7)), f, g)) x = Den defs reg g x) ∧
  ¬ Equiv defs reg (lam% S(A("COMP"), S(A("CONS")), N(1))) (lam% S(A("CONS")))

/-- The algebra holds over every table that keeps the mu's forms and the primitives the identities name, binds CONS and
CONST to lambda's own bodies (Base), and leaves INSERT, and and not to the mu. -/
theorem algebraHolds {defs : Defs} (reg : Reg) (hb : Base defs) (hi : defs["INSERT"]? = none)
    (hand : defs["and"]? = none) (hnot : defs["not"]? = none) : AlgebraHolds defs reg :=
  ⟨fun fs g hne => law_I1 hb fs hne g, fun f gs => law_I2 hb f gs, fun f g₁ g₂ gs => law_I3 hb hi f g₁ g₂ gs,
    fun f g => law_I3_one hb hi f g, fun hbu f c g => law_I4 hb hbu f c g, fun fs s hs => law_I5_le hb fs s hs,
    fun fs s hs x hdef => law_I5 hb fs s hs x hdef, fun p f g h => law_II1 hb p f g h,
    fun p f g h => law_II2 hb p f g h, fun p q f g h x hq => law_II3 hb hand hnot p q f g h x hq,
    fun p f g h => law_II31 hb p f g h, fun c f => law_III1_le hb c f, fun c f x hf => law_III1 hb c f x hf,
    fun b f hbot x => law_III11 hb b f hbot x, fun f => law_III2 hb f, fun f g => law_III4 hb f g,
    fun pre post p g h => law_IV1 hb pre post p g h,
    fun _ _ _ _ _ hF x v => expansion_iterate hb.comp hb.cond hF x v,
    fun f g x => cond_not_bottom hb f g x, law_I1_empty_fails hb⟩

end Algebra


/-! ## Reading named definitions from a lambda file -/

open Lean Elab Command in
/-- `DEFS_OF("path", "name", ...);` reads the lambda file at path (relative to the file it stands in) with Lean's parser,
statement by statement as PART reads one, and elaborates the DEFs of the names given, each by DEF's own elaborator (a
Lean constant `L.<name>` holding its body), and nothing else; a name the file does not define is an error. -/
syntax (name := lamDefsOf) "DEFS_OF(" str ", " str,+ ")" ";" : command

open Lean Elab Command in
@[command_elab lamDefsOf] def elabDefsOf : CommandElab := fun stx => do
  match stx with
  | `(command| DEFS_OF($p:str, $ns:str,*);) =>
    let want := ns.getElems.map (·.getString)
    let here := System.FilePath.mk (← getFileName)
    let path := (here.parent.getD ".") / p.getString
    let input ← IO.FS.readFile path
    let ictx := Parser.mkInputContext input path.toString
    let env ← getEnv
    let pmctx : Parser.ParserModuleContext := { env, options := {}, currNamespace := .anonymous, openDecls := [] }
    let mut ps : Parser.ModuleParserState := {}
    let mut msgs : MessageLog := {}
    let mut found : Array String := #[]
    repeat
      let (cmd, ps', msgs') := Parser.parseCommand ictx pmctx ps msgs
      ps := ps'
      msgs := msgs'
      if Parser.isTerminalCommand cmd then break
      if cmd.getKind == ``lamDef then
        let n := (cmd[1].isStrLit?).getD ""
        if want.contains n && !found.contains n then
          elabCommand cmd
          found := found.push n
    for m in msgs.toList do
      if m.severity == .error then throwError "lambda reader: {path}: {← m.data.toString}"
    for n in want do
      unless found.contains n do throwError "lambda reader: {path}: no DEF(\"{n}\")"
  | _ => throwUnsupportedSyntax
