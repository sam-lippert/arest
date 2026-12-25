import LambdaHost.Core.PrimCost
/-
A TABLE THAT EXTENDS ANOTHER. A state, an app and a compile each run the core's definitions beside definitions of their
own. Where a table holds every definition the smaller one holds, as it holds it, and adds only names the mu without them
cannot resolve (Extends), what the mu answers over the smaller table it answers over the larger (Den_ext), in the same
number of steps, whatever functions a host registers there (steps_ext): a run over the smaller table that reads a name
it does not hold fails. So what is proved of lambda/base's definitions over coreTable holds of every table an app is
served from that extends it.
-/
namespace Core
open Mu Algebra

/-- The forms the mu runs, which a sequence headed by an undefined atom names. -/
def forms : List String := ["COMP", "COND", "ALPHA", "INSERT", "WHILE"]

/-- A name the mu resolves only by a definition: not apply, no form, no primitive, and no registration. -/
def Unresolved (reg : Reg) (k : String) : Prop := k ≠ "apply" ∧ k ∉ forms ∧ (∀ x, Mu.prim k x = none) ∧ reg k = none

/-- A table d₂ extends d₁ where it answers every name d₁ defines, or d₁ leaves undefined and the mu would resolve
otherwise, as d₁ does, and adds only names the mu without them cannot resolve. What the mu answers over d₁ it answers
over d₂: a run over d₁ that reads such a name fails. -/
def Extends (reg : Reg) (d₁ d₂ : Defs) : Prop := ∀ k, d₁[k]? = d₂[k]? ∨ (d₁[k]? = none ∧ Unresolved reg k)

theorem ev_ext {d₁ d₂ : Defs} {reg : Reg} (h : Extends reg d₁ d₂) :
    ∀ n f x, ELe (evE d₁ reg n f x) (evE d₂ reg n f x)
  | 0, _, _ => ELe.error _ _
  | n + 1, f, x => by
    have ih : ∀ f x, ELe (evE d₁ reg n f x) (evE d₂ reg n f x) := ev_ext h n
    unfold evE
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact ELe.refl _
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      rcases h name with he | ⟨hn, ha, _, hp, hr⟩
      · rw [he]
        split
        · exact ELe.tryCatch (ih _ _) (traced_error _)
        · split
          · exact ELe.bind (ELe.refl _) fun p => by cases p; exact ih _ _
          · exact ELe.refl _
      · intro v hv
        rw [hn] at hv
        simp only [beq_iff_eq, ha, ite_false, hp x, hr] at hv
        exact nomatch hv
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine ELe.bind (ELe.refl _) fun _ => ?_
      split
      · intro v hv
        exact nomatch hv
      · dsimp only
        split
        · rename_i hd _
          rcases h hd with he | ⟨hn, _, hf, _, _⟩
          · have hc : d₁.contains hd = d₂.contains hd := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, he]
            rw [hc]
            split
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
          · have hc : d₁.contains hd = false := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, hn, Option.isSome_none]
            intro v hv
            rw [hc] at hv
            simp only [Bool.false_eq_true, ite_false] at hv
            split at hv <;> simp_all [forms]
        · exact ih _ _

/-- Den over an extended table: what the mu means over d₁, it means over d₂. -/
theorem Den_ext {d₁ d₂ : Defs} {reg : Reg} (h : Extends reg d₁ d₂) {f x v : V} (hv : Den d₁ reg f x = some v) :
    Den d₂ reg f x = some v := by
  obtain ⟨n, hn⟩ := (Den_eq_some d₁ reg).mp hv
  exact (Den_eq_some d₂ reg).mpr ⟨n, toOption_eq_some.mpr (ev_ext h n f x v (toOption_eq_some.mp hn))⟩

/-! ## The steps over an extended table -/

section sim
open Steps
variable {m₁ m₂ : Type → Type} [Monad m₁] [MonadExcept String m₁] [LawfulMonad m₁]
  [Monad m₂] [MonadExcept String m₂] [LawfulMonad m₂] {R : ∀ {α : Type}, m₁ α → m₂ α → Prop} (S : Sim m₁ m₂ R)
include S

/-- With failure below everything, the mu keeps a relation from a table without functions of a host to one that
extends it, under any functions. -/
theorem ev_sim_ext {d₁ d₂ : Defs} (h : Extends (fun _ => none) d₁ d₂)
    (bot : ∀ {α : Type} (e : String) (b : m₂ α), R (throw e : m₁ α) b) {reg₁ : String → Option (V → m₁ V)}
    {reg₂ : String → Option (V → m₂ V)} (hreg : ∀ name, reg₁ name = none) {tick₁ : m₁ Unit} {tick₂ : m₂ Unit}
    (ht : R tick₁ tick₂) : ∀ n f x, R (ev d₁ reg₁ tick₁ n f x) (ev d₂ reg₂ tick₂ n f x)
  | 0, _, _ => by rw [ev.eq_1]; exact bot _ _
  | n + 1, f, x => by
    have ih : ∀ f x, R (ev d₁ reg₁ tick₁ n f x) (ev d₂ reg₂ tick₂ n f x) := ev_sim_ext h bot hreg ht n
    cases f with
    | n i =>
      rw [ev.eq_2, ev.eq_2]
      exact S.rbind ht fun _ => S.select i x
    | s name =>
      rw [ev.eq_3, ev.eq_3]
      refine S.rbind ht fun _ => ?_
      rcases h name with he | ⟨hn, ha, _, hp, _⟩
      · rw [he]
        split
        · exact S.rethrow name (ih _ _)
        · split
          · exact S.rbind (S.pair x) fun p => by cases p; exact ih _ _
          · split
            · exact S.ofExcept _
            · rw [hreg name]
              exact bot _ _
      · refine (fun (w : ∀ b, R _ b) => w _) fun b => ?_
        simp only [hn, beq_iff_eq, ha, ite_false, hp x, hreg name]
        exact bot _ _
    | q form =>
      rw [ev.eq_4, ev.eq_4]
      refine S.rbind ht fun _ => ?_
      -- a sequence without members fails before it reads its head
      split <;> try refine S.rbind (S.rthrow _) fun _ => ?_
      all_goals
        dsimp only
        split
        · rename_i hd _
          rcases h hd with he | ⟨hn, _, hf, _, _⟩
          · have hc : d₁.contains hd = d₂.contains hd := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, he]
            rw [hc]
            split
            · exact ih _ _
            · split
              · exact S.compose ih _ _ _
              · exact S.rbind (ih _ _) fun _ => S.ite _ (ih _ _) (ih _ _)
              · exact S.rbind (S.seq x) fun _ => S.rbind (S.mapM_array (fun _ => ih _ _) _) fun _ => S.rpure _
              · refine S.rbind (S.seq x) fun _ => ?_
                exact S.ite _ (S.rbind (S.rthrow _) fun _ => S.fold ih _ _ _ _) (S.fold ih _ _ _ _)
              · exact S.iterate_mono bot ih _ _ _ _ (Nat.le_refl _) _
              · exact S.rthrow _
          · have hc : d₁.contains hd = false := by
              simp only [Std.HashMap.contains_eq_isSome_getElem?, hn, Option.isSome_none]
            refine (fun (w : ∀ b, R _ b) => w _) fun b => ?_
            simp only [hc, Bool.false_eq_true, ite_false]
            split <;> first | (exfalso; simp_all [forms]; done) | exact bot _ _
        · exact ih _ _

end sim

open Steps in
/-- What the counting mu answers over d₁ with no registered functions it answers over d₂, under any,
in the same steps. -/
theorem run_ext {d₁ d₂ : Defs} (h : Extends (fun _ => none) d₁ d₂) (reg : Reg) (n : Nat) (f x : V) (s : Nat) (v : V)
    (s' : Nat) (hr : Steps.evC d₁ (fun _ => none) n f x s = .ok (v, s')) : Steps.evC d₂ reg n f x s = .ok (v, s') :=
  ev_sim_ext sim_count_mono h (fun _ _ _ _ _ h => nomatch h) (reg₁ := regC fun _ => none) (reg₂ := regC reg)
    (fun _ => rfl) (tick₁ := count) (tick₂ := count) (fun _ _ _ h => h) n f x s v s' hr

/-- The steps the mu takes over a table without the host's functions it takes over a table that extends it, under any
of them. -/
theorem steps_ext {d₁ d₂ : Defs} (h : Extends (fun _ => none) d₁ d₂) (reg : Reg) {f x v : V} {k : Nat}
    (hs : Steps.Steps d₁ (fun _ => none) f x v k) : Steps.Steps d₂ reg f x v k := by
  obtain ⟨n, hn⟩ := hs
  refine ⟨n, ?_⟩
  simp only [Steps.runO, Steps.run] at hn ⊢
  cases hr : Steps.evC d₁ (fun _ => none) n f x 0 with
  | error e => rw [hr] at hn; cases hn
  | ok p =>
    rw [hr] at hn
    cases hn
    rw [run_ext h reg n f x 0 v k hr]
    rfl

/-! ## The core's table, extended -/

/-- A definition the smaller table holds, the larger holds. -/
theorem ext_some {reg : Reg} {d₁ d₂ : Defs} (h : Extends reg d₁ d₂) {k : String} {v : V} (hk : d₁[k]? = some v) :
    d₂[k]? = some v := by
  rcases h k with he | ⟨hn, _⟩
  · rw [← he, hk]
  · rw [hk] at hn; cases hn

/-- A name the mu resolves itself and the smaller table leaves to it, the larger leaves to it. -/
theorem ext_none {reg : Reg} {d₁ d₂ : Defs} (h : Extends reg d₁ d₂) {k : String} (hk : d₁[k]? = none)
    (hm : k = "apply" ∨ k ∈ forms ∨ (Mu.prim k (.q #[])).isSome = true) : d₂[k]? = none := by
  rcases h k with he | ⟨_, ha, hf, hp, _⟩
  · rw [← he, hk]
  · rcases hm with hm | hm | hm
    · exact absurd hm ha
    · exact absurd hm hf
    · rw [hp] at hm; cases hm

end Core
