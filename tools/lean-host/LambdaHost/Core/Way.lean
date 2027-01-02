import LambdaHost.Core.ReachReads
import LambdaHost.Core.RunsCost
import LambdaHost.Core.KeyedCost

/-! # One proof for what a program answers and for what it takes

The rules by which an answer of a form is put together from those of its parts are also the rules by which its bound is.
A Way is anything closed under them: that the mu answers so (Way.ans), and that it does within the bound that the
program's text gives (Way.runs). What is proved of every way is proved of both. -/
namespace Core.Reach
open Mu Algebra

/-- What holds of a form, an operand and an answer by the rules of the forms. -/
structure Way (R : Form → Obj → Obj → Prop) : Prop where
  pure : ∀ {f : Form} {x v : Obj}, f.usesDedup = false → evF f x = some v → R f x v
  comp : ∀ {f g : Form} {x u v : Obj}, R g x u → R f u v → R (.comp f g) x v
  pair : ∀ {f g : Form} {x u v : Obj}, R f x u → R g x v → R (.pair f g) x (.q [u, v])
  each : ∀ {α : Type} {f : Form} {enc out : α → Obj} {xs : List α}, (∀ a ∈ xs, R f (enc a) (out a)) →
    R (.alpha f) (.q (xs.map enc)) (.q (xs.map out))
  cond : ∀ {p f g : Form} {x v : Obj} {b : Bool}, R p x (tv b) → (b = true → R f x v) → (b = false → R g x v) → R (.cond p f g) x v
  once : ∀ {xs : List Obj}, xs.length < 2 ^ 62 → R (.prim "dedup") (.q xs) (.q (dedupL xs))

namespace Way
variable {R : Form → Obj → Obj → Prop} (w : Way R)
include w

theorem nil {x : Obj} : R (listF []) x (.q []) := w.pure rfl rfl
theorem cons {f : Form} {fs : List Form} {x v : Obj} {vs : List Obj} (hf : R f x v) (hs : R (listF fs) x (.q vs)) :
    R (listF (f :: fs)) x (.q (v :: vs)) :=
  w.comp (w.pair hf hs) (w.pure rfl (by rw [evF_prim, prim_apndl]))
theorem op {k : String} {f : Form} {x u v : Obj} (hk : (k == "dedup") = false) (hf : R f x u) (h : prim k u = some v) :
    R (Reach.op k f) x v := w.comp hf (w.pure (f := .prim k) hk h)
theorem bin {k : String} {f g : Form} {x a b v : Obj} (hk : (k == "dedup") = false) (hf : R f x a) (hg : R g x b)
    (h : prim k (.q [a, b]) = some v) : R (Reach.bin k f g) x v := w.op hk (w.pair hf hg) h
theorem const {o x : Obj} : R (.const o) x o := w.pure rfl rfl
theorem one {f : Form} {x v : Obj} (h : R f x v) : R (.alpha f) (.q [x]) (.q [v]) :=
  w.each (α := Unit) (xs := [()]) (enc := fun _ => x) (out := fun _ => v) fun _ _ => h
theorem when {p f g : Form} {x v : Obj} {b : Bool} (hu : p.usesDedup = false) (hq : evF p x = some (tv b))
    (hf : b = true → R f x v) (hg : b = false → R g x v) : R (.cond p f g) x v := w.cond (w.pure hu hq) hf hg
theorem dedup {f : Form} {x : Obj} {xs : List Obj} (hf : R f x (.q xs)) (small : xs.length < 2 ^ 62) :
    R (Reach.op "dedup" f) x (.q (dedupL xs)) := w.comp hf (w.once small)
end Way

/-- A form's dedups stand outside its filters and folds, and each is of a list that a machine's sequences hold. -/
def Meets : Form → Obj → Prop
  | .prim p, x => p = "dedup" → ∀ xs, x = .q xs → xs.length < 2 ^ 62
  | .comp f g, x => Meets g x ∧ ∀ u, evF g x = some u → Meets f u
  | .pair f g, x => Meets f x ∧ Meets g x
  | .alpha f, x => ∀ xs, x = .q xs → ∀ y ∈ xs, Meets f y
  | .cond p f g, x => Meets p x ∧ (evF p x = some T → Meets f x) ∧ (evF p x = some F → Meets g x)
  | f, _ => f.usesDedup = false

theorem meets_pure : ∀ (f : Form), f.usesDedup = false → ∀ x, Meets f x
  | .prim p, h, _ => fun e => by subst e; simp [Form.usesDedup] at h
  | .sel _, _, _ => rfl
  | .const _, _, _ => rfl
  | .comp f g, h, x => by
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at h
    exact ⟨meets_pure g h.2 x, fun u _ => meets_pure f h.1 u⟩
  | .pair f g, h, x => by
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at h
    exact ⟨meets_pure f h.1 x, meets_pure g h.2 x⟩
  | .alpha f, h, _ => fun _ _ y _ => meets_pure f h y
  | .filter _, h, _ => h
  | .cond p f g, h, x => by
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at h
    exact ⟨meets_pure p h.1.1 x, fun _ => meets_pure f h.1.2 x, fun _ => meets_pure g h.2 x⟩
  | .iter _ _, h, _ => h
  | .insert _, h, _ => h

/-- **What a form says is what it answers, by any way.** -/
theorem Way.evals {R : Form → Obj → Obj → Prop} (w : Way R) : ∀ (f : Form) {x v : Obj}, Meets f x → evF f x = some v → R f x v
  | .prim p, x, v, m, h => by
    by_cases e : p = "dedup"
    · subst e
      cases x with
      | a | n => cases h
      | q xs =>
        rw [evF_prim, prim_dedup] at h
        cases h
        exact w.once (m rfl xs rfl)
    · exact w.pure (by simpa [Form.usesDedup] using e) h
  | .sel k, _, _, _, h => w.pure rfl h
  | .const c, _, _, _, h => w.pure rfl h
  | .comp f g, x, v, m, h => by
    rw [evF_comp] at h
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp h
    exact w.comp (w.evals g m.1 hu) (w.evals f (m.2 u hu) hv)
  | .pair f g, x, v, m, h => by
    rw [evF_pair] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact w.pair (w.evals f m.1 ha) (w.evals g m.2 hb)
  | .alpha f, x, v, m, h => by
    cases x with
    | a | n => cases h
    | q xs =>
      have each : ∀ {xs vs : List Obj}, (∀ y ∈ xs, Meets f y) → xs.mapM (evF f) = some vs →
          ∃ ps : List (Obj × Obj), xs = ps.map (·.1) ∧ vs = ps.map (·.2) ∧ ∀ p ∈ ps, R f p.1 p.2 := by
        intro xs
        induction xs with
        | nil => intro vs _ h; cases h; exact ⟨[], rfl, rfl, by simp⟩
        | cons y ys ih =>
          intro vs m h
          rw [List.mapM_cons] at h
          obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨ps, rfl, rfl, hp⟩ := ih (fun z hz => m z (List.mem_cons_of_mem _ hz)) has
          exact ⟨(y, a) :: ps, rfl, rfl, by
            intro p hp'
            rcases List.mem_cons.mp hp' with rfl | hp'
            · exact w.evals f (m y List.mem_cons_self) ha
            · exact hp p hp'⟩
      rw [evF_alpha] at h
      obtain ⟨vs, hvs, h⟩ := Option.map_eq_some_iff.mp h
      subst h
      obtain ⟨ps, rfl, rfl, hp⟩ := each (m xs rfl) hvs
      exact w.each hp
  | .filter p, _, _, m, h => w.pure m h
  | .cond p f g, x, v, m, h => by
    rw [evF] at h
    split at h
    · rename_i e; exact w.cond (b := true) (w.evals p m.1 e) (fun _ => w.evals f (m.2.1 e) h) (fun k => by cases k)
    · rename_i e; exact w.cond (b := false) (w.evals p m.1 e) (fun k => by cases k) (fun _ => w.evals g (m.2.2 e) h)
    · cases h
  | .iter _ _, _, _, m, h => w.pure m h
  | .insert _, _, _, m, h => w.pure m h

theorem meets_onceF (x : Obj) : Meets Agg.onceF x := by
  refine ⟨meets_pure _ rfl x, fun h => ?_, fun _ => meets_pure _ rfl x⟩
  intro _ xs hx
  subst hx
  have : evF Agg.shortF (.q xs) = some (tv (decide (xs.length < 2 ^ 62))) := rfl
  rw [this] at h
  by_cases hlt : xs.length < 2 ^ 62
  · exact hlt
  · simp [hlt, tv, T, F] at h

/-- An aggregate's dedups are behind a test of the length. -/
theorem meets_aggF (a : Agg.ARule) (x : Obj) : Meets (Agg.aggF a) x := by
  have pure : ∀ f : Form, f.usesDedup = false → ∀ u, Meets f u := meets_pure
  unfold Agg.aggF
  split
  · exact ⟨⟨⟨pure _ (by simp [Form.usesDedup, JoinForm.compileJR_noDedup]) x, fun u _ => meets_onceF u⟩,
      fun u _ => pure _ (by simp [Form.usesDedup, rowF_noDedup]) u⟩, fun u _ => pure _ rfl u⟩
  refine ⟨⟨⟨pure _ (by simp [Form.usesDedup, JoinForm.compileJR_noDedup]) x, fun u _ => meets_onceF u⟩,
    fun u _ => ⟨⟨pure _ (by simp [Form.usesDedup, aggKeyF_noDedup]) u, fun w _ => meets_onceF w⟩, pure _ rfl u⟩⟩,
    fun u _ => pure _ ?_ u⟩
  simp [Agg.factF, Agg.factKF, Agg.valsF, Agg.valsKF, Agg.keyedRowsF, Agg.keyRowF, Agg.fitsF, Compare.gtF,
    Form.usesDedup, aggKeyF_noDedup, placeF_noDedup, fold_noDedup]

section
variable {defs : Defs} {reg : Reg}

/-- That the mu answers so is a way. -/
theorem Way.ans (hB : OnBase defs) : Way (Ans defs reg) where
  pure hu h := .pure hB.coreDefs hu h
  comp hg hf := .comp hB.coreDefs hg hf
  pair hf hg := .pair hB.coreDefs hf hg
  each h := .each hB.coreDefs h
  cond hp hf hg := .cond hB.coreDefs hp hf hg
  once small := dedupSpec hB.dedupDefs _ (Nat.lt_trans small (by decide))

end
end Core.Reach
