import LambdaHost.Core.Bridge
import LambdaHost.Core.Cost
/-
WHAT A COMPILED FORM TAKES IN STEPS OF THE MU. Core.Cost's evK counts a run of a form by a charge for each combining
form and primitive. Charging each combining form what the mu takes for the lambda object Form.toV writes of it, and
each primitive what the mu takes for it (muK), bounds the mu's steps: where the mu takes at most ps for each primitive
the core names but dedup (PrimSteps), it runs every form that applies no dedup to evF's answer in at most evK's count
(bridge_steps), and since a run's steps are its count (Steps.unique), every run of it takes at most that
(steps_le_evK).

What the mu takes for a combining form, over its parts' steps: a selector 1; a constant 5 (its form, CONST's definition,
COMP and two selectors); a composition 1; a pair, CONS of two, 8; apply-to-all 1; a condition 1; insert 1; a filter,
flatten ∘ α(p → [id]; φ̄), at most 22 and 10 for each member (theta:flatten over n sequences takes 20 + n:
steps_flatten); an iteration n times, a WHILE that counts to n, at most 34 and 42 for each application (steps_iterLoop).
-/
namespace Core
open Mu Algebra

/-! ## The mu's charges -/

/-- What the mu takes for each combining form's lambda object over its parts' steps, and ps for each primitive. -/
def muK (ps : String → Obj → Nat) : Charges where
  prim := ps
  sel := 1
  const := 5
  comp := 1
  pair := 8
  alpha := 1
  filter := 22
  filterEach := 10
  cond := 1
  iter := 34
  iterEach := 42
  insert := 1

/-- The mu takes at most ps p x steps for each primitive p the core names but dedup, at an operand x where the core's
primitive answers. -/
def PrimSteps (defs : Defs) (reg : Reg) (ps : String → Obj → Nat) : Prop :=
  ∀ p, p ≠ "dedup" → ∀ x v, Core.prim p x = some v → ∃ k, Steps.Steps defs reg (primV p) x.toV v.toV k ∧ k ≤ ps p x

/-- The mu takes at most ps "dedup" steps to keep a list once, one short enough to be asked (Agg.onceF). -/
def DedupSteps (defs : Defs) (reg : Reg) (ps : String → Obj → Nat) : Prop :=
  ∀ xs : List Obj, xs.length < 2 ^ 62 →
    ∃ k, Steps.Steps defs reg (.s "theta:dedup") (Obj.q xs).toV (Obj.q (dedupL xs)).toV k ∧ k ≤ ps "dedup" (.q xs)

/-! ## What evK's count is made of, by form -/

section inversions
variable {κ : Charges}

theorem evK_prim_inv {p : String} {x v : Obj} {c : Nat} (h : evK κ (.prim p) x = some (v, c)) :
    Core.prim p x = some v ∧ c = κ.prim p x := by
  simp only [evK, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨w, hw, rfl, rfl⟩ := h
  exact ⟨hw, rfl⟩

theorem evK_sel_inv {k : Nat} {x v : Obj} {c : Nat} (h : evK κ (.sel k) x = some (v, c)) :
    ∃ xs, x = .q xs ∧ k ≠ 0 ∧ xs[k - 1]? = some v ∧ c = κ.sel := by
  cases x with
  | q xs =>
    simp only [evK] at h
    split at h
    · cases h
    · rename_i hk
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, rfl⟩ := h
      exact ⟨xs, rfl, hk, hw, rfl⟩
  | a _ => simp [evK] at h
  | n _ => simp [evK] at h

theorem evK_const_inv {o x v : Obj} {c : Nat} (h : evK κ (.const o) x = some (v, c)) : v = o ∧ c = κ.const := by
  simp only [evK, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem evK_comp_inv {f g : Form} {x v : Obj} {c : Nat} (h : evK κ (.comp f g) x = some (v, c)) :
    ∃ u a b, evK κ g x = some (u, a) ∧ evK κ f u = some (v, b) ∧ c = κ.comp + a + b := by
  simp only [evK] at h
  cases hg : evK κ g x with
  | none => simp [hg] at h
  | some ua =>
    obtain ⟨u, a⟩ := ua
    simp only [hg, Option.bind_some] at h
    cases hf : evK κ f u with
    | none => simp [hf] at h
    | some vb =>
      obtain ⟨w, b⟩ := vb
      simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨u, a, b, rfl, hf, rfl⟩

theorem evK_pair_inv {f g : Form} {x v : Obj} {c : Nat} (h : evK κ (.pair f g) x = some (v, c)) :
    ∃ u w a b, evK κ f x = some (u, a) ∧ evK κ g x = some (w, b) ∧ v = .q [u, w] ∧ c = κ.pair + a + b := by
  simp only [evK] at h
  cases hf : evK κ f x with
  | none => simp [hf] at h
  | some ua =>
    obtain ⟨u, a⟩ := ua
    cases hg : evK κ g x with
    | none => simp [hf, hg] at h
    | some wb =>
      obtain ⟨w, b⟩ := wb
      simp only [hf, hg, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨u, w, a, b, rfl, rfl, rfl, rfl⟩

theorem evK_alpha_inv {f : Form} {x v : Obj} {c : Nat} (h : evK κ (.alpha f) x = some (v, c)) :
    ∃ xs vs s, x = .q xs ∧ sumC (evK κ f) xs = some (vs, s) ∧ v = .q vs ∧ c = κ.alpha + s := by
  cases x with
  | q xs =>
    simp only [evK] at h
    cases hs : sumC (evK κ f) xs with
    | none => simp [hs] at h
    | some vss =>
      obtain ⟨vs, s⟩ := vss
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨xs, vs, s, rfl, hs, rfl, rfl⟩
  | a _ => simp [evK] at h
  | n _ => simp [evK] at h

theorem evK_filter_inv {p : Form} {x v : Obj} {c : Nat} (h : evK κ (.filter p) x = some (v, c)) :
    ∃ xs bs s, x = .q xs ∧ sumC (evK κ p) xs = some (bs, s) ∧
      v = .q (((xs.zip bs).filter fun yb => holds (some yb.2)).map (·.1)) ∧
      c = κ.filter + κ.filterEach * xs.length + s := by
  cases x with
  | q xs =>
    simp only [evK] at h
    cases hs : sumC (evK κ p) xs with
    | none => simp [hs] at h
    | some bss =>
      obtain ⟨bs, s⟩ := bss
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨xs, bs, s, rfl, hs, rfl, rfl⟩
  | a _ => simp [evK] at h
  | n _ => simp [evK] at h

theorem evK_cond_inv {p f g : Form} {x v : Obj} {c : Nat} (h : evK κ (.cond p f g) x = some (v, c)) :
    ∃ t a b, evK κ p x = some (t, a) ∧ c = κ.cond + a + b ∧
      ((t = T ∧ evK κ f x = some (v, b)) ∨ (t = F ∧ evK κ g x = some (v, b))) := by
  simp only [evK] at h
  cases hp : evK κ p x with
  | none => simp [hp] at h
  | some ta =>
    obtain ⟨t, a⟩ := ta
    simp only [hp, Option.bind_some] at h
    rcases t with s | n | l
    · by_cases hT : s = "T"
      · subst hT
        cases hf : evK κ f x with
        | none => simp [hf] at h
        | some wb =>
          obtain ⟨w, b⟩ := wb
          simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, a, b, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hF : s = "F"
        · subst hF
          cases hg : evK κ g x with
          | none => simp [hg] at h
          | some wb =>
            obtain ⟨w, b⟩ := wb
            simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, a, b, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · simp [hT, hF] at h
    · simp at h
    · simp at h

theorem evK_insert_inv {f : Form} {x v : Obj} {c : Nat} (h : evK κ (.insert f) x = some (v, c)) :
    ∃ xs s, x = .q xs ∧ insC (evK κ f) xs = some (v, s) ∧ c = κ.insert + s := by
  cases x with
  | q xs =>
    simp only [evK] at h
    cases hs : insC (evK κ f) xs with
    | none => simp [hs] at h
    | some ws =>
      obtain ⟨w, s⟩ := ws
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨xs, s, rfl, hs, rfl⟩
  | a _ => simp [evK] at h
  | n _ => simp [evK] at h

/-- An iteration's count from the front: its first application, then the rest from what that answers. -/
theorem repeatK_front (f : Form) : ∀ (m : Nat) (u : Obj) (c : Nat),
    Nat.repeat (stepK κ f) (m + 1) (some (u, c)) =
      (evK κ f u).bind fun (w, d) => Nat.repeat (stepK κ f) m (some (w, c + κ.iterEach + d))
  | 0, u, c => by
    simp only [Nat.repeat, stepK, Option.bind_some]
    cases evK κ f u <;> rfl
  | m + 1, u, c => by
    rw [Nat.repeat, repeatK_front f m u c]
    cases evK κ f u with
    | none => rfl
    | some wd => rfl

end inversions

/-! ## The mu's steps, constructed -/

/-- f takes, at each member of a list, the steps to the member of another at its place, K in all. -/
inductive StepsL (defs : Defs) (reg : Reg) (f : V) : List V → List V → Nat → Prop
  | nil : StepsL defs reg f [] [] 0
  | cons {y w : V} {ys ws : List V} {k K : Nat} : Steps.Steps defs reg f y w k → StepsL defs reg f ys ws K →
      StepsL defs reg f (y :: ys) (w :: ws) (k + K)

/-- f folded from the right over a list onto an accumulator, to z, K steps in all. -/
inductive StepsF (defs : Defs) (reg : Reg) (f : V) : List V → V → V → Nat → Prop
  | nil {acc : V} : StepsF defs reg f [] acc acc 0
  | cons {y : V} {l : List V} {acc w z : V} {K k : Nat} : StepsF defs reg f l acc w K →
      Steps.Steps defs reg f (.q #[y, w]) z k → StepsF defs reg f (y :: l) acc z (K + k)

section mu
variable {defs : Defs} {reg : Reg}

theorem steps_count {f x v : V} {k k' : Nat} (h : Steps.Steps defs reg f x v k) (e : k = k') :
    Steps.Steps defs reg f x v k' := e ▸ h

theorem runO_mono {n m : Nat} (hm : n ≤ m) {f x : V} {r : V × Nat} (h : Steps.runO defs reg n f x = some r) :
    Steps.runO defs reg m f x = some r := by
  simp only [Steps.runO] at h ⊢
  cases hr : Steps.run defs reg n f x with
  | error _ => rw [hr] at h; exact nomatch h
  | ok p =>
    rw [hr] at h
    cases h
    rw [Steps.run_mono defs reg hm hr]
    rfl

theorem StepsL.runs {f : V} {ys ws : List V} {K : Nat} (h : StepsL defs reg f ys ws K) :
    ∃ n, ∀ m, n ≤ m → ∃ rs : List (V × Nat), ys.mapM (Steps.runO defs reg m f) = some rs ∧
      rs.map Prod.fst = ws ∧ (rs.map Prod.snd).sum = K := by
  induction h with
  | nil => exact ⟨0, fun _ _ => ⟨[], rfl, rfl, rfl⟩⟩
  | @cons y w ys ws k K hy _ ih =>
    obtain ⟨n₁, h₁⟩ := hy.mono
    obtain ⟨n₂, h₂⟩ := ih
    refine ⟨max n₁ n₂, fun m hm => ?_⟩
    obtain ⟨rs, hrs, hf, hs⟩ := h₂ m (by omega)
    refine ⟨(w, k) :: rs, ?_, by simp [hf], by simp [hs]⟩
    rw [List.mapM_cons, h₁ m (by omega), hrs]
    rfl

/-- ALPHA f over a list where f takes K steps at its members in all: 1 + K. -/
theorem steps_alpha_mk (ha : defs["ALPHA"]? = none) {f : V} {ys ws : List V} {K : Nat}
    (h : StepsL defs reg f ys ws K) :
    Steps.Steps defs reg (form "ALPHA" [f]) (.q ys.toArray) (.q ws.toArray) (1 + K) := by
  obtain ⟨n, hn⟩ := h.runs
  obtain ⟨rs, hrs, hf, hs⟩ := hn n (Nat.le_refl _)
  refine ⟨n + 1, ?_⟩
  rw [Steps.run_alpha defs reg ha, List.toList_toArray, hrs, Option.map_some, hf, hs]

theorem itR_mono {p g : V} : ∀ {j j' n n' : Nat} {v : V} {r : V × Nat}, j ≤ j' → n ≤ n' →
    Steps.itR (Steps.runO defs reg n) p g j v = some r → Steps.itR (Steps.runO defs reg n') p g j' v = some r
  | 0, _, _, _, _, _, _, _, h => by simp [Steps.itR] at h
  | _ + 1, 0, _, _, _, _, hj, _, _ => absurd hj (by omega)
  | j + 1, j' + 1, n, n', v, r, hj, hn, h => by
    simp only [Steps.itR] at h ⊢
    cases hp : Steps.runO defs reg n p v with
    | none => rw [hp] at h; exact nomatch h
    | some q =>
      rw [hp, Option.bind_some] at h
      rw [runO_mono hn hp, Option.bind_some]
      by_cases hT : isT q.1 = true
      · simp only [hT, ↓reduceIte] at h ⊢
        cases hg : Steps.runO defs reg n g v with
        | none => rw [hg] at h; exact nomatch h
        | some w =>
          rw [hg, Option.bind_some] at h
          rw [runO_mono hn hg, Option.bind_some]
          cases hi : Steps.itR (Steps.runO defs reg n) p g j w.1 with
          | none => rw [hi] at h; exact nomatch h
          | some z =>
            rw [hi] at h
            rw [itR_mono (by omega) hn hi]
            exact h
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact h

/-- WHILE where the test answers other than T: 1 and the test's steps. -/
theorem steps_while_stop (hw : defs["WHILE"]? = none) {p g x b : V} {a : Nat} (hp : Steps.Steps defs reg p x b a)
    (hb : isT b = false) : Steps.Steps defs reg (form "WHILE" [p, g]) x x (1 + a) := by
  obtain ⟨n, hn⟩ := hp.mono
  refine ⟨n + 1 + 1, ?_⟩
  rw [Steps.run_while defs reg hw]
  simp only [Steps.itR, hn (n + 1) (by omega), Option.bind_some, hb, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- WHILE where the test answers T: the test's steps, the body's, and WHILE's from what the body answers. -/
theorem steps_while_step (hw : defs["WHILE"]? = none) {p g x b w z : V} {a c k : Nat}
    (hp : Steps.Steps defs reg p x b a) (hb : isT b = true) (hg : Steps.Steps defs reg g x w c)
    (hr : Steps.Steps defs reg (form "WHILE" [p, g]) w z k) :
    Steps.Steps defs reg (form "WHILE" [p, g]) x z (a + c + k) := by
  obtain ⟨N, hN⟩ := hr
  cases N with
  | zero => exact nomatch hN
  | succ N =>
    rw [Steps.run_while defs reg hw] at hN
    simp only [Option.map_eq_some_iff] at hN
    obtain ⟨⟨z', k'⟩, hi, he⟩ := hN
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨n₁, h₁⟩ := hp.mono
    obtain ⟨n₂, h₂⟩ := hg.mono
    refine ⟨max N (max n₁ n₂) + 1 + 1, ?_⟩
    rw [Steps.run_while defs reg hw]
    simp only [Steps.itR, h₁ (max N (max n₁ n₂) + 1) (by omega), Option.bind_some, hb, ↓reduceIte,
      h₂ (max N (max n₁ n₂) + 1) (by omega)]
    rw [itR_mono (by omega) (by omega) hi]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem StepsF.runs {f : V} {l : List V} {acc z : V} {K : Nat} (h : StepsF defs reg f l acc z K) :
    ∃ n, ∀ m, n ≤ m → Steps.foldR (Steps.runO defs reg m) f l acc = some (z, K) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | @cons y l acc w z K k _ hy ih =>
    obtain ⟨n₁, h₁⟩ := ih
    obtain ⟨n₂, h₂⟩ := hy.mono
    refine ⟨max n₁ n₂, fun m hm => ?_⟩
    show ((Steps.foldR (Steps.runO defs reg m) f l acc).bind fun p =>
      (Steps.runO defs reg m f (.q #[y, p.1])).map fun q => (q.1, p.2 + q.2)) = _
    rw [h₁ m (by omega), Option.bind_some, h₂ m (by omega)]
    rfl

theorem run_insert_concat (hi : defs["INSERT"]? = none) {n : Nat} (f : V) (l : List V) (acc : V) :
    Steps.runO defs reg (n + 1) (form "INSERT" [f]) (.q (l ++ [acc]).toArray) =
      (Steps.foldR (Steps.runO defs reg n) f l acc).map fun q => (q.1, 1 + q.2) := by
  cases l with
  | nil => exact Steps.run_insert defs reg hi f acc []
  | cons y ys =>
    have e : y :: ys ++ [acc] = y :: (ys ++ [acc]) := rfl
    rw [e, Steps.run_insert defs reg hi f y (ys ++ [acc])]
    have h1 : (y :: (ys ++ [acc])).dropLast = y :: ys := by
      rw [← List.cons_append, List.dropLast_concat]
    have h2 : (y :: (ys ++ [acc])).getLast (List.cons_ne_nil y (ys ++ [acc])) = acc :=
      @List.getLast_concat _ acc (y :: ys)
    rw [h1, h2]

/-- INSERT f over a list and an accumulator after it, f's applications taking K steps in all: 1 + K. -/
theorem steps_insert_mk (hi : defs["INSERT"]? = none) {f : V} {l : List V} {acc z : V} {K : Nat}
    (h : StepsF defs reg f l acc z K) :
    Steps.Steps defs reg (form "INSERT" [f]) (.q (l ++ [acc]).toArray) z (1 + K) := by
  obtain ⟨n, hn⟩ := h.runs
  exact ⟨n + 1, by rw [run_insert_concat hi, hn n (Nat.le_refl _)]; rfl⟩

/-- An atom no definition names runs in one step to what Mu.prim or its registration answers. -/
theorem run_atom {n : Nat} {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") (x : V) :
    Steps.runO defs reg (n + 1) (.s name) x = (primOr reg name x).toOption.map (·, 1) := by
  cases hp : Mu.prim name x with
  | some r => simp only [Steps.run_prim defs reg h ha hp, primOr, hp]
  | none =>
    simp only [Steps.runO, Steps.run, Steps.evC]
    rw [ev.eq_3]
    split
    · rename_i hb
      rw [h] at hb
      exact nomatch hb
    · have hne : (name == "apply") = false := by simpa using ha
      show ((if (name == "apply") = true then _ else _ : Steps.CM V) 1).toOption = _
      rw [hne]
      show ((match Mu.prim name x with | some r => (MonadExcept.ofExcept r : Steps.CM V) | none => _) 1).toOption = _
      rw [primOr, hp]
      cases hr : reg name with
      | none => simp only [Steps.regC, hr, Option.map_none]; rfl
      | some g =>
        simp only [Steps.regC, hr, Option.map_some]
        show ((MonadExcept.ofExcept (g x) : Steps.CM V) 1).toOption = _
        rw [Steps.ofExcept_CM]
        cases g x <;> rfl

/-- An atom no definition names takes one step wherever it answers, Mu.prim's and a registration's alike. -/
theorem steps_atom {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") {x v : V}
    (hD : Den defs reg (.s name) x = some v) : Steps.Steps defs reg (.s name) x v 1 :=
  ⟨0 + 1, by rw [run_atom h ha, ← Den_prim defs reg h ha, hD]; rfl⟩

theorem steps_sel1 (a b : V) : Steps.Steps defs reg (.n 1) (.q #[a, b]) a 1 :=
  Steps.steps_sel 1 0 rfl [a, b] (by simp)

theorem steps_sel2 (a b : V) : Steps.Steps defs reg (.n 2) (.q #[a, b]) b 1 :=
  Steps.steps_sel 2 1 rfl [a, b] (by simp)

theorem steps_cons1 (hb : Base defs) {f x u : V} {a : Nat} (hf : Steps.Steps defs reg f x u a) :
    Steps.Steps defs reg (form "CONS" [f]) x (.q #[u]) (7 + a) := by
  have h := Steps.steps_cons hb (fs := [f]) (rs := [(u, a)]) rfl (fun i hi _ => by
    cases i with
    | zero => exact hf
    | succ j => exact absurd hi (by simp))
  exact steps_count h (by simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; omega)

theorem steps_cons2 (hb : Base defs) {f g x u w : V} {a b : Nat} (hf : Steps.Steps defs reg f x u a)
    (hg : Steps.Steps defs reg g x w b) : Steps.Steps defs reg (form "CONS" [f, g]) x (.q #[u, w]) (8 + a + b) := by
  have h := Steps.steps_cons hb (fs := [f, g]) (rs := [(u, a), (w, b)]) rfl (fun i hi _ => by
    cases i with
    | zero => exact hf
    | succ j =>
      cases j with
      | zero => exact hg
      | succ j => exact absurd hi (by simp))
  exact steps_count h (by simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]; omega)

variable (hd : BaseDefs defs)
include hd

theorem steps_id (x : V) : Steps.Steps defs reg (.s "id") x x 1 :=
  Steps.steps_prim hd.base.id (by decide) rfl

/-- theta:append_phi takes 17 steps: its definition, COMP, CONS of id and φ̄, and apndr. -/
theorem steps_append_phi (xs : List V) :
    Steps.Steps defs reg (.s "theta:append_phi") (.q xs.toArray) (V.q (xs ++ [V.q #[]]).toArray) 17 := by
  have e1 : L.«theta:append_phi» = form "COMP" [.s "apndr", form "CONS" [.s "id", form "CONST" [.q #[]]]] := rfl
  have hc : Steps.Steps defs reg (form "CONS" [.s "id", form "CONST" [.q #[]]]) (.q xs.toArray)
      (.q #[.q xs.toArray, .q #[]]) 14 :=
    steps_cons2 hd.base (steps_id hd _) (Steps.steps_const hd.base _ _)
  have ha : Steps.Steps defs reg (.s "apndr") (.q #[.q xs.toArray, .q #[]]) (V.q (xs ++ [V.q #[]]).toArray) 1 :=
    Steps.steps_prim hd.apndr (by decide) (by simp [Mu.prim, pair, seq]; rfl)
  have hb : Steps.Steps defs reg L.«theta:append_phi» (.q xs.toArray) (V.q (xs ++ [V.q #[]]).toArray) 16 := by
    rw [e1]; exact (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hc, ha, rfl⟩
  exact Steps.steps_def hd.append_phi hb

theorem stepsF_cat : ∀ ls : List (List V),
    StepsF defs reg (.s "cat") (ls.map fun l => V.q l.toArray) (.q #[]) (.q ls.flatten.toArray) ls.length
  | [] => StepsF.nil
  | l :: ls => StepsF.cons (stepsF_cat ls) (steps_atom hd.cat (by decide) (Den_cat hd l ls.flatten))

/-- theta:flatten over n sequences takes 20 + n steps: its definition, COMP, theta:append_phi's 17, and INSERT cat's
1 + n. -/
theorem steps_flatten (ls : List (List V)) :
    Steps.Steps defs reg (.s "theta:flatten") (.q (ls.map fun l => V.q l.toArray).toArray) (.q ls.flatten.toArray)
      (20 + ls.length) := by
  have e1 : L.«theta:flatten» = form "COMP" [form "INSERT" [.s "cat"], .s "theta:append_phi"] := rfl
  have hi := steps_insert_mk (reg := reg) hd.insert (stepsF_cat (reg := reg) hd ls)
  have hb : Steps.Steps defs reg L.«theta:flatten» (.q (ls.map fun l => V.q l.toArray).toArray)
      (.q ls.flatten.toArray) (1 + 17 + (1 + ls.length)) := by
    rw [e1]; exact (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, steps_append_phi hd _, hi, rfl⟩
  exact steps_count (Steps.steps_def hd.flatten hb) (by omega)

/-- What a filter applies to each member: p → [id]; φ̄. -/
def filterBody (pv : V) : V := .q #[.s "COND", pv, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]

omit hd in
theorem isT_T : isT (T : Obj).toV = true := by rw [isT_toV]; exact holds_tv true

omit hd in
theorem isT_F : isT (F : Obj).toV = false := by rw [isT_toV]; exact holds_tv false

/-- The filter's body at a member takes 1, p's steps, and 8 where p answers T or 5 where not. -/
theorem steps_filterBody {pv : V} {y b : Obj} {kp : Nat} (hp : Steps.Steps defs reg pv y.toV b.toV kp) :
    ∃ k, Steps.Steps defs reg (filterBody pv) y.toV (.q (if holds (some b) then [y.toV] else []).toArray) k ∧
      k ≤ 9 + kp := by
  by_cases hb : holds (some b) = true
  · have hc : Steps.Steps defs reg (form "CONS" [.s "id"]) y.toV (.q #[y.toV]) 8 :=
      steps_cons1 hd.base (steps_id hd _)
    have h : Steps.Steps defs reg (form "COND" [pv, form "CONS" [.s "id"], form "CONST" [.q #[]]]) y.toV
        (.q #[y.toV]) (1 + kp + 8) :=
      (Steps.steps_cond hd.base.cond).mpr ⟨b.toV, kp, 8, hp, by rw [ite_eq_left (by rw [isT_toV, hb])]; exact hc, rfl⟩
    refine ⟨1 + kp + 8, ?_, by omega⟩
    rw [ite_eq_left hb]
    exact h
  · have hc : Steps.Steps defs reg (form "CONST" [.q #[]]) y.toV (.q #[]) 5 := Steps.steps_const hd.base _ _
    have h : Steps.Steps defs reg (form "COND" [pv, form "CONS" [.s "id"], form "CONST" [.q #[]]]) y.toV
        (.q #[]) (1 + kp + 5) :=
      (Steps.steps_cond hd.base.cond).mpr ⟨b.toV, kp, 5, hp, by rw [ite_eq_right (by rw [isT_toV]; exact hb)]; exact hc,
        rfl⟩
    refine ⟨1 + kp + 5, ?_, by omega⟩
    rw [ite_eq_right hb]
    exact h

/-- The counted loop's test at ⟨i, x⟩ takes 16 steps: COMP, CONS of the bound and the count, and gt. -/
theorem steps_iterTest (n i : Nat) (xv : V) :
    Steps.Steps defs reg (Form.toV.iterTest n) (.q #[.n i, xv]) (tv (decide (i < n))).toV 16 := by
  have hc : Steps.Steps defs reg (form "CONS" [form "CONST" [.n n], .n 1]) (.q #[.n i, xv]) (.q #[.n n, .n i]) 14 :=
    steps_cons2 hd.base (Steps.steps_const hd.base _ _) (steps_sel1 _ _)
  have hg : Steps.Steps defs reg (.s "gt") (.q #[.n n, .n i]) (tv (decide (i < n))).toV 1 :=
    steps_atom hd.gt (by decide) (Den_gt_n hd n i)
  exact (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hc, hg, rfl⟩

/-- The counted loop's body at ⟨i, x⟩ takes 26 steps and the form's: CONS of the next count and the form applied. -/
theorem steps_iterStep (fv : V) (i : Nat) (hi : i + 1 < 2 ^ 63) (x u : Obj) {kf : Nat}
    (hf : Steps.Steps defs reg fv x.toV u.toV kf) :
    Steps.Steps defs reg (Form.toV.iterStep fv) (Obj.q [.n i, x]).toV (Obj.q [.n (i + 1), u]).toV (26 + kf) := by
  have hc1 : Steps.Steps defs reg (form "CONS" [.n 1, form "CONST" [.n 1]]) (.q #[.n i, x.toV]) (.q #[.n i, .n 1]) 14 :=
    steps_cons2 hd.base (steps_sel1 _ _) (Steps.steps_const hd.base _ _)
  have hp : Steps.Steps defs reg (.s "+") (.q #[.n i, .n 1]) (Obj.n (i + 1)).toV 1 :=
    steps_atom hd.plus (by decide) (Den_plus_n hd i 1 hi)
  have h1 : Steps.Steps defs reg (form "COMP" [.s "+", form "CONS" [.n 1, form "CONST" [.n 1]]]) (.q #[.n i, x.toV])
      (Obj.n (i + 1)).toV 16 := (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hc1, hp, rfl⟩
  have h2 : Steps.Steps defs reg (form "COMP" [fv, .n 2]) (.q #[.n i, x.toV]) u.toV (2 + kf) :=
    steps_count ((Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, steps_sel2 _ _, hf, rfl⟩) (by omega)
  exact steps_count (steps_cons2 hd.base h1 h2) (by omega)

/-- The counted loop from count i, m applications to go: 17, and 42 and the form's for each application, which the
iteration's count from i on covers. -/
theorem steps_iterLoop {ps : String → Obj → Nat} (f : Form) (fv : V) (n : Nat)
    (hf : ∀ y w d, evK (muK ps) f y = some (w, d) → ∃ k, Steps.Steps defs reg fv y.toV w.toV k ∧ k ≤ d) :
    ∀ (m i : Nat) (u v : Obj) (c c' : Nat), i + m = n → n < 2 ^ 63 →
      Nat.repeat (stepK (muK ps) f) m (some (u, c)) = some (v, c') →
      ∃ k, Steps.Steps defs reg (form "WHILE" [Form.toV.iterTest n, Form.toV.iterStep fv]) (Obj.q [.n i, u]).toV
        (Obj.q [.n n, v]).toV k ∧ c + k ≤ c' + 17
  | 0, i, u, v, c, c', hi, _, h => by
    simp only [Nat.repeat, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : i = n := by omega
    subst this
    refine ⟨1 + 16, steps_while_stop hd.while_ (steps_iterTest hd i i u.toV) ?_, by omega⟩
    rw [isT_toV, holds_tv]
    simp
  | m + 1, i, u, v, c, c', hi, hn, h => by
    rw [repeatK_front] at h
    cases hu : evK (muK ps) f u with
    | none => simp [hu] at h
    | some wd =>
      obtain ⟨w, d⟩ := wd
      simp only [hu, Option.bind_some] at h
      obtain ⟨kf, hkf, hlf⟩ := hf u w d hu
      obtain ⟨k', hk', hle⟩ := steps_iterLoop f fv n hf m (i + 1) w v _ c' (by omega) hn h
      refine ⟨16 + (26 + kf) + k', steps_while_step hd.while_ (steps_iterTest hd n i u.toV) ?_
        (steps_iterStep hd fv i (by omega) u w hkf) hk', ?_⟩
      · rw [isT_toV, holds_tv]
        exact decide_eq_true (by omega)
      · simp only [muK] at hle
        omega

/-- n compositions of a form, from the front: 1 for the last, and 1 and the form's for each composition. -/
theorem steps_iterV {ps : String → Obj → Nat} (f : Form) (fv : V)
    (hf : ∀ y w d, evK (muK ps) f y = some (w, d) → ∃ k, Steps.Steps defs reg fv y.toV w.toV k ∧ k ≤ d) :
    ∀ (m : Nat) (u v : Obj) (c c' : Nat), Nat.repeat (stepK (muK ps) f) m (some (u, c)) = some (v, c') →
      ∃ k, Steps.Steps defs reg (Form.toV.iterV m fv) u.toV v.toV k ∧ c + k ≤ c' + 1
  | 0, u, v, c, c', h => by
    simp only [Nat.repeat, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, steps_id hd u.toV, Nat.le_refl _⟩
  | m + 1, u, v, c, c', h => by
    rw [repeatK_front] at h
    cases hu : evK (muK ps) f u with
    | none => simp [hu] at h
    | some wd =>
      obtain ⟨w, d⟩ := wd
      simp only [hu, Option.bind_some] at h
      obtain ⟨kf, hkf, hlf⟩ := hf u w d hu
      obtain ⟨k', hk', hle⟩ := steps_iterV f fv hf m w v _ c' h
      refine ⟨1 + kf + k', (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hkf, hk', rfl⟩, ?_⟩
      simp only [muK] at hle
      omega

end mu

/-! ## The mu's steps for the core's forms -/

section bridge
variable {defs : Defs} {reg : Reg}

/-- Over a list, a form's count under charges, each member's run of F bounded by its count and e: the runs of F at the
members in all, bounded by e for each member and the counts. -/
theorem sumC_stepsL {κ : Charges} {p : Form} {F : V} {e : Nat} (out : Obj → Obj → V)
    (hp : ∀ y b d, evK κ p y = some (b, d) → ∃ k, Steps.Steps defs reg F y.toV (out y b) k ∧ k ≤ e + d) :
    ∀ (xs bs : List Obj) (s : Nat), sumC (evK κ p) xs = some (bs, s) →
      bs.length = xs.length ∧ ∃ K, StepsL defs reg F (xs.map Obj.toV) ((xs.zip bs).map fun yb => out yb.1 yb.2) K ∧
        K ≤ e * xs.length + s
  | [], bs, s, h => by
    simp only [sumC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, 0, StepsL.nil, by simp⟩
  | y :: ys, bs, s, h => by
    simp only [sumC] at h
    cases hy : evK κ p y with
    | none => simp [hy] at h
    | some bd =>
      obtain ⟨b, d⟩ := bd
      cases hys : sumC (evK κ p) ys with
      | none => simp [hy, hys] at h
      | some rest =>
        obtain ⟨bs', s'⟩ := rest
        simp only [hy, hys, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, K, hK, hle⟩ := sumC_stepsL out hp ys bs' s' hys
        obtain ⟨k, hk, hlk⟩ := hp y b d hy
        refine ⟨by simp [hl], k + K, StepsL.cons hk hK, ?_⟩
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega

/-- Insert's count under charges, each application's run of F bounded by its count: F folded from the right over the
members but the last, onto the last, bounded by the count. -/
theorem insC_stepsF {κ : Charges} {f : Form} {F : V}
    (hf : ∀ y w d, evK κ f y = some (w, d) → ∃ k, Steps.Steps defs reg F y.toV w.toV k ∧ k ≤ d) :
    ∀ (y : Obj) (l : List Obj) (v : Obj) (s : Nat), insC (evK κ f) (y :: l) = some (v, s) →
      ∃ K, StepsF defs reg F (((y :: l).dropLast).map Obj.toV) ((y :: l).getLast (List.cons_ne_nil y l)).toV
        v.toV K ∧ K ≤ s
  | y, [], v, s, h => by
    simp only [insC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, StepsF.nil, Nat.le_refl _⟩
  | y, z :: l, v, s, h => by
    simp only [insC] at h
    cases hr : insC (evK κ f) (z :: l) with
    | none => simp [hr] at h
    | some ac =>
      obtain ⟨acc, c⟩ := ac
      simp only [hr, Option.bind_some] at h
      cases hw : evK κ f (.q [y, acc]) with
      | none => simp [hw] at h
      | some wd =>
        obtain ⟨w, d⟩ := wd
        simp only [hw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨K, hK, hle⟩ := insC_stepsF hf z l acc c hr
        obtain ⟨k, hk, hlk⟩ := hf _ _ _ hw
        exact ⟨K + k, StepsF.cons hK hk, by omega⟩

/-- The mu runs every form that applies no dedup to evF's answer in at most evK's count under muK, wherever it takes
at most ps for each primitive. -/
theorem bridge_steps {ps : String → Obj → Nat} (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) :
    ∀ (f : Form), f.usesDedup = false → ∀ (x v : Obj) (c : Nat), evK (muK ps) f x = some (v, c) →
      ∃ k, Steps.Steps defs reg f.toV x.toV v.toV k ∧ k ≤ c := by
  intro f
  induction f with
  | prim p =>
    intro hu x v c h
    obtain ⟨hp, rfl⟩ := evK_prim_inv h
    have hne : p ≠ "dedup" := by simpa [Form.usesDedup] using hu
    exact hps p hne x v hp
  | sel k =>
    intro _ x v c h
    obtain ⟨xs, rfl, hk, hv, rfl⟩ := evK_sel_inv h
    obtain ⟨hlt, hw⟩ := List.getElem?_eq_some_iff.mp hv
    have hs := Steps.steps_sel (defs := defs) (reg := reg) (k : Int) (k - 1) (by omega) (xs.map Obj.toV)
      (by simpa using hlt)
    simp only [List.getElem_map, hw] at hs
    refine ⟨1, ?_, Nat.le_refl _⟩
    rw [toV_q]
    exact hs
  | const o =>
    intro _ x v c h
    obtain ⟨rfl, rfl⟩ := evK_const_inv h
    exact ⟨5, Steps.steps_const hd.base _ _, Nat.le_refl _⟩
  | comp f g ihf ihg =>
    intro hu x v c h
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    obtain ⟨u, a, b, hg, hf, rfl⟩ := evK_comp_inv h
    obtain ⟨kg, hkg, hlg⟩ := ihg hu.2 x u a hg
    obtain ⟨kf, hkf, hlf⟩ := ihf hu.1 u v b hf
    exact ⟨1 + kg + kf, (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hkg, hkf, rfl⟩, by simp only [muK]; omega⟩
  | pair f g ihf ihg =>
    intro hu x v c h
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    obtain ⟨u, w, a, b, hf, hg, rfl, rfl⟩ := evK_pair_inv h
    obtain ⟨kf, hkf, hlf⟩ := ihf hu.1 x u a hf
    obtain ⟨kg, hkg, hlg⟩ := ihg hu.2 x w b hg
    exact ⟨8 + kf + kg, steps_cons2 hd.base hkf hkg, by simp only [muK]; omega⟩
  | alpha f ih =>
    intro hu x v c h
    simp only [Form.usesDedup] at hu
    obtain ⟨xs, vs, s, rfl, hs, rfl, rfl⟩ := evK_alpha_inv h
    obtain ⟨hl, K, hK, hle⟩ := sumC_stepsL (e := 0) (fun _ b => b.toV)
      (fun y b d hy => by obtain ⟨k, hk, hlk⟩ := ih hu y b d hy; exact ⟨k, hk, by omega⟩) xs vs s hs
    have hv : (xs.zip vs).map (fun yb => yb.2.toV) = vs.map Obj.toV := by
      rw [show (fun yb : Obj × Obj => yb.2.toV) = Obj.toV ∘ Prod.snd from rfl, ← List.map_map,
        List.map_snd_zip (by omega : vs.length ≤ xs.length)]
    rw [hv] at hK
    refine ⟨1 + K, ?_, by simp only [muK]; omega⟩
    rw [toV_q, toV_q]
    exact steps_alpha_mk hd.base.alpha hK
  | filter p ih =>
    intro hu x v c h
    simp only [Form.usesDedup] at hu
    obtain ⟨xs, bs, s, rfl, hs, rfl, rfl⟩ := evK_filter_inv h
    obtain ⟨hl, K, hK, hle⟩ := sumC_stepsL (e := 9) (F := filterBody p.toV)
      (fun y b => V.q (if holds (some b) then [y.toV] else []).toArray)
      (fun y b d hy => by
        obtain ⟨kp, hkp, hlp⟩ := ih hu y b d hy
        obtain ⟨k, hk, hlk⟩ := steps_filterBody hd hkp
        exact ⟨k, hk, by omega⟩) xs bs s hs
    have ha := steps_alpha_mk hd.base.alpha hK
    have hfl := steps_flatten (reg := reg) hd ((xs.zip bs).map fun yb => if holds (some yb.2) then [yb.1.toV] else [])
    rw [List.map_map] at hfl
    have hc := (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, ha, hfl, rfl⟩
    refine ⟨1 + (1 + K) + (20 + ((xs.zip bs).map fun yb => if holds (some yb.2) then [yb.1.toV] else []).length),
      ?_, ?_⟩
    · rw [toV_q, toV_q, flatten_filter xs bs hl.symm]
      exact hc
    · simp only [List.length_map, List.length_zip, hl, Nat.min_self, muK]
      omega
  | cond p f g ihp ihf ihg =>
    intro hu x v c h
    simp only [Form.usesDedup, Bool.or_eq_false_iff] at hu
    obtain ⟨t, a, b, hp, rfl, hbr⟩ := evK_cond_inv h
    obtain ⟨kp, hkp, hlp⟩ := ihp hu.1.1 x t a hp
    rcases hbr with ⟨rfl, hf⟩ | ⟨rfl, hg⟩
    · obtain ⟨kf, hkf, hlf⟩ := ihf hu.1.2 x v b hf
      refine ⟨1 + kp + kf, (Steps.steps_cond hd.base.cond).mpr ⟨_, _, _, hkp, ?_, rfl⟩, by simp only [muK]; omega⟩
      rw [ite_eq_left isT_T]
      exact hkf
    · obtain ⟨kg, hkg, hlg⟩ := ihg hu.2 x v b hg
      refine ⟨1 + kp + kg, (Steps.steps_cond hd.base.cond).mpr ⟨_, _, _, hkp, ?_, rfl⟩, by simp only [muK]; omega⟩
      rw [ite_eq_right (by rw [isT_F]; exact Bool.false_ne_true)]
      exact hkg
  | iter n f ih =>
    intro hu x v c h
    simp only [Form.usesDedup] at hu
    have hf : ∀ y w d, evK (muK ps) f y = some (w, d) → ∃ k, Steps.Steps defs reg f.toV y.toV w.toV k ∧ k ≤ d :=
      fun y w d hy => ih hu y w d hy
    rw [evK_iter] at h
    by_cases hn : n < 2 ^ 63
    · obtain ⟨k, hk, hle⟩ := steps_iterLoop hd f f.toV n hf n 0 x v _ c (by omega) hn h
      have hc : Steps.Steps defs reg (form "CONS" [form "CONST" [.n 0], .s "id"]) x.toV (Obj.q [.n 0, x]).toV 14 :=
        steps_cons2 hd.base (Steps.steps_const hd.base _ _) (steps_id hd _)
      have hi := (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hc, hk, rfl⟩
      have ho := (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, hi, steps_sel2 (Obj.n n).toV v.toV, rfl⟩
      have e : (Form.iter n f).toV = Form.toV.iterLoop n f.toV := by simp [Form.toV, hn]
      refine ⟨1 + (1 + 14 + k) + 1, ?_, ?_⟩
      · rw [e]
        exact ho
      · simp only [muK] at hle
        omega
    · obtain ⟨k, hk, hle⟩ := steps_iterV hd f f.toV hf n x v _ c h
      have e : (Form.iter n f).toV = Form.toV.iterV n f.toV := by simp [Form.toV, hn]
      refine ⟨k, ?_, by simp only [muK] at hle; omega⟩
      rw [e]
      exact hk
  | insert f ih =>
    intro hu x v c h
    simp only [Form.usesDedup] at hu
    obtain ⟨xs, s, rfl, hs, rfl⟩ := evK_insert_inv h
    cases xs with
    | nil => simp [insC] at hs
    | cons y l =>
      obtain ⟨K, hK, hle⟩ := insC_stepsF (fun y w d hy => ih hu y w d hy) y l v s hs
      have hi := steps_insert_mk hd.insert hK
      have e : (y :: l).dropLast.map Obj.toV ++ [((y :: l).getLast (List.cons_ne_nil y l)).toV] =
          (y :: l).map Obj.toV := by
        have := congrArg (List.map Obj.toV) (List.dropLast_concat_getLast (List.cons_ne_nil y l))
        rwa [List.map_append] at this
      rw [e] at hi
      refine ⟨1 + K, ?_, by simp only [muK]; omega⟩
      rw [toV_q]
      exact hi

/-- Every run of a form that applies no dedup takes at most evK's count of it under muK, to evF's answer. -/
theorem steps_le_evK {ps : String → Obj → Nat} (hd : BaseDefs defs) (hps : PrimSteps defs reg ps) {f : Form}
    (hu : f.usesDedup = false) {x v : Obj} {c : Nat} (h : evK (muK ps) f x = some (v, c)) {w : V} {k : Nat}
    (hk : Steps.Steps defs reg f.toV x.toV w k) : w = v.toV ∧ k ≤ c := by
  obtain ⟨k', hk', hle⟩ := bridge_steps hd hps f hu x v c h
  obtain ⟨rfl, rfl⟩ := hk.unique hk'
  exact ⟨rfl, hle⟩

end bridge

end Core
