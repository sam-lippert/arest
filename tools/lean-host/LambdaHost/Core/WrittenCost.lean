import LambdaHost.Core.Paying
import LambdaHost.Core.ChangeItems

/-! # What a definition takes as it is written

A program writes the object of a form (Form.lam), in which a list of functions is one construction, and a definition by its
kind and its object (Made.madeV), of which the kind's maker makes that object when it is asked first. Here it is counted: the
object of a form takes no more steps than the form, and a definition by its kind as many and those that making it takes, a
number of its own that no operand changes. -/
namespace Core.Reach
open Mu Algebra

section
variable {defs : Defs} {reg : Reg}

/-- g is answered by h in no more steps. -/
def Less (defs : Defs) (reg : Reg) (g h : V) : Prop := ∀ x v k, DenK defs reg g x = some (v, k) → ∃ i, i ≤ k ∧ DenK defs reg h x = some (v, i)

theorem Less.refl (g : V) : Less defs reg g g := fun _ _ k h => ⟨k, Nat.le_refl _, h⟩
theorem Less.trans {f g h : V} (a : Less defs reg f g) (b : Less defs reg g h) : Less defs reg f h := fun x v k e => by
  obtain ⟨i, hi, e1⟩ := a x v k e
  obtain ⟨j, hj, e2⟩ := b x v i e1
  exact ⟨j, Nat.le_trans hj hi, e2⟩

theorem seqK_less {α : Type} {g h : α → Option (V × Nat)} (less : ∀ a v k, g a = some (v, k) → ∃ i, i ≤ k ∧ h a = some (v, i)) :
    ∀ (l : List α) (vs : List V) (k : Nat), seqK g l = some (vs, k) → ∃ i, i ≤ k ∧ seqK h l = some (vs, i)
  | [], vs, k, e => ⟨k, Nat.le_refl _, by simpa [seqK] using e⟩
  | a :: l, vs, k, e => by
    simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨⟨v, j⟩, h1, ⟨us, m⟩, h2, e⟩ := e
    obtain ⟨i, hi, e1⟩ := less a v j h1
    obtain ⟨n, hn, e2⟩ := seqK_less less l us m h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i + n, by omega, by simp [seqK, e1, e2]⟩

/-! ## Each form of the mu -/

variable (hb : BaseDefs defs)
include hb

theorem less_comp {f f' g g' : V} (a : Less defs reg f f') (b : Less defs reg g g') :
    Less defs reg (.q #[.s "COMP", f, g]) (.q #[.s "COMP", f', g']) := fun x v k e => by
  obtain ⟨y, i, j, h1, h2, rfl⟩ := (Steps.steps_comp2 hb.base.comp).mp (DenK_iff.mp e)
  obtain ⟨i', hi, e1⟩ := b _ _ _ (DenK_iff.mpr h1)
  obtain ⟨j', hj, e2⟩ := a _ _ _ (DenK_iff.mpr h2)
  exact ⟨1 + i' + j', by omega, DenK_iff.mpr ((Steps.steps_comp2 hb.base.comp).mpr ⟨y, i', j', DenK_iff.mp e1, DenK_iff.mp e2, rfl⟩)⟩

theorem less_cond {p p' f f' g g' : V} (a : Less defs reg p p') (b : Less defs reg f f') (c : Less defs reg g g') :
    Less defs reg (.q #[.s "COND", p, f, g]) (.q #[.s "COND", p', f', g']) := fun x v k e => by
  obtain ⟨t, i, j, h1, h2, rfl⟩ := (Steps.steps_cond hb.base.cond).mp (DenK_iff.mp e)
  obtain ⟨i', hi, e1⟩ := a _ _ _ (DenK_iff.mpr h1)
  have : ∃ j', j' ≤ j ∧ Steps.Steps defs reg (if isT t then f' else g') x v j' := by
    by_cases ht : isT t = true
    · rw [ite_eq_left ht] at h2 ⊢
      obtain ⟨j', hj, e2⟩ := b _ _ _ (DenK_iff.mpr h2); exact ⟨j', hj, DenK_iff.mp e2⟩
    · rw [ite_eq_right ht] at h2 ⊢
      obtain ⟨j', hj, e2⟩ := c _ _ _ (DenK_iff.mpr h2); exact ⟨j', hj, DenK_iff.mp e2⟩
  obtain ⟨j', hj, e2⟩ := this
  exact ⟨1 + i' + j', by omega, DenK_iff.mpr ((Steps.steps_cond hb.base.cond).mpr ⟨t, i', j', DenK_iff.mp e1, e2, rfl⟩)⟩

theorem less_alpha {f f' : V} (a : Less defs reg f f') : Less defs reg (.q #[.s "ALPHA", f]) (.q #[.s "ALPHA", f']) := fun x v k e => by
  cases x with
  | q xs =>
    rw [kA hb.base, Option.map_eq_some_iff] at e
    obtain ⟨⟨vs, j⟩, h1, e⟩ := e
    obtain ⟨i, hi, e1⟩ := seqK_less (a · · ·) xs.toList vs j h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨1 + i, by omega, by rw [kA hb.base, e1]; rfl⟩
  | s t => have := Den_of_DenK e; rw [show V.q #[.s "ALPHA", f] = form "ALPHA" [f] from rfl, Den_alpha_atom defs reg hb.base.alpha f _ (fun _ h => by cases h)] at this; cases this
  | n t => have := Den_of_DenK e; rw [show V.q #[.s "ALPHA", f] = form "ALPHA" [f] from rfl, Den_alpha_atom defs reg hb.base.alpha f _ (fun _ h => by cases h)] at this; cases this

theorem less_pair {f f' g g' : V} (a : Less defs reg f f') (b : Less defs reg g g') :
    Less defs reg (.q #[.s "CONS", f, g]) (.q #[.s "CONS", f', g']) := fun x v k e => by
  have e : DenK defs reg (.q (.s "CONS" :: [f, g]).toArray) x = some (v, k) := e
  rw [kS hb.base, Option.map_eq_some_iff] at e
  obtain ⟨⟨vs, j⟩, h1, e⟩ := e
  simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
  obtain ⟨⟨u, j1⟩, k1, ⟨us, m⟩, ⟨⟨w, j2⟩, k2, ⟨_, _⟩, e0, e3⟩, e4⟩ := h1
  obtain ⟨i1, hi1, e1⟩ := a _ _ _ k1
  obtain ⟨i2, hi2, e2⟩ := b _ _ _ k2
  simp only [Option.some.injEq, Prod.mk.injEq] at e0 e3 e4 e
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨rfl, rfl⟩ := e3
  obtain ⟨rfl, rfl⟩ := e4
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨6 + 2 + (i1 + (i2 + 0)), by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
  show DenK defs reg (.q (.s "CONS" :: [f', g']).toArray) x = _
  rw [kS hb.base]
  simp [seqK, e1, e2]

omit hb in
/-- g answers what the functions of a list do, each at its place, and takes no fewer steps than they, but for three. -/
def Lists (defs : Defs) (reg : Reg) (g : V) (fs : List V) : Prop := ∀ x v k, DenK defs reg g x = some (v, k) →
  ∃ ws n, v = .q ws.toArray ∧ seqK (fun f => DenK defs reg f x) fs = some (ws, n) ∧ fs.length + n ≤ k + 3

theorem lists_cons (fs : List V) : Lists defs reg (.q (.s "CONS" :: fs).toArray) fs := fun x v k e => by
  rw [kS hb.base, Option.map_eq_some_iff] at e
  obtain ⟨⟨ws, n⟩, h, e⟩ := e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨ws, n, rfl, h, by omega⟩

theorem lists_none : Lists defs reg (.q #[.s "CONST", .q #[]]) [] := fun x v k e => by
  rw [kK hb.base] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨[], 0, rfl, rfl, by simp⟩

/-- A function before those of a construction is a construction of one more, and takes fewer steps. -/
theorem less_apndl {f f' g : V} {fs : List V} (a : Less defs reg f f') (b : Lists defs reg g fs) :
    Less defs reg (.q #[.s "COMP", .s "apndl", .q #[.s "CONS", f, g]]) (.q (.s "CONS" :: f' :: fs).toArray) := fun x v k e => by
  obtain ⟨y, i, j, h1, h2, rfl⟩ := (Steps.steps_comp2 hb.base.comp).mp (DenK_iff.mp e)
  have h1 : DenK defs reg (.q (.s "CONS" :: [f, g]).toArray) x = some (y, i) := DenK_iff.mpr h1
  rw [kS hb.base, Option.map_eq_some_iff] at h1
  obtain ⟨⟨vs, j'⟩, h1, e⟩ := h1
  simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h1
  obtain ⟨⟨u, j1⟩, k1, ⟨us, m⟩, ⟨⟨w, j2⟩, k2, ⟨_, _⟩, e0, e3⟩, e4⟩ := h1
  obtain ⟨i1, hi1, e1⟩ := a _ _ _ k1
  obtain ⟨ws, n, rfl, h3, few⟩ := b _ _ _ k2
  simp only [Option.some.injEq, Prod.mk.injEq] at e0 e3 e4 e
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨rfl, rfl⟩ := e3
  obtain ⟨rfl, rfl⟩ := e4
  obtain ⟨rfl, rfl⟩ := e
  have run := Den_of_DenK (DenK_iff.mpr h2)
  have put : Den defs reg (.s "apndl") (.q #[u, .q ws.toArray]) = some (.q (u :: ws).toArray) := by
    rw [Den_prim defs reg hb.apndl (by decide)]; simp [primOr, Mu.prim, Mu.pair, Mu.seq]
  rw [put] at run
  obtain rfl := Option.some.inj run
  have one : 1 ≤ j := by
    obtain ⟨n, hn⟩ := h2
    cases n with
    | zero => exact nomatch hn
    | succ n => rw [run_atom hb.apndl (by decide)] at hn
                obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp hn
                exact Nat.le_of_eq (congrArg Prod.snd e)
  refine ⟨6 + (fs.length + 1) + (i1 + n), by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
  rw [kS hb.base]
  simp [seqK, e1, h3]

theorem foldR_less {f f' : V} (a : Less defs reg f f') {n : Nat} : ∀ (l : List V) (acc z : V) (k : Nat),
    Steps.foldR (Steps.runO defs reg n) f l acc = some (z, k) → ∃ i, i ≤ k ∧ StepsF defs reg f' l acc z i
  | [], acc, z, k, e => by
    simp only [Steps.foldR, List.foldr_nil, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨0, Nat.le_refl _, .nil⟩
  | y :: l, acc, z, k, e => by
    have e : ((Steps.foldR (Steps.runO defs reg n) f l acc).bind fun p =>
      (Steps.runO defs reg n f (.q #[y, p.1])).map fun q => (q.1, p.2 + q.2)) = some (z, k) := e
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨⟨w, j⟩, h1, ⟨z', m⟩, h2, e⟩ := e
    obtain ⟨i, hi, k1⟩ := foldR_less a l acc w j h1
    obtain ⟨i', hi', k2⟩ := a _ _ _ (runO_DenK h2)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i + i', by omega, .cons k1 (DenK_iff.mp k2)⟩

theorem less_insert {f f' : V} (a : Less defs reg f f') : Less defs reg (.q #[.s "INSERT", f]) (.q #[.s "INSERT", f']) := fun x v k e => by
  cases x with
  | q xs =>
    obtain ⟨l⟩ := xs
    cases h : l.reverse with
    | nil =>
      obtain rfl : l = [] := by simpa using h
      have := Den_of_DenK e
      rw [show V.q #[.s "INSERT", f] = form "INSERT" [f] from rfl, Den_insert defs reg hb.insert] at this
      cases this
    | cons acc r =>
      obtain rfl : l = r.reverse ++ [acc] := by rw [← List.reverse_reverse l, h, List.reverse_cons]
      obtain ⟨n, hn⟩ := DenK_succ e 1
      rw [show V.q #[.s "INSERT", f] = form "INSERT" [f] from rfl, run_insert_concat hb.insert, Option.map_eq_some_iff] at hn
      obtain ⟨⟨z, j⟩, h1, e⟩ := hn
      obtain ⟨i, hi, k1⟩ := foldR_less hb a _ _ _ _ h1
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨1 + i, by omega, DenK_iff.mpr (steps_insert_mk hb.insert k1)⟩
  | s t => have := Den_of_DenK e; rw [show V.q #[.s "INSERT", f] = form "INSERT" [f] from rfl, Den_insert_atom defs reg hb.insert f _ (fun _ h => by cases h)] at this; cases this
  | n t => have := Den_of_DenK e; rw [show V.q #[.s "INSERT", f] = form "INSERT" [f] from rfl, Den_insert_atom defs reg hb.insert f _ (fun _ h => by cases h)] at this; cases this

theorem itR_less {p p' g g' : V} (a : Less defs reg p p') (b : Less defs reg g g') {n : Nat} : ∀ (m : Nat) (x z : V) (k : Nat),
    Steps.itR (Steps.runO defs reg n) p g m x = some (z, k) → ∃ i, i ≤ 1 + k ∧ Steps.Steps defs reg (form "WHILE" [p', g']) x z i
  | 0, _, _, _, e => nomatch e
  | m + 1, x, z, k, e => by
    simp only [Steps.itR, Option.bind_eq_some_iff] at e
    obtain ⟨⟨t, j⟩, h1, e⟩ := e
    obtain ⟨i, hi, k1⟩ := a _ _ _ (runO_DenK h1)
    by_cases ht : isT t = true
    · simp only [ht, ite_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨⟨w, c⟩, h2, ⟨z', r⟩, h3, e⟩ := e
      obtain ⟨i', hi', k2⟩ := b _ _ _ (runO_DenK h2)
      obtain ⟨s, hs, k3⟩ := itR_less a b m w z' r h3
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨i + i' + s, by omega, steps_while_step hb.while_ (DenK_iff.mp k1) ht (DenK_iff.mp k2) k3⟩
    · have hf : isT t = false := by simpa using ht
      simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨1 + i, by omega, steps_while_stop hb.while_ (DenK_iff.mp k1) hf⟩

theorem less_while {p p' g g' : V} (a : Less defs reg p p') (b : Less defs reg g g') :
    Less defs reg (.q #[.s "WHILE", p, g]) (.q #[.s "WHILE", p', g']) := fun x v k e => by
  obtain ⟨n, hn⟩ := DenK_succ e 1
  rw [show V.q #[.s "WHILE", p, g] = form "WHILE" [p, g] from rfl, Steps.run_while defs reg hb.while_, Option.map_eq_some_iff] at hn
  obtain ⟨⟨z, j⟩, h1, e⟩ := hn
  obtain ⟨i, hi, k1⟩ := itR_less hb a b _ _ _ _ h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨i, hi, DenK_iff.mpr k1⟩

/-! ## The object of a form -/

/-- **The object of a form takes no more steps than the form.** -/
theorem less_lam : ∀ f : Form, Less defs reg f.toV f.lam.toV := by
  intro f
  induction f with
  | prim p => rw [Form.lam, Made.primO_toV]; exact .refl _
  | sel k => exact .refl _
  | const c => simpa [Form.lam, Made.con, Form.toV] using Less.refl (defs := defs) (reg := reg) _
  | pair f g ihf ihg => simpa [Form.lam, Made.lst, Form.toV] using less_pair hb ihf ihg
  | alpha f ih => simpa [Form.lam, Made.alp, Form.toV] using less_alpha hb ih
  | insert f ih => simpa [Form.lam, Form.toV] using less_insert hb ih
  | cond p f g ihp ihf ihg => simpa [Form.lam, Made.ite', Form.toV] using less_cond hb ihp ihf ihg
  | filter p ih =>
    have := less_comp hb (.refl (.s "theta:flatten")) (less_alpha hb (less_cond hb ih (.refl (.q #[.s "CONS", .s "id"])) (.refl (.q #[.s "CONST", .q #[]]))))
    simpa [Form.lam, Made.fil, Made.cmp, Made.alp, Made.ite', Made.lst, Made.con, Form.toV] using this
  | iter n f ih =>
    rw [Form.lam, Form.toV]
    split
    · have body := less_pair hb (.refl (.q #[.s "COMP", .s "+", .q #[.s "CONS", .n 1, .q #[.s "CONST", .n 1]]])) (less_comp hb ih (.refl (.n 2)))
      have : (Made.iterO n f.lam).toV = Form.toV.iterLoop n f.lam.toV := by
        simp [Made.iterO, Made.cmp, Made.lst, Made.con, Form.toV.iterLoop, Form.toV.iterTest, Form.toV.iterStep]
      rw [this]
      exact less_comp hb (.refl _) (less_comp hb (less_while hb (.refl _) body) (.refl _))
    · rename_i h
      clear h
      induction n with
      | zero => exact .refl _
      | succ n ihn => simpa [Made.iterAllO, Made.cmp, Form.toV.iterV] using less_comp hb ihn ih
  | comp f g ihf ihg =>
    have plain := less_comp hb ihf ihg
    by_cases h : (∀ a b, g ≠ .pair a b) ∨ f ≠ .prim "apndl"
    · rw [Made.lam_comp f g h]; simpa [Made.cmp, Form.toV] using plain
    · have hf : f = .prim "apndl" := by
        cases Classical.em (f = .prim "apndl") with
        | inl h => exact h
        | inr n => exact absurd (.inr n) h
      obtain ⟨a, b, hg⟩ : ∃ a b, g = .pair a b := by
        refine Classical.byContradiction fun n => h (.inl fun a b e => n ⟨a, b, e⟩)
      subst hf hg
      have pair : Less defs reg (Form.pair a b).toV (.q #[.s "CONS", a.lam.toV, b.lam.toV]) := by
        have : (Form.pair a b).lam.toV = .q #[.s "CONS", a.lam.toV, b.lam.toV] := by simp [Form.lam, Made.lst]
        rw [← this]; exact ihg
      rw [Form.lam]
      split
      · rename_i fs e
        have list : Lists defs reg b.lam.toV (fs.map Obj.toV) := by
          unfold Made.fnsOf at e
          split at e
          · rename_i fs' e'
            injection e with e; subst e; rw [e']; simpa using lists_cons hb (reg := reg) _
          · rename_i e'
            injection e with e; subst e; rw [e']; simpa using lists_none hb (reg := reg)
          · cases e
        refine (less_comp hb (.refl _) pair).trans ?_
        rw [Made.lst_toV _ (by simp), List.map_cons]
        exact less_apndl hb (.refl a.lam.toV) list
      · have e : (Made.cmp (.a "apndl") (Made.lst [a.lam, b.lam])).toV = .q #[.s "COMP", .s "apndl", .q #[.s "CONS", a.lam.toV, b.lam.toV]] := by simp [Made.cmp, Made.lst]
        rw [e]
        exact less_comp hb (.refl (.s "apndl")) pair

/-! ## A definition, by its name -/

/-- What answers a form in no more steps, told by a name: one step more. -/
theorem takes_less {k : String} {body : V} (hk : defs[k]? = some body) {g : V} (less : Less defs reg g body) : Takes defs reg k g 1 1 := fun x v j h => by
  obtain ⟨i, hi, e⟩ := less x v j (DenK_iff.mpr h)
  exact ⟨1 + i, by omega, Steps.steps_def hk (DenK_iff.mp e)⟩

/-- A definition that is its form. -/
theorem takes_form {k : String} {f : Form} (hk : defs[k]? = some f.toV) : Takes defs reg k f.toV 1 1 := takes_less hb hk (.refl _)

/-- The object of a kind is asked: it is made by the kind's maker, which takes the same whatever is asked, and is applied. -/
theorem less_made (hm : defs["MADE"]? = some L.MADE) {m o f : V} {c : Nat} (make : DenK defs reg m o = some (f, c)) {x v : V} {k : Nat}
    (h : DenK defs reg f x = some (v, k)) : ∃ i, i ≤ c + k + 20 ∧ DenK defs reg (form "MADE" [m, o]) x = some (v, i) := by
  have tl : DenK defs reg (.s "tl") (form "MADE" [m, o]) = some (.q #[m, o], 1) := by
    rw [kP hb.base.tl (by decide), show form "MADE" [m, o] = .q (.s "MADE" :: [m, o]).toArray from rfl, Den_prim defs reg hb.base.tl (by decide)]; rfl
  refine ⟨1 + (1 + (1 + (6 + 2 + ((1 + (1 + 1 + (1 + c))) + (1 + 0)) + (1 + k)))), by omega, ?_⟩
  rw [show form "MADE" [m, o] = .q (.s "MADE" :: [m, o]).toArray from rfl, kMeta hm, kD hm, Made.made_is_lambdas,
    show form "COMP" [.s "apply", form "CONS" [form "COMP" [.s "apply", .s "tl", .n 1], .n 2]] =
      .q (.s "COMP" :: [.s "apply", .q (.s "CONS" :: [.q (.s "COMP" :: [.s "apply", .s "tl", .n 1]).toArray, .n 2]).toArray]).toArray from rfl,
    kC hb.base]
  simp only [Steps.compR, Option.bind_some]
  rw [kS hb.base]
  simp only [seqK, kC hb.base, Steps.compR, Option.bind_some]
  rw [kN1, kN2]
  simp only [Option.bind_some, Option.map_some, show V.q (.s "MADE" :: [m, o]).toArray = form "MADE" [m, o] from rfl, tl, kAp hb.base.apply, make, List.length_cons, List.length_nil]
  rw [h]
  simp only [Option.map_some, Option.bind_some, Nat.zero_add]

/-- **A definition by its kind and its object takes what its form does, and a number more that no operand changes.** -/
theorem takes_made (hd : CoreDefs defs) (hm : defs["MADE"]? = some L.MADE) {k maker : String} {m f : Form} {o : Obj}
    (hk : defs[k]? = some (Made.madeV maker o)) (means : Den defs reg (.s maker) = Den defs reg m.toV) (pure : m.usesDedup = false) (h : Made.Makes o m f) :
    ∃ a, Takes defs reg k f.toV a 1 := by
  have run : Den defs reg (.s maker) o.toV = some f.lam.toV := by rw [means, bridge_pure hd m pure o _ h]
  obtain ⟨c, hc⟩ : ∃ c, DenK defs reg (.s maker) o.toV = some (f.lam.toV, c) := by
    cases e : DenK defs reg (.s maker) o.toV with
    | none => have := DenK_fst (defs := defs) (reg := reg) (.s maker) o.toV; rw [e, run] at this; cases this
    | some p => exact ⟨p.2, e ▸ value_of e run⟩
  refine ⟨c + 21, fun x v j hs => ?_⟩
  obtain ⟨i, hi, e⟩ := less_lam hb f x v j (DenK_iff.mpr hs)
  obtain ⟨n, hn, e2⟩ := less_made hb hm hc e
  exact ⟨1 + n, by omega, Steps.steps_def hk (DenK_iff.mp e2)⟩

end
end Core.Reach
