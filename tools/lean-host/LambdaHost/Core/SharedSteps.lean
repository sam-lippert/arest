import LambdaHost.Core.WrittenCost
import LambdaHost.Core.Served

/-! # What writing a program in shared pieces costs

The compile writes each list of functions as one construction, applies a table of constants to its key itself, and names each
large form that a definition holds, so that a form that stands in several is written once (Core/Share.lean). The first two
take no more steps than what they stand for (less_listed). A name takes one step each time its form is applied, and a form
applied takes one at least. So a definition as it is written takes at most twice the steps of the one it was given as
(written_takes), and that is so of every definition of a program that the compile prints (rows_take). -/
namespace Core.Reach
open Mu Algebra
open Steps (compR)

section
variable {defs : Defs} {reg : Reg} {c : Nat}

/-- What answers has taken a step. -/
theorem DenK_pos {g x v : V} {k : Nat} (h : DenK defs reg g x = some (v, k)) : 1 ≤ k := by
  obtain ⟨n, hn⟩ := DenK_succ h 1
  rcases Nat.eq_zero_or_pos k with rfl | p
  · exfalso
    have ok : Steps.run defs reg (n + 1) g x = .ok (v, 0) := by
      unfold Steps.runO at hn
      cases e : Steps.run defs reg (n + 1) g x with
      | error _ => rw [e] at hn; cases hn
      | ok p => rw [e] at hn; cases hn; rfl
    have b := Steps.budget_complete defs reg 0 (n + 1) g x v 0 ok (Nat.le_refl _)
    cases b
  · exact p

/-- g' answers what g does, in no more than c times the steps. -/
def Double (c : Nat) (defs : Defs) (reg : Reg) (g g' : V) : Prop := ∀ x v k, DenK defs reg g x = some (v, k) → ∃ i, i ≤ c * k ∧ DenK defs reg g' x = some (v, i)
/-- And where c is two, in one fewer, so that a name may stand for it. -/
def Under (c : Nat) (defs : Defs) (reg : Reg) (g g' : V) : Prop := ∀ x v k, DenK defs reg g x = some (v, k) → ∃ i, i + (c - 1) ≤ c * k ∧ DenK defs reg g' x = some (v, i)

section
variable (hc : c = 1 ∨ c = 2)
include hc

theorem Under.double {g g' : V} (h : Under c defs reg g g') : Double c defs reg g g' := fun x v k e => by
  obtain ⟨i, hi, e'⟩ := h x v k e; exact ⟨i, by (rcases hc with rfl | rfl <;> omega), e'⟩
theorem Under.refl (g : V) : Under c defs reg g g := fun _ _ k e => ⟨k, by have := DenK_pos e; (rcases hc with rfl | rfl <;> omega), e⟩
omit hc in
theorem Under.named {g g' : V} {name : String} (h : Under 2 defs reg g g') (hk : defs[name]? = some g') : Double 2 defs reg g (.s name) := fun x v k e => by
  obtain ⟨i, hi, e'⟩ := h x v k e
  exact ⟨1 + i, by omega, by rw [kD hk, e']; rfl⟩

/-- Each of some functions so. -/
inductive Doubles (c : Nat) (defs : Defs) (reg : Reg) : List V → List V → Prop
  | nil : Doubles c defs reg [] []
  | cons {a b : V} {as bs : List V} (h : Double c defs reg a b) (hs : Doubles c defs reg as bs) : Doubles c defs reg (a :: as) (b :: bs)

omit hc in
theorem Doubles.length {as bs : List V} (h : Doubles c defs reg as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem compR_double {as bs : List V} (h : Doubles c defs reg as bs) : ∀ (x v : V) (k : Nat), compR (DenK defs reg) as x = some (v, k) →
    ∃ i, i ≤ c * k ∧ compR (DenK defs reg) bs x = some (v, i) := by
  induction h with
  | nil => exact fun x v k e => ⟨k, by (rcases hc with rfl | rfl <;> omega), e⟩
  | cons h hs ih =>
    intro x v k e
    simp only [compR, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨⟨y, i⟩, h1, ⟨z, j⟩, h2, e⟩ := e
    obtain ⟨i', hi, e1⟩ := ih x y i h1
    obtain ⟨j', hj, e2⟩ := h y z j h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i' + j', by (rcases hc with rfl | rfl <;> omega), by simp [compR, e1, e2]⟩

theorem seqK_doubles {as bs : List V} (h : Doubles c defs reg as bs) (x : V) : ∀ (vs : List V) (k : Nat), seqK (fun f => DenK defs reg f x) as = some (vs, k) →
    ∃ i, i ≤ c * k ∧ seqK (fun f => DenK defs reg f x) bs = some (vs, i) := by
  induction h with
  | nil => exact fun vs k e => ⟨k, by (rcases hc with rfl | rfl <;> omega), e⟩
  | cons h hs ih =>
    intro vs k e
    simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨⟨v, j⟩, h1, ⟨us, m⟩, h2, e⟩ := e
    obtain ⟨i, hi, e1⟩ := h x v j h1
    obtain ⟨n, hn, e2⟩ := ih us m h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i + n, by (rcases hc with rfl | rfl <;> omega), by simp [seqK, e1, e2]⟩

theorem seqK_double {g h : V → Option (V × Nat)} (less : ∀ a v k, g a = some (v, k) → ∃ i, i ≤ c * k ∧ h a = some (v, i)) :
    ∀ (l : List V) (vs : List V) (k : Nat), seqK g l = some (vs, k) → ∃ i, i ≤ c * k ∧ seqK h l = some (vs, i)
  | [], vs, k, e => ⟨k, by (rcases hc with rfl | rfl <;> omega), by simpa [seqK] using e⟩
  | a :: l, vs, k, e => by
    simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨⟨v, j⟩, h1, ⟨us, m⟩, h2, e⟩ := e
    obtain ⟨i, hi, e1⟩ := less a v j h1
    obtain ⟨n, hn, e2⟩ := seqK_double less l us m h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i + n, by (rcases hc with rfl | rfl <;> omega), by simp [seqK, e1, e2]⟩

/-! ## A form of other functions -/

section
variable (hb : BaseDefs defs)
include hb

theorem under_comp {as bs : List V} (h : Doubles c defs reg as bs) : Under c defs reg (form "COMP" as) (form "COMP" bs) := fun x v k e => by
  have e : DenK defs reg (.q (.s "COMP" :: as).toArray) x = some (v, k) := e
  rw [kC hb.base, Option.map_eq_some_iff] at e
  obtain ⟨⟨w, j⟩, h1, e⟩ := e
  obtain ⟨i, hi, e1⟩ := compR_double hc h x w j h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨1 + i, by (rcases hc with rfl | rfl <;> omega), by show DenK defs reg (.q (.s "COMP" :: bs).toArray) x = _; rw [kC hb.base, e1]; rfl⟩

theorem under_cons {as bs : List V} (h : Doubles c defs reg as bs) : Under c defs reg (form "CONS" as) (form "CONS" bs) := fun x v k e => by
  have e : DenK defs reg (.q (.s "CONS" :: as).toArray) x = some (v, k) := e
  rw [kS hb.base, Option.map_eq_some_iff] at e
  obtain ⟨⟨vs, j⟩, h1, e⟩ := e
  obtain ⟨i, hi, e1⟩ := seqK_doubles hc h x vs j h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨6 + bs.length + i, by rw [h.length]; (rcases hc with rfl | rfl <;> omega), by show DenK defs reg (.q (.s "CONS" :: bs).toArray) x = _; rw [kS hb.base, e1]; rfl⟩

theorem under_cond {p p' f f' g g' : V} (a : Double c defs reg p p') (b : Double c defs reg f f') (d : Double c defs reg g g') :
    Under c defs reg (form "COND" [p, f, g]) (form "COND" [p', f', g']) := fun x v k e => by
  obtain ⟨t, i, j, h1, h2, rfl⟩ := (Steps.steps_cond hb.base.cond).mp (DenK_iff.mp e)
  obtain ⟨i', hi, e1⟩ := a _ _ _ (DenK_iff.mpr h1)
  have : ∃ j', j' ≤ c * j ∧ Steps.Steps defs reg (if isT t then f' else g') x v j' := by
    by_cases ht : isT t = true
    · rw [ite_eq_left ht] at h2 ⊢
      obtain ⟨j', hj, e2⟩ := b _ _ _ (DenK_iff.mpr h2); exact ⟨j', hj, DenK_iff.mp e2⟩
    · rw [ite_eq_right ht] at h2 ⊢
      obtain ⟨j', hj, e2⟩ := d _ _ _ (DenK_iff.mpr h2); exact ⟨j', hj, DenK_iff.mp e2⟩
  obtain ⟨j', hj, e2⟩ := this
  exact ⟨1 + i' + j', by (rcases hc with rfl | rfl <;> omega), DenK_iff.mpr ((Steps.steps_cond hb.base.cond).mpr ⟨t, i', j', DenK_iff.mp e1, e2, rfl⟩)⟩

theorem under_alpha {f f' : V} (a : Double c defs reg f f') : Under c defs reg (form "ALPHA" [f]) (form "ALPHA" [f']) := fun x v k e => by
  cases x with
  | q xs =>
    have e : DenK defs reg (.q #[.s "ALPHA", f]) (.q xs) = some (v, k) := e
    rw [kA hb.base, Option.map_eq_some_iff] at e
    obtain ⟨⟨vs, j⟩, h1, e⟩ := e
    obtain ⟨i, hi, e1⟩ := seqK_double hc (a · · ·) xs.toList vs j h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨1 + i, by (rcases hc with rfl | rfl <;> omega), by show DenK defs reg (.q #[.s "ALPHA", f']) (.q xs) = _; rw [kA hb.base, e1]; rfl⟩
  | s t => have := Den_of_DenK e; rw [Den_alpha_atom defs reg hb.base.alpha f _ (fun _ h => by cases h)] at this; cases this
  | n t => have := Den_of_DenK e; rw [Den_alpha_atom defs reg hb.base.alpha f _ (fun _ h => by cases h)] at this; cases this

omit hb in
theorem foldR_double {f f' : V} (a : Double c defs reg f f') {n : Nat} : ∀ (l : List V) (acc z : V) (k : Nat),
    Steps.foldR (Steps.runO defs reg n) f l acc = some (z, k) → ∃ i, i ≤ c * k ∧ StepsF defs reg f' l acc z i
  | [], acc, z, k, e => by
    simp only [Steps.foldR, List.foldr_nil, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨0, by (rcases hc with rfl | rfl <;> omega), .nil⟩
  | y :: l, acc, z, k, e => by
    have e : ((Steps.foldR (Steps.runO defs reg n) f l acc).bind fun p =>
      (Steps.runO defs reg n f (.q #[y, p.1])).map fun q => (q.1, p.2 + q.2)) = some (z, k) := e
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨⟨w, j⟩, h1, ⟨z', m⟩, h2, e⟩ := e
    obtain ⟨i, hi, k1⟩ := foldR_double a l acc w j h1
    obtain ⟨i', hi', k2⟩ := a _ _ _ (runO_DenK h2)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨i + i', by (rcases hc with rfl | rfl <;> omega), .cons k1 (DenK_iff.mp k2)⟩

theorem under_insert {f f' : V} (a : Double c defs reg f f') : Under c defs reg (form "INSERT" [f]) (form "INSERT" [f']) := fun x v k e => by
  cases x with
  | q xs =>
    obtain ⟨l⟩ := xs
    cases h : l.reverse with
    | nil =>
      obtain rfl : l = [] := by simpa using h
      have := Den_of_DenK e
      rw [Den_insert defs reg hb.insert] at this
      cases this
    | cons acc r =>
      obtain rfl : l = r.reverse ++ [acc] := by rw [← List.reverse_reverse l, h, List.reverse_cons]
      obtain ⟨n, hn⟩ := DenK_succ e 1
      rw [run_insert_concat hb.insert, Option.map_eq_some_iff] at hn
      obtain ⟨⟨z, j⟩, h1, e⟩ := hn
      obtain ⟨i, hi, k1⟩ := foldR_double hc a _ _ _ _ h1
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨1 + i, by (rcases hc with rfl | rfl <;> omega), DenK_iff.mpr (steps_insert_mk hb.insert k1)⟩
  | s t => have := Den_of_DenK e; rw [Den_insert_atom defs reg hb.insert f _ (fun _ h => by cases h)] at this; cases this
  | n t => have := Den_of_DenK e; rw [Den_insert_atom defs reg hb.insert f _ (fun _ h => by cases h)] at this; cases this

theorem itR_double {p p' g g' : V} (a : Double c defs reg p p') (b : Double c defs reg g g') {n : Nat} : ∀ (m : Nat) (x z : V) (k : Nat),
    Steps.itR (Steps.runO defs reg n) p g m x = some (z, k) → ∃ i, i ≤ 1 + c * k ∧ Steps.Steps defs reg (form "WHILE" [p', g']) x z i
  | 0, _, _, _, e => nomatch e
  | m + 1, x, z, k, e => by
    simp only [Steps.itR, Option.bind_eq_some_iff] at e
    obtain ⟨⟨t, j⟩, h1, e⟩ := e
    obtain ⟨i, hi, k1⟩ := a _ _ _ (runO_DenK h1)
    by_cases ht : isT t = true
    · simp only [ht, ite_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨⟨w, c⟩, h2, ⟨z', r⟩, h3, e⟩ := e
      obtain ⟨i', hi', k2⟩ := b _ _ _ (runO_DenK h2)
      obtain ⟨s, hs, k3⟩ := itR_double a b m w z' r h3
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨i + i' + s, by (rcases hc with rfl | rfl <;> omega), steps_while_step hb.while_ (DenK_iff.mp k1) ht (DenK_iff.mp k2) k3⟩
    · have hf : isT t = false := by simpa using ht
      simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨1 + i, by (rcases hc with rfl | rfl <;> omega), steps_while_stop hb.while_ (DenK_iff.mp k1) hf⟩

theorem under_while {p p' g g' : V} (a : Double c defs reg p p') (b : Double c defs reg g g') :
    Under c defs reg (form "WHILE" [p, g]) (form "WHILE" [p', g']) := fun x v k e => by
  obtain ⟨n, hn⟩ := DenK_succ e 1
  rw [Steps.run_while defs reg hb.while_, Option.map_eq_some_iff] at hn
  obtain ⟨⟨z, j⟩, h1, e⟩ := hn
  obtain ⟨i, hi, k1⟩ := itR_double hc hb a b _ _ _ _ h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨i, by (rcases hc with rfl | rfl <;> omega), DenK_iff.mpr k1⟩

/-- A form each of whose arguments stands where a function does, of others for these. -/
theorem under_form {h : String} {as bs : List V} (hq : isForm (.s h :: as) = true) (d : Doubles c defs reg as bs) :
    Under c defs reg (form h as) (form h bs) := by
  simp only [isForm] at hq
  split at hq
  · rename_i hh
    rcases Bool.or_eq_true_iff.mp hh with hh | hh <;> obtain rfl := eq_of_beq hh
    · exact under_comp hc hb d
    · exact under_cons hc hb d
  · split at hq
    · obtain rfl := eq_of_beq hq
      cases d with | cons a d => cases d with | cons b d => cases d with | cons c d => cases d; exact under_cond hc hb a b c
    · obtain rfl := eq_of_beq hq
      cases d with | cons a d => cases d with | cons b d => cases d; exact under_while hc hb a b
    · rcases Bool.or_eq_true_iff.mp hq with hh | hh <;> obtain rfl := eq_of_beq hh
      · cases d with | cons a d => cases d; exact under_alpha hc hb a
      · cases d with | cons a d => cases d; exact under_insert hc hb a
    · cases hq
end
end

/-! ## Lists written flat, and tables applied -/

theorem Less.once {g g' : V} (h : Less defs reg g g') : Double 1 defs reg g g' := fun x v k e => by
  obtain ⟨i, hi, e'⟩ := h x v k e; exact ⟨i, by omega, e'⟩
theorem Under.less {g g' : V} (h : Under 1 defs reg g g') : Less defs reg g g' := fun x v k e => by
  obtain ⟨i, hi, e'⟩ := h x v k e; exact ⟨i, by omega, e'⟩

section
variable (hb : BaseDefs defs)
include hb

theorem lists_of {g : V} {gs : List V} (h : listOf? g = some gs) : Lists defs reg g gs := by
  unfold listOf? at h
  split at h
  · rename_i xs
    split at h
    · rename_i e
      cases h
      rw [show V.q xs = .q (.s "CONS" :: gs).toArray by rw [← e, Array.toArray_toList]]
      exact lists_cons hb gs
    · rename_i ys e
      split at h
      · rename_i hy
        cases h
        rw [show V.q xs = .q #[.s "CONST", .q #[]] by rw [← Array.toArray_toList (xs := xs), e, Array.isEmpty_iff.mp hy]]
        exact lists_none hb
      · cases h
    · cases h
  · cases h

theorem less_consOf (v : V) : Less defs reg v (consOf v) := by
  unfold consOf
  split
  · rename_i xs
    split
    · rename_i ys e
      split
      · rename_i f g e'
        split
        · rename_i gs hg
          rw [show V.q xs = .q #[.s "COMP", .s "apndl", .q #[.s "CONS", f, g]] by
            rw [show (#[.s "CONS", f, g] : Array V) = ys by rw [← Array.toArray_toList (xs := ys), e'], ← Array.toArray_toList (xs := xs), e]]
          exact less_apndl hb (.refl f) (lists_of hb hg)
        · exact .refl _
      · exact .refl _
    · exact .refl _
  · exact .refl _

theorem less_consV (v : V) : Less defs reg v (consV v) := by
  unfold consV consV?
  split
  · split
    · split
      · rw [Option.getD_some]; exact less_consOf hb _
      · exact .refl _
    · exact .refl _
  · exact .refl _

/-- theta:at_key asks for the key's text and applies the keyed rows to it. -/
theorem at_key_steps (hk : defs["theta:at_key"]? = some atKeyBody) (y ix : V) : DenK defs reg (.s "theta:at_key") (.q #[y, ix]) =
    (DenK defs reg (.s "rmap:vtext") y).bind fun p => (DenK defs reg ix p.1).map fun q => (q.1, 14 + p.2 + q.2) := by
  rw [kD hk, show atKeyBody = .q (.s "COMP" :: [.s "apply", .q (.s "CONS" :: [.n 2, .q (.s "COMP" :: [.s "rmap:vtext", .n 1]).toArray]).toArray]).toArray from rfl, kC hb.base]
  simp only [compR, Option.bind_some]
  rw [kS hb.base]
  simp only [seqK]
  rw [show DenK defs reg (.n 2) (.q #[y, ix]) = some (ix, 1) from kN2 y ix [], kC hb.base]
  simp only [compR, Option.bind_some]
  rw [show DenK defs reg (.n 1) (.q #[y, ix]) = some (y, 1) from kN1 y [ix]]
  cases h : DenK defs reg (.s "rmap:vtext") y with
  | none => simp [h]
  | some p =>
    obtain ⟨t, i⟩ := p
    simp only [Option.bind_some, h, Option.map_some]
    rw [show (V.q [ix, t].toArray) = .q #[ix, t] from rfl, kAp hb.base.apply]
    cases DenK defs reg ix t with
    | none => rfl
    | some q => simp; omega

theorem less_tableV (hk : defs["theta:at_key"]? = some atKeyBody) (hh : defs["theta:has_key"]? = some hasKeyBody) (v : V) : Less defs reg v (tableV v) := by
  have pairs : ∀ (key t x : V), DenK defs reg (.q (.s "CONS" :: [key, .q #[.s "CONST", t]]).toArray) x =
      (DenK defs reg key x).map fun p => (.q #[p.1, t], 13 + p.2) := fun key t x => by
    rw [kS hb.base]
    simp only [seqK]
    rw [kK hb.base]
    cases DenK defs reg key x with
    | none => rfl
    | some p => simp; omega
  unfold tableV
  split
  · rename_i key rest
    intro x v k e
    have e : DenK defs reg (.q (.s "COMP" :: [.s "theta:has_key", .q (.s "CONS" :: [key, .q #[.s "CONST", .q ⟨.s "COND" :: rest⟩]]).toArray]).toArray) x = some (v, k) := e
    show ∃ i, i ≤ k ∧ DenK defs reg (.q (.s "COMP" :: [.s "not", .s "null", .q ⟨.s "COND" :: rest⟩, .s "rmap:vtext", key]).toArray) x = some (v, i)
    rw [kC hb.base] at e ⊢
    simp only [compR, Option.bind_some] at e ⊢
    rw [pairs] at e
    cases h1 : DenK defs reg key x with
    | none => rw [h1] at e; cases e
    | some p =>
      obtain ⟨y, a⟩ := p
      rw [h1] at e
      simp only [Option.bind_some, Option.map_some] at e ⊢
      rw [kD hh, show hasKeyBody = .q (.s "COMP" :: [.s "not", .s "null", .s "theta:at_key"]).toArray from rfl, kC hb.base] at e
      simp only [compR, Option.bind_some] at e
      rw [at_key_steps hb hk] at e
      cases h2 : DenK defs reg (.s "rmap:vtext") y with
      | none => rw [h2] at e; cases e
      | some p =>
        obtain ⟨t, b⟩ := p
        rw [h2] at e
        simp only [Option.bind_some] at e ⊢
        cases h3 : DenK defs reg (.q ⟨.s "COND" :: rest⟩) t with
        | none => rw [h3] at e; cases e
        | some p =>
          obtain ⟨u, d⟩ := p
          rw [h3] at e
          simp only [Option.bind_some, Option.map_some] at e ⊢
          cases h4 : DenK defs reg (.s "null") u with
          | none => rw [h4] at e; cases e
          | some p =>
            obtain ⟨n, f⟩ := p
            rw [h4] at e
            simp only [Option.bind_some] at e ⊢
            cases h5 : DenK defs reg (.s "not") n with
            | none => rw [h5] at e; cases e
            | some p =>
              rw [h5] at e
              simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e ⊢
              obtain ⟨rfl, rfl⟩ := e
              exact ⟨_, by omega, rfl, rfl⟩
  · rename_i key rest
    intro x v k e
    have e : DenK defs reg (.q (.s "COMP" :: [.s "theta:at_key", .q (.s "CONS" :: [key, .q #[.s "CONST", .q ⟨.s "COND" :: rest⟩]]).toArray]).toArray) x = some (v, k) := e
    show ∃ i, i ≤ k ∧ DenK defs reg (.q (.s "COMP" :: [.q ⟨.s "COND" :: rest⟩, .s "rmap:vtext", key]).toArray) x = some (v, i)
    rw [kC hb.base] at e ⊢
    simp only [compR, Option.bind_some] at e ⊢
    rw [pairs] at e
    cases h1 : DenK defs reg key x with
    | none => rw [h1] at e; cases e
    | some p =>
      obtain ⟨y, a⟩ := p
      rw [h1] at e
      simp only [Option.bind_some, Option.map_some] at e ⊢
      rw [at_key_steps hb hk] at e
      cases h2 : DenK defs reg (.s "rmap:vtext") y with
      | none => rw [h2] at e; cases e
      | some p =>
        obtain ⟨t, b⟩ := p
        rw [h2] at e
        simp only [Option.bind_some] at e ⊢
        cases h3 : DenK defs reg (.q ⟨.s "COND" :: rest⟩) t with
        | none => rw [h3] at e; cases e
        | some p =>
          rw [h3] at e
          simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e ⊢
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨_, by omega, rfl, rfl⟩
  · exact .refl _

/-- **What the compile rewrites takes no more steps than what it was.** -/
theorem less_listed (hk : defs["theta:at_key"]? = some atKeyBody) (hh : defs["theta:has_key"]? = some hasKeyBody) : ∀ (k : Nat) (v : V), Less defs reg v (listed k v)
  | 0, .s _ => .refl _
  | 0, .n _ => .refl _
  | 0, .q _ => .refl _
  | _ + 1, .s _ => .refl _
  | _ + 1, .n _ => .refl _
  | k + 1, .q xs => by
    rw [listed]
    refine .trans ?_ (.trans (less_consV hb _) (less_tableV hb hk hh _))
    cases hq : overForm (listed k) xs.toList with
    | none => exact .refl _
    | some v' =>
      obtain ⟨f, as, e, rfl, hs⟩ := overForm_some hq
      have hs : isForm (.s f :: as) = true := (isForm_eq _).trans hs
      have each : ∀ l : List V, Doubles 1 defs reg l (l.map (listed k)) := fun l => by
        induction l with
        | nil => exact .nil
        | cons a l ih => exact .cons (less_listed hk hh k a).once ih
      rw [Option.getD_some, show V.q xs = form f as by rw [form, ← e, Array.toArray_toList]]
      exact (under_form (.inl rfl) hb hs (each as)).less

/-! ## A definition written after others -/

omit hb in
theorem nameV_steps (fpos : Bool) (st : Sharing) {v body : V} (hI : st.Inv) (hd : HoldsAll defs (nameV fpos st body).1.defs.toList)
    (h : Under 2 defs reg v body) : Double 2 defs reg v (nameV fpos st body).2 ∧ (fpos = false → Under 2 defs reg v (nameV fpos st body).2) := by
  have u := h.double (.inr rfl)
  unfold nameV at hd ⊢
  split at hd
  · rename_i hf
    have no : fpos = false → False := fun e => by rw [e] at hf; cases hf
    rw [ite_eq_left hf]
    simp only at hd ⊢
    split at hd
    · rename_i p hp
      have hm := List.mem_of_find?_eq_some hp
      have hv : p.2 = body := eq_of_veq _ _ (by have := List.find?_some hp; exact this)
      exact ⟨h.named (hv ▸ hd p (hI _ p hm)), fun e => (no e).elim⟩
    · exact ⟨h.named (hd (formName (hashV body) (st.named.getD (hashV body) []).length, body) (by simp)), fun e => (no e).elim⟩
  · rename_i hf
    rw [ite_eq_right hf]
    exact ⟨u, fun _ => h⟩

omit hb in
mutual
/-- A value with its large forms named, under a table that holds these. -/
theorem shareV_steps (hb : BaseDefs defs) (hp : Plain defs) : ∀ (v : V) (fpos : Bool) (st : Sharing), st.Inv → HoldsAll defs (shareV fpos st v).1.defs.toList →
    Double 2 defs reg v (shareV fpos st v).2 ∧ (fpos = false → Under 2 defs reg v (shareV fpos st v).2)
  | .s a, fpos, st, _, _ => by
    have u : Under 2 defs reg (.s a) (.s a) := .refl (.inr rfl) _
    rw [shareV]
    · exact ⟨u.double (.inr rfl), fun _ => u⟩
    · exact nofun
  | .n a, fpos, st, _, _ => by
    have u : Under 2 defs reg (.n a) (.n a) := .refl (.inr rfl) _
    rw [shareV]
    · exact ⟨u.double (.inr rfl), fun _ => u⟩
    · exact nofun
  | .q ⟨xs⟩, fpos, st, hI, hd => by
    by_cases hq : isForm xs = true
    · rw [shareV_form hq] at hd ⊢
      obtain ⟨h1, h2, h3⟩ := shareL_means xs st hI
      obtain ⟨g1, g2, g3⟩ := nameV_means fpos (shareL st xs).1 (.q ⟨(shareL st xs).2⟩) h1
      have hh := shareL_steps hb hp xs st hI (holds_of_prefix g2 hd)
      refine nameV_steps fpos _ h1 hd ?_
      match xs, hq, hh with
      | .s h :: as, hq, hh =>
        obtain ⟨bs, hbs⟩ := shareL_head st h as
        rw [hbs] at hh ⊢
        cases hh with | cons _ hh => exact under_form (.inr rfl) hb hq hh
      | [], hq, _ => simp [isForm] at hq
      | .n _ :: _, hq, _ => simp [isForm] at hq
      | .q _ :: _, hq, _ => simp [isForm] at hq
    · rw [shareV_other hq] at hd ⊢
      exact nameV_steps fpos st hI hd (.refl (.inr rfl) _)
theorem shareL_steps (hb : BaseDefs defs) (hp : Plain defs) : ∀ (xs : List V) (st : Sharing), st.Inv → HoldsAll defs (shareL st xs).1.defs.toList →
    Doubles 2 defs reg xs (shareL st xs).2
  | [], st, _, _ => by rw [shareL]; exact .nil
  | x :: xs, st, hI, hd => by
    by_cases hc : (st.cut != 0 && restV st.cut x != 0) = true
    · rw [shareL_small hc] at hd ⊢
      exact .cons ((Under.refl (.inr rfl) x).double (.inr rfl)) (shareL_steps hb hp xs st hI hd)
    · rw [shareL_cons hc] at hd ⊢
      obtain ⟨h1, h2, h3⟩ := shareV_means x true st hI
      obtain ⟨g1, g2, g3⟩ := shareL_means xs (shareV true st x).1 h1
      exact .cons (shareV_steps hb hp x true st hI (holds_of_prefix g2 hd)).1 (shareL_steps hb hp xs _ h1 hd)
end

/-- A definition written after others takes, by its name, at most twice the steps of what it was given as. -/
theorem written_takes (hp : Plain defs) (st : Sharing) (p : String × (Unit → V)) (hI : st.Inv) (hd : HoldsAll defs (writtenOf st p).defs.toList) :
    Takes defs reg p.1 (p.2 ()) 0 2 := fun x v k e => by
  obtain ⟨j, hj, e1⟩ := less_listed hb hp.atKey hp.hasKey 1000000 (p.2 ()) x v k (DenK_iff.mpr e)
  have e2 : writtenOf st p = { (shareV false st (listed 1000000 (p.2 ()))).1 with
    defs := (shareV false st (listed 1000000 (p.2 ()))).1.defs.push (p.1, (shareV false st (listed 1000000 (p.2 ()))).2) } := rfl
  rw [e2] at hd
  have here := hd (p.1, (shareV false st (listed 1000000 (p.2 ()))).2) (by simp)
  obtain ⟨i, hi, e3⟩ := (shareV_steps hb hp (listed 1000000 (p.2 ())) false st hI fun q hq => hd q (by simp only [Array.toList_push, List.mem_append]; exact .inl hq)).2 rfl x v j e1
  exact ⟨1 + i, by omega, Steps.steps_def here (DenK_iff.mp e3)⟩

theorem fold_takes (hp : Plain defs) : ∀ (said : List (String × (Unit → V))) (st : Sharing), st.Inv → HoldsAll defs (said.foldl writtenOf st).defs.toList →
    ∀ p ∈ said, Takes defs reg p.1 (p.2 ()) 0 2
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | d :: said, st, hI, hd => fun p hm => by
    obtain ⟨h1, _, _⟩ := writtenOf_means st d hI
    obtain ⟨g2, _⟩ := fold_means said (writtenOf st d) h1
    rcases List.mem_cons.mp hm with rfl | hm
    · exact written_takes hb hp st p hI (holds_of_prefix g2 hd)
    · exact fold_takes hp said _ h1 hd p hm
end

/-- What is defined takes, by its name, one step more than its body: twice as many at most. -/
theorem Takes.of_def {k : String} {v : V} (hk : defs[k]? = some v) : Takes defs reg k v 0 2 := fun x y j h => by
  have := DenK_pos (DenK_iff.mpr h)
  exact ⟨1 + j, by omega, Steps.steps_def hk h⟩

section
variable (hb : BaseDefs defs)
include hb

/-- A name for a form, where it stands for the object of it. -/
theorem takes_lam {k : String} {f : Form} (hk : Takes defs reg k f.lam.toV 0 2) : Takes defs reg k f.toV 0 2 := fun x v j h => by
  obtain ⟨i, hi, e⟩ := less_lam hb f x v j (DenK_iff.mpr h)
  obtain ⟨n, hn, e2⟩ := hk x v i (DenK_iff.mp e)
  exact ⟨n, by omega, e2⟩

/-- **A definition by its kind and its object, as it is written, takes twice what its form does at most, and a number more
that no operand changes.** -/
theorem takes_kind (hd : CoreDefs defs) (hm : defs["MADE"]? = some L.MADE) {k maker : String} {m f : Form} {o : Obj}
    (hk : Takes defs reg k (Made.madeV maker o) 0 2) (means : Takes defs reg maker m.toV 0 2) (pure : m.usesDedup = false) (h : Made.Makes o m f) :
    ∃ a, Takes defs reg k f.toV a 2 := by
  have run : Den defs reg m.toV o.toV = some f.lam.toV := bridge_pure hd m pure o _ h
  obtain ⟨c0, hc0⟩ := Steps.Steps.den_iff.mpr run
  obtain ⟨c, _, hc⟩ := means _ _ _ hc0
  refine ⟨2 * (c + 20), fun x v j hs => ?_⟩
  obtain ⟨i, hi, e⟩ := less_lam hb f x v j (DenK_iff.mpr hs)
  obtain ⟨n, hn, e2⟩ := less_made hb hm (DenK_iff.mpr hc) e
  obtain ⟨n', hn', e3⟩ := hk x v n (DenK_iff.mp e2)
  exact ⟨n', by omega, e3⟩

/-- Under a table that holds each definition written, each definition said takes, by its name, at most twice what the
value said does. -/
theorem rows_take (hp : Plain defs) (cut : Nat) (said : List (String × (Unit → V))) (hd : HoldsAll defs (rows cut said)) :
    ∀ p ∈ said, Takes defs reg p.1 (p.2 ()) 0 2 := by
  have none_named : Sharing.Inv { cut } := fun _ q hq => by simp at hq
  intro p hm
  rw [rows] at hd
  split at hd
  · rename_i all hj
    obtain ⟨ps, hps, hm⟩ := mem_together hm
    refine fold_takes hb hp ps { cut } none_named (fun d hm' => hd d ?_) p hm
    refine joined_mem hj d ?_
    exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨ps, hps, rfl⟩, hm'⟩
  · exact fold_takes hb hp said { cut } none_named hd p hm
end

/-- **What the census prints takes at most twice the steps of what it was given**, over the table that a host makes of the
two texts: each definition, by its name, of any operand. -/
theorem serve_takes {driver : List (String × V)} (reg : Reg) {cut : Nat} {baseText : String} {said : List (String × (Unit → V))}
    {ds : List (String × V)} (h : serve driver cut baseText said = .ok ds) {bs ss : List Text.Stmt} (hbs : Text.file baseText = some bs)
    (hss : Text.file (String.join (ds.map fun d => Text.line d.1 d.2)) = some ss) :
    ∀ p ∈ said, Takes (table (table {} bs) ss) reg p.1 (p.2 ()) 0 2 := by
  obtain ⟨bs', ss', h1, h2, on, _, _, _⟩ := serve_means reg h
  obtain rfl := Option.some.inj (hbs.symm.trans h1)
  obtain rfl := Option.some.inj (hss.symm.trans h2)
  unfold serve admitted baseOf at h
  rw [hbs] at h
  simp only [pure, Except.pure, admittedOver] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hs
  have he : ds = rows cut said := by
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    injection h with h
    exact h.symm
  subst he
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hs
  rw [servable, Bool.and_eq_true, List.all_eq_true] at hs
  obtain rfl := Option.some.inj (hss.symm.trans (Text.read_written _ hs.2))
  exact rows_take on.baseDefs on.plain cut said (table_get _ _ (distinct_nodup _ _ hs.1)).1
end
end Core.Reach
