import LambdaHost.Core.MuCost
/-
WHAT EACH OF THE CORE'S PRIMITIVES TAKES IN STEPS OF THE MU. Core.MuCost bounds a form's steps by its count under
charges that take ps steps for each primitive, where the mu takes at most ps (PrimSteps). This file states ps for
lambda/base's definitions (psCore). An atom no definition names takes one step wherever it answers, Mu.prim's and a
registration's alike (MuCost: steps_atom), so each primitive the mu runs itself takes one; theta:member, not, null,
theta:filter_eq and distl composed, takes 25 steps and 6 for each member it scans (steps_member); theta:flatten takes
20 and one for each sequence (MuCost: steps_flatten). The keyed lookups and the definitions the core leaves to the mu
take at most what a bound pk says (KeyedSteps). So PrimSteps holds of psCore pk over a table that holds lambda/base's
definitions (primSteps_core).
-/

namespace Core
open Mu Algebra

section compose
variable {defs : Defs} {reg : Reg}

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

/-- COMP of four: their steps, last first, and one. -/
theorem steps_comp4 (hc : defs["COMP"]? = none) {f g h i x y w u z : V} {a b c d : Nat}
    (hi : Steps.Steps defs reg i x y a) (hh : Steps.Steps defs reg h y w b) (hg : Steps.Steps defs reg g w u c)
    (hf : Steps.Steps defs reg f u z d) :
    Steps.Steps defs reg (form "COMP" [f, g, h, i]) x z (1 + a + b + c + d) := by
  obtain ⟨n₁, h₁⟩ := hi.mono
  obtain ⟨n₂, h₂⟩ := hh.mono
  obtain ⟨n₃, h₃⟩ := hg.mono
  obtain ⟨n₄, h₄⟩ := hf.mono
  refine ⟨max (max n₁ n₂) (max n₃ n₄) + 1, ?_⟩
  rw [Steps.run_comp defs reg hc]
  simp only [Steps.compR, Option.bind_some, h₁ (max (max n₁ n₂) (max n₃ n₄)) (by omega),
    h₂ (max (max n₁ n₂) (max n₃ n₄)) (by omega), h₃ (max (max n₁ n₂) (max n₃ n₄)) (by omega),
    h₄ (max (max n₁ n₂) (max n₃ n₄)) (by omega), Option.map_some]
  congr 2
  omega

/-- A fold's count, restated. -/
theorem stepsF_count {f : V} {l : List V} {acc z : V} {K K' : Nat} (h : StepsF defs reg f l acc z K) (e : K = K') :
    StepsF defs reg f l acc z K' := e ▸ h

end compose

section member
variable {defs : Defs} {reg : Reg} (hd : BaseDefs defs)
include hd

/-- theta:keep_eq takes 6 steps: its definition, COND, the test eq ∘ 1, and apndl or 2. -/
theorem steps_keep_eq (x y : Obj) (acc : List Obj) :
    Steps.Steps defs reg (.s "theta:keep_eq") (.q #[(Obj.q [x, y]).toV, (Obj.q acc).toV])
      (Obj.q (if Obj.beq x y then Obj.q [x, y] :: acc else acc)).toV 6 := by
  have e1 : L.«theta:keep_eq» = form "COND" [form "COMP" [.s "eq", .n 1], .s "apndl", .n 2] := rfl
  have ht : Steps.Steps defs reg (form "COMP" [.s "eq", .n 1]) (.q #[(Obj.q [x, y]).toV, (Obj.q acc).toV])
      (tv (Obj.beq x y)).toV 3 :=
    (Steps.steps_comp2 hd.base.comp).mpr ⟨_, 1, 1, steps_sel1 _ _, steps_atom hd.eq (by decide) (Den_eq hd x y), rfl⟩
  have hbody : Steps.Steps defs reg L.«theta:keep_eq» (.q #[(Obj.q [x, y]).toV, (Obj.q acc).toV])
      (Obj.q (if Obj.beq x y then Obj.q [x, y] :: acc else acc)).toV 5 := by
    rw [e1]
    refine (Steps.steps_cond hd.base.cond).mpr ⟨_, 3, 1, ht, ?_, rfl⟩
    cases hb : Obj.beq x y
    · rw [show isT (tv false).toV = false from isT_F]
      exact steps_sel2 _ _
    · rw [show isT (tv true).toV = true from isT_T]
      have := steps_atom (reg := reg) hd.apndl (by decide) (Den_apndl hd (Obj.q [x, y]) acc)
      simpa [toV_q] using this
  exact Steps.steps_def hd.keep_eq hbody

/-- INSERT theta:keep_eq over x paired with each of ys, from the empty sequence: 6 steps for each. -/
theorem stepsF_keep_eq (x : Obj) : ∀ ys : List Obj,
    StepsF defs reg (.s "theta:keep_eq") (ys.map fun y => (Obj.q [x, y]).toV) (.q #[])
      (Obj.q ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y])).toV (6 * ys.length)
  | [] => by simpa using (StepsF.nil (defs := defs) (reg := reg) (f := .s "theta:keep_eq") (acc := .q #[]))
  | y :: ys => by
    have ih := stepsF_keep_eq x ys
    have hs := steps_keep_eq (reg := reg) hd x y ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y])
    have e : (if Obj.beq x y then Obj.q [x, y] :: ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y])
        else (ys.filter (Obj.beq x)).map fun y => Obj.q [x, y]) =
        ((y :: ys).filter (Obj.beq x)).map fun y => Obj.q [x, y] := by
      cases hb : Obj.beq x y <;> simp [List.filter_cons, hb]
    rw [e] at hs
    exact stepsF_count (StepsF.cons ih hs) (by simp; omega)

/-- theta:member takes 25 steps and 6 for each member it scans: distl, theta:filter_eq's append and INSERT of
theta:keep_eq, null and not. -/
theorem steps_member (x : Obj) (ys : List Obj) :
    Steps.Steps defs reg (.s "theta:member") (Obj.q [x, .q ys]).toV (tv (ys.any (Obj.beq x))).toV
      (25 + 6 * ys.length) := by
  have e1 : L.«theta:member» = form "COMP" [.s "not", .s "null", .s "theta:filter_eq", .s "distl"] := rfl
  have e2 : L.«theta:filter_eq» = form "COMP" [form "INSERT" [.s "theta:keep_eq"], .s "theta:append_phi"] := rfl
  have h1 := steps_atom hd.distl (by decide) (Den_distl (reg := reg) hd x ys)
  have h2a := steps_append_phi (reg := reg) hd (ys.map fun z => (Obj.q [x, z]).toV)
  have h2b := steps_insert_mk hd.insert (stepsF_keep_eq (reg := reg) hd x ys)
  have h2 : Steps.Steps defs reg (.s "theta:filter_eq") (Obj.q (ys.map fun z => Obj.q [x, z])).toV
      (Obj.q ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y])).toV (1 + (1 + 17 + (1 + 6 * ys.length))) := by
    refine Steps.steps_def hd.filter_eq ?_
    rw [e2, toV_q, List.map_map]
    exact (Steps.steps_comp2 hd.base.comp).mpr ⟨_, _, _, h2a, h2b, rfl⟩
  have h3 := steps_atom hd.null (by decide)
    (Den_null (reg := reg) hd ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y]))
  have h4 := steps_atom hd.not (by decide)
    (Den_not (reg := reg) hd ((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y]).isEmpty)
  have hv : (!((ys.filter (Obj.beq x)).map fun y => Obj.q [x, y]).isEmpty) = ys.any (Obj.beq x) := by
    rw [List.isEmpty_map, filter_isEmpty]; simp
  rw [hv] at h4
  have hb := steps_comp4 hd.base.comp h1 h2 h3 h4
  rw [← e1] at hb
  exact steps_count (Steps.steps_def hd.member hb) (by omega)

end member

/-- The keyed lookups the core's primitives name. -/
def keyedNames : List String := ["theta:keyed", "theta:at_key", "theta:has_key"]

/-- What the mu takes for a primitive of the core at an operand: theta:member's scan 25 and 6 for each member it
scans, theta:flatten's 20 and 1 for each sequence, a keyed lookup, keeping a list once and a definition the core leaves
to the mu pk, and every other primitive, which the mu runs itself, one. -/
def psCore (pk : String → Obj → Nat) (p : String) (x : Obj) : Nat :=
  if p = "member" then (match x with | .q [_, .q ys] => 25 + 6 * ys.length | _ => 0)
  else if p = "concat" then (match x with | .q xs => 20 + xs.length | _ => 0)
  else if p = "dedup" then pk p x
  else if (keyedNames.contains p || givenNames.contains p) = true then pk p x
  else 1

/-- The keyed lookups, keeping a list once and the definitions the core leaves to the mu take at most pk steps. -/
def KeyedSteps (defs : Defs) (reg : Reg) (pk : String → Obj → Nat) : Prop :=
  (∀ p, (keyedNames.contains p || givenNames.contains p) = true → ∀ x v, Core.prim p x = some v →
    ∃ k, Steps.Steps defs reg (primV p) x.toV v.toV k ∧ k ≤ pk p x) ∧ DedupSteps defs reg pk

theorem dedupSteps_core {defs : Defs} {reg : Reg} {pk : String → Obj → Nat} (hk : KeyedSteps defs reg pk) :
    DedupSteps defs reg (psCore pk) := hk.2

/-- A primitive the mu runs itself is charged one. -/
theorem one_le_psCore {pk : String → Obj → Nat} {p : String} (x : Obj)
    (h3 : (keyedNames.contains p || givenNames.contains p) = false) (h1 : p ≠ "member" := by decide)
    (h2 : p ≠ "concat" := by decide) (h4 : p ≠ "dedup" := by decide) : 1 ≤ psCore pk p x := by
  have e : psCore pk p x = 1 := by simp only [psCore, if_neg h1, if_neg h2, if_neg h4, h3, Bool.false_eq_true, if_false]
  exact Nat.le_of_eq e.symm

/-- A keyed lookup or a definition the core leaves to the mu is charged pk. -/
theorem psCore_keyed {pk : String → Obj → Nat} {p : String} (x : Obj)
    (h : (keyedNames.contains p || givenNames.contains p) = true) : psCore pk p x = pk p x := by
  have h1 : p ≠ "member" := by rintro rfl; exact absurd h (by decide)
  have h2 : p ≠ "concat" := by rintro rfl; exact absurd h (by decide)
  have h4 : p ≠ "dedup" := by rintro rfl; exact absurd h (by decide)
  simp only [psCore, if_neg h1, if_neg h2, if_neg h4, if_pos h]

/-- Over a table that holds lambda/base's definitions, the mu takes at most psCore pk steps for each primitive
but dedup, where the keyed lookups and the definitions the core leaves to it take at most pk. -/
theorem primSteps_core {defs : Defs} {reg : Reg} {pk : String → Obj → Nat} (hd : BaseDefs defs)
    (hk : KeyedSteps defs reg pk) : PrimSteps defs reg (psCore pk) := by
  intro p hdd x v h
  cases hkg : (keyedNames.contains p || givenNames.contains p)
  case true => rw [psCore_keyed x hkg]; exact hk.1 p hkg x v h
  have hq : p ≠ "value:text_add" := by rintro rfl; exact absurd hkg (by decide)
  rw [primV_of hq]
  unfold Core.prim at h
  split at h
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.base.tl (by decide) (Den_tl hd _ _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.eq (by decide) (Den_eq hd _ _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.not (by decide) (Den_not hd true), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.not (by decide) (Den_not hd false), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.and (by decide) (Den_and hd true true), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.and (by decide) (Den_and hd true false), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.and (by decide) (Den_and hd false true), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.and (by decide) (Den_and hd false false), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.distl (by decide) (Den_distl hd _ _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.base.distr (by decide) (Den_distr hd _ _), one_le_psCore _ hkg⟩
  · rename_i xs
    cases hm : xs.mapM Obj.seq? with
    | none => rw [hm] at h; cases h
    | some ls =>
      rw [hm, Option.map_some] at h
      injection h with h; subst h
      rw [mapM_seq xs ls hm]
      have := steps_flatten (reg := reg) hd (ls.map (·.map Obj.toV))
      simp only [List.map_map, Function.comp_def, List.length_map] at this
      refine ⟨20 + ls.length, ?_, by simp [psCore]⟩
      show Steps.Steps defs reg (.s "theta:flatten") _ _ _
      simp only [toV_q, List.map_map, Function.comp_def, List.map_flatten]
      exact this
  · injection h with h; subst h; exact ⟨_, steps_member hd _ _, by simp [psCore]⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.apndl (by decide) (Den_apndl hd _ _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.base.id (by decide) (Den_id' hd _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.null (by decide) (Den_null hd []), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.null (by decide) (Den_null hd (_ :: _)), one_le_psCore _ hkg⟩
  · exact absurd rfl hdd
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.length (by decide) (Den_length hd _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.gt (by decide) (Den_gt_a hd _ _), one_le_psCore _ hkg⟩
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.gt (by decide) (Den_gt_n hd _ _), one_le_psCore _ hkg⟩
  · split at h
    · injection h with h; subst h
      exact ⟨1, steps_atom hd.plus (by decide) (Den_plus_n hd _ _ (by assumption)), one_le_psCore _ hkg⟩
    · cases h
  · split at h
    · injection h with h; subst h
      exact ⟨1, steps_atom hd.times (by decide) (Den_times_n hd _ _ (by assumption)), one_le_psCore _ hkg⟩
    · cases h
  · injection h with h; subst h
    exact ⟨1, steps_atom hd.chars (by decide) (Den_chars_obj hd _), one_le_psCore _ hkg⟩
  · exact absurd hkg (by decide)
  · exact absurd hkg (by decide)
  · exact absurd hkg (by decide)
  · split at h
    · rename_i hg
      rw [hg, Bool.or_true] at hkg
      cases hkg
    · cases h

end Core
