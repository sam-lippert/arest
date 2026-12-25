import LambdaHost.Core.MuCost
/-
AN ANSWER BESIDE ITS COUNT OF STEPS. The mu answers f at x in one number of steps or not at all (Steps.unique), so the
answer and its count are a function of f and x: DenK, the pair, which is some exactly where the steps are
(DenK_iff) and whose first is the meaning (DenK_fst). It obeys an equation for each of the mu's forms beside the one
the meaning obeys (Core.Dedup: eC, eS, eK, eIf, eA, eId, eN), with what the form takes added: a composition 1, a
construction of k 6 + k, a constant 5, a condition 1, apply-to-all 1, a definition 1, a metacomposition 1, apply 1, a
primitive and a selector 1 in all, a WHILE 1 beside its tests and bodies. So a proof that evaluates a definition of
lambda/base by rewriting answers its count when it is replayed over DenK.

Within says that f answers v at x in at most K steps, which is what a loop's bound is proved by: kW_step adds a round's
test and body to what is left, and kW_stop ends it.
-/
namespace Core
open Mu Algebra

section pair
variable {defs : Defs} {reg : Reg}

open Classical in
/-- f's answer at x beside the number of steps the mu takes to it, none where it answers nothing. -/
noncomputable def DenK (defs : Defs) (reg : Reg) (f x : V) : Option (V × Nat) :=
  if h : ∃ p : V × Nat, Steps.Steps defs reg f x p.1 p.2 then some h.choose else none

/-- DenK is some of an answer and a count exactly where the mu answers it in that count of steps. -/
theorem DenK_iff {f x y : V} {k : Nat} : DenK defs reg f x = some (y, k) ↔ Steps.Steps defs reg f x y k := by
  unfold DenK
  constructor
  · intro h
    split at h
    · rename_i hp
      have hs := hp.choose_spec
      have he := Option.some.inj h
      rw [he] at hs
      exact hs
    · cases h
  · intro h
    have hp : ∃ p : V × Nat, Steps.Steps defs reg f x p.1 p.2 := ⟨(y, k), h⟩
    rw [dite_eq_left hp]
    obtain ⟨h1, h2⟩ := hp.choose_spec.unique h
    exact congrArg some (Prod.ext h1 h2)

theorem DenK_some {f x : V} {p : V × Nat} : DenK defs reg f x = some p ↔ Steps.Steps defs reg f x p.1 p.2 :=
  DenK_iff (y := p.1) (k := p.2)

/-- DenK's first is the meaning. -/
theorem DenK_fst (f x : V) : (DenK defs reg f x).map Prod.fst = Den defs reg f x := by
  apply Option.ext
  intro v
  rw [← Steps.Steps.den_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨p, hp, he⟩ => ⟨p.2, he ▸ DenK_some.mp hp⟩, fun ⟨k, hk⟩ => ⟨(v, k), DenK_iff.mpr hk, rfl⟩⟩

theorem Den_of_DenK {f x v : V} {k : Nat} (h : DenK defs reg f x = some (v, k)) : Den defs reg f x = some v := by
  rw [← DenK_fst, h]; rfl

theorem DenK_none {f x : V} (h : Den defs reg f x = none) : DenK defs reg f x = none := by
  rw [← DenK_fst, Option.map_eq_none_iff] at h; exact h

/-! ## What a finite run finds, and what DenK holds, are the same -/

/-- The mu's applications at one fuel are DenK's where they answer. -/
theorem runO_DenK {n : Nat} {f x : V} {p : V × Nat} (h : Steps.runO defs reg n f x = some p) :
    DenK defs reg f x = some p := DenK_some.mpr ⟨n, h⟩

/-- The answers of g along a list, beside their counts' sum. -/
def seqK {α : Type} (g : α → Option (V × Nat)) : List α → Option (List V × Nat)
  | [] => some ([], 0)
  | a :: l => (g a).bind fun p => (seqK g l).map fun q => (p.1 :: q.1, p.2 + q.2)

theorem seqK_mapM {α : Type} (g : α → Option (V × Nat)) :
    ∀ l : List α, seqK g l = (l.mapM g).map fun rs => (rs.map Prod.fst, (rs.map Prod.snd).sum)
  | [] => rfl
  | a :: l => by
    rw [seqK, seqK_mapM g l, List.mapM_cons]
    cases g a with
    | none => rfl
    | some p => cases l.mapM g <;> rfl

theorem seqK_map {α β : Type} (g : β → Option (V × Nat)) (h : α → β) :
    ∀ l : List α, seqK g (l.map h) = seqK (fun a => g (h a)) l
  | [] => rfl
  | a :: l => by simp only [List.map_cons, seqK, seqK_map g h l]

theorem seqK_le {α : Type} {g g' : α → Option (V × Nat)} (h : ∀ a p, g a = some p → g' a = some p) :
    ∀ (l : List α) (r : List V × Nat), seqK g l = some r → seqK g' l = some r
  | [], _, hr => hr
  | a :: l, r, hr => by
    simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr ⊢
    obtain ⟨p, hp, q, hq, he⟩ := hr
    exact ⟨p, h a p hp, q, seqK_le h l q hq, he⟩

theorem compR_le {g g' : V → V → Option (V × Nat)} (h : ∀ f x p, g f x = some p → g' f x = some p) :
    ∀ (fs : List V) (x : V) (r : V × Nat), Steps.compR g fs x = some r → Steps.compR g' fs x = some r
  | [], _, _, hr => hr
  | f :: fs, x, r, hr => by
    simp only [Steps.compR, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨p, hp, q, hq, he⟩ := hr
    exact ⟨p, compR_le h fs x p hp, q, h f p.1 q hq, he⟩

/-- A composition DenK answers, a run of enough fuel answers. -/
theorem compR_run : ∀ (fs : List V) (x : V) (r : V × Nat), Steps.compR (DenK defs reg) fs x = some r →
    ∃ n, Steps.compR (Steps.runO defs reg n) fs x = some r
  | [], _, _, hr => ⟨0, hr⟩
  | f :: fs, x, r, hr => by
    simp only [Steps.compR, Option.bind_eq_some_iff] at hr
    obtain ⟨p, hp, q, hq, he⟩ := hr
    obtain ⟨n₁, h₁⟩ := compR_run fs x p hp
    obtain ⟨n₂, h₂⟩ := DenK_some.mp hq
    refine ⟨max n₁ n₂, ?_⟩
    simp only [Steps.compR, Option.bind_eq_some_iff]
    exact ⟨p, compR_le (fun _ _ _ h => runO_mono (Nat.le_max_left n₁ n₂) h) fs x p h₁, q,
      runO_mono (Nat.le_max_right n₁ n₂) h₂, he⟩

/-- Applications along a list DenK answers, a run of enough fuel answers. -/
theorem seqK_run {α : Type} (f x : α → V) : ∀ (l : List α) (r : List V × Nat),
    seqK (fun a => DenK defs reg (f a) (x a)) l = some r →
      ∃ n, seqK (fun a => Steps.runO defs reg n (f a) (x a)) l = some r
  | [], _, hr => ⟨0, hr⟩
  | a :: l, r, hr => by
    simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
    obtain ⟨p, hp, q, hq, he⟩ := hr
    obtain ⟨n₁, h₁⟩ := DenK_some.mp hp
    obtain ⟨n₂, h₂⟩ := seqK_run f x l q hq
    refine ⟨max n₁ n₂, ?_⟩
    simp only [seqK, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨p, runO_mono (Nat.le_max_left n₁ n₂) h₁, q,
      seqK_le (fun _ _ h => runO_mono (Nat.le_max_right n₁ n₂) h) l q h₂, he⟩

/-- An answer of a form is one of a run whose fuel is a successor. -/
theorem DenK_succ {f x : V} {p : V × Nat} (h : DenK defs reg f x = some p) (c : Nat) :
    ∃ n, Steps.runO defs reg (n + c) f x = some p := by
  obtain ⟨n, hn⟩ := DenK_some.mp h
  exact ⟨n, runO_mono (Nat.le_add_right n c) hn⟩

/-! ## The equations, form by form -/

/-- A composition: 1 beside its stages. -/
theorem kC' (hc : defs["COMP"]? = none) (fs : List V) (x : V) : DenK defs reg (.q (.s "COMP" :: fs).toArray) x =
    (Steps.compR (DenK defs reg) fs x).map fun p => (p.1, 1 + p.2) := by
  apply Option.ext
  intro r
  constructor
  · intro h
    obtain ⟨n, hn⟩ := DenK_succ h 1
    rw [show V.q (.s "COMP" :: fs).toArray = form "COMP" fs from rfl, Steps.run_comp defs reg hc,
      Option.map_eq_some_iff] at hn
    obtain ⟨p, hp, he⟩ := hn
    exact Option.map_eq_some_iff.mpr ⟨p, compR_le (fun _ _ _ h => runO_DenK h) fs x p hp, he⟩
  · intro h
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn⟩ := compR_run fs x p hp
    refine runO_DenK (n := n + 1) ?_
    rw [show V.q (.s "COMP" :: fs).toArray = form "COMP" fs from rfl, Steps.run_comp defs reg hc, hn]
    exact congrArg some he

/-- A condition: 1 beside its test and the branch taken. -/
theorem kIf' (hc : defs["COND"]? = none) (p f g x : V) : DenK defs reg (.q #[.s "COND", p, f, g]) x =
    (DenK defs reg p x).bind fun b =>
      (if isT b.1 then DenK defs reg f x else DenK defs reg g x).map fun r => (r.1, 1 + b.2 + r.2) := by
  apply Option.ext
  rintro ⟨z, k⟩
  rw [DenK_iff, show V.q #[.s "COND", p, f, g] = form "COND" [p, f, g] from rfl, Steps.steps_cond hc]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨b, a, c, hp, hb, rfl⟩
    refine ⟨(b, a), DenK_iff.mpr hp, (z, c), ?_, rfl, rfl⟩
    by_cases hT : isT b = true
    · simp only [hT, ite_true] at hb ⊢; exact DenK_iff.mpr hb
    · simp only [hT] at hb ⊢; exact DenK_iff.mpr hb
  · rintro ⟨⟨b, a⟩, hp, ⟨z', c⟩, hb, rfl, rfl⟩
    refine ⟨b, a, c, DenK_iff.mp hp, ?_, rfl⟩
    by_cases hT : isT b = true
    · simp only [hT, ite_true] at hb ⊢; exact DenK_iff.mp hb
    · simp only [hT] at hb ⊢; exact DenK_iff.mp hb

/-- An answer with its count is the answer Den gives. -/
theorem value_of {f x v w : V} {k : Nat} (h : DenK defs reg f x = some (w, k)) (hd : Den defs reg f x = some v) :
    DenK defs reg f x = some (v, k) := by
  have := Den_of_DenK h
  rw [hd] at this
  cases this
  exact h

/-- The answer Den gives, with the count of the run. -/
theorem count_of {f x v : V} {k : Nat} (hd : Den defs reg f x = some v)
    (h : (DenK defs reg f x).map Prod.snd = some k) : DenK defs reg f x = some (v, k) := by
  obtain ⟨⟨w, k'⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact value_of hw hd

/-- A sequence whose head a definition names is applied by metacomposition (Backus 13.3.2): 1 beside its head's
application to the sequence and the operand. -/
theorem kMeta {h : String} {body : V} (hh : defs[h]? = some body) (args : List V) (x : V) :
    DenK defs reg (.q (.s h :: args).toArray) x =
      (DenK defs reg (.s h) (.q #[.q (.s h :: args).toArray, x])).map fun p => (p.1, 1 + p.2) := by
  have hc : defs.contains h = true := by simp [Std.HashMap.contains_eq_isSome_getElem?, hh]
  rw [show V.q (.s h :: args).toArray = form h args from rfl]
  apply Option.ext
  intro r
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := DenK_succ hr 1
    rw [Steps.run_metac defs reg hc, Option.map_eq_some_iff] at hn
    obtain ⟨p, hp, he⟩ := hn
    exact Option.map_eq_some_iff.mpr ⟨p, runO_DenK hp, he⟩
  · intro hr
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨n, hn⟩ := DenK_some.mp hp
    exact runO_DenK (n := n + 1) (by rw [Steps.run_metac defs reg hc, hn]; exact congrArg some he)

/-- A definition: 1 beside its body. -/
theorem kD {name : String} {body : V} (h : defs[name]? = some body) (x : V) :
    DenK defs reg (.s name) x = (DenK defs reg body x).map fun p => (p.1, 1 + p.2) := by
  apply Option.ext
  intro r
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := DenK_succ hr 1
    rw [Steps.run_def defs reg h, Option.map_eq_some_iff] at hn
    obtain ⟨p, hp, he⟩ := hn
    exact Option.map_eq_some_iff.mpr ⟨p, runO_DenK hp, he⟩
  · intro hr
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨n, hn⟩ := DenK_some.mp hp
    exact runO_DenK (n := n + 1) (by rw [Steps.run_def defs reg h, hn]; exact congrArg some he)

/-- apply: 1 beside what it applies. -/
theorem kAp (h : defs["apply"]? = none) (g y : V) :
    DenK defs reg (.s "apply") (.q #[g, y]) = (DenK defs reg g y).map fun p => (p.1, 1 + p.2) := by
  apply Option.ext
  intro r
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := DenK_succ hr 1
    rw [Steps.run_apply defs reg h, Option.map_eq_some_iff] at hn
    obtain ⟨p, hp, he⟩ := hn
    exact Option.map_eq_some_iff.mpr ⟨p, runO_DenK hp, he⟩
  · intro hr
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨n, hn⟩ := DenK_some.mp hp
    exact runO_DenK (n := n + 1) (by rw [Steps.run_apply defs reg h, hn]; exact congrArg some he)

/-- A primitive no definition names, or a function the host registers: 1 where it answers. -/
theorem kP {name : String} (h : defs[name]? = none) (ha : name ≠ "apply") (x : V) :
    DenK defs reg (.s name) x = (Den defs reg (.s name) x).map (·, 1) := by
  cases hD : Den defs reg (.s name) x with
  | none => exact DenK_none hD
  | some v => exact DenK_iff.mpr (steps_atom h ha hD)

/-- A selector: 1 where it answers. -/
theorem kN' (i : Int) (x : V) :
    DenK defs reg (.n i) x = (select (m := Except String) i x).toOption.map (·, 1) := by
  apply Option.ext
  intro r
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := DenK_succ hr 1
    rw [Steps.run_sel] at hn
    rw [← hn]
    cases select (m := Except String) i x <;> rfl
  · intro hr
    refine runO_DenK (n := 0 + 1) ?_
    rw [Steps.run_sel, ← hr]
    cases select (m := Except String) i x <;> rfl

/-- A selector where the meaning is known: 1. -/
theorem kSel {i : Int} {x v : V} (h : Den defs reg (.n i) x = some v) : DenK defs reg (.n i) x = some (v, 1) := by
  rw [Den_sel] at h
  rw [kN', h]; rfl

theorem kN1 (a : V) (l : List V) : DenK defs reg (.n 1) (.q (a :: l).toArray) = some (a, 1) := by
  refine kSel ?_
  rw [Den_sel]; have := select_list (a :: l) 0 (by simp); simpa using this
theorem kN2 (a b : V) (l : List V) : DenK defs reg (.n 2) (.q (a :: b :: l).toArray) = some (b, 1) := by
  refine kSel ?_
  rw [Den_sel]; have := select_list (a :: b :: l) 1 (by simp); simpa using this
theorem kN3 (a b c : V) (l : List V) : DenK defs reg (.n 3) (.q (a :: b :: c :: l).toArray) = some (c, 1) := by
  refine kSel ?_
  rw [Den_sel]; have := select_list (a :: b :: c :: l) 2 (by simp); simpa using this
theorem kN4 (a b c d : V) (l : List V) :
    DenK defs reg (.n 4) (.q (a :: b :: c :: d :: l).toArray) = some (d, 1) := by
  refine kSel ?_
  rw [Den_sel]; have := select_list (a :: b :: c :: d :: l) 3 (by simp); simpa using this
theorem kN5 (a b c d e : V) (l : List V) :
    DenK defs reg (.n 5) (.q (a :: b :: c :: d :: e :: l).toArray) = some (e, 1) := by
  refine kSel ?_
  rw [Den_sel]; have := select_list (a :: b :: c :: d :: e :: l) 4 (by simp); simpa using this

section base
variable (hb : Base defs)
include hb

theorem kC (fs : List V) (x : V) : DenK defs reg (.q (.s "COMP" :: fs).toArray) x =
    (Steps.compR (DenK defs reg) fs x).map fun p => (p.1, 1 + p.2) := kC' hb.comp fs x

theorem kIf (p f g x : V) : DenK defs reg (.q #[.s "COND", p, f, g]) x =
    (DenK defs reg p x).bind fun b =>
      (if isT b.1 then DenK defs reg f x else DenK defs reg g x).map fun r => (r.1, 1 + b.2 + r.2) :=
  kIf' hb.cond p f g x

/-- A constant: 5. -/
theorem kK (c x : V) : DenK defs reg (.q #[.s "CONST", c]) x = some (c, 5) :=
  DenK_iff.mpr (Steps.steps_const hb c x)

theorem kId (x : V) : DenK defs reg (.s "id") x = some (x, 1) :=
  DenK_iff.mpr (Steps.steps_prim hb.id (by decide) rfl)

/-- A construction of k: 6 + k beside its members. -/
theorem kS (fs : List V) (x : V) : DenK defs reg (.q (.s "CONS" :: fs).toArray) x =
    (seqK (fun f => DenK defs reg f x) fs).map fun q => (V.q q.1.toArray, 6 + fs.length + q.2) := by
  apply Option.ext
  intro r
  constructor
  · intro h
    obtain ⟨n, hn⟩ := DenK_succ h 5
    rw [show V.q (.s "CONS" :: fs).toArray = form "CONS" fs from rfl, Steps.run_cons reg hb,
      Option.map_eq_some_iff] at hn
    obtain ⟨rs, hrs, he⟩ := hn
    refine Option.map_eq_some_iff.mpr ⟨(rs.map Prod.fst, (rs.map Prod.snd).sum), ?_, he⟩
    refine seqK_le (g := fun f => Steps.runO defs reg n f x) (fun f p hp => runO_DenK hp) fs _ ?_
    rw [seqK_mapM, hrs]; rfl
  · intro h
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn⟩ := seqK_run (defs := defs) (reg := reg) (fun f => f) (fun _ => x) fs q hq
    refine runO_DenK (n := n + 5) ?_
    rw [show V.q (.s "CONS" :: fs).toArray = form "CONS" fs from rfl, Steps.run_cons reg hb]
    rw [seqK_mapM, Option.map_eq_some_iff] at hn
    obtain ⟨rs, hrs, hq'⟩ := hn
    rw [hrs, Option.map_some, ← he, ← hq']

/-- Apply-to-all: 1 beside its applications. -/
theorem kA (f : V) (xs : Array V) : DenK defs reg (.q #[.s "ALPHA", f]) (.q xs) =
    (seqK (DenK defs reg f) xs.toList).map fun q => (V.q q.1.toArray, 1 + q.2) := by
  apply Option.ext
  intro r
  constructor
  · intro h
    obtain ⟨n, hn⟩ := DenK_succ h 1
    rw [show V.q #[.s "ALPHA", f] = form "ALPHA" [f] from rfl, Steps.run_alpha defs reg hb.alpha,
      Option.map_eq_some_iff] at hn
    obtain ⟨rs, hrs, he⟩ := hn
    refine Option.map_eq_some_iff.mpr ⟨(rs.map Prod.fst, (rs.map Prod.snd).sum), ?_, he⟩
    refine seqK_le (g := Steps.runO defs reg n f) (fun a p hp => runO_DenK hp) _ _ ?_
    rw [seqK_mapM, hrs]; rfl
  · intro h
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n, hn⟩ := seqK_run (defs := defs) (reg := reg) (fun _ => f) (fun a => a) xs.toList q hq
    refine runO_DenK (n := n + 1) ?_
    rw [show V.q #[.s "ALPHA", f] = form "ALPHA" [f] from rfl, Steps.run_alpha defs reg hb.alpha]
    rw [seqK_mapM, Option.map_eq_some_iff] at hn
    obtain ⟨rs, hrs, hq'⟩ := hn
    rw [hrs, Option.map_some, ← he, ← hq']

end base

/-! ## Answers within a bound -/

/-- f at x answers v in at most K steps. -/
def Within (defs : Defs) (reg : Reg) (f x v : V) (K : Nat) : Prop := ∃ k, DenK defs reg f x = some (v, k) ∧ k ≤ K

theorem Within.mono {f x v : V} {K K' : Nat} (h : Within defs reg f x v K) (hK : K ≤ K') : Within defs reg f x v K' :=
  h.imp fun _ hk => ⟨hk.1, Nat.le_trans hk.2 hK⟩

theorem Within.den {f x v : V} {K : Nat} (h : Within defs reg f x v K) : Den defs reg f x = some v :=
  Den_of_DenK h.choose_spec.1

/-- A definition is within one more than its body. -/
theorem Within.def {name : String} {body : V} (h : defs[name]? = some body) {x v : V} {K : Nat}
    (hb : Within defs reg body x v K) : Within defs reg (.s name) x v (1 + K) := by
  obtain ⟨k, hk, hle⟩ := hb
  exact ⟨1 + k, by rw [kD h, hk]; rfl, by omega⟩

/-- A WHILE whose test answers other than T answers its operand, in the test's steps and one. -/
theorem kW_stop (hw : defs["WHILE"]? = none) {p g x b : V} {a : Nat} (hp : DenK defs reg p x = some (b, a))
    (hb : isT b = false) : DenK defs reg (.q #[.s "WHILE", p, g]) x = some (x, 1 + a) :=
  DenK_iff.mpr (steps_while_stop hw (DenK_iff.mp hp) hb)

/-- A WHILE whose test answers T takes the test's steps and the body's, and what it takes from the body's answer. -/
theorem kW_step (hw : defs["WHILE"]? = none) {p g x b y z : V} {a c k : Nat} (hp : DenK defs reg p x = some (b, a))
    (hb : isT b = true) (hg : DenK defs reg g x = some (y, c))
    (hr : DenK defs reg (.q #[.s "WHILE", p, g]) y = some (z, k)) :
    DenK defs reg (.q #[.s "WHILE", p, g]) x = some (z, a + c + k) :=
  DenK_iff.mpr (steps_while_step hw (DenK_iff.mp hp) hb (DenK_iff.mp hg) (DenK_iff.mp hr))

/-- Applications along a list, each answering h a within c a, answer the list of h within the sum of the bounds. -/
theorem seqK_within {α : Type} (g : α → Option (V × Nat)) (h : α → V) (c : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, ∃ k, g a = some (h a, k) ∧ k ≤ c a) →
      ∃ K, seqK g l = some (l.map h, K) ∧ K ≤ (l.map c).sum
  | [], _ => ⟨0, rfl, Nat.le_refl _⟩
  | a :: l, hl => by
    obtain ⟨k, hk, hle⟩ := hl a (List.mem_cons_self ..)
    obtain ⟨K, hK, hle'⟩ := seqK_within g h c l fun b hb => hl b (List.mem_cons_of_mem _ hb)
    refine ⟨k + K, by simp only [seqK, hk, hK, Option.bind_some, Option.map_some, List.map_cons], ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Applications along a list that take c of each member take the sum of those. -/
theorem seqK_each {α : Type} (g : α → Option (V × Nat)) (h : α → V) (c : α → Nat) :
    ∀ l : List α, (∀ a ∈ l, g a = some (h a, c a)) → seqK g l = some (l.map h, (l.map c).sum)
  | [], _ => rfl
  | a :: l, hl => by
    simp only [seqK, hl a (List.mem_cons_self ..), Option.bind_some,
      seqK_each g h c l fun b hb => hl b (List.mem_cons_of_mem _ hb), Option.map_some, List.map_cons, List.sum_cons]

/-- Applications along a list that take c steps each take c times its length. -/
theorem seqK_const {α : Type} (g : α → Option (V × Nat)) (h : α → V) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, g a = some (h a, c)) → seqK g l = some (l.map h, c * l.length)
  | [], _ => rfl
  | a :: l, hl => by
    simp only [seqK, hl a (List.mem_cons_self ..), Option.bind_some,
      seqK_const g h c l fun b hb => hl b (List.mem_cons_of_mem _ hb), Option.map_some, List.map_cons,
      List.length_cons, Nat.mul_succ]
    congr 2
    omega

end pair

end Core
