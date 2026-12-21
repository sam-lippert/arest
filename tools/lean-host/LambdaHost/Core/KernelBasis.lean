import LambdaHost.Core.KeyedRuns

/-!
The library sufficient for metacomposing and applying the seed checkers.
Only the evaluator's combining forms, its own primitives, and the four
definitions below can be reached. Quoted objects are data. There is no
primitive that accepts an arbitrary program for execution in this fragment.
-/
namespace Core.KernelBasis
open Mu Algebra

def table : Defs :=
  ({} : Defs) |>.insert "CONS" L.CONS |>.insert "CONST" L.CONST
    |>.insert "theta:append_phi" L.«theta:append_phi» |>.insert "theta:flatten" L.«theta:flatten»

def fits : Form → Bool
  | .prim p => ["apndl", "concat", "tl", "eq", "not", "and", "distl", "distr",
      "id", "null", "length", "gt"].contains p
  | .const _ | .sel _ => true
  | .comp f g | .pair f g => fits f && fits g
  | .alpha f | .filter f | .insert f => fits f
  | .cond p f g => fits p && fits f && fits g
  | .iter _ _ => false

theorem base : Base table := by
  constructor <;> (simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)

theorem cons2 {defs : Defs} (hd : Base defs) {reg : Reg} (f g x : V) :
    Den defs reg (.q #[.s "CONS", f, g]) x =
      (Den defs reg f x).bind fun a => (Den defs reg g x).map fun b => .q #[a, b] := by
  rw [show V.q #[V.s "CONS", f, g] = form "CONS" [f, g] from rfl, Den_cons reg hd]
  simp only [List.mapM_cons, List.mapM_nil]
  cases Den defs reg f x <;> cases Den defs reg g x <;> rfl

variable {reg : Reg}

private theorem insertFree : table["INSERT"]? = none := by
  simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
  rfl

private theorem appendEmpty (xs : List V) :
    Den table reg (.s "theta:append_phi") (.q xs.toArray) = some (.q (xs ++ [V.q #[]]).toArray) := by
  have d : table["theta:append_phi"]? = some L.«theta:append_phi» := by
    simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl
  have e : L.«theta:append_phi» = .q #[.s "COMP", .s "apndr",
    .q #[.s "CONS", .s "id", form "CONST" [.q #[]]]] := rfl
  rw [Den_def table reg d, e, Den_comp2 base, cons2 base, Den_id reg base, Den_const reg base,
    Option.bind_some, Option.map_some, Option.bind_some]
  refine Den_native (by simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)
    (by decide) ?_
  simp [Mu.prim, pair, seq]; rfl

private theorem cat (xs ys : List V) :
    Den table reg (.s "cat") (.q #[.q xs.toArray,.q ys.toArray]) = some (.q (xs ++ ys).toArray) := by
  refine Den_native (by simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl)
    (by decide) ?_
  simp [Mu.prim, pair, seq]; rfl

private theorem foldCat (ls : List (List V)) :
    insL (Den table reg) (.s "cat") ((ls.map fun l => V.q l.toArray) ++ [.q #[]]) =
      some (.q ls.flatten.toArray) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases ls with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, insL, Option.bind_some]
      rw [show (#[] : Array V) = ([] : List V).toArray from rfl, cat]
      simp
    | cons m ms =>
      simp only [List.map_cons, List.cons_append] at ih ⊢
      rw [insL, ih, Option.bind_some, cat]
      simp

private theorem flatten (ls : List (List V)) :
    Den table reg (.s "theta:flatten") (.q (ls.map fun l => V.q l.toArray).toArray) =
      some (.q ls.flatten.toArray) := by
  have d : table["theta:flatten"]? = some L.«theta:flatten» := by
    simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl
  have e : L.«theta:flatten» = .q #[.s "COMP", form "INSERT" [.s "cat"], .s "theta:append_phi"] := rfl
  rw [Den_def table reg d, e, Den_comp2 base, appendEmpty, Option.bind_some]
  exact (Den_insert table reg insertFree (.s "cat") _).trans (foldCat ls)

/-- For a native operation, absence of a shadowing definition in both
tables reduces both denotations to the same evaluator rule. -/
private theorem primitive (p : String) (hp : fits (.prim p)) (x v : Obj)
    (h : evF (.prim p) x = some v) : Den table reg (primV p) x.toV = some v.toV := by
  by_cases hc : p = "concat"
  · subst p
    cases x with
    | a _ => cases h
    | n _ => cases h
    | q xs =>
      change (xs.mapM Obj.seq?).map (Obj.q ∘ List.flatten) = some v at h
      obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [mapM_seq xs ls hl]
      have hf := flatten (reg := reg) (ls.map (·.map Obj.toV))
      simp only [toV_q, Function.comp_def, List.map_map, List.map_flatten] at hf ⊢
      exact hf
  have hn : primV p = .s p ∧ p ≠ "apply" ∧ table[p]? = none ∧
      dedupTable[p]? = none ∧ (Form.prim p).usesDedup = false := by
    simp [fits, hc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, by decide,
        by simp only [table, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]; rfl, ?_, rfl⟩
    · exact dedupTable_core.apndl
    · exact dedupTable_core.base.tl
    · exact dedupTable_core.eq
    · exact dedupTable_core.not
    · exact dedupTable_core.and
    · exact dedupTable_core.distl
    · exact dedupTable_core.base.distr
    · exact dedupTable_core.base.id
    · exact dedupTable_core.null
    · exact dedupTable_core.length
    · exact dedupTable_core.gt
  obtain ⟨name, distinct, small, large, pure⟩ := hn
  rw [name, Den_prim table reg small distinct, ← Den_prim dedupTable reg large distinct, ← name]
  exact bridge_pure dedupTable_core _ pure x v h

/-- Both ALPHA and the conditional inside a filter act elementwise.
The latter can retain the argument as well as inspecting its answer. -/
private theorem each (f : Form) (body : V) (post : Obj × Obj → V)
    (ok : ∀ x v, evF f x = some v → Den table reg body x.toV = some (post (x,v)))
    {xs bs : List Obj} (h : xs.mapM (evF f) = some bs) :
    (xs.map Obj.toV).mapM (Den table reg body) = some ((xs.zip bs).map post) := by
  induction xs generalizing bs with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,hv,hw⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs,hvs,e⟩ := Option.bind_eq_some_iff.mp hw
    change some (v :: vs) = some bs at e
    cases e
    simp [List.mapM_cons, ok _ _ hv, ih hvs]

/-- Every successful answer of a form in this fragment is the answer
of the evaluator with just the four definitions, under any registry. -/
theorem bridge (reg : Reg) (f : Form) (hf : fits f) (x v : Obj) (h : evF f x = some v) :
    Den table reg f.toV x.toV = some v.toV := by
  induction f generalizing x v with
  | prim p => exact primitive p hf x v h
  | sel k =>
    cases x with
    | q xs =>
      by_cases hk : k = 0
      · subst hk; rw [evF_sel0] at h; cases h
      · simp only [evF, hk, ite_false] at h
        rw [Form.toV, Den_sel]
        exact select_toV k xs v hk h
    | a _ => cases h
    | n _ => cases h
  | const c =>
    injection h with h; subst h
    exact Den_const reg base _ _
  | comp f g ihf ihg =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hf
    obtain ⟨u,hg,hu⟩ := Option.bind_eq_some_iff.mp (show (evF g x).bind (evF f) = _ from h)
    rw [Form.toV, Den_comp2 base, ihg b x u hg, Option.bind_some, ihf a u v hu]
  | pair f g ihf ihg =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hf
    rw [evF_pair] at h
    obtain ⟨u,hu,hw⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hg,e⟩ := Option.bind_eq_some_iff.mp hw
    cases e
    rw [Form.toV, cons2 base, ihf a x u hu, Option.bind_some, ihg b x w hg]
    rfl
  | alpha f ih =>
    cases x with
    | q xs =>
      rw [evF_alpha] at h
      obtain ⟨vs, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      have E := each f f.toV (Obj.toV ∘ Prod.snd) (ih hf) hm
      rw [← List.map_map, List.map_snd_zip (Nat.le_of_eq (mapM_length _ _ _ hm).symm)] at E
      rw [Form.toV, toV_q, toV_q,
        show V.q #[V.s "ALPHA", f.toV] = form "ALPHA" [f.toV] from rfl,
        Den_alpha table reg base.alpha, List.toList_toArray, E]
      rfl
    | a _ => cases h
    | n _ => cases h
  | filter p ih =>
    cases x with
    | q xs =>
      rw [evF_filter_def] at h
      obtain ⟨bs, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      let body : V := .q #[.s "COND", p.toV, .q #[.s "CONS", .s "id"], .q #[.s "CONST", .q #[]]]
      let keep := fun yb : Obj × Obj => if holds (some yb.2) then [yb.1.toV] else []
      have ok : ∀ y b, evF p y = some b → Den table reg body y.toV = some (.q (keep (y,b)).toArray) := by
        intro y b hb
        rw [Den_cond' base, ih hf y b hb, Option.bind_some, isT_toV]
        dsimp only [keep]
        cases holds (some b)
        · exact Den_const reg base _ _
        · rw [show V.q #[V.s "CONS", V.s "id"] = form "CONS" [.s "id"] from rfl, Den_cons reg base]
          simp [Den_id reg base]
      have e := each p body (fun z => .q (keep z).toArray) ok hm
      have flat := flatten (reg := reg) ((xs.zip bs).map keep)
      simp only [List.map_map, Function.comp_def] at flat
      simp only [Form.toV, toV_q]
      rw [Den_comp2 base, show V.q #[V.s "ALPHA", body] = form "ALPHA" [body] from rfl,
        Den_alpha table reg base.alpha, List.toList_toArray, e, Option.map_some, Option.bind_some,
        flat, flatten_filter xs bs (mapM_length _ _ _ hm)]
    | a _ => cases h
    | n _ => cases h
  | cond p f g ihp ihf ihg =>
    simp only [fits, Bool.and_eq_true] at hf
    obtain ⟨⟨a,b⟩,c⟩ := hf
    rw [Form.toV, Den_cond' base]
    rw [evF] at h
    split at h
    · rename_i hp
      rw [ihp a _ _ hp, Option.bind_some]
      exact ihf b _ _ h
    · rename_i hp
      rw [ihp a _ _ hp, Option.bind_some]
      exact ihg c _ _ h
    · cases h
  | iter _ _ _ => cases hf
  | insert f ih =>
    cases x with
    | q xs =>
      rw [Form.toV, toV_q, show V.q #[V.s "INSERT", f.toV] = form "INSERT" [f.toV] from rfl,
        Den_insert table reg insertFree]
      exact insO_den (evF f) f.toV (ih hf) xs v h
    | a _ => cases h
    | n _ => cases h

end Core.KernelBasis
