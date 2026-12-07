import LambdaHost.Core.UCv
/-
A UNIQUENESS CONSTRAINT OVER ITS FACT TYPE'S RELATION. The store holds each fact type as its own relation, as Codd
holds an n-ary relation, so a check of the constraint reads that relation and not the whole population: no filter by
fact type and no tl per fact (rows_cost's 3 + 5|P| + N). A key of one role is that role's value itself, one selector,
not a sequence of one built by apndl. So

  compileUCr [k] = eq ∘ [length ∘ dedup ∘ α (k+1), length] ∘ dedup
  compileUCr ks  = eq ∘ [length ∘ dedup ∘ α key, length] ∘ dedup

compileUCr_correct says it answers exactly whether compileUC answers no pair; compileUCr_cost says it takes 11 + M
applications for a key of one role and 11 + (1 + 4k)M for k roles, M the relation's facts without repeats, besides its
two dedups and lengths. Its key form (keyForm) is also what a write's check reads its key with (UCInc.lean), and
keyIndex_eq says the key index a store keeps for the relation is exactly that form applied to each of its facts.
-/
namespace Core

/-! ## Atoms without repeats -/

theorem any_beq_atoms (s : String) : ∀ L : List String, (L.map Obj.a).any (Obj.beq (.a s)) = decide (s ∈ L)
  | [] => rfl
  | t :: L => by
    simp only [List.map_cons, List.any_cons, beq_atoms, any_beq_atoms s L, List.mem_cons]
    by_cases h : s = t <;> simp [h]

theorem dedupL_atoms : ∀ L : List String, dedupL (L.map Obj.a) = (ddS L).map Obj.a
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, dedupL, any_beq_atoms, ddS]
    by_cases h : x ∈ xs
    · simp [h, dedupL_atoms xs]
    · simp [h, dedupL_atoms xs]

/-- The value at a position (counted from 0). -/
def valAt (k : Nat) (x : List String) : String := x[k]?.getD ""

theorem injOn_valAt (k : Nat) (R : List (List String)) : InjOn (valAt k) R ↔ InjOn (key [k]) R := by
  simp [InjOn, key, valAt]

/-! ## The verdict over a relation -/

/-- A relation as the object a host reads: the sequence of its facts. -/
def relObj (R : List (List String)) : Obj := .q (R.map row)

/-- Whether a key form tells apart the relation's facts without repeats. -/
def verdictF (kf : Form) : Form :=
  .comp (.comp (.prim "eq") (.pair (.comp (.prim "length") (.comp (.prim "dedup") (.alpha kf))) (.prim "length")))
    (.prim "dedup")

/-- The form taking a fact's key: a key of one role is that role's value, one selector; a key of more roles the
sequence of their values. -/
def keyForm : List Nat → Form
  | [k] => .sel (k + 1)
  | ks => keyF ks

/-- The compiled uniqueness constraint over its fact type's relation. -/
def compileUCr (ks : List Nat) : Form := verdictF (keyForm ks)

/-- A relation's key index, in the shape keyForm answers: atoms for a key of one role, sequences for more. -/
def keyIndex : List Nat → List (List String) → Obj
  | [k], R => .q ((R.map (valAt k)).map Obj.a)
  | ks, R => .q ((R.map (key ks)).map row)

/-- A function answering for every element of a mapped list answers for the list. -/
theorem mapM_map_some {α β γ : Type} (f : β → Option γ) (g : α → β) (r : α → γ) :
    ∀ L : List α, (∀ x ∈ L, f (g x) = some (r x)) → (L.map g).mapM f = some (L.map r)
  | [], _ => rfl
  | x :: L, h => by
    simp only [List.map_cons, List.mapM_cons, h x (by simp),
      mapM_map_some f g r L (fun y hy => h y (by simp [hy]))]
    rfl

theorem sel_val (k : Nat) (x : List String) (hk : k < x.length) :
    evF (.sel (k + 1)) (row x) = some (.a (valAt k x)) := by
  simp [row, evF_sel, valAt, List.getElem?_eq_getElem hk]

theorem sel_val_cost (k : Nat) (x : List String) (hk : k < x.length) :
    evC (.sel (k + 1)) (row x) = some (.a (valAt k x), 1) := by
  simp [row, evC_sel, valAt, List.getElem?_eq_getElem hk]

/-- The key index is the key form applied to each fact of the relation: one index serves the verdict and every
write's check. -/
theorem keyIndex_eq (ks : List Nat) (R : List (List String)) (h : ∀ r ∈ R, ∀ k ∈ ks, k < r.length) :
    evF (.alpha (keyForm ks)) (relObj R) = some (keyIndex ks R) := by
  have gen : evF (.alpha (keyF ks)) (relObj R) = some (.q ((R.map (key ks)).map row)) := by
    rw [relObj, evF_alpha, mapM_some _ (fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?)))]
    · simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
    · intro o ho
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
      rw [keyF_correct x ks (h x hx)]
      simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  match ks, h, gen with
  | [k], h, _ =>
    show evF (.alpha (.sel (k + 1))) (relObj R) = some (.q ((R.map (valAt k)).map Obj.a))
    rw [relObj, evF_alpha, mapM_map_some _ row (fun x => Obj.a (valAt k x)) R
      (fun x hx => sel_val k x (h x hx k (by simp)))]
    simp [Function.comp_def]
  | [], _, g => exact g
  | _ :: _ :: _, _, g => exact g

theorem verdict_keyF (ks : List Nat) (R : List (List String)) (h : ∀ r ∈ R, ∀ k ∈ ks, k < r.length) :
    evF (verdictF (keyF ks)) (relObj R) =
      some (tv ((ddS ((ddS R).map (key ks))).length == (ddS R).length)) := by
  have hm : ((ddS R).map row).mapM (evF (keyF ks)) =
      some (((ddS R).map row).map fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?))) := by
    apply mapM_some
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    rw [keyF_correct x ks (h x (mem_ddS.mp hx))]
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  have hrow : (((ddS R).map row).map fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?))) =
      ((ddS R).map (key ks)).map row := by
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  rw [verdictF, relObj, evF_comp, evF_prim, prim_dedup, dedupL_rows, Option.bind_some, evF_comp, evF_pair, evF_comp,
    evF_comp, evF_alpha, hm, hrow, Option.map_some, Option.bind_some, evF_prim, prim_dedup, dedupL_rows,
    Option.bind_some, evF_prim, prim_length, Option.bind_some, evF_prim, prim_length, Option.bind_some,
    Option.bind_some, evF_prim, prim_eq]
  simp only [List.length_map, Obj.beq]

theorem verdict_sel (k : Nat) (R : List (List String)) (h : ∀ r ∈ R, k < r.length) :
    evF (verdictF (.sel (k + 1))) (relObj R) =
      some (tv ((ddS ((ddS R).map (valAt k))).length == (ddS R).length)) := by
  let gk : Obj → Obj := fun o => match o with | .q xs => xs[k]?.getD (.a "") | o => o
  have hm' : ((ddS R).map row).mapM (evF (.sel (k + 1))) = some (((ddS R).map row).map gk) := by
    apply mapM_some
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    have hk := h x (mem_ddS.mp hx)
    simp [gk, row, evF_sel, List.getElem?_eq_getElem hk]
  have hm : ((ddS R).map row).mapM (evF (.sel (k + 1))) =
      some (((ddS R).map (valAt k)).map Obj.a) := by
    rw [hm', List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hk := h x (mem_ddS.mp hx)
    simp [gk, row, valAt, List.getElem?_eq_getElem hk]
  rw [verdictF, relObj, evF_comp, evF_prim, prim_dedup, dedupL_rows, Option.bind_some, evF_comp, evF_pair, evF_comp,
    evF_comp, evF_alpha, hm, Option.map_some, Option.bind_some, evF_prim, prim_dedup, dedupL_atoms,
    Option.bind_some, evF_prim, prim_length, Option.bind_some, evF_prim, prim_length, Option.bind_some,
    Option.bind_some, evF_prim, prim_eq]
  simp only [List.length_map, Obj.beq]

/-- The verdict over the relation of a fact type answers exactly whether the compiled constraint finds no pair. -/
theorem compileUCr_correct (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) :
    evF (compileUCr ks) (relObj (ofType P ft)) = some (tv (ucSpec P ft ks).isEmpty) := by
  have key_case : evF (verdictF (keyF ks)) (relObj (ofType P ft)) = some (tv (ucSpec P ft ks).isEmpty) := by
    rw [verdict_keyF ks _ h]
    congr 2
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, ddS_map_length _ _ (nodup_ddS _), injOn_ddS, ucSpec_isEmpty P ft ks h]
  match ks, h, key_case with
  | [k], h, _ =>
    show evF (verdictF (.sel (k + 1))) _ = _
    rw [verdict_sel k _ (fun r hr => h r hr k (by simp))]
    congr 2
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, ddS_map_length _ _ (nodup_ddS _), injOn_ddS, injOn_valAt, ucSpec_isEmpty P ft [k] h]
  | [], _, kc => exact kc
  | _ :: _ :: _, _, kc => exact kc

/-! ## Its count -/

/-- A key form's cost per fact. -/
def keyCost : List Nat → Nat
  | [_] => 1
  | ks => 1 + 4 * ks.length

theorem verdict_cost (kf : Form) (c : Nat) (g : Obj → Obj) (R : List (List String))
    (hk : ∀ o ∈ (ddS R).map row, evC kf o = some (g o, c)) :
    (evC (verdictF kf) (relObj R)).map Prod.snd = some (11 + c * (ddS R).length) := by
  have ha := sumC_const (evC kf) g c ((ddS R).map row) hk
  rw [verdictF, relObj, evC_comp, evC_prim, prim_dedup, dedupL_rows]
  simp only [Option.map_some, Option.bind_some, evC_comp, evC_pair, evC_alpha, ha, evC_prim, prim_dedup,
    prim_length, prim_eq, List.length_map]
  congr 1
  omega

/-- The verdict over a relation takes 11 + M applications for a key of one role and 11 + (1 + 4k)M for k roles, M the
relation's facts without repeats, besides its two dedups and lengths. -/
theorem compileUCr_cost (ks : List Nat) (R : List (List String)) (h : ∀ r ∈ R, ∀ k ∈ ks, k < r.length) :
    (evC (compileUCr ks) (relObj R)).map Prod.snd = some (11 + keyCost ks * (ddS R).length) := by
  have key_case : (evC (verdictF (keyF ks)) (relObj R)).map Prod.snd =
      some (11 + (1 + 4 * ks.length) * (ddS R).length) := by
    apply verdict_cost _ _ (fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?)))
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    rw [keyF_cost x ks (h x (mem_ddS.mp hx))]
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  match ks, h, key_case with
  | [k], h, _ =>
    show (evC (verdictF (.sel (k + 1))) _).map Prod.snd = _
    apply verdict_cost _ 1 (fun o => match o with | .q xs => xs[k]?.getD (.a "") | o => o)
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    have hk := h x (mem_ddS.mp hx) k (by simp)
    simp [row, evC_sel, List.getElem?_eq_getElem hk]
  | [], _, kc => exact kc
  | _ :: _ :: _, _, kc => exact kc

end Core
