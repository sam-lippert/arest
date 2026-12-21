import LambdaHost.Core.CellBounds

/-! The history lookup is separate from the loader for impacted cells.
These bounds count role probes even when a subject is repeated in
different roles. They do not impose a limit on a probe's fanout. -/
namespace Core.Serve

private def AtMost (f : Form) (x : Obj) (n : Nat) : Prop :=
  ∀ y, evF f x = some y → ∃ ys, y = .q ys ∧ ys.length ≤ n

private theorem cat_bound (fs : List Form) (x : Obj) (n : Nat)
    (h : ∀ f ∈ fs, AtMost f x n) :
    AtMost (catF fs) x (fs.length * n) := by
  induction fs with
  | nil =>
    intro y hy
    change some (Obj.q []) = some y at hy
    exact ⟨[], (Option.some.inj hy).symm, Nat.zero_le _⟩
  | cons f fs ih =>
    intro y hy
    rw [catF, evF_comp, evF_pair] at hy
    cases hf : evF f x with
    | none => simp [hf] at hy
    | some a =>
      obtain ⟨as', rfl, ha⟩ := h f (by simp) _ hf
      cases hg : evF (catF fs) x with
      | none => simp [hf, hg] at hy
      | some b =>
        obtain ⟨bs, rfl, hb⟩ := ih (fun g hg' => h g (List.mem_cons_of_mem _ hg')) _ hg
        rw [hf, Option.bind_some, hg, Option.bind_some, Option.bind_some, evF_prim, prim_concat2] at hy
        refine ⟨_, (Option.some.inj hy).symm, ?_⟩
        rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ n]
        exact Nat.add_le_add ha hb

private theorem trigger_column (k : String) (i : Nat) (C : List Fact) :
    AtMost (.comp (.alpha (.sel (i+1))) (typeF k)) (popObj C) C.length := by
  intro y h
  rw [evF_comp, typeF_correct, Option.bind_some, popObj, evF_alpha] at h
  cases hx : ((sliceOf C k).map Fact.obj).mapM (evF (.sel (i+1))) with
  | none => simp [hx] at h
  | some ys =>
    rw [hx, Option.map_some] at h
    refine ⟨ys, (Option.some.inj h).symm, ?_⟩
    rw [← mapM_length _ _ _ hx, List.length_map]
    exact List.length_filter_le _ _

private theorem member_column (k : String) (pred : Form) (C : List Fact) :
    AtMost (.comp (.alpha (.sel 2)) (.comp (.filter pred) (typeF k))) (popObj C) C.length := by
  intro y h
  rw [evF_comp, evF_comp, typeF_correct, Option.bind_some] at h
  let xs := (sliceOf C k).map Fact.obj
  change evF (.comp (.alpha (.sel 2)) (.filter pred)) (.q xs) = some y at h
  have hl : xs.length ≤ C.length := by
    rw [show xs = (sliceOf C k).map Fact.obj from rfl, List.length_map]
    exact List.length_filter_le _ _
  suffices ∃ ys, y = Obj.q ys by
    obtain ⟨ys, rfl⟩ := this
    exact ⟨ys, rfl, Nat.le_trans (CellRead.filter_project_length 2 pred xs ys h) hl⟩
  rw [evF_comp, evF_filter_def] at h
  cases hx : xs.mapM (evF pred) with
  | none => simp [hx] at h
  | some flags =>
    rw [hx, Option.map_some, Option.bind_some, evF_alpha] at h
    cases hm : (((xs.zip flags).filter fun yb => holds (some yb.2)).map Prod.fst).mapM (evF (.sel 2)) with
    | none => simp [hm] at h
    | some ys =>
      rw [hm, Option.map_some] at h
      exact ⟨_, (Option.some.inj h).symm⟩

/-- The instance-of column and each declared trigger role can contribute
at most one player per filed fact. Deduplication only reduces that count. -/
theorem subjects_bound {A : App} {C : List Fact} {y : Obj}
    (h : evF (subjectsF A) (popObj C) = some y) :
    ∃ ids, y = Obj.q ids ∧ ids.length ≤ (1 + (triggers A).length) * C.length := by
  let types := (A.ms.map (·.ty)).eraseDups
  let pred := Form.comp (.prim "member") (.pair (.sel 3) (.const (atoms types)))
  let fs := Form.comp (.alpha (.sel 2)) (.comp (.filter pred) (typeF A.ik)) ::
    (triggers A).map fun (k, i) => Form.comp (.alpha (.sel (i+1))) (typeF k)
  have hf : ∀ f ∈ fs, AtMost f (popObj C) C.length := by
    intro f hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact member_column _ _ _
    obtain ⟨⟨k,i⟩, _, rfl⟩ := List.mem_map.mp ht
    exact trigger_column _ _ _
  change (evF (catF fs) (popObj C)).bind (evF (.prim "dedup")) = some y at h
  cases hg : evF (catF fs) (popObj C) with
  | none => simp [hg] at h
  | some z =>
    obtain ⟨zs, rfl, hz⟩ := cat_bound _ _ _ hf _ hg
    rw [hg, Option.bind_some, evF_prim, prim_dedup] at h
    refine ⟨_, (Option.some.inj h).symm, Nat.le_trans (dedupL_length_le _) ?_⟩
    simpa only [fs, List.length_cons, List.length_map, Nat.add_comm 1] using hz

open CellRead in
/-- The actual probe form pairs the trigger roles with the deduplicated
subjects of the filed additions and withdrawals. -/
theorem historyProbes_eq {A : App} {filed : Form} {x : Obj} {C : List Fact} {ids : List Obj}
    (hf : evF filed x = some (popObj C))
    (hs : evF (subjectsF A) (popObj C) = some (.q ids)) :
    evF (allHistoryProbesF A filed) x =
      some (.q (cross ((triggers A).map roleObj) ids)) := by
  let one := fun r => ids.map fun v => Obj.q [r, v]
  rw [allHistoryProbesF, evF_comp, evF_comp, evF_comp, evF_pair, evF_const,
    Option.bind_some, evF_comp, hf, Option.bind_some, hs, Option.bind_some, Option.bind_some, evF_prim,
    prim_distr, Option.bind_some, evF_alpha, List.mapM_map,
    mapM_some (evF (.prim "distl") ∘ fun y => Obj.q [y, .q ids]) (Obj.q ∘ one) _ (fun r _ => prim_distl r ids),
    Option.map_some, Option.bind_some, evF_prim]
  let roles := (triggers A).map roleObj
  change prim "concat" (.q (roles.map (Obj.q ∘ one))) = some (.q (cross roles ids))
  simpa only [List.map_map, cross, List.flatMap_def] using prim_concat (roles.map one)

theorem allHistoryProbes_bound {A : App} {filed : Form} {x : Obj} {C : List Fact} {qs : List Obj}
    (hf : evF filed x = some (popObj C))
    (hq : evF (allHistoryProbesF A filed) x = some (.q qs)) :
    qs.length ≤ (triggers A).length * ((1 + (triggers A).length) * C.length) := by
  cases hs : evF (subjectsF A) (popObj C) with
  | none => simp [allHistoryProbesF, evF_comp, evF_pair, evF_const, hf, hs] at hq
  | some y =>
    obtain ⟨ids, rfl, h⟩ := subjects_bound hs
    rw [historyProbes_eq hf hs] at hq
    rw [← Obj.q.inj (Option.some.inj hq), CellRead.cross_length, List.length_map]
    exact Nat.mul_le_mul_left _ h

open CellRead

/-- Whether one of this subject's machine memberships consumes this
trigger role. A shared identifier does not collapse its type names. -/
def historyMatch (ik : String) (ms : List Machine) (r : Role) (x : String) (P : List Fact) : Bool :=
  ms.any fun m => decide (r ∈ m.steps.map fun s => (s.k, s.pos)) && decide ((ik,[x,m.ty]) ∈ P)

theorem historyMatch_correct (ik : String) (ms : List Machine) (r : Role) (x : String) (P : List Fact) :
    evF (historyMatchF ik ms) (.q [.q [roleObj r, .a x], popObj P]) =
      some (tv (historyMatch ik ms r x P)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    let pairs := m.steps.map fun s => (s.k, s.pos)
    let input := Obj.q [.q [roleObj r, .a x], popObj P]
    let roles := m.steps.map fun s => Obj.q [.a s.k, .n s.pos]
    let trigger := Form.comp (.prim "member") (.pair (.comp (.sel 1) (.sel 1)) (.const (.q roles)))
    let fact := listF [.const (.a ik), .comp (.sel 2) (.sel 1), .const (.a m.ty)]
    let member := Form.comp (.prim "member") (.pair fact (.sel 2))
    have ht : evF trigger input = some (tv (decide (r ∈ pairs))) := by
      change prim "member" (.q [roleObj r, .q roles]) = _
      have eq : roles = pairs.map roleObj := by simp [roles, pairs, roleObj, Function.comp_def]
      rw [eq, prim_member, any_beq_emb roleObj]
      intro a b
      apply Bool.eq_iff_iff.mpr
      simp [DS.beq_iff, roleObj, Prod.ext_iff]
    have hm : evF member input = some (tv (decide ((ik,[x,m.ty]) ∈ P))) := by
      change prim "member" (.q [(Fact.obj (ik,[x,m.ty])), popObj P]) = _
      rw [popObj, prim_member, any_beq_emb _ obj_beq_eq]
      by_cases h : (ik,[x,m.ty]) ∈ P <;> simp [h]
    have both : evF (.cond trigger member (.const F)) input =
        some (tv (decide (r ∈ pairs) && decide ((ik,[x,m.ty]) ∈ P))) := by
      rw [Compare.evF_cond_tv ht]
      split <;> simp_all only [Bool.true_and, Bool.false_and, Bool.not_eq_true, evF_const]
      rfl
    rw [historyMatchF, Compare.evF_cond_tv both, ih, evF_const]
    unfold historyMatch
    rw [List.any_cons]
    generalize (decide (r ∈ pairs) && decide ((ik,[x,m.ty]) ∈ P)) = b
    cases b <;> rfl

/-- Filtering full history probes can only decrease the number of
database lookups. The full bound also covers absent evidence. -/
theorem historyProbes_bound {A : App} {filed : Form} {old : Option Form}
    {x : Obj} {C : List Fact} {qs : List Obj}
    (hf : evF filed x = some (popObj C))
    (hq : evF (historyProbesF A filed old) x = some (.q qs)) :
    qs.length ≤ (triggers A).length * ((1 + (triggers A).length) * C.length) := by
  cases old with
  | none => exact allHistoryProbes_bound hf hq
  | some prior =>
    simp only [historyProbesF] at hq
    split at hq
    · exact allHistoryProbes_bound hf hq
    cases hs : evF (subjectsF A) (popObj C) with
    | none =>
      simp only [evF_comp, evF_pair, allHistoryProbesF, evF_const, hf, hs, Option.bind_some, Option.bind_none] at hq
      cases hq
    | some y =>
      obtain ⟨ids, rfl, h⟩ := subjects_bound hs
      rw [evF_comp, evF_comp, evF_comp, evF_pair, historyProbes_eq hf hs, Option.bind_some] at hq
      generalize evF _ x = answer at hq
      cases answer with
      | none => simp at hq
      | some evidence =>
        rw [Option.bind_some, Option.bind_some, evF_prim, prim_distr, Option.bind_some] at hq
        have le := filter_project_length 1 (historyMatchF A.ik A.ms)
          ((cross ((triggers A).map roleObj) ids).map fun p => Obj.q [p,evidence]) qs hq
        rw [List.length_map, cross_length, List.length_map] at le
        exact Nat.le_trans le (Nat.mul_le_mul_left _ h)

end Core.Serve
