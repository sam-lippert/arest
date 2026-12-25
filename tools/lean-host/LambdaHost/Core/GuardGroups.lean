import LambdaHost.Core.Local

/- The two guard relations are ordinary populations. Read from a transition
back to each guard, then from that guard to all the fact types it references.
Keep a group even when its guard names no fact type. -/
namespace Core.Serve.Guard

def attaches : String := "GuardGuardsTransition"
def references : String := "GuardReferencesFactType"

def other (rev : Bool) (x : String) : List String → List String
  | [a, b] => if (if rev then b else a) == x then [if rev then a else b] else []
  | _ => []

theorem other_one (rev : Bool) (x : String) (r : List String) : (other rev x r).length ≤ 1 := by
  unfold other
  split
  · cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split
    all_goals first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  · exact Nat.zero_le 1

def groups (P : List Fact) (tr : String) : List (List String) :=
  ((ofType P attaches).flatMap (other true tr)).map fun g =>
    (ofType P references).flatMap (other false g)

/-- Over ⟨row, value⟩, navigate one binary fact in the requested direction. -/
private def otherF (rev : Bool) : Form :=
  let binary := Form.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 1)) (.const (.n 2)))
  let test := Form.comp (.prim "eq") (.pair (.comp (.sel (if rev then 2 else 1)) (.sel 1)) (.sel 2))
  let value := Form.comp (.sel (if rev then 1 else 2)) (.sel 1)
  .cond binary (.cond test (listF [value]) (.const (.q []))) (.const (.q []))

private def targetsF (rev : Bool) : Form :=
  .comp (.prim "concat") (.comp (.alpha (otherF rev)) (.prim "distr"))

/-- ⟨declaration facts, transition⟩ to one list of keys per attached guard. -/
def groupsF : Form :=
  let guards := Form.comp (targetsF true) (.pair (.comp (rowsF attaches) (.sel 1)) (.sel 2))
  .comp (.alpha (targetsF false)) (.comp (.prim "distl") (.pair (.comp (rowsF references) (.sel 1)) guards))

private theorem otherF_correct (rev : Bool) (x : String) (r : List String) :
    evF (otherF rev) (.q [row r, .a x]) = some (atoms (other rev x r)) := by
  have binary : evF (.comp (.prim "eq") (.pair (.comp (.prim "length") (.sel 1)) (.const (.n 2))))
      (.q [row r, .a x]) = some (tv (r.length == 2)) := by
    simp only [row, evF_comp, evF_pair, evF_const, evF_sel, Nat.sub_self, List.getElem?_cons_zero,
      Option.bind_some, evF_prim, prim_length, prim_eq, List.length_map]
    rfl
  by_cases h : r.length = 2
  · rw [h] at binary
    rw [otherF, evF_cond_T _ _ _ _ binary]
    obtain _|⟨a, _|⟨b, _|⟨c, cs⟩⟩⟩ := r <;> simp at h
    have he : evF (.comp (.prim "eq") (.pair (.comp (.sel (if rev then 2 else 1)) (.sel 1)) (.sel 2)))
        (.q [row [a,b], .a x]) = some (tv ((if rev then b else a) == x)) := by cases rev <;> rfl
    rw [other]
    cases hb : ((if rev then b else a) == x) with
    | true =>
      rw [hb] at he
      rw [evF_cond_T _ _ _ _ he]
      cases rev <;> rfl
    | false =>
      rw [hb] at he
      rw [evF_cond_F _ _ _ _ he]
      rfl
  · rw [beq_eq_false_iff_ne.mpr h] at binary
    rw [otherF, evF_cond_F _ _ _ _ binary, evF_const]
    have ho : other rev x r = [] := by
      unfold other
      split
      · simp at h
      · rfl
    rw [ho]
    rfl

private theorem targetsF_correct (rev : Bool) (x : String) (rs : List (List String)) :
    evF (targetsF rev) (.q [.q (rs.map row), .a x]) = some (atoms (rs.flatMap (other rev x))) := by
  rw [targetsF, evF_comp, evF_comp, evF_prim, prim_distr, Option.bind_some, evF_alpha, List.map_map, Function.comp_def,
    mapM_map_some _ _ (fun r => atoms (other rev x r)) rs (fun r _ => otherF_correct _ _ _),
    Option.map_some, Option.bind_some, evF_prim]
  simp only [atoms, List.map_flatMap]
  exact prim_concat_map (fun r => (other rev x r).map Obj.a) rs

theorem groupsF_correct (P : List Fact) (tr : String) :
    evF groupsF (.q [popObj P, .a tr]) = some (.q ((groups P tr).map atoms)) := by
  simp only [groupsF, evF_comp, evF_pair, evF_sel, Nat.sub_self, Nat.add_one_sub_one, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.bind_some, rows_correct, targetsF_correct]
  rw [atoms, evF_prim, prim_distl, Option.bind_some, evF_alpha, List.map_map, Function.comp_def,
    mapM_map_some _ _ (fun g => atoms ((ofType P references).flatMap (other false g))) _
      (fun g _ => targetsF_correct _ _ _), Option.map_some, groups, List.map_map]
  rfl

private theorem mem_targets (P : List Fact) (ft : String) (rev : Bool) (x y : String) :
    y ∈ (ofType P ft).flatMap (other rev x) ↔ (ft, if rev then [y, x] else [x, y]) ∈ P := by
  rw [List.mem_flatMap, ← mem_ofType]
  constructor
  · rintro ⟨r, hr, hy⟩
    unfold other at hy
    split at hy
    · rename_i a b
      cases rev <;> simp [List.mem_ite_nil_right] at hy
      all_goals obtain ⟨rfl, rfl⟩ := hy; exact hr
    · contradiction
  · intro h
    refine ⟨_, h, ?_⟩
    cases rev <;> simp [other]

/-- Each attached guard must have a witness for its declaration and every
referenced fact type must pass the test. Other guards have no bearing on it. -/
theorem groups_all (P : List Fact) (tr : String) (test : String → Prop) :
    (∀ ks ∈ groups P tr, ks ≠ [] ∧ ∀ k ∈ ks, test k) ↔
      ∀ g, (attaches, [g, tr]) ∈ P → (∃ k, (references, [g, k]) ∈ P) ∧
        ∀ k, (references, [g, k]) ∈ P → test k := by
  simp only [groups, List.forall_mem_map, ne_eq, List.eq_nil_iff_forall_not_mem, mem_targets, Bool.false_eq_true,
    ite_false, ite_true]
  simp

/-- Reordering declarations only reorders groups and their member keys. -/
theorem groups_perm {P Q : List Fact} (h : P.Perm Q) (tr : String) (test : List String → Bool)
    (hinv : ∀ xs ys : List String, xs.Perm ys → test xs = test ys) :
    (groups P tr).all test = (groups Q tr).all test := by
  have rows (ft : String) : (ofType P ft).Perm (ofType Q ft) :=
    (h.filter _).map _
  have guards := (rows attaches).flatMap_right (other true tr)
  have same (g : String) :
      test ((ofType P references).flatMap (other false g)) =
        test ((ofType Q references).flatMap (other false g)) :=
    hinv _ _ ((rows references).flatMap_right (other false g))
  simp only [groups, List.all_map, Function.comp_def, same]
  exact guards.all_eq

/-- Rebuilding from a projection that retains the two declaration relations
retains every guard group, in the same order. -/
theorem groups_filter (P : List Fact) (tr : String) (p : Fact → Bool)
    (h : ∀ f ∈ P, f.1 = attaches ∨ f.1 = references → p f = true) :
    groups (P.filter p) tr = groups P tr := by
  have same (ft : String) (ht : ft = attaches ∨ ft = references) :
      ofType (P.filter p) ft = ofType P ft := by
    simp only [ofType, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro f hf
    by_cases he : f.1 = ft
    · rw [h f hf (he ▸ ht)]
      simp
    · simp [he]
  simp only [groups, same attaches (.inl rfl), same references (.inr rfl)]

structure GroupsCorrect : Prop where
  emitted : ∀ P tr, evF groupsF (.q [popObj P, .a tr]) = some (.q ((groups P tr).map atoms))
  declared : ∀ P tr (test : String → Prop),
    (∀ ks ∈ groups P tr, ks ≠ [] ∧ ∀ k ∈ ks, test k) ↔
      ∀ g, (attaches, [g, tr]) ∈ P → (∃ k, (references, [g, k]) ∈ P) ∧
        ∀ k, (references, [g, k]) ∈ P → test k
  perm : ∀ P Q : List Fact, P.Perm Q → ∀ tr (test : List String → Bool),
    (∀ xs ys : List String, xs.Perm ys → test xs = test ys) →
    (groups P tr).all test = (groups Q tr).all test
  replay : ∀ (P : List Fact) tr (p : Fact → Bool), (∀ f ∈ P, f.1 = attaches ∨ f.1 = references → p f = true) →
    groups (P.filter p) tr = groups P tr

theorem groupsCorrect : GroupsCorrect where
  emitted := groupsF_correct
  declared := groups_all
  perm := fun _ _ h => groups_perm h
  replay := groups_filter

end Core.Serve.Guard
