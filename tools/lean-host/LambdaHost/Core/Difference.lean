import LambdaHost.Core.Create
/-
WHAT ONE LIST HOLDS THAT ANOTHER LACKS. exceptF compares each member of the first with every member of the second, which
costs the one's length times the other's. keyedDiffF gives each member of the second its text and orders them once, and
finds each member of the first among them by halving. diffF takes the second way where the first list is long, and both
answer the same (diffF_correct). Closing asks it for what a rule derives that the population lacks (Core.Close:
lacksRF), a write for the facts added that a table lacks (Core.Exact), a check for what is missing (Core.Check).
-/
namespace Core

/-- ⟨A, B⟩, two lists, to the members of A that are not members of B, each found among B's by key (theta:keyed). -/
def keyedDiffF : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter (.comp (.prim "not") (.prim "theta:has_key")))
    (.comp (.prim "distr") (.pair (.sel 1) (.comp (.prim "theta:keyed")
      (.pair (.const (.n 1)) (.comp (.alpha (.pair (.prim "id") (.prim "id"))) (.sel 2)))))))

/-- The difference indexes the whole of each member, so two rows that agree at one role alone stay distinct. -/
theorem keyedDiffF_correct (xs ys : List Obj) (size : ys.length < 2 ^ 62) :
    evF keyedDiffF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  let entry := fun y => Obj.q [y, y]
  obtain ⟨ix, keyed, look⟩ := Keyed.keyed_find (ys.map entry) (by
    intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, _, rfl⟩) (by simpa)
  let pred := Form.comp (.prim "not") (.prim "theta:has_key")
  have hp (x : Obj) : evF pred (.q [x, ix]) = some (tv !(ys.any (Obj.beq x))) := by
    have same : ((ys.map entry).any fun r => Obj.beq (Keyed.headO r) x) = ys.any (Obj.beq x) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.any_map, List.any_eq_true, entry, Keyed.headO, DS.beq_iff]
    unfold pred
    rw [evF_comp, evF_prim, JoinForm.prim_hasKey, (look x).2,
        same, Option.bind_some, evF_prim, prim_not]
  have pairs : ys.mapM (evF (.pair (.prim "id") (.prim "id"))) = some (ys.map entry) :=
    mapM_some _ _ _ (by intros; rfl)
  have first : evF (.sel 1) (.q [.q xs, .q ys]) = some (.q xs) := rfl
  have second : evF (.sel 2) (.q [.q xs, .q ys]) = some (.q ys) := rfl
  unfold pred at hp
  simp only [keyedDiffF, first, Option.bind_some, evF_comp, evF_pair, evF_const, second,
    evF_alpha, pairs, Option.map_some, evF_prim, Agg.prim_keyedP, keyed, prim_distr]
  rw [evF_filter _ _ (by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      rw [hp]
      rfl), Option.bind_some, evF_alpha, List.filter_map, List.mapM_map]
  rw [mapM_some (evF (.sel 1) ∘ fun x => Obj.q [x, ix]) id]
  · simp only [List.map_id, except, Option.map_some]
    congr 2
    exact List.filter_congr fun x _ => by simp only [Function.comp, hp, holds_tv]
  · intro x _
    rfl

/-- The most members of A that are each compared with every member of B. An index sorts B for whatever is asked of it,
some hundreds of comparisons for each of B's members. -/
def scanMembers : Nat := 256

/-- ⟨A, B⟩ to the members of A that are not members of B: by key (keyedDiffF) where A has many members and B fewer than
theta:keyed numbers, and by comparing each with B's otherwise (exceptF). -/
def diffF : Form :=
  .cond (Compare.andF (Compare.gtF (.comp (.prim "length") (.sel 1)) (.const (.n scanMembers)))
    (Compare.gtF (.const (.n (2 ^ 62))) (.comp (.prim "length") (.sel 2)))) keyedDiffF exceptF

theorem diffF_correct (xs ys : List Obj) : evF diffF (.q [.q xs, .q ys]) = some (.q (except xs ys)) := by
  have hlen (zs : List Obj) : prim "length" (.q zs) = some (.n zs.length) := rfl
  have hfit : evF (Compare.andF (Compare.gtF (.comp (.prim "length") (.sel 1)) (.const (.n scanMembers)))
      (Compare.gtF (.const (.n (2 ^ 62))) (.comp (.prim "length") (.sel 2)))) (.q [.q xs, .q ys]) =
      some (tv (decide (xs.length > scanMembers) && decide (ys.length < 2 ^ 62))) := by
    refine Compare.evF_andF ?_ ?_ <;>
      simp [Compare.gtF, evF_comp, evF_pair, evF_const, evF_prim, evF_sel, hlen, prim_gt_n]
  rw [diffF, Compare.evF_cond_tv hfit]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact keyedDiffF_correct xs ys h.2
  · exact exceptF_correct xs ys

end Core
