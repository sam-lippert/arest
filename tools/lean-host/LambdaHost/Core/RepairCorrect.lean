import LambdaHost.Core.RepairRounds

/-! Correctness of selective reclosure within one stratum. Its inputs
include lower strata and that stratum's aggregate results. Membership is
the observable here. Order and redundant witnesses can differ. -/
namespace Core
open Finiteness

/-- The stored rows outside the set of invalidated predicates. -/
def stableRows (H : List String) (s : List Fact) : List Fact :=
  s.filter fun f => !H.contains f.1

theorem mem_stableRows {H : List String} {s : List Fact} {f : Fact} :
    f ∈ stableRows H s ↔ f ∈ s ∧ f.1 ∉ H := by
  simp [stableRows]

/-- A producer of an unaffected head reads only unaffected predicates,
including its denied legs. -/
private theorem stable_reads {R : List Join.JRule} {H : List String} (hc : Signed.Closed R H)
    {r : Join.JRule} (hr : r ∈ R) (hh : r.head ∉ H) {t : String} (ht : t ∈ joinReads r) :
    t ∉ H := fun hm => hh (hc r hr t ht hm)

private theorem next_population (R : List Join.JRule) : ∀ (k : Nat) (P : List Fact),
    closeN R (k + 1) P = closeN R k P ∨ closeN R (k + 1) P = growSpec R (closeN R k P)
  | 0, P => by simp only [closeN]; split <;> simp
  | k + 1, P => by
    simp only [closeN]
    split
    · exact Or.inl rfl
    · exact next_population R k _

/-- Preserve each unaffected conclusion by induction on its first
possible round. This establishes that cached materializations remain
grounded even if a rule in the stratum is recursive. -/
private theorem stable_sound (R : List Join.JRule) (H : List String)
    (hc : Signed.Closed R H) (hd : Join.DeniedFixed R) (P Q : List Fact)
    (same : Same (stableRows H P) (stableRows H Q)) :
    ∀ k, Sub (stableRows H (closeN R k P)) (closeSpec R Q) := by
  have hq := close_least R Q
  have base : Sub (stableRows H P) (closeSpec R Q) :=
    fun x hx => hq.1 x (mem_stableRows.mp ((same x).mp hx)).1
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    rcases next_population R k P with h | h
    · rw [h]; exact ih
    rw [h]
    intro x hx
    obtain ⟨hx, hu⟩ := mem_stableRows.mp hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x (mem_stableRows.mpr ⟨hx, hu⟩)
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
    have hh : r.head ∉ H := by rwa [← (derive_fst hx).1]
    have read := fun {t} ht => stable_reads hc hr hh (t := t) ht
    have hs : SameOn (joinReads r) (closeN R k P) (stableRows H (closeN R k P)) := by
      intro t ht v
      rw [mem_stableRows]
      exact ⟨fun e => ⟨e, read ht⟩, And.left⟩
    apply hq.2.1 x
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨r, hr, Join.derive_mono_denied ih ?_ x ((derive_sameOn r hs x).mp hx)⟩
    intro l hl hn v hv
    have hm := read (List.mem_map_of_mem hl)
    have hv' := hq.2.2.2 hd r hr l hl hn v hv
    have hp := (same (l.ft, v)).mpr (mem_stableRows.mpr ⟨hv', hm⟩)
    exact mem_stableRows.mpr ⟨sub_closeN R k P _ (mem_stableRows.mp hp).1, hm⟩

/-- The unchanged rows of the materialization are still justified and
already complete with respect to all unaffected inputs. -/
theorem stable_close (R : List Join.JRule) (H : List String)
    (hc : Signed.Closed R H) (hd : Join.DeniedFixed R) (P Q : List Fact)
    (same : Same (stableRows H P) (stableRows H Q)) :
    Same (stableRows H (closeSpec R P)) (stableRows H (closeSpec R Q)) := by
  intro x
  rw [mem_stableRows, mem_stableRows]
  exact ⟨fun hx => ⟨stable_sound R H hc hd P Q same _ x (mem_stableRows.mpr hx), hx.2⟩,
    fun hx => ⟨stable_sound R H hc hd Q P (same_symm same) _ x (mem_stableRows.mpr hx), hx.2⟩⟩

/-- Removing invalidated predicates and replaying all their producers
agrees with recomputing the entire stratum. The cache consists of the
unaffected rows of the old closure. Neither closure is assumed correct
relative to the other. -/
theorem repairStratum_same (R : List Join.JRule) (H : List String)
    (hc : Signed.Closed R H) (hd : Join.DeniedFixed R) (P Q : List Fact)
    (same : Same (stableRows H P) (stableRows H Q)) :
    Same (closeSpec (repairRules H R) (Q ++ stableRows H (closeSpec R P))) (closeSpec R Q) := by
  let D := repairRules H R
  let B := Q ++ stableRows H (closeSpec R P)
  let V := closeSpec D B
  let F := closeSpec R Q
  have preserved := stable_close R H hc hd P Q same
  have hq := close_least R Q
  have hv := close_least D B
  have init : Sub B F := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hq.1 _ hx
    · exact (mem_stableRows.mp ((preserved x).mp hx)).1
  have sub : Sub V F := by
    apply hv.2.2.1 F init
    · intro r hr
      intro l hl hn v h
      exact List.mem_append_left _ (hq.2.2.2 hd r (List.mem_filter.mp hr).1 l hl hn v h)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hx
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
      exact hq.2.1 x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, (List.mem_filter.mp hr).1, hx⟩))
  have retained : ∀ x ∈ F, x.1 ∉ H → x ∈ V := fun x hx ht =>
    hv.1 x (List.mem_append_right _ ((preserved x).mpr (mem_stableRows.mpr ⟨hx, ht⟩)))
  have rev : Sub F V := by
    apply hq.2.2.1 V
    · exact fun x hx => hv.1 x (List.mem_append_left _ hx)
    · exact fun r hr l hl hn v h => hq.2.2.2 hd r hr l hl hn v (sub _ h)
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    by_cases hh : r.head ∈ H
    · have hr' : r ∈ D := List.mem_filter.mpr ⟨hr, List.contains_iff_mem.mpr hh⟩
      exact hv.2.1 x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr', hx⟩))
    · have hs : SameOn (joinReads r) V F :=
        fun t ht v => ⟨sub _, fun h => retained _ h (stable_reads hc hr hh ht)⟩
      have xf := hq.2.1 x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, (derive_sameOn r hs x).mp hx⟩))
      exact retained x xf (by rwa [(derive_fst hx).1])
  exact fun x => ⟨sub x, rev x⟩

/-- Reading the relations named by the generated table suffices for
each selected producer, including alternative supports. Count works
with membership alone. Other aggregates can also depend on order. -/
def RepairSupport (S : CSchema) (roots : List String) (k : String) : Prop :=
  let H := chOf (impactSchema S) k
  let need := look (repairPlan S roots).reads k
  (∀ a ∈ S.aggs, ∀ f ∈ joinReads a.jr, f ∈ H → a.head ∈ H) ∧
  (∀ P Q, SameOn need P Q →
    (∀ r ∈ repairRules H S.rules, Same (Join.derive P r) (Join.derive Q r)) ∧
    (∀ a ∈ repairAggs H S.aggs, a.op = .count → Same (a.derive P) (a.derive Q))) ∧
  (∀ P Q, (∀ f ∈ need, ofType P f = ofType Q f) →
    ∀ a ∈ repairAggs H S.aggs, a.derive P = a.derive Q)

theorem repairSupport (S : CSchema) (roots : List String) (k : String) (hk : k ∈ roots) :
    RepairSupport S roots k := by
  let H := chOf (impactSchema S) k
  have support : Sub (impactReads S H) (look (repairPlan S roots).reads k) := by
    intro f hf
    let need := (H ++ impactReads S H ++ (S.readLists.filter (touch H)).flatten).eraseDups
    refine List.mem_flatMap.mpr ⟨(k,need), List.mem_filter.mpr ⟨?_,by simp⟩, ?_⟩
    · exact List.mem_map.mpr ⟨(k,H), List.mem_map.mpr ⟨k, List.mem_eraseDups.mpr hk, rfl⟩, rfl⟩
    · exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_append_right _ hf))
  refine ⟨fun _ ha _ hf h => impact_aggregate_closed ha hf h, ?_, ?_⟩
  · intro P Q same
    have sub : SameOn (impactReads S H) P Q := fun f hf => same f (support f hf)
    constructor
    · intro r hr
      obtain ⟨hr, hh⟩ := List.mem_filter.mp hr
      exact impact_derive_same hr (List.contains_iff_mem.mp hh) sub
    · intro a ha hc
      obtain ⟨ha, hh⟩ := List.mem_filter.mp ha
      exact impact_count_same ha (List.contains_iff_mem.mp hh) hc sub
  · intro P Q same a ha
    obtain ⟨ha, hh⟩ := List.mem_filter.mp ha
    exact impact_aggregate_eq ha (List.contains_iff_mem.mp hh) (fun f hf => same f (support f hf))

end Core
