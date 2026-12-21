import LambdaHost.Core.Exact

namespace Core
open Finiteness

/-- Dependency analysis only. Changes can invalidate a denied leg or alter an
aggregate. Follow every leg when computing the heads to revisit. -/
def impactSchema (S : CSchema) : CSchema :=
  { S with rules := S.lv.map fun r => { r with legs := r.legs.map fun l => { l with neg := false } } }

/-- A changed fact type reaches the head of every rule reading it, in either
polarity. The level rules include a stand-in for every aggregate. -/
theorem impact_closed {S : CSchema} {k f : String} {r : Join.JRule} (hr : r ∈ S.lv)
    (hf : f ∈ joinReads r) (ht : f ∈ chOf (impactSchema S) k) :
    r.head ∈ chOf (impactSchema S) k := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hf
  let q : Join.JRule := { r with legs := r.legs.map fun (p : Join.Leg) => { p with neg := false } }
  have hq : q ∈ (impactSchema S).rules := List.mem_map.mpr ⟨r, hr, rfl⟩
  exact (chOf_ok (impactSchema S) k).2 q hq
    ⟨{ l with neg := false }, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl, ht⟩

theorem joinReads_stand (a : Agg.ARule) : joinReads a.stand = joinReads a.jr := by
  simp only [joinReads, Agg.ARule.stand, List.map_map, Function.comp_def]

theorem impact_aggregate_closed {S : CSchema} {k f : String} {a : Agg.ARule} (ha : a ∈ S.aggs)
    (hf : f ∈ joinReads a.jr) (ht : f ∈ chOf (impactSchema S) k) :
    a.head ∈ chOf (impactSchema S) k :=
  impact_closed (stand_lv ha) (by rwa [joinReads_stand]) ht

/-- Read every producer of a head being revisited. A second producer can
still support a fact that the first one no longer derives. -/
def impactReads (S : CSchema) (heads : List String) : List String :=
  (S.lv.filter fun r => heads.contains r.head).flatMap joinReads

theorem impact_reads {S : CSchema} {heads : List String} {r : Join.JRule}
    (hr : r ∈ S.lv) (hh : r.head ∈ heads) : Sub (joinReads r) (impactReads S heads) := by
  intro f hf
  exact List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hh⟩, hf⟩

/-- Agreement on the selected reads suffices for each original producer.
The derivations still use the original polarity of every leg. -/
theorem impact_derive_same {S : CSchema} {heads : List String} {r : Join.JRule}
    (hr : r ∈ S.rules) (hh : r.head ∈ heads) {P Q : List Fact}
    (h : SameOn (impactReads S heads) P Q) : Same (Join.derive P r) (Join.derive Q r) :=
  derive_sameOn r fun f hf => h f (impact_reads (rule_lv hr) hh f hf)

theorem impact_count_same {S : CSchema} {heads : List String} {a : Agg.ARule}
    (ha : a ∈ S.aggs) (hh : a.head ∈ heads) (hc : a.op = .count) {P Q : List Fact}
    (h : SameOn (impactReads S heads) P Q) : Same (a.derive P) (a.derive Q) := by
  have hr := impact_reads (stand_lv ha) hh
  rw [joinReads_stand] at hr
  exact count_same hc (derive_sameOn a.jr fun f hf => h f (hr f hf))

/-- Any aggregate agrees if its input rows also agree in order. -/
theorem impact_aggregate_eq {S : CSchema} {heads : List String} {a : Agg.ARule}
    (ha : a ∈ S.aggs) (hh : a.head ∈ heads) {P Q : List Fact}
    (h : ∀ f ∈ impactReads S heads, ofType P f = ofType Q f) : a.derive P = a.derive Q := by
  have hr := impact_reads (stand_lv ha) hh
  rw [joinReads_stand] at hr
  exact Agg.derive_congr (Join.derive_congr fun l hl => h l.ft (hr l.ft (List.mem_map_of_mem hl)))

end Core
