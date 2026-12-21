import LambdaHost.Core.GuardPlan

/- Reverse lookup for an event whose guard decision changes. A removed
attachment names its own transition. For the other two cases it suffices
to inspect the attachments and references live after the change. -/
namespace Core.Serve.Guard

/-- A change of membership. Order and duplicate copies are immaterial. -/
def Changed (P Q : List Fact) (f : Fact) : Prop :=
  (f ∈ P ∧ f ∉ Q) ∨ (f ∈ Q ∧ f ∉ P)

def DeclarationChange (P Q : List Fact) (tr : String) : Prop :=
  (∃ g, Changed P Q (attaches, [g, tr])) ∨
    ∃ g, (attaches, [g, tr]) ∈ Q ∧ ∃ k, Changed P Q (references, [g, k])

/-- The first player of a changed witness can be in any event role.
A reference to the event's own type needs no stored witness. -/
def WitnessChange (P Q : List Fact) (tr : String) (event : Fact) : Prop :=
  ∃ g, (attaches, [g, tr]) ∈ Q ∧ ∃ w, Changed P Q w ∧
    (references, [g, w.1]) ∈ Q ∧ w.1 ≠ event.1 ∧ ∃ x ∈ event.2, w.2.head? = some x

theorem permits_iff (P : List Fact) (tr : String) (event : Fact) :
    permits P tr event = true ↔
      ∀ g, (attaches, [g, tr]) ∈ P → (∃ k, (references, [g, k]) ∈ P) ∧
        ∀ k, (references, [g, k]) ∈ P → Supported event P k := by
  rw [permits, holds_iff, ← groups_all]
  constructor
  · rintro ⟨hp, hq⟩ ks hk
    exact ⟨hp ks hk, fun k h => hq k (List.mem_flatten.mpr ⟨ks, hk, h⟩)⟩
  · intro h
    refine ⟨fun ks hk => (h ks hk).1, fun k hk => ?_⟩
    obtain ⟨ks, hks, hm⟩ := List.mem_flatten.mp hk
    exact (h ks hks).2 k hm

/-- Locality only requires agreement on witness existence for the
referenced types and event players. -/
theorem permits_congr {P Q : List Fact} {tr : String} {event : Fact}
    (attachments : ∀ g, (attaches, [g, tr]) ∈ P ↔ (attaches, [g, tr]) ∈ Q)
    (refs : ∀ g, (attaches, [g, tr]) ∈ Q →
      ∀ k, (references, [g, k]) ∈ P ↔ (references, [g, k]) ∈ Q)
    (support : ∀ g, (attaches, [g, tr]) ∈ Q → ∀ k, (references, [g, k]) ∈ Q →
      k ≠ event.1 → ∀ x ∈ event.2, Witness P k x ↔ Witness Q k x) :
    permits P tr event = permits Q tr event := by
  apply Bool.eq_iff_iff.mpr
  rw [permits_iff, permits_iff]
  apply forall_congr'
  intro g
  rw [attachments]
  apply forall_congr'
  intro hg
  simp only [refs g hg]
  apply and_congr_right
  intro _
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  by_cases he : k = event.1
  · exact iff_of_true (.inl he) (.inl he)
  exact or_congr_right (exists_congr fun x => and_congr_right (support g hg k hk he x))

private theorem unchanged {P Q : List Fact} {f : Fact} (h : ¬ Changed P Q f) : f ∈ P ↔ f ∈ Q :=
  ⟨fun hp => Classical.byContradiction fun hn => h (.inl ⟨hp, hn⟩),
   fun hq => Classical.byContradiction fun hn => h (.inr ⟨hq, hn⟩)⟩

theorem impact {P Q : List Fact} {tr : String} {event : Fact}
    (h : permits P tr event ≠ permits Q tr event) :
    DeclarationChange P Q tr ∨ WitnessChange P Q tr event := by
  apply Classical.byContradiction
  intro hn
  apply h
  refine permits_congr (fun g => unchanged fun ha => hn (.inl (.inl ⟨g, ha⟩)))
    (fun g hg k => unchanged fun hr => hn (.inl (.inr ⟨g, hg, k, hr⟩))) ?_
  intro g hg k hk he x hx
  have eq : ∀ w : Fact, w.1 = k → w.2.head? = some x → (w ∈ P ↔ w ∈ Q) := by
    intro w hw hwx
    apply unchanged
    intro delta
    exact hn (.inr ⟨g, hg, w, delta, hw ▸ hk, hw ▸ he, x, hx, hwx⟩)
  constructor
  · rintro ⟨w, hw, hwk, hwx⟩
    exact ⟨w, (eq w hwk hwx).mp hw, hwk, hwx⟩
  · rintro ⟨w, hw, hwk, hwx⟩
    exact ⟨w, (eq w hwk hwx).mpr hw, hwk, hwx⟩

theorem permits_perm {P Q : List Fact} (h : P.Perm Q) (tr : String) (event : Fact) :
    permits P tr event = permits Q tr event := by
  apply Bool.eq_iff_iff.mpr
  simp only [permits_iff, Supported, Witness, h.mem_iff]

/-- The reverse event read probes every one-based role position given
by the mapped arity. This includes repeated players and non-subject roles. -/
theorem reverse_role (event : Fact) (x : String) {arity : Nat} (ha : event.2.length = arity) :
    x ∈ event.2 ↔ ∃ role ∈ (List.range arity).map (· + 1), event.2[role - 1]? = some x := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have bound := (List.getElem?_eq_some_iff.mp hi).1
    rw [ha] at bound
    exact ⟨i + 1, List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩, hi⟩
  · rintro ⟨i, _, hi⟩
    exact List.mem_iff_getElem?.mpr ⟨_, hi⟩

/-- A difference in the events that qualify for a transition comes from
an event insertion or withdrawal, a declaration edit, or a witness change. -/
theorem qualifying_impact {P Q : List Fact} {tr k : String} {event : Fact}
    (delta : Changed ((sliceOf P k).filter (permits P tr))
      ((sliceOf Q k).filter (permits Q tr)) event) :
    Changed P Q event ∨ DeclarationChange P Q tr ∨ WitnessChange P Q tr event := by
  by_cases he : Changed P Q event
  · exact .inl he
  refine .inr (impact ?_)
  intro hf
  have hx := unchanged he
  simp only [Changed, List.mem_filter, sliceOf, hf, hx, and_not_self, or_self] at delta

structure ImpactCorrect : Prop where
  decision : ∀ {P Q tr event}, permits P tr event ≠ permits Q tr event →
    DeclarationChange P Q tr ∨ WitnessChange P Q tr event
  qualified : ∀ {P Q tr k event}, Changed ((sliceOf P k).filter (permits P tr))
    ((sliceOf Q k).filter (permits Q tr)) event →
    Changed P Q event ∨ DeclarationChange P Q tr ∨ WitnessChange P Q tr event
  role : ∀ event : Fact, ∀ x {arity : Nat}, event.2.length = arity →
    (x ∈ event.2 ↔ ∃ role ∈ (List.range arity).map (· + 1), event.2[role - 1]? = some x)
  perm : ∀ {P Q : List Fact}, P.Perm Q → ∀ tr e, permits P tr e = permits Q tr e

theorem impactCorrect : ImpactCorrect :=
  ⟨impact, qualifying_impact, reverse_role, permits_perm⟩

end Core.Serve.Guard
