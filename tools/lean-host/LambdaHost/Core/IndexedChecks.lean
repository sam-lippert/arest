import LambdaHost.Core.JoinSlice
import LambdaHost.Core.Participation

/-! # A constraint asked by the instance

A mandatory role and a participation are each asked of the store for the instances a change names, by index. Applying
the change to those answers gives exactly the new violations the populations have. -/
namespace Core.IndexedChecks

/-- The indexed reader agrees on every role that names this player.
Rows for any other player, including other positions of this same
relation, need not be present. -/
def AtPlayer (ps : List (String × Nat)) (x : String) (P R : List Fact) : Prop :=
  ∀ p ∈ ps, ∀ row : List String, row[p.2]? = some x → ((p.1, row) ∈ P ↔ (p.1, row) ∈ R)

private theorem sameViolation {P R : List Fact} {ps : List (String × Nat)} {k x : String} {j : Nat}
    (h : AtPlayer ((k, j) :: ps) x P R) :
    x ∈ mcSpec P ps k j ↔ x ∈ mcSpec R ps k j := by
  have role (p : String × Nat) (hp : p ∈ (k, j) :: ps) :
      JoinSlice.Witness P p.1 p.2 x ↔ JoinSlice.Witness R p.1 p.2 x := by
    constructor
    · rintro ⟨r, hr, pos⟩
      exact ⟨r, (h p hp r pos).mp hr, pos⟩
    · rintro ⟨r, hr, pos⟩
      exact ⟨r, (h p hp r pos).mpr hr, pos⟩
  rw [JoinSlice.violation, JoinSlice.violation]
  refine and_congr ?_ (not_congr (role (k, j) (List.mem_cons_self ..)))
  constructor
  · rintro ⟨p, hp, w⟩
    exact ⟨p, hp, (role p (List.mem_cons_of_mem _ hp)).mp w⟩
  · rintro ⟨p, hp, w⟩
    exact ⟨p, hp, (role p (List.mem_cons_of_mem _ hp)).mpr w⟩

/-- Candidates of mandatoryDeltaF. The revised slice can discharge a
player with positive evidence. An absent witness still needs a lookup. -/
def candidate (ps : List (String × Nat)) (k : String) (j : Nat)
    (added lost model : List Fact) (x : String) : Prop :=
  (JoinSlice.Plays added ps x ∨ JoinSlice.Witness lost k j x) ∧ ¬ JoinSlice.Witness model k j x

/-- Applying the same signed delta to the addressed replies gives exactly
the new offending players, including when the old store already had
violations or a player has several witnesses. -/
theorem indexedMandatory (ps : List (String × Nat)) (k : String) (j : Nat)
    (P Q added lost model R T : List Fact) (x : String)
    (delta : ∀ f, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added)
    (overlay : ∀ f, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added)
    (sound : ∀ f ∈ model, f ∈ Q)
    (lookup : candidate ps k j added lost model x → AtPlayer ((k, j) :: ps) x P R) :
    (x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      candidate ps k j added lost model x ∧ x ∈ mcSpec T ps k j ∧ x ∉ mcSpec R ps k j := by
  have revised (h : candidate ps k j added lost model x) : AtPlayer ((k, j) :: ps) x Q T := by
    intro p hp row pos
    rw [delta, overlay, lookup h p hp row pos]
  constructor
  · intro fresh
    have selected : candidate ps k j added lost model x := by
      refine ⟨?_, ?_⟩
      · rcases JoinSlice.changed fresh with ⟨p,hp,r,now,old,pos⟩ | ⟨r,prior,gone,pos⟩
        · exact .inl ⟨p,hp,r,((delta _).mp now).resolve_left (fun h => old h.1),pos⟩
        · exact .inr ⟨r,Classical.byContradiction (fun kept =>
            gone ((delta _).mpr (.inl ⟨prior,kept⟩))),pos⟩
      · rintro ⟨r, hr, pos⟩
        exact ((JoinSlice.violation Q ps k j x).mp fresh.1).2 ⟨r, sound _ hr, pos⟩
    exact ⟨selected, (sameViolation (revised selected)).mp fresh.1,
      fun h => fresh.2 ((sameViolation (lookup selected)).mpr h)⟩
  · rintro ⟨selected, now, old⟩
    exact ⟨(sameViolation (revised selected)).mpr now,
      fun h => old ((sameViolation (lookup selected)).mp h)⟩

/-- The roles an instance's participation reads, each at the instance's position. -/
def participationRolesAt (ik : String) (cs : List (String × Nat × Nat)) : List (String × Nat) :=
  (ik, 0) :: cs.map fun c => (c.1, c.2.2)

private theorem sameParticipation {P R : List Fact} {ik noun : String} {cs : List (String × Nat × Nat)}
    {subs : List String} {x : String} (h : AtPlayer (participationRolesAt ik cs) x P R) :
    Unparticipating P ik noun cs subs x ↔ Unparticipating R ik noun cs subs x := by
  have filed (n : String) : (ik, [x, n]) ∈ P ↔ (ik, [x, n]) ∈ R :=
    h (ik, 0) List.mem_cons_self [x, n] rfl
  have role (c : String × Nat × Nat) (hc : c ∈ cs) (v : List String) (pos : v[c.2.2]? = some x) :
      (c.1, v) ∈ P ↔ (c.1, v) ∈ R :=
    h (c.1, c.2.2) (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)) v pos
  constructor
  · rintro ⟨hn, hs, hc⟩
    exact ⟨(filed noun).mp hn, fun s hs' he => hs s hs' ((filed s).mpr he),
      fun c hc' v hv hl hp => hc c hc' v ((role c hc' v hp).mpr hv) hl hp⟩
  · rintro ⟨hn, hs, hc⟩
    exact ⟨(filed noun).mpr hn, fun s hs' he => hs s hs' ((filed s).mp he),
      fun c hc' v hv hl hp => hc c hc' v ((role c hc' v hp).mp hv) hl hp⟩

/-- Candidates of participationDeltaF: an instance newly filed under the
type, or one that lost a filing under a subtype or a fact of a role. -/
def participationCandidate (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (added lost : List Fact) (x : String) : Prop :=
  (ik, [x, noun]) ∈ added ∨ (∃ s ∈ subs, (ik, [x, s]) ∈ lost) ∨
    ∃ c ∈ cs, ∃ v, (c.1, v) ∈ lost ∧ v[c.2.2]? = some x

/-- Applying the same signed delta to the replies read by instance gives
exactly the instances that newly fail to participate, including where the
old store already failed or an instance has several witnesses. -/
theorem indexedParticipation (ik noun : String) (cs : List (String × Nat × Nat)) (subs : List String)
    (P Q added lost R T : List Fact) (x : String)
    (delta : ∀ f, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added)
    (overlay : ∀ f, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added)
    (lookup : participationCandidate ik noun cs subs added lost x →
      AtPlayer (participationRolesAt ik cs) x P R) :
    (Unparticipating Q ik noun cs subs x ∧ ¬ Unparticipating P ik noun cs subs x) ↔
      participationCandidate ik noun cs subs added lost x ∧ Unparticipating T ik noun cs subs x ∧
        ¬ Unparticipating R ik noun cs subs x := by
  have revised (h : participationCandidate ik noun cs subs added lost x) :
      AtPlayer (participationRolesAt ik cs) x Q T := by
    intro p hp row pos
    rw [delta, overlay, lookup h p hp row pos]
  constructor
  · rintro ⟨now, old⟩
    have selected : participationCandidate ik noun cs subs added lost x := by
      obtain ⟨filedQ, noSub, noRole⟩ := now
      by_cases filedP : (ik, [x, noun]) ∈ P
      · refine .inr (Classical.byContradiction fun kept => old ⟨filedP, ?_, ?_⟩)
        · intro s hs he
          exact noSub s hs ((delta _).mpr (.inl ⟨he, fun gone => kept (.inl ⟨s, hs, gone⟩)⟩))
        · intro c hc v hv hl hp
          exact noRole c hc v ((delta _).mpr (.inl ⟨hv, fun gone => kept (.inr ⟨c, hc, v, gone, hp⟩)⟩)) hl hp
      · exact .inl (((delta _).mp filedQ).resolve_left fun h => filedP h.1)
    exact ⟨selected, (sameParticipation (revised selected)).mp now,
      fun h => old ((sameParticipation (lookup selected)).mpr h)⟩
  · rintro ⟨selected, now, old⟩
    exact ⟨(sameParticipation (revised selected)).mpr now,
      fun h => old ((sameParticipation (lookup selected)).mp h)⟩

structure Correct : Prop where
  mandatory : ∀ ps k j P Q added lost model R T x,
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f ∈ model, f ∈ Q) →
    (candidate ps k j added lost model x → AtPlayer ((k, j) :: ps) x P R) →
    ((x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      candidate ps k j added lost model x ∧ x ∈ mcSpec T ps k j ∧ x ∉ mcSpec R ps k j)
  participation : ∀ ik noun cs subs P Q added lost R T x,
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    (participationCandidate ik noun cs subs added lost x → AtPlayer (participationRolesAt ik cs) x P R) →
    ((Unparticipating Q ik noun cs subs x ∧ ¬ Unparticipating P ik noun cs subs x) ↔
      participationCandidate ik noun cs subs added lost x ∧ Unparticipating T ik noun cs subs x ∧
        ¬ Unparticipating R ik noun cs subs x)
  reports : ∀ (P : List Fact) ik noun cs subs, (∀ c ∈ cs, c.2.2 < c.2.1) → ∀ x,
    (noun ++ " participates", [x]) ∈ Join.derive P (participationTest ik noun cs subs) ↔
      Unparticipating P ik noun cs subs x
  decoded : ∀ ik q noun cs subs, participationOf? ik q = some (noun, cs, subs) →
    q = participationTest ik noun cs subs ∧ ∀ c ∈ cs, c.2.2 < c.2.1
  slices : JoinSlice.Correct

theorem correct : Correct where
  mandatory := indexedMandatory
  participation := indexedParticipation
  reports := fun _ ik noun cs subs hcs x => participationTest_reports ik noun cs subs hcs x
  decoded := fun _ _ _ _ _ h => participationOf?_sound h
  slices := JoinSlice.correct

end Core.IndexedChecks

