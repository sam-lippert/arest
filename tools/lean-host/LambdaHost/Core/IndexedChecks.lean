import LambdaHost.Core.JoinSlice
import LambdaHost.Core.Participation

/-! # A constraint asked by the instance

A mandatory role, and a test that asks one fact of each object as its witness, are each asked of the store for the
objects a change names, by index. Applying the change to those answers gives exactly the new violations the populations
have. The facts that can be a witness are read first, and the others, of which an object can have as many as the store
holds, only for an object with no witness left. -/
namespace Core.IndexedChecks
open Join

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

/-- A test of whether an object has a witness: a said leg that holds of the object, the variable 0, and denied legs of
which one is to hold of it, each with the position the object has in it. The denied legs share nothing with the said
one but the object. -/
structure Witnessed where
  said : Leg
  pos : Nat
  denied : List (Leg × Nat)

/-- Where a leg says the object. -/
def objectAt (l : Leg) : Option Nat := l.args.findIdx? (· == .var 0)

theorem objectAt_some {l : Leg} {i : Nat} (h : objectAt l = some i) : l.args[i]? = some (.var 0) := by
  obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getElem?_eq_getElem hi, beq_iff_eq.mp hp]

/-- A test read as one of a witness, where it is one. -/
def witnessedOf? (q : JRule) : Option Witnessed :=
  match q.legs with
  | [] => none
  | l :: ds =>
    if (!l.neg && !ds.isEmpty && q.cmps.isEmpty && q.out == [.var 0] && ds.all fun d =>
        d.neg && (vars d.args).all fun i => i == 0 || !(vars l.args).contains i) = true then
      (objectAt l).bind fun i => (ds.mapM fun d => (objectAt d).map (d, ·)).map (⟨l, i, ·⟩)
    else none

/-- Whether a leg holds of an object, whatever its other variables are. -/
def HoldsOf (P : List Fact) (l : Leg) (x : String) : Prop :=
  ∃ σ : Nat → String, σ 0 = x ∧ (l.ft, l.args.map (ev σ)) ∈ P

/-- What a test of a witness is: its legs, each with the object where it says. -/
structure Witnessed.Of (w : Witnessed) (q : JRule) : Prop where
  legs : q.legs = w.said :: w.denied.map Prod.fst
  pos : w.said.args[w.pos]? = some (.var 0)
  each : ∀ d ∈ w.denied, d.1.args[d.2]? = some (.var 0)
  report : ∀ (P : List Fact) (x : String),
    (q.head, [x]) ∈ derive P q ↔ HoldsOf P w.said x ∧ ∀ d ∈ w.denied, ¬ HoldsOf P d.1 x

private theorem vars_mem {as : List Arg} {i j : Nat} (h : as[j]? = some (.var i)) : i ∈ vars as :=
  List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? h, rfl⟩

private theorem mapM_pairs {ds : List Leg} : ∀ {js : List (Leg × Nat)},
    ds.mapM (fun d => (objectAt d).map (d, ·)) = some js →
      js.map Prod.fst = ds ∧ ∀ p ∈ js, objectAt p.1 = some p.2 := by
  induction ds with
  | nil => rintro js h; simp at h; subst h; simp
  | cons d ds ih =>
    intro js h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨p, ⟨i, hi, rfl⟩, js', hjs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hjs
    refine ⟨by simp [h1], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hi
    · exact h2 p hp

theorem witnessedOf_sound {q : JRule} {w : Witnessed} (h : witnessedOf? q = some w) : w.Of q := by
  unfold witnessedOf? at h
  split at h
  · cases h
  · rename_i l ds hl
    split at h
    · rename_i hc
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨i, hi, js, hjs, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
        List.isEmpty_iff] at hc
      obtain ⟨⟨⟨⟨hneg, -⟩, hcmps⟩, hout⟩, hds⟩ := hc
      obtain ⟨hfst, hat⟩ := mapM_pairs hjs
      have hpos := objectAt_some hi
      have h0 : 0 ∈ vars l.args := vars_mem hpos
      have hsf : SaidFirst q [l] ds := by
        refine ⟨by simpa using hl, by simpa using hneg, fun d hd => (hds d hd).1, ?_, by simp [hcmps]⟩
        intro i' hi'
        rw [hout] at hi'
        simp only [vars, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hi'
        subst hi'
        exact ⟨l, List.mem_singleton_self _, h0⟩
      refine ⟨by simp [hl, hfst], hpos, fun d hd => objectAt_some (hat d hd), fun P x => ?_⟩
      have hden : (∀ d ∈ js, ¬ HoldsOf P d.1 x) ↔ ∀ d ∈ ds, ¬ HoldsOf P d x := by
        rw [← hfst]; simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      rw [mem_derive_saidFirst hsf, hden]
      constructor
      · rintro ⟨σ, hs, hd, -, he⟩
        have hx : σ 0 = x := by
          rw [hout] at he
          simpa [ev] using (Prod.mk.inj he).2.symm
        refine ⟨⟨σ, hx, hs l (List.mem_singleton_self _)⟩, fun d hdm ⟨τ, hτ, hf⟩ => ?_⟩
        refine hd d hdm (fun i => if i ∈ vars l.args then σ i else τ i) (fun l' hl' i hi => ?_) ?_
        · rw [List.mem_singleton.mp hl'] at hi
          simp [hi]
        · have : d.args.map (ev fun i => if i ∈ vars l.args then σ i else τ i) = d.args.map (ev τ) := by
            refine List.map_congr_left fun a ha => ?_
            cases a with
            | val c => rfl
            | var i =>
              have hi : i ∈ vars d.args := List.mem_filterMap.mpr ⟨_, ha, rfl⟩
              rcases (hds d hdm).2 i hi with rfl | hn
              · simp [ev, h0, hx, hτ]
              · have : i ∉ vars l.args := by simpa using hn
                simp [ev, this]
          rw [this]; exact hf
      · rintro ⟨⟨σ, hx, hf⟩, hd⟩
        refine ⟨σ, fun l' hl' => by rw [List.mem_singleton.mp hl']; exact hf, fun d hdm τ hag hdf => ?_,
          by simp [hcmps], by simp [hout, ev, hx]⟩
        exact hd d hdm ⟨τ, by rw [hag l (List.mem_singleton_self _) 0 h0, hx], hdf⟩
    · cases h

/-- Two populations with the same facts of an object at the position a leg says it agree on whether the leg holds of
it. -/
theorem holdsOf_at {P R : List Fact} {l : Leg} {i : Nat} {x : String} (hi : l.args[i]? = some (.var 0))
    (h : AtPlayer [(l.ft, i)] x P R) : HoldsOf P l x ↔ HoldsOf R l x := by
  have row (σ : Nat → String) (hx : σ 0 = x) : (l.ft, l.args.map (ev σ)) ∈ P ↔ (l.ft, l.args.map (ev σ)) ∈ R :=
    h (l.ft, i) (List.mem_singleton_self _) _ (by rw [List.getElem?_map, hi]; simp [ev, hx])
  exact ⟨fun ⟨σ, hx, hf⟩ => ⟨σ, hx, (row σ hx).mp hf⟩, fun ⟨σ, hx, hf⟩ => ⟨σ, hx, (row σ hx).mpr hf⟩⟩

/-- The positions of the object in the denied legs, whose facts are read first. -/
def Witnessed.first (w : Witnessed) : List (String × Nat) := w.denied.map fun d => (d.1.ft, d.2)

/-- What can add a violation: a new fact of the said leg, or the loss of a witness. -/
def Witnessed.Touched (w : Witnessed) (added lost : List Fact) (x : String) : Prop :=
  HoldsOf added w.said x ∨ ∃ d ∈ w.denied, HoldsOf lost d.1 x

/-- Whether an object is without a witness after the change is said by the facts of the denied legs about it, read
before the change and changed alike. -/
theorem unwitnessed_at {q : JRule} {w : Witnessed} (hw : w.Of q) {P Q added lost R T : List Fact} {x : String}
    (delta : ∀ f, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added)
    (overlay : ∀ f, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added)
    (lookup : AtPlayer w.first x P R) :
    (∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) ↔ ∀ d ∈ w.denied, ¬ HoldsOf T d.1 x := by
  refine forall_congr' fun d => forall_congr' fun hd => not_congr (holdsOf_at (hw.each d hd) ?_)
  intro p hp row pos
  rw [List.mem_singleton.mp hp] at pos ⊢
  rw [delta, overlay, lookup (d.1.ft, d.2) (List.mem_map_of_mem hd) row pos]

/-- The new violations of a test of a witness, asked by the object: of the objects C covers, those the change touches
among them, the ones without a witness after it, and of these alone the facts of the said leg too. The change applied
to those facts gives exactly the objects that newly have no witness, including where the store already lacked one. -/
theorem indexedWitnessed {q : JRule} {w : Witnessed} (hw : w.Of q) {P Q added lost R T : List Fact} {x : String}
    {C : Prop} (delta : ∀ f, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added)
    (overlay : ∀ f, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added)
    (cover : w.Touched added lost x → C)
    (lookup : C → (∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) → AtPlayer ((w.said.ft, w.pos) :: w.first) x P R) :
    ((q.head, [x]) ∈ derive Q q ∧ (q.head, [x]) ∉ derive P q) ↔
      C ∧ (∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) ∧ (q.head, [x]) ∈ derive T q ∧ (q.head, [x]) ∉ derive R q := by
  have asked (hc : C) (hn : ∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) :
      ((q.head, [x]) ∈ derive Q q ↔ (q.head, [x]) ∈ derive T q) ∧
        ((q.head, [x]) ∈ derive P q ↔ (q.head, [x]) ∈ derive R q) := by
    have hl := lookup hc hn
    have hr : AtPlayer ((w.said.ft, w.pos) :: w.first) x Q T := fun p hp row pos => by
      rw [delta, overlay, hl p hp row pos]
    have same {A B : List Fact} (h : AtPlayer ((w.said.ft, w.pos) :: w.first) x A B) :
        (q.head, [x]) ∈ derive A q ↔ (q.head, [x]) ∈ derive B q := by
      rw [hw.report, hw.report]
      refine and_congr (holdsOf_at hw.pos fun p hp => h p ?_)
        (forall_congr' fun d => forall_congr' fun hd => not_congr (holdsOf_at (hw.each d hd) fun p hp => h p ?_))
      · rw [List.mem_singleton.mp hp]; exact List.mem_cons_self
      · rw [List.mem_singleton.mp hp]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hd)
    exact ⟨same hr, same hl⟩
  constructor
  · rintro ⟨now, old⟩
    obtain ⟨⟨σ, hx, hf⟩, hn⟩ := (hw.report Q x).mp now
    have touched : w.Touched added lost x := by
      rcases (delta _).mp hf with ⟨hp, -⟩ | ha
      · have : ∃ d ∈ w.denied, HoldsOf P d.1 x := Classical.byContradiction fun hno =>
          old ((hw.report P x).mpr ⟨⟨σ, hx, hp⟩, fun d hd hh => hno ⟨d, hd, hh⟩⟩)
        obtain ⟨d, hd, τ, hτ, hg⟩ := this
        refine .inr ⟨d, hd, τ, hτ, Classical.byContradiction fun kept => ?_⟩
        exact hn d hd ⟨τ, hτ, (delta _).mpr (.inl ⟨hg, kept⟩)⟩
      · exact .inl ⟨σ, hx, ha⟩
    have hc := cover touched
    exact ⟨hc, hn, (asked hc hn).1.mp now, fun h => old ((asked hc hn).2.mpr h)⟩
  · rintro ⟨hc, hn, now, old⟩
    exact ⟨(asked hc hn).1.mpr now, fun h => old ((asked hc hn).2.mp h)⟩

structure Correct : Prop where
  mandatory : ∀ ps k j P Q added lost model R T x,
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f ∈ model, f ∈ Q) →
    (candidate ps k j added lost model x → AtPlayer ((k, j) :: ps) x P R) →
    ((x ∈ mcSpec Q ps k j ∧ x ∉ mcSpec P ps k j) ↔
      candidate ps k j added lost model x ∧ x ∈ mcSpec T ps k j ∧ x ∉ mcSpec R ps k j)
  decoded : ∀ q w, witnessedOf? q = some w → w.Of q
  unwitnessed : ∀ (q : JRule) (w : Witnessed), w.Of q → ∀ (P Q added lost R T : List Fact) (x : String),
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    AtPlayer w.first x P R → ((∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) ↔ ∀ d ∈ w.denied, ¬ HoldsOf T d.1 x)
  witnessed : ∀ (q : JRule) (w : Witnessed), w.Of q →
    ∀ (P Q added lost R T : List Fact) (x : String) (C : Prop),
    (∀ f : Fact, f ∈ Q ↔ (f ∈ P ∧ f ∉ lost) ∨ f ∈ added) →
    (∀ f : Fact, f ∈ T ↔ (f ∈ R ∧ f ∉ lost) ∨ f ∈ added) →
    (w.Touched added lost x → C) →
    (C → (∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) → AtPlayer ((w.said.ft, w.pos) :: w.first) x P R) →
    (((q.head, [x]) ∈ derive Q q ∧ (q.head, [x]) ∉ derive P q) ↔
      C ∧ (∀ d ∈ w.denied, ¬ HoldsOf Q d.1 x) ∧ (q.head, [x]) ∈ derive T q ∧ (q.head, [x]) ∉ derive R q)
  slices : JoinSlice.Correct

theorem correct : Correct where
  mandatory := indexedMandatory
  decoded := fun _ _ h => witnessedOf_sound h
  unwitnessed := fun _ _ hw _ _ _ _ _ _ _ delta overlay lookup => unwitnessed_at hw delta overlay lookup
  witnessed := fun _ _ hw _ _ _ _ _ _ _ _ delta overlay cover lookup => indexedWitnessed hw delta overlay cover lookup
  slices := JoinSlice.correct

end Core.IndexedChecks

