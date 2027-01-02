import LambdaHost.Core.Judge
import LambdaHost.Core.Families
/-
A write judged from what it adds. A store holds its facts as a table, each fact type's facts as rows, closed under the
schema's rules, and a write gives an input. Closing is driven by what is added: each rule is joined from each of its
said legs over the added facts alone, its other legs read from the table and the added facts (Join.deriveFrom,
fromLegs), and a round keeps only the derived facts the table and the added facts lack (freshT), stratum by stratum, so
the table is read and never copied (closeStrataT, closeStrataT_same). The verdict lists, for each constraint the input's
guard picks, the violations the added facts make that the table does not have, from those facts (newDF), and needs no
store free of violations: a mandatory constraint checks the players the added facts give its roles against the
mandatory role's column (mcDF); a uniqueness constraint pairs the added rows the table lacks with the rows sharing their
key (ucDF, dPairs); a membership test joins outward from the added facts and drops what its join derives over the
table alone, read only at those facts (testDF, heldR); and an external uniqueness takes the rows its join adds and pairs
them with the rows sharing their key (xucDF, keyedR). Each is read where the added facts reach, so its cost follows
what a write adds. The judged create from what a write adds runs as one form under the mu (createTV, createT_mu) and
agrees with the judged create over the table's facts (createT_agrees): the table and what it commits are that create's
closure, and the violations it lists have the members of those that create names (DeltaWrite).
-/
namespace Core
open Finiteness Mu Algebra

/-! ### A join from facts it is given -/

namespace Join

/-- What a rule derives where its first leg reads the facts D and every other leg the population Q. -/
def deriveFrom (Q D : List Fact) (r : JRule) : List Fact :=
  match r.legs with
  | [] => []
  | l :: ls => (ls.foldl (step Q) (step D [[]] l)).filterMap fun e =>
      if cmpsOk e r.cmps then (r.out.mapM (inst e)).map (r.head, ·) else none

/-- Legs joined into no assignment leave none. -/
theorem fold_nil (Q : List Fact) : ∀ ls : List Leg, ls.foldl (step Q) [] = []
  | [] => rfl
  | l :: ls => by
    have : step Q [] l = [] := by unfold step; split <;> simp
    rw [List.foldl_cons, this, fold_nil Q ls]

/-- A join from facts none of which is of its first leg's fact type, a said leg, derives nothing. -/
theorem deriveFrom_nil {Q D : List Fact} {r : JRule} {l : Leg} {ls : List Leg} (hr : r.legs = l :: ls)
    (hl : l.neg = false) (hD : ofType D l.ft = []) : deriveFrom Q D r = [] := by
  have h0 : step D [[]] l = [] := by simp [step, hl, hD]
  unfold deriveFrom
  rw [hr]
  simp only [h0, fold_nil, List.filterMap_nil]

end Join

/-- A join whose said legs come first derives a fact only where its said legs bind every variable of its consequent and
of its comparisons. -/
theorem safe_of_derive {P : List Fact} {r : Join.JRule} {said denied : List Join.Leg}
    (hl : r.legs = said ++ denied) (hp : ∀ l ∈ said, l.neg = false) (hn : ∀ l ∈ denied, l.neg = true) {f : Fact}
    (hf : f ∈ Join.derive P r) : Join.Safe { r with legs := said } := by
  simp only [Join.derive, List.mem_filterMap] at hf
  obtain ⟨e, he, hf⟩ := hf
  rw [Join.envsOf, hl, List.foldl_append, Join.fold_denied denied _ hn, List.mem_filter] at he
  have hb := Join.fold_bindsIn (P := P) (D := fun i => ∃ l ∈ said, i ∈ Join.vars l.args) said [[]] hp
    (fun l hl i hi => ⟨l, hl, hi⟩) (by intro e he i w h; simp at he; subst he; simp at h) e he.1
  have hbound : ∀ i, (e.lookup i).isSome → ∃ l ∈ said, i ∈ Join.vars l.args := by
    intro i hi
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi
    exact hb i w hw
  split at hf
  · rename_i hc
    cases hm : r.out.mapM (Join.inst e) with
    | none => rw [hm] at hf; cases hf
    | some vs =>
      refine ⟨fun i hi => hbound i (Join.mapM_inst_isSome hm i hi), fun c hcm i hi => hbound i ?_⟩
      have hcc := List.all_eq_true.mp hc c hcm
      cases ha : Join.inst e c.a with
      | none => rw [ha] at hcc; simp at hcc
      | some x =>
        cases hb' : Join.inst e c.b with
        | none => rw [ha, hb'] at hcc; simp at hcc
        | some y =>
          have hab : [c.a, c.b].mapM (Join.inst e) = some [x, y] := by simp [List.mapM_cons, ha, hb']
          exact Join.mapM_inst_isSome hab i hi
  · cases hf

/-- The said legs of a join, and its denied ones. -/
def saidOf (r : Join.JRule) : List Join.Leg := r.legs.filter (!·.neg)
def negLegs (r : Join.JRule) : List Join.Leg := r.legs.filter (·.neg)

theorem saidOf_said {r : Join.JRule} : ∀ l ∈ saidOf r, l.neg = false := by
  intro l hl; simpa [saidOf] using (List.mem_filter.mp hl).2

theorem negLegs_denied {r : Join.JRule} : ∀ l ∈ negLegs r, l.neg = true := by
  intro l hl; simpa [negLegs] using (List.mem_filter.mp hl).2

/-- A join whose said legs come first is its said legs, then its denied ones. -/
theorem legs_split {r : Join.JRule} (hr : Join.saidFirst r.legs = r.legs) : r.legs = saidOf r ++ negLegs r :=
  hr.symm

/-- Whether the said legs of a join name every value that it concludes or compares. -/
def bound (r : Join.JRule) : Bool := Join.safeB { r with legs := saidOf r }

/-- A rule that concludes or compares a value that no fact it asks for names concludes nothing. -/
theorem derive_unbound {P : List Fact} {r : Join.JRule} (hr : Join.saidFirst r.legs = r.legs) (h : bound r = false) :
    Join.derive P r = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hf => by
    have := (Join.safeB_iff _).mpr (safe_of_derive (legs_split hr) saidOf_said negLegs_denied hf)
    rw [show Join.safeB _ = bound r from rfl, h] at this
    cases this

/-- Legs in an order to join them in from the variables B: next the first that shares a variable with those bound,
else the first, so a leg is joined to what is bound wherever one can be. -/
def joinOrder : Nat → List Nat → List Join.Leg → List Join.Leg
  | 0, _, ls => ls
  | _ + 1, _, [] => []
  | n + 1, B, l :: ls =>
    match (l :: ls).find? (fun l' => (Join.vars l'.args).any B.contains) with
    | some l' => l' :: joinOrder n (B ++ Join.vars l'.args) ((l :: ls).erase l')
    | none => l :: joinOrder n (B ++ Join.vars l.args) ls

theorem joinOrder_perm : ∀ (n : Nat) (B : List Nat) (ls : List Join.Leg), (joinOrder n B ls).Perm ls
  | 0, _, _ => List.Perm.refl _
  | _ + 1, _, [] => List.Perm.refl _
  | n + 1, B, l :: ls => by
    unfold joinOrder
    split
    · rename_i l' hf
      exact ((joinOrder_perm n _ _).cons l').trans (List.perm_cons_erase (List.mem_of_find?_eq_some hf)).symm
    · exact (joinOrder_perm n _ ls).cons l

/-- A join's legs from its said leg l: l, its other said legs in join order, then its denied legs. -/
def fromLeg (r : Join.JRule) (l : Join.Leg) : Join.JRule :=
  { r with legs := l :: joinOrder (saidOf r).length (Join.vars l.args) ((saidOf r).erase l) ++ negLegs r }

/-- A join from each of its said legs (fromLeg); none of a join whose said legs leave a variable of its consequent or
of a comparison unbound, which derives nothing (safe_of_derive). -/
def fromLegs (r : Join.JRule) : List Join.JRule :=
  if Join.safeB { r with legs := saidOf r } then (saidOf r).map (fromLeg r) else []

/-- From a said leg, the said legs are that leg and the others, in another order. -/
theorem fromLeg_perm {r : Join.JRule} {l : Join.Leg} (hl : l ∈ saidOf r) :
    (l :: joinOrder (saidOf r).length (Join.vars l.args) ((saidOf r).erase l)).Perm (saidOf r) :=
  ((joinOrder_perm _ _ _).cons l).trans (List.perm_cons_erase hl).symm

/-- A join from a said leg of a join whose said legs bind what it reads is said first, the leg first. -/
theorem fromLeg_saidFirst {r : Join.JRule} {l : Join.Leg} (hl : l ∈ saidOf r)
    (hs : Join.Safe { r with legs := saidOf r }) :
    SaidFirst (fromLeg r l) (l :: joinOrder (saidOf r).length (Join.vars l.args) ((saidOf r).erase l)) (negLegs r) := by
  have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
  refine ⟨rfl, fun x hx => saidOf_said x ((hm x).mp hx), negLegs_denied, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, hix⟩ := hs.1 i hi
    exact ⟨x, (hm x).mpr hx, hix⟩
  · intro c hc i hi
    obtain ⟨x, hx, hix⟩ := hs.2 c hc i hi
    exact ⟨x, (hm x).mpr hx, hix⟩

/-! ### What a join derives from the facts a write adds -/

/-- A join whose first leg is said derives, from facts D of that leg's fact type that Q holds, no more than over Q. -/
theorem deriveFrom_sub {Q D : List Fact} {r : Join.JRule} {l : Join.Leg} {ls : List Join.Leg}
    (hr : r.legs = l :: ls) (hl : l.neg = false) (hD : ∀ v, (l.ft, v) ∈ D → (l.ft, v) ∈ Q) :
    Sub (Join.deriveFrom Q D r) (Join.derive Q r) := by
  intro f hf
  unfold Join.deriveFrom at hf
  rw [hr] at hf
  simp only [Join.derive, Join.envsOf, hr, List.foldl_cons, List.mem_filterMap] at hf ⊢
  obtain ⟨e, he, hf⟩ := hf
  exact ⟨e, Join.fold_mono_on ls _ _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (Join.step_mono_on (fun _ v hv => hD v hv) (fun h => by simp [hl] at h) (Sub.refl _)) e he, hf⟩

/-- A join whose said legs come first, l first, derives from the facts D of l's fact type, its other legs read over Q,
the consequent under each assignment that makes l a fact of D and its other said legs facts of Q and passes its
comparisons, where no assignment agreeing with it on the said legs' variables makes a denied leg a fact of Q. -/
theorem deriveFrom_complete {Q D : List Fact} {q : Join.JRule} {l : Join.Leg} {said denied : List Join.Leg}
    (hq : SaidFirst q (l :: said) denied) {σ : Nat → String} (hl : (l.ft, l.args.map (Join.ev σ)) ∈ D)
    (hsd : ∀ l' ∈ said, (l'.ft, l'.args.map (Join.ev σ)) ∈ Q)
    (hdn : ∀ l' ∈ denied, ∀ τ : Nat → String, (∀ l'' ∈ l :: said, ∀ i ∈ Join.vars l''.args, τ i = σ i) →
      (l'.ft, l'.args.map (Join.ev τ)) ∉ Q)
    (hcs : ∀ c ∈ q.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) :
    (q.head, q.out.map (Join.ev σ)) ∈ Join.deriveFrom Q D q := by
  obtain ⟨hlg, hp, hn, hs⟩ := hq
  have hl0 : l.neg = false := hp l List.mem_cons_self
  obtain ⟨e1, he1, ha1, -, hb1⟩ := Join.fold_complete (P := D) (σ := σ) [l] [[]] (by simp [hl0]) (by simp [hl]) []
    (List.mem_singleton_self _) (by intro i w h; simp at h)
  obtain ⟨e', he', ha', hx', hb'⟩ := Join.fold_complete (P := Q) said (Join.step D [[]] l)
    (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hsd e1 (by simpa using he1) ha1
  have hb : ∀ x ∈ l :: said, ∀ i ∈ Join.vars x.args, (e'.lookup i).isSome := by
    intro x hx i hi
    rcases List.mem_cons.mp hx with hxl | hx
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb1 x (by simp [hxl]) i hi)
      simp [hx' i w hw]
    · exact hb' x hx i hi
  have hden : (denied.all fun l => (ofType Q l.ft).all fun v => (Join.matchArgs e' l.args v).isNone) = true := by
    apply List.all_eq_true.mpr
    intro l' hl'
    apply List.all_eq_true.mpr
    intro v hv
    cases hm : Join.matchArgs e' l'.args v with
    | none => rfl
    | some e'' =>
      exfalso
      obtain ⟨hx, hvs⟩ := Join.matchArgs_sound hm
      refine hdn l' hl' (Join.total e'') (fun l'' hl'' i hi => ?_) ?_
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb l'' hl'' i hi)
        rw [ha' i w hw]
        simp [Join.total, hx i w hw]
      · rw [Join.map_ev_total hvs]
        exact mem_ofType.mp hv
  have bound : ∀ (a : Join.Arg) (c : Join.Comp), c ∈ q.cmps → (∀ i ∈ Join.vars [a], i ∈ Join.vars [c.a, c.b]) →
      Join.inst e' a = some (Join.ev σ a) := by
    intro a c hc hsub
    apply Join.inst_bound ha' a
    intro i hi
    obtain ⟨x, hxm, hix⟩ := hs.2 c hc i (hsub i hi)
    exact hb x hxm i hix
  have hok : Join.cmpsOk e' q.cmps = true := by
    apply List.all_eq_true.mpr
    intro c hc
    rw [bound c.a c hc (fun i hi => Join.vars_pair hi), bound c.b c hc (fun i hi => Join.vars_pair' hi)]
    exact hcs c hc
  unfold Join.deriveFrom
  rw [hlg]
  simp only [List.cons_append, List.mem_filterMap]
  refine ⟨e', ?_, ?_⟩
  · rw [List.foldl_append, Join.fold_denied denied _ hn, List.mem_filter]
    exact ⟨he', hden⟩
  · simp only [hok, ↓reduceIte]
    rw [Join.mapM_inst_bound ha' q.out ?_]
    · rfl
    intro i hi
    obtain ⟨x, hxm, hix⟩ := hs.1 i hi
    exact hb x hxm i hix

theorem mem_fromLegs {r r' : Join.JRule} :
    r' ∈ fromLegs r ↔ Join.Safe { r with legs := saidOf r } ∧ ∃ l ∈ saidOf r, r' = fromLeg r l := by
  unfold fromLegs
  split
  · rename_i h
    simp only [List.mem_map]
    exact ⟨fun ⟨l, hl, he⟩ => ⟨(Join.safeB_iff _).mp h, l, hl, he.symm⟩, fun ⟨_, l, hl, he⟩ => ⟨l, hl, he.symm⟩⟩
  · rename_i h
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hs
    exact absurd ((Join.safeB_iff _).mpr hs) h

/-- What a join whose said legs come first derives, from a said leg's facts among A, it derives over s, A among s. -/
theorem from_sound {s A : List Fact} {r r' : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs)
    (hr' : r' ∈ fromLegs r) (hA : Sub A s) : Sub (Join.deriveFrom s A r') (Join.derive s r) := by
  obtain ⟨hs, l, hl, rfl⟩ := mem_fromLegs.mp hr'
  intro f hf
  have h1 := deriveFrom_sub (Q := s) (D := A) (r := fromLeg r l) rfl (saidOf_said l hl) (fun v hv => hA _ hv) f hf
  have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩
  exact (derive_perm (fromLeg_saidFirst hl hs) hq (fromLeg_perm hl) (List.Perm.refl _) rfl rfl rfl f).mp h1

/-- Over B and the facts A, where B holds what a join whose said legs come first derives over it, each fact the join
derives that neither holds it derives from the facts A of one of its said legs, joined from that leg (fromLegs). -/
theorem fresh_from {B A : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs)
    (hB : Sub (Join.derive B r) B) {f : Fact} (hf : f ∈ Join.derive (B ++ A) r) (hn : f ∉ B ++ A) :
    ∃ r' ∈ fromLegs r, f ∈ Join.deriveFrom (B ++ A) A r' := by
  have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hf
  have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩
  obtain ⟨σ, hsd, hdn, hcs, rfl⟩ := (mem_derive_saidFirst hq f).mp hf
  have hex : ∃ l ∈ saidOf r, (l.ft, l.args.map (Join.ev σ)) ∈ A := by
    apply Classical.byContradiction
    intro hno
    apply hn
    apply List.mem_append_left
    apply hB
    refine (mem_derive_saidFirst hq _).mpr ⟨σ, fun l hl => ?_,
      fun l hl τ hτ hm => hdn l hl τ hτ (List.mem_append_left _ hm), hcs, rfl⟩
    rcases List.mem_append.mp (hsd l hl) with h | h
    · exact h
    · exact absurd ⟨l, hl, h⟩ hno
  obtain ⟨l, hl, hlA⟩ := hex
  refine ⟨fromLeg r l, mem_fromLegs.mpr ⟨hs, l, hl, rfl⟩, ?_⟩
  have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
  exact deriveFrom_complete (fromLeg_saidFirst hl hs) hlA
    (fun l' hl' => hsd l' ((hm l').mp (List.mem_cons_of_mem _ hl')))
    (fun l' hl' τ hτ => hdn l' hl' τ (fun l'' hl'' => hτ l'' ((hm l'').mpr hl''))) hcs

/-- What a join whose said legs come first, l first, derives from the facts D of l's fact type, its other legs read over
Q, is its consequent under an assignment that makes l a fact of D and its other said legs facts of Q, that no assignment
agreeing with it on the said legs' variables makes a denied leg a fact of Q, and that passes its comparisons. -/
theorem deriveFrom_sound {Q D : List Fact} {q : Join.JRule} {l : Join.Leg} {said denied : List Join.Leg}
    (hlg : q.legs = (l :: said) ++ denied) (hp : ∀ x ∈ l :: said, x.neg = false) (hn : ∀ x ∈ denied, x.neg = true)
    {f : Fact} (hf : f ∈ Join.deriveFrom Q D q) :
    ∃ σ : Nat → String, (l.ft, l.args.map (Join.ev σ)) ∈ D ∧ (∀ l' ∈ said, (l'.ft, l'.args.map (Join.ev σ)) ∈ Q) ∧
      (∀ l' ∈ denied, ∀ τ : Nat → String, (∀ l'' ∈ l :: said, ∀ i ∈ Join.vars l''.args, τ i = σ i) →
        (l'.ft, l'.args.map (Join.ev τ)) ∉ Q) ∧
      (∀ c ∈ q.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) ∧ f = (q.head, q.out.map (Join.ev σ)) := by
  have hl0 : l.neg = false := hp l List.mem_cons_self
  have hsp : ∀ x ∈ said, x.neg = false := fun x hx => hp x (List.mem_cons_of_mem _ hx)
  unfold Join.deriveFrom at hf
  rw [hlg] at hf
  simp only [List.cons_append, List.mem_filterMap] at hf
  obtain ⟨e', he', hf⟩ := hf
  rw [List.foldl_append, Join.fold_denied denied _ hn, List.mem_filter] at he'
  obtain ⟨he', hden⟩ := he'
  split at hf
  · rename_i hc
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨vs, hvs, rfl⟩ := hf
    obtain ⟨e1, he1, hx1, hall⟩ := Join.fold_sound (P := Q) said (Join.step D [[]] l) hsp e' he'
    obtain ⟨e0, -, v, hv, hm0⟩ := (Join.mem_step_pos hl0).mp he1
    obtain ⟨-, hv1⟩ := Join.matchArgs_sound hm0
    have h0 : ∀ e ∈ Join.step D [[]] l, Join.BindsIn (fun i => ∃ y ∈ l :: said, i ∈ Join.vars y.args) e :=
      fun e he => Join.fold_bindsIn (P := D) (D := fun i => ∃ y ∈ l :: said, i ∈ Join.vars y.args) [l] [[]]
        (by simp [hl0]) (fun x hx i hi => ⟨x, by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self, hi⟩)
        (by intro e he i w h; simp at he; subst he; simp at h) e (by simpa using he)
    have hbe := Join.fold_bindsIn (P := Q) (D := fun i => ∃ y ∈ l :: said, i ∈ Join.vars y.args) said _ hsp
      (fun x hx i hi => ⟨x, List.mem_cons_of_mem _ hx, hi⟩) h0 e' he'
    refine ⟨Join.total e', ?_, fun l' hl' => ?_, fun l' hl' τ hτ hQ => ?_, Join.cmpsOk_sound hc, ?_⟩
    · rw [Join.map_ev_total (Join.mapM_inst_ext hx1 hv1)]
      exact mem_ofType.mp hv
    · obtain ⟨w, hw, hwm⟩ := hall l' hl'
      rw [Join.map_ev_total hw]
      exact hwm
    · have hag : Join.Agrees τ e' := by
        intro i w h
        obtain ⟨y, hy, hiy⟩ := hbe i w h
        rw [hτ y hy i hiy]
        simp [Join.total, h]
      obtain ⟨e'', hm, -⟩ := Join.matchArgs_complete hag l'.args
      have hno := List.all_eq_true.mp (List.all_eq_true.mp hden l' hl') _ (mem_ofType.mpr hQ)
      rw [hm] at hno
      simp at hno
    · rw [Join.map_ev_total hvs]
  · cases hf

/-- Over Q, holding B and held by B with the facts D, each fact a join whose said legs come first derives over Q and
not over B it derives from the facts D of one of its said legs, joined from that leg (fromLegs). -/
theorem new_from {B Q D : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs) (hBQ : Sub B Q)
    (hQ : Sub Q (B ++ D)) {f : Fact} (hf : f ∈ Join.derive Q r) (hn : f ∉ Join.derive B r) :
    ∃ r' ∈ fromLegs r, f ∈ Join.deriveFrom Q D r' := by
  have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hf
  have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩
  obtain ⟨σ, hsd, hdn, hcs, rfl⟩ := (mem_derive_saidFirst hq f).mp hf
  have hex : ∃ l ∈ saidOf r, (l.ft, l.args.map (Join.ev σ)) ∈ D := by
    apply Classical.byContradiction
    intro hno
    apply hn
    refine (mem_derive_saidFirst hq _).mpr ⟨σ, fun l hl => ?_, fun l hl τ hτ hm => hdn l hl τ hτ (hBQ _ hm), hcs, rfl⟩
    rcases List.mem_append.mp (hQ _ (hsd l hl)) with h | h
    · exact h
    · exact absurd ⟨l, hl, h⟩ hno
  obtain ⟨l, hl, hlD⟩ := hex
  refine ⟨fromLeg r l, mem_fromLegs.mpr ⟨hs, l, hl, rfl⟩, ?_⟩
  have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
  exact deriveFrom_complete (fromLeg_saidFirst hl hs) hlD
    (fun l' hl' => hsd l' ((hm l').mp (List.mem_cons_of_mem _ hl')))
    (fun l' hl' τ hτ => hdn l' hl' τ (fun l'' hl'' => hτ l'' ((hm l'').mpr hl''))) hcs

/-- A join with the leg s first, its said legs after it in join order, then its denied legs. -/
def seedR (r : Join.JRule) (s : Join.Leg) : Join.JRule :=
  { r with legs := s :: joinOrder (saidOf r).length (Join.vars s.args) (saidOf r) ++ negLegs r }

theorem seedR_saidFirst {r : Join.JRule} {s : Join.Leg} (hs : Join.Safe { r with legs := saidOf r })
    (hpos : s.neg = false) :
    SaidFirst (seedR r s) (s :: joinOrder (saidOf r).length (Join.vars s.args) (saidOf r)) (negLegs r) := by
  have hm := fun x => (joinOrder_perm (saidOf r).length (Join.vars s.args) (saidOf r)).mem_iff (a := x)
  refine ⟨rfl, fun x hx => ?_, negLegs_denied, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact hpos
    · exact saidOf_said x ((hm x).mp hx)
  · intro i hi
    obtain ⟨x, hx, hix⟩ := hs.1 i hi
    exact ⟨x, List.mem_cons_of_mem _ ((hm x).mpr hx), hix⟩
  · intro c hc i hi
    obtain ⟨x, hx, hix⟩ := hs.2 c hc i hi
    exact ⟨x, List.mem_cons_of_mem _ ((hm x).mpr hx), hix⟩

/-- A join from a leg s whose values are a selection sel of its consequent's values, and whose variables its said legs
bind, derives from the facts K what the join derives whose selection, as a fact of s's fact type, K holds. -/
theorem mem_seedR {Q K : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs)
    (hs : Join.Safe { r with legs := saidOf r }) (s : Join.Leg) (hpos : s.neg = false)
    (hsv : ∀ i ∈ Join.vars s.args, ∃ l ∈ saidOf r, i ∈ Join.vars l.args) (sel : List String → List String)
    (hsel : ∀ σ : Nat → String, s.args.map (Join.ev σ) = sel (r.out.map (Join.ev σ))) (f : Fact) :
    f ∈ Join.deriveFrom Q K (seedR r s) ↔ f ∈ Join.derive Q r ∧ (s.ft, sel f.2) ∈ K := by
  have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩
  have hm := fun x => (joinOrder_perm (saidOf r).length (Join.vars s.args) (saidOf r)).mem_iff (a := x)
  constructor
  · intro hf
    obtain ⟨σ, hK, hsd, hdn, hcs, rfl⟩ := deriveFrom_sound (seedR_saidFirst hs hpos).1
      (seedR_saidFirst hs hpos).2.1 negLegs_denied hf
    refine ⟨(mem_derive_saidFirst hq _).mpr ⟨σ, fun l hl => hsd l ((hm l).mpr hl), fun l hl τ hτ => hdn l hl τ ?_,
      hcs, rfl⟩, ?_⟩
    · intro l'' hl'' i hi
      rcases List.mem_cons.mp hl'' with rfl | hl''
      · obtain ⟨x, hx, hix⟩ := hsv i hi
        exact hτ x hx i hix
      · exact hτ l'' ((hm l'').mp hl'') i hi
    · show (s.ft, sel (r.out.map (Join.ev σ))) ∈ K
      rw [← hsel σ]
      exact hK
  · rintro ⟨hf, hK⟩
    obtain ⟨σ, hsd, hdn, hcs, rfl⟩ := (mem_derive_saidFirst hq f).mp hf
    exact deriveFrom_complete (seedR_saidFirst hs hpos) (by rw [hsel σ]; exact hK)
      (fun l hl => hsd l ((hm l).mp hl))
      (fun l hl τ hτ => hdn l hl τ (fun l'' hl'' i hi => hτ l'' (List.mem_cons_of_mem _ ((hm l'').mpr hl'')) i hi))
      hcs

/-- A join from its own consequent: what it derives that the facts K hold. -/
def heldR (r : Join.JRule) : Join.JRule := seedR r ⟨r.head, r.out, false⟩

theorem mem_heldR {Q K : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs)
    (hs : Join.Safe { r with legs := saidOf r }) (f : Fact) :
    f ∈ Join.deriveFrom Q K (heldR r) ↔ f ∈ Join.derive Q r ∧ f ∈ K := by
  rw [heldR, mem_seedR hsf hs _ rfl hs.1 id (fun _ => rfl)]
  constructor
  · rintro ⟨hf, hK⟩
    refine ⟨hf, ?_⟩
    rw [show f = (r.head, f.2) from Prod.ext (derive_fst hf).1 rfl]
    exact hK
  · rintro ⟨hf, hK⟩
    refine ⟨hf, ?_⟩
    rw [show f = (r.head, f.2) from Prod.ext (derive_fst hf).1 rfl] at hK
    exact hK

theorem vars_tail {as : List Join.Arg} {i : Nat} (h : i ∈ Join.vars as.tail) : i ∈ Join.vars as := by
  simp only [Join.vars, List.mem_filterMap] at h ⊢
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, List.mem_of_mem_tail ha, he⟩

/-- A join from its own consequent less its first value: what it derives whose values after the first K holds, as a
fact of its fact type. -/
def keyedR (r : Join.JRule) : Join.JRule := seedR r ⟨r.head, r.out.tail, false⟩

theorem mem_keyedR {Q K : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs)
    (hs : Join.Safe { r with legs := saidOf r }) (f : Fact) :
    f ∈ Join.deriveFrom Q K (keyedR r) ↔ f ∈ Join.derive Q r ∧ (r.head, f.2.tail) ∈ K :=
  mem_seedR hsf hs _ rfl (fun i hi => hs.1 i (vars_tail hi)) List.tail (fun _ => List.map_tail) f

/-! ### Closing from the facts a write adds -/

/-- The facts the rules R derive over B and the facts A, joined from a said leg's facts among A, that neither holds. -/
def freshT (R : List Join.JRule) (B A : List Fact) : List Fact :=
  (R.flatMap fun r => (fromLegs r).flatMap (Join.deriveFrom (B ++ A) A)).filter fun f => !decide (f ∈ B ++ A)

/-- Those facts, each once. -/
def newT (R : List Join.JRule) (B A : List Fact) : List Fact := ddS (freshT R B A)

/-- Closing rounds over B from the facts A, at most k of them: A, grown by the facts each round adds (newT). -/
def closeTN (R : List Join.JRule) (B : List Fact) : Nat → List Fact → List Fact
  | 0, A => A
  | k + 1, A => if (newT R B A).isEmpty then A else closeTN R B k (A ++ newT R B A)

/-- Over B holding what each rule, its said legs first, derives over B, the facts a round adds from A are those a round
over B and A adds. -/
theorem mem_newT {R : List Join.JRule} {B A : List Fact} (hsf : ∀ r ∈ R, Join.saidFirst r.legs = r.legs)
    (hB : ∀ r ∈ R, Sub (Join.derive B r) B) : Same (newT R B A) (newSpec R (B ++ A)) := by
  intro x
  rw [mem_newSpec]
  simp only [newT, mem_ddS, freshT, List.mem_filter, derivedSpec, List.mem_flatMap,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨r, hr, r', hr', hx⟩, hn⟩
    exact ⟨⟨r, hr, from_sound (hsf r hr) hr' (fun y hy => List.mem_append_right _ hy) x hx⟩, hn⟩
  · rintro ⟨⟨r, hr, hx⟩, hn⟩
    obtain ⟨r', hr', hx'⟩ := fresh_from (hsf r hr) (hB r hr) hx hn
    exact ⟨⟨r, hr, r', hr', hx'⟩, hn⟩

/-- A round over populations that hold the same facts adds the same facts. -/
theorem newSpec_same (R : List Join.JRule) {s s' : List Fact} (h : Same s s') : Same (newSpec R s) (newSpec R s') := by
  intro x
  simp only [mem_newSpec, derivedSpec, List.mem_flatMap]
  constructor
  · rintro ⟨⟨r, hr, hx⟩, hn⟩
    exact ⟨⟨r, hr, (derive_same h r x).mp hx⟩, fun h' => hn ((h x).mpr h')⟩
  · rintro ⟨⟨r, hr, hx⟩, hn⟩
    exact ⟨⟨r, hr, (derive_same h r x).mpr hx⟩, fun h' => hn ((h x).mp h')⟩

/-- Closing populations that hold the same facts reaches populations that hold the same facts. -/
theorem closeN_same (R : List Join.JRule) : ∀ (k : Nat) {s s' : List Fact}, Same s s' →
    Same (closeN R k s) (closeN R k s')
  | 0, _, _, h => h
  | k + 1, s, s', h => by
    have he := isEmpty_same (newSpec_same R h)
    simp only [closeN]
    rw [he]
    by_cases hc : (newSpec R s').isEmpty = true
    · simp only [hc, ↓reduceIte]
      exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact closeN_same R k fun x => by
        simp only [growSpec, List.mem_append]
        exact or_congr (h x) (newSpec_same R h x)

/-- Closing from A over B, where B holds what each rule, its said legs first, derives over B, reaches with B the facts
closing B and A reaches. -/
theorem closeTN_same {R : List Join.JRule} {B : List Fact} (hsf : ∀ r ∈ R, Join.saidFirst r.legs = r.legs)
    (hB : ∀ r ∈ R, Sub (Join.derive B r) B) : ∀ (k : Nat) (A : List Fact),
      Same (B ++ closeTN R B k A) (closeN R k (B ++ A))
  | 0, A => same_refl _
  | k + 1, A => by
    have hn : Same (newT R B A) (newSpec R (B ++ A)) := mem_newT hsf hB
    have he := isEmpty_same hn
    simp only [closeTN, closeN]
    rw [he]
    by_cases hc : (newSpec R (B ++ A)).isEmpty = true
    · simp only [hc, ↓reduceIte]
      exact same_refl _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine same_trans (closeTN_same hsf hB k (A ++ newT R B A)) (closeN_same R k fun x => ?_)
      simp only [growSpec, List.mem_append, hn x, or_assoc]

/-- The facts closing adds over B from A: closeTN for as many rounds as closing B and A takes. -/
def closeTSpec (R : List Join.JRule) (B A : List Fact) : List Fact := closeTN R B (rounds R (B ++ A)) A

/-! The compiler closes over a table for roundsUB rounds (`@[csimp]` closeTSpec_eq_closeTSpecFast): each round adds a
candidate that B and the facts closed so far do not hold (freshT_cand), so as many rounds as there are candidates close
it (closeT_closed), and more rounds change nothing (closeTN_more). -/

/-- A fact a rule with another's consequent derives over candidates is a candidate. -/
theorem derive_cand {R : List Join.JRule} {P s : List Fact} (h : Sub s (cand R P)) {r r' : Join.JRule} (hr : r ∈ R)
    (hh : r'.head = r.head) (ho : r'.out = r.out) {x : Fact} (hd : x ∈ Join.derive s r') : x ∈ cand R P := by
  have hv : ∀ y ∈ x.2, y ∈ cvals R P := by
    intro y hy
    rcases Join.derive_vals hd y hy with ⟨g, hg, hyg⟩ | hy
    · exact vals_cand R P (mem_vals.mpr ⟨g, h g hg, hyg⟩)
    · rw [ho] at hy
      simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨r, hr, by simp only [outVals, List.mem_filterMap]; exact ⟨_, hy, rfl⟩⟩
  obtain ⟨h1, h2⟩ := derive_shape hd
  rw [hh] at h1
  rw [ho] at h2
  obtain ⟨ft, vs⟩ := x
  simp only at h1 h2 hv
  subst h1
  exact List.mem_eraseDups.mpr (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨vs, mem_tuples.mpr ⟨h2, hv⟩, rfl⟩⟩))

/-- A fact a round adds over candidates B and A is a candidate. -/
theorem freshT_cand {R : List Join.JRule} {P B A : List Fact} (h : Sub (B ++ A) (cand R P)) {x : Fact}
    (hx : x ∈ freshT R B A) : x ∈ cand R P := by
  simp only [freshT, List.mem_filter, List.mem_flatMap] at hx
  obtain ⟨⟨r, hr, r', hr', hd⟩, _⟩ := hx
  unfold fromLegs at hr'
  split at hr'
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr'
    have hs := deriveFrom_sub (Q := B ++ A) (D := A) (r := fromLeg r l) (l := l) rfl (saidOf_said l hl)
      (fun _ hv => List.mem_append_right _ hv)
    exact derive_cand (r' := fromLeg r l) h hr rfl rfl (hs x hd)
  · cases hr'

/-- The candidates B and A do not hold. -/
def unheldT (R : List Join.JRule) (P B A : List Fact) : Nat := (cand R P).countP fun f => !decide (f ∈ B ++ A)

/-- As many rounds over B as B and A leave candidates unheld close A. -/
theorem closeT_fuel (R : List Join.JRule) (P B : List Fact) :
    ∀ k A, Sub (B ++ A) (cand R P) → unheldT R P B A ≤ k → (newT R B (closeTN R B k A)).isEmpty = true
  | k, A, hs, hk => by
    by_cases he : (newT R B A).isEmpty = true
    · cases k <;> simp [closeTN, he]
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using he)
      have hxf : x ∈ freshT R B A := by simpa [newT, mem_ddS] using hx
      have hxc := freshT_cand hs hxf
      have hxn : x ∉ B ++ A := by
        unfold freshT at hxf
        simpa using (List.mem_filter.mp hxf).2
      have hg : Sub (B ++ (A ++ newT R B A)) (cand R P) := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y (List.mem_append_left _ hy)
        · rcases List.mem_append.mp hy with hy | hy
          · exact hs y (List.mem_append_right _ hy)
          · exact freshT_cand hs (by simpa [newT, mem_ddS] using hy)
      have hlt : unheldT R P B (A ++ newT R B A) < unheldT R P B A :=
        countP_lt _ _ _ (fun z _ hz => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append] at hz ⊢
          exact fun h => hz (h.elim Or.inl fun h => Or.inr (Or.inl h))) x hxc
          (by simpa using hxn) (by simp [hx])
      match k with
      | 0 => omega
      | k + 1 =>
        simp only [closeTN, he, ↓reduceIte, Bool.false_eq_true]
        exact closeT_fuel R P B k (A ++ newT R B A) hg (by omega)

theorem closeT_closed (R : List Join.JRule) (B A : List Fact) : (newT R B (closeTSpec R B A)).isEmpty = true :=
  closeT_fuel R (B ++ A) B _ A (sub_cand R (B ++ A)) List.countP_le_length

/-- Closing over B for more rounds than closing takes changes nothing. -/
theorem closeTN_more (R : List Join.JRule) (B : List Fact) : ∀ (k j : Nat) (A : List Fact),
    (newT R B (closeTN R B k A)).isEmpty = true → closeTN R B (k + j) A = closeTN R B k A
  | 0, j, A, h => by
    rw [Nat.zero_add]
    cases j with
    | zero => rfl
    | succ j => simp only [closeTN] at h ⊢; simp [h]
  | k + 1, j, A, h => by
    rw [Nat.add_right_comm]
    simp only [closeTN] at h ⊢
    by_cases he : (newT R B A).isEmpty = true
    · simp only [he, ↓reduceIte]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact closeTN_more R B k j _ h

/-- closeTSpec, closing for roundsUB rounds. -/
def closeTSpecFast (R : List Join.JRule) (B A : List Fact) : List Fact := closeTN R B (roundsUB R (B ++ A)) A

@[csimp] theorem closeTSpec_eq_closeTSpecFast : @closeTSpec = @closeTSpecFast := by
  funext R B A
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (rounds_le_roundsUB R (B ++ A))
  simp only [closeTSpecFast, hj]
  exact (closeTN_more R B _ j A (closeT_closed R B A)).symm

/-- The strata's closings from A over B, in order. -/
def closeStrataT : List (List Join.JRule) → List Fact → List Fact → List Fact
  | [], _, A => A
  | Rk :: rest, B, A => closeStrataT rest B (closeTSpec Rk B A)

/-- What a round adds is of a rule's consequent, joined from a fact, among those it starts from, that a leg the rule
says matches. -/
theorem newT_derived {R : List Join.JRule} {B A : List Fact} {f : Fact} (hf : f ∈ newT R B A) :
    ∃ r ∈ R, (f.1 = r.head ∧ f.2.length = r.out.length) ∧ ∃ l ∈ saidOf r, ∃ v, (l.ft, v) ∈ A := by
  simp only [newT, mem_ddS, freshT, List.mem_filter, List.mem_flatMap] at hf
  obtain ⟨⟨r, hr, r', hr', hd⟩, -⟩ := hf
  obtain ⟨-, l, hl, rfl⟩ := mem_fromLegs.mp hr'
  have hs := derive_shape (deriveFrom_sub (Q := B ++ A) (D := A) (r := fromLeg r l) (l := l) rfl (saidOf_said l hl)
    (fun _ hv => List.mem_append_right _ hv) f hd)
  refine ⟨r, hr, hs, l, hl, ?_⟩
  obtain ⟨σ, hA, -⟩ := deriveFrom_sound (q := fromLeg r l) (l := l) (denied := negLegs r) rfl
    (fun x hx => saidOf_said x ((fromLeg_perm hl).mem_iff.mp hx)) negLegs_denied hd
  exact ⟨_, hA⟩

/-- What holds of the facts a closing starts from, and of each consequent of a rule where it holds of a fact a leg the
rule says matches, holds of the facts the closing ends with. -/
theorem closeTN_all {R : List Join.JRule} {B : List Fact} {p : Fact → Prop}
    (step : ∀ r ∈ R, ∀ l ∈ saidOf r, ∀ v, p (l.ft, v) → ∀ f : Fact, f.1 = r.head → f.2.length = r.out.length → p f) :
    ∀ (k : Nat) (A : List Fact), (∀ f ∈ A, p f) → ∀ f ∈ closeTN R B k A, p f
  | 0, _, h => h
  | k + 1, A, h => by
    simp only [closeTN]
    split
    · exact h
    · refine closeTN_all step k _ fun f hf => (List.mem_append.mp hf).elim (h f) fun hf => ?_
      obtain ⟨r, hr, hs, l, hl, v, hv⟩ := newT_derived hf
      exact step r hr l hl v (h _ hv) f hs.1 hs.2

/-- And of those the strata's closings, in order, end with. -/
theorem closeStrataT_all {p : Fact → Prop} : ∀ (Rs : List (List Join.JRule)) (B A : List Fact),
    (∀ Rk ∈ Rs, ∀ r ∈ Rk, ∀ l ∈ saidOf r, ∀ v, p (l.ft, v) → ∀ f : Fact, f.1 = r.head → f.2.length = r.out.length →
      p f) → (∀ f ∈ A, p f) → ∀ f ∈ closeStrataT Rs B A, p f
  | [], _, _, _, h => h
  | Rk :: rest, B, A, hs, h => closeStrataT_all rest B _ (fun R hR => hs R (List.mem_cons_of_mem _ hR))
      (closeTN_all (hs Rk List.mem_cons_self) _ A h)

/-- The strata's closings from facts that hold a value at each position of M end with facts that do. -/
theorem closeStrataT_posOn {M : List (String × Nat)} {Rs : List (List Join.JRule)} (hR : ∀ Rk ∈ Rs, RulesPos M Rk)
    (B : List Fact) {A : List Fact} (h : PosOn M A) : PosOn M (closeStrataT Rs B A) :=
  closeStrataT_all Rs B A (fun Rk hk r hr _ _ _ _ _ h1 h2 p hp => by
    rw [h2]
    exact hR Rk hk r hr p (h1 ▸ hp)) h

theorem closeStrata_same : ∀ (Rs : List (List Join.JRule)) {s s' : List Fact}, Same s s' →
    Same (closeStrata Rs s) (closeStrata Rs s')
  | [], _, _, h => h
  | Rk :: rest, _, _, h => closeStrata_same rest (close_same_of_same Rk h)

/-- The strata closed from A over B, B holding what each rule, its said legs first, derives over B, reach with B the
facts the strata closed over B and A reach. -/
theorem closeStrataT_same {B : List Fact} : ∀ (Rs : List (List Join.JRule)),
    (∀ Rk ∈ Rs, ∀ r ∈ Rk, Join.saidFirst r.legs = r.legs) → (∀ Rk ∈ Rs, ∀ r ∈ Rk, Sub (Join.derive B r) B) →
    ∀ A, Same (B ++ closeStrataT Rs B A) (closeStrata Rs (B ++ A))
  | [], _, _, _ => same_refl _
  | Rk :: rest, hsf, hB, A =>
    same_trans (closeStrataT_same rest (fun R h => hsf R (List.mem_cons_of_mem _ h))
        (fun R h => hB R (List.mem_cons_of_mem _ h)) (closeTSpec Rk B A))
      (closeStrata_same rest (closeTN_same (hsf Rk List.mem_cons_self) (hB Rk List.mem_cons_self)
        (rounds Rk (B ++ A)) A))

/-- Closing facts that hold what each rule derives over them leaves them as they are. -/
theorem closeN_closed {R : List Join.JRule} {B : List Fact} (hB : ∀ r ∈ R, Sub (Join.derive B r) B) :
    ∀ k, closeN R k B = B
  | 0 => rfl
  | k + 1 => by
    have he : (newSpec R B).isEmpty = true := by
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
      intro x hx
      obtain ⟨hd, hn⟩ := mem_newSpec.mp hx
      obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hd
      exact hn (hB r hr x hxr)
    simp only [closeN, he, ↓reduceIte]

theorem closeStrata_closed {B : List Fact} : ∀ (Rs : List (List Join.JRule)),
    (∀ Rk ∈ Rs, ∀ r ∈ Rk, Sub (Join.derive B r) B) → closeStrata Rs B = B
  | [], _ => rfl
  | Rk :: rest, hB => by
    rw [closeStrata, closeSpec, closeN_closed (hB Rk List.mem_cons_self)]
    exact closeStrata_closed rest fun R h => hB R (List.mem_cons_of_mem _ h)

/-! ### A population fact type by fact type

A store holds its population fact type by fact type, as its tables do: an entry is a fact type with the rows of its
facts. A form that reads a fact type's rows from such a table (rowsT) asks only the table's entries, where one that
reads them from a population of facts (rowsF) asks every fact. Every form a constraint compiles to reads its population
through a reader (Reads), so it reads either. -/

/-- A population fact type by fact type: each fact type with the rows of its facts. -/
abbrev Tbl := List (String × List (List String))

/-- A table as an object: a sequence of entries ⟨fact type, ⟨row, …⟩⟩. -/
def tblObj (L : Tbl) : Obj := .q (L.map fun e => .q [.a e.1, .q (e.2.map row)])

/-- A table's facts, entry by entry. -/
def tblFacts (L : Tbl) : List Fact := L.flatMap fun e => e.2.map (e.1, ·)

theorem ofType_entry (e : String × List (List String)) (ft : String) :
    ofType (e.2.map (e.1, ·)) ft = if e.1 = ft then e.2 else [] := by
  by_cases h : e.1 = ft
  · simp [ofType, h, List.filter_map, Function.comp_def]
  · simp [ofType, h, List.filter_map, Function.comp_def]

theorem ofType_tblFacts (L : Tbl) (ft : String) :
    ofType (tblFacts L) ft = (L.filter (·.1 == ft)).flatMap (·.2) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [show tblFacts (e :: L) = e.2.map (e.1, ·) ++ tblFacts L from rfl, ofType_append, ih, ofType_entry]
    by_cases h : e.1 = ft
    · simp [h]
    · simp [h]

/-- A fact type's rows read from a table: its entries' rows, joined. -/
def rowsT (ft : String) : Form :=
  .comp (.prim "concat") (.comp (.alpha (.sel 2)) (.filter (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft))))))

theorem rowsT_reads (L : Tbl) : Reads rowsT (tblObj L) (tblFacts L) := by
  intro ft
  have hv : ∀ e : String × List (List String),
      evF (.comp (.prim "eq") (.pair (.sel 1) (.const (.a ft)))) (.q [.a e.1, .q (e.2.map row)]) =
        some (tv (e.1 == ft)) := by
    intro e
    rw [evF_comp, evF_pair, show evF (.sel 1) (.q [.a e.1, .q (e.2.map row)]) = some (.a e.1) from rfl, evF_const]
    simp only [Option.bind_some]
    rw [evF_prim, prim_eq]
    rfl
  rw [rowsT, evF_comp, evF_comp, tblObj, evF_filter _ _ (by
    intro y hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
    rw [hv]; rfl), Option.bind_some, List.filter_map, evF_alpha,
    mapM_map_some (evF (.sel 2)) _ (fun e : String × List (List String) => Obj.q (e.2.map row))]
  · simp only [Option.map_some, Option.bind_some, evF_prim]
    rw [prim_concat_map (fun e : String × List (List String) => e.2.map row), ofType_tblFacts, List.map_flatMap]
    congr 3
    apply List.filter_congr
    intro e _
    simp [hv, holds_tv]
  · intro e _
    rfl

/-- The state a closing from what a write adds reads: the table and the facts it has added. -/
def stT (L : Tbl) (A : List Fact) : Obj := .q [tblObj L, popObj A]

/-- A fact type's rows over the state: the table's, then the added facts'. -/
def rdS (ft : String) : Form := .comp (.prim "concat") (.pair (.comp (rowsT ft) (.sel 1)) (.comp (rowsF ft) (.sel 2)))

theorem rdS_reads (L : Tbl) (A : List Fact) : Reads rdS (stT L A) (tblFacts L ++ A) := by
  intro ft
  rw [rdS, evF_comp, evF_pair, evF_comp, show evF (.sel 1) (stT L A) = some (tblObj L) from rfl, Option.bind_some,
    rowsT_reads L ft, Option.bind_some, evF_comp, show evF (.sel 2) (stT L A) = some (popObj A) from rfl,
    Option.bind_some, rows_correct, Option.bind_some, Option.bind_some, evF_prim, prim_concat2, ofType_append,
    List.map_append]

/-- A fact type's rows among the added facts alone. -/
def rdA (ft : String) : Form := .comp (rowsF ft) (.sel 2)

theorem rdA_reads (L : Tbl) (A : List Fact) : Reads rdA (stT L A) A := by
  intro ft
  rw [rdA, evF_comp, show evF (.sel 2) (stT L A) = some (popObj A) from rfl, Option.bind_some, rows_correct]

/-- A reader with the literal facts Ls in place of the facts of their fact types. -/
def litRd (Ls : List Fact) (rd : String → Form) (ft : String) : Form :=
  if Ls.any (·.1 == ft) then .const (.q ((ofType Ls ft).map row)) else rd ft

theorem ofType_withLits (Ls P : List Fact) (ft : String) :
    ofType (withLits Ls P) ft = if Ls.any (·.1 == ft) then ofType Ls ft else ofType P ft := by
  rw [withLits, ofType_append]
  by_cases h : Ls.any (·.1 == ft) = true
  · have : ofType (P.filter fun f => !Ls.any fun g => g.1 == f.1) ft = [] := by
      simp only [ofType, List.filter_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro f _ hf
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hf
      obtain ⟨he, hn⟩ := hf
      rw [he] at hn
      rw [hn] at h
      exact Bool.false_ne_true h
    rw [this, List.nil_append]
    simp only [h, ↓reduceIte]
  · have hP : ofType (P.filter fun f => !Ls.any fun g => g.1 == f.1) ft = ofType P ft := by
      simp only [ofType, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro f _
      by_cases hf : f.1 = ft
      · subst hf; simp [h]
      · simp [hf]
    have hL : ofType Ls ft = [] := by
      simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro g hg he
      exact h (List.any_eq_true.mpr ⟨g, hg, by simp [he]⟩)
    rw [hP, hL, List.append_nil]
    simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem litRd_reads {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (Ls : List Fact) :
    Reads (litRd Ls rd) X (withLits Ls P) := by
  intro ft
  rw [litRd, ofType_withLits]
  split
  · rfl
  · exact hX ft

/-- A fact type's rows over the state, the table's alone. -/
def rdT (ft : String) : Form := .comp (rowsT ft) (.sel 1)

theorem rdT_reads (L : Tbl) (A : List Fact) : Reads rdT (stT L A) (tblFacts L) := by
  intro ft
  rw [rdT, evF_comp, show evF (.sel 1) (stT L A) = some (tblObj L) from rfl, Option.bind_some, rowsT_reads L ft]

/-- A reader applied to the part p of what it reads. -/
def onF (p : Form) (rd : String → Form) (ft : String) : Form := .comp (rd ft) p

theorem onF_reads {p : Form} {rd : String → Form} {X Y : Obj} {P : List Fact} (hp : evF p X = some Y)
    (hY : Reads rd Y P) : Reads (onF p rd) X P := by
  intro ft
  rw [onF, evF_comp, hp, Option.bind_some, hY ft]

/-- The facts of P of a fact type no literal fact of Ls is of: a population with the literal facts is these and Ls. -/
def noLits (Ls P : List Fact) : List Fact := P.filter fun f => !Ls.any fun g => g.1 == f.1

theorem mem_noLits {Ls P : List Fact} {f : Fact} : f ∈ noLits Ls P ↔ f ∈ P ∧ ∀ g ∈ Ls, g.1 ≠ f.1 := by
  simp only [noLits, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, ne_eq]

theorem ofType_noLits (Ls P : List Fact) (ft : String) :
    ofType (noLits Ls P) ft = if Ls.any (·.1 == ft) then [] else ofType P ft := by
  by_cases h : Ls.any (·.1 == ft) = true
  · simp only [h, ↓reduceIte]
    simp only [noLits, ofType, List.filter_filter, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro f _ hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hf
    obtain ⟨he, hn⟩ := hf
    rw [he] at hn
    rw [hn] at h
    exact Bool.false_ne_true h
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [noLits, ofType, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro f _
    by_cases hf : f.1 = ft
    · subst hf; simp [h]
    · simp [hf]

/-- A reader with no facts in place of the facts of the literal facts' fact types. -/
def noLitRd (Ls : List Fact) (rd : String → Form) (ft : String) : Form :=
  if Ls.any (·.1 == ft) then .const (.q []) else rd ft

theorem noLitRd_reads {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (Ls : List Fact) :
    Reads (noLitRd Ls rd) X (noLits Ls P) := by
  intro ft
  rw [noLitRd, ofType_noLits]
  split
  · rfl
  · exact hX ft

/-- The literal facts with a population hold the literal facts with a population it holds. -/
theorem withLits_sub_append (Ls B A : List Fact) : Sub (withLits Ls B) (withLits Ls (B ++ A)) := by
  intro f hf
  rw [mem_withLits] at hf ⊢
  rcases hf with ⟨hB, hg⟩ | hL
  · exact Or.inl ⟨List.mem_append_left _ hB, hg⟩
  · exact Or.inr hL

/-- The literal facts with B and A are held by those with B and the facts of A of no literal fact's fact type. -/
theorem withLits_append_sub (Ls B A : List Fact) : Sub (withLits Ls (B ++ A)) (withLits Ls B ++ noLits Ls A) := by
  intro f hf
  rw [mem_withLits] at hf
  rw [List.mem_append, mem_withLits, mem_noLits]
  rcases hf with ⟨hBA, hg⟩ | hL
  · rcases List.mem_append.mp hBA with hB | hA
    · exact Or.inl (Or.inl ⟨hB, hg⟩)
    · exact Or.inr ⟨hA, hg⟩
  · exact Or.inl (Or.inr hL)

/-- Over X: g over ⟨f's answer, X⟩ where f answers a nonempty sequence, else the empty sequence, so what g reads is
read only where f answers something. -/
def ifSomeF (f g : Form) : Form :=
  .comp (.cond (.comp (.prim "null") (.sel 1)) (.const (.q [])) g) (.pair f (.prim "id"))

theorem ifSomeF_correct {f g : Form} {X : Obj} {xs zs : List Obj} (hf : evF f X = some (.q xs))
    (hg : xs ≠ [] → evF g (.q [.q xs, X]) = some (.q zs)) (hz : xs = [] → zs = []) :
    evF (ifSomeF f g) X = some (.q zs) := by
  have hpair : evF (.pair f (.prim "id")) X = some (.q [.q xs, X]) := by
    simp [evF_pair, hf, evF_prim, prim_id]
  rw [ifSomeF, evF_comp, hpair, Option.bind_some]
  cases xs with
  | nil =>
    rw [evF_cond_T _ _ _ _ (by simp [evF_comp, evF_sel, evF_prim, prim_null, tv]), evF_const, hz rfl]
  | cons x xs =>
    rw [evF_cond_F _ _ _ _ (by simp [evF_comp, evF_sel, evF_prim, prim_null, tv])]
    exact hg (List.cons_ne_nil x xs)

/-! ### The verdicts over a reader -/

theorem holdRows_reads {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P) (ft : String)
    (ks : List Nat) : evF (holdRowsF ft ks rd) X = evF (holdRowsF ft ks) (popObj P) := by
  simp only [holdRowsF, evF_comp, hX ft, rows_correct]

/-- A membership test over a reader: its join, the literal facts read in place of the facts of their fact types. -/
def testRF (S : CSchema) (q : Join.JRule) (rd : String → Form) : Form := JoinForm.compileJR q (litRd (litsFor S q) rd)

theorem testRF_correct (S : CSchema) (q : Join.JRule) {rd : String → Form} {X : Obj} {P : List Fact}
    (hX : Reads rd X P) :
    evF (testRF S q rd) X = some (.q ((Join.derive (withLits S.lits P) q).map Fact.obj)) := by
  rw [testRF, JoinForm.compileJR_correctR (litRd_reads hX (litsFor S q)) q, derive_litsFor]

/-! ### A join from facts it is given, as a form -/

namespace JoinForm
open Join

/-- What a rule's consequent makes of rows read at the variables B: each row that passes the comparisons, its
consequent's fact. -/
def rowsOut (jr : JRule) (B : List Nat) (rows : List (List String)) : List Fact :=
  rows.filterMap fun r => if cmpsRow B r jr.cmps then (jr.out.mapM (outVal B r)).map (jr.head, ·) else none

/-- Over the rows of assignments, read at the variables they bind, the consequent makes the assignments' facts. -/
theorem rowsOut_envs (jr : JRule) (B : List Nat) (envs : List Env) (hd : ∀ e ∈ envs, Dom e B) :
    rowsOut jr B (envs.map (toRow B)) =
      envs.filterMap fun e => if cmpsOk e jr.cmps then (jr.out.mapM (inst e)).map (jr.head, ·) else none := by
  rw [rowsOut, List.filterMap_map]
  apply filterMap_congr'
  intro e he
  have ho : outVal B (toRow B e) = inst e := by
    funext a
    exact outVal_row (hd e he) a
  have hc : cmpsRow B (toRow B e) jr.cmps = cmpsOk e jr.cmps := by
    unfold cmpsRow cmpsOk
    rw [ho]
    congr 1
  simp only [Function.comp_apply, ho, hc]

/-- The consequent's form over the rows after the legs, as compileJR ends: each row that passes the comparisons made
its fact. -/
def outRowsF (jr : JRule) (fs : List Form) (B : List Nat) : Form :=
  .comp (.alpha (.comp (.prim "apndl") (.pair (.const (.a jr.head)) (listF fs)))) (passF B jr.cmps)

theorem evF_outRows (jr : JRule) (B : List Nat) (fs : List Form) (hm : jr.out.mapM (outF B) = some fs)
    (rows : List (List String)) (hlen : ∀ r ∈ rows, r.length = B.length) :
    evF (outRowsF jr fs B) (.q (rows.map row)) = some (.q ((rowsOut jr B rows).map Fact.obj)) := by
  have key : ∀ (rows : List (List String)), (∀ r ∈ rows, r.length = B.length) →
      (rows.map row).mapM (evF (.comp (.prim "apndl") (.pair (.const (.a jr.head)) (listF fs)))) =
        some ((rows.filterMap fun r => (jr.out.mapM (outVal B r)).map (jr.head, ·)).map Fact.obj) := by
    intro rows
    induction rows with
    | nil => intro _; rfl
    | cons r rows ih =>
      intro hr
      obtain ⟨vs, hv, hf⟩ := out_some _ r (hr r (by simp)) jr.out fs hm
      have he : evF (.comp (.prim "apndl") (.pair (.const (.a jr.head)) (listF fs))) (row r) =
          some (Fact.obj (jr.head, vs)) := by
        simp [evF_comp, evF_pair, evF_const, evF_listF, hf, evF_prim, prim_apndl, Fact.obj]
      simp [List.mapM_cons, he, ih (fun r' hr' => hr r' (by simp [hr'])), hv]
  have hlenF : ∀ r ∈ rows.filter (fun r => cmpsRow B r jr.cmps), r.length = B.length :=
    fun r hr => hlen r (List.mem_filter.mp hr).1
  rw [outRowsF, evF_comp, evF_passF _ _ _ hlen, Option.bind_some, evF_alpha, key _ hlenF, rowsOut,
    ← List.filterMap_filter]
  rfl

/-- A join from its first leg, as a form: the first leg's facts read by rd1 and every other leg's by rd, then the
consequent's form. -/
def compileFrom (jr : JRule) (rd1 rd : String → Form) : Form :=
  match jr.legs with
  | [] => .const (.q [])
  | l :: ls =>
    match jr.out.mapM (outF (legsB (nextB [] l) ls)) with
    | some fs =>
      .comp (outRowsF jr fs (legsB (nextB [] l) ls))
        (.comp (.sel 1) (.comp (legsF (nextB [] l) ls rd)
          (.comp (legForm [] l rd1) (.pair (.const (.q [.q []])) (.prim "id")))))
    | none => .const (.q [])

/-- The form answers what the join derives from the facts its first leg reads (deriveFrom). -/
theorem compileFrom_correct {rd1 rd : String → Form} {X : Obj} {Q D : List Fact} (h1 : Reads rd1 X D)
    (hX : Reads rd X Q) (jr : JRule) :
    evF (compileFrom jr rd1 rd) X = some (.q ((deriveFrom Q D jr).map Fact.obj)) := by
  obtain ⟨head, out, legs, cmps⟩ := jr
  cases legs with
  | nil => simp [compileFrom, deriveFrom, evF_const]
  | cons l ls =>
    have hd0 : ∀ e ∈ ([[]] : List Env), Dom e [] := by
      intro e he
      simp at he
      subst he
      intro i
      simp
    obtain ⟨hs1, hdom1⟩ := step_sim D l [] [[]] hd0
    rw [show ([[]] : List Env).map (toRow []) = [[]] from rfl, rowStep_fst] at hs1 hdom1
    have hr1 : (rowStep D ([], [[]]) l).2 = (step D [[]] l).map (toRow (nextB [] l)) := by rw [hs1]
    obtain ⟨hrows, hdom⟩ := sim_fold Q ls (nextB [] l) (step D [[]] l) hdom1
    have hlen1 : ∀ r ∈ (step D [[]] l).map (toRow (nextB [] l)), r.length = (nextB [] l).length := by
      intro r hr
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      simp [toRow]
    obtain ⟨hev, hB, hlen⟩ := evF_legsF hX ls (nextB [] l) _ hlen1
    rw [hB] at hrows hdom
    have hl1 := evF_legForm h1 [] l [[]] (by simp)
    rw [hr1] at hl1
    have hstart : evF (.pair (.const (.q [.q []])) (.prim "id")) X = some (stX [[]] X) := by
      simp [evF_pair, evF_const, evF_prim, prim_id, stX, row]
    have hout : deriveFrom Q D ⟨head, out, l :: ls, cmps⟩ =
        rowsOut ⟨head, out, l :: ls, cmps⟩ (legsB (nextB [] l) ls)
          ((ls.foldl (rowStep Q) (nextB [] l, (step D [[]] l).map (toRow (nextB [] l)))).2) := by
      rw [hrows, rowsOut_envs _ _ _ hdom]
      rfl
    rw [hout]
    simp only [compileFrom]
    split
    · rename_i fs hm
      rw [evF_comp, evF_comp, evF_comp, evF_comp, hstart, Option.bind_some, hl1, Option.bind_some, hev,
        Option.bind_some, stX, sel1, Option.bind_some, evF_outRows _ _ fs hm _ hlen]
    · rename_i hm
      rw [evF_const]
      congr 2
      rw [eq_comm, List.map_eq_nil_iff, rowsOut, List.filterMap_eq_nil_iff]
      intro r _
      simp [out_none _ r _ hm]

theorem legNegF_noDedupR (ft : String) (n : Nat) (cs : List Chk) (rd : String → Form)
    (hrd : ∀ ft, (rd ft).usesDedup = false) : (legNegF ft n cs rd).usesDedup = false := by
  simp [legNegF, legOnF, factOkF, Form.usesDedup, keepF_noDedup, jtestF_noDedup, hrd]

theorem legSemiF_noDedupR (ft : String) (n : Nat) (cs : List Chk) (rd : String → Form)
    (hrd : ∀ ft, (rd ft).usesDedup = false) : (legSemiF ft n cs rd).usesDedup = false := by
  simp [legSemiF, legOnF, factOkF, Form.usesDedup, keepF_noDedup, jtestF_noDedup, hrd]

theorem legForm_noDedupR (B : List Nat) (l : Leg) (rd : String → Form) (hrd : ∀ ft, (rd ft).usesDedup = false) :
    (legForm B l rd).usesDedup = false := by
  unfold legForm
  split
  · simp [legNegF_noDedupR _ _ _ rd hrd, Form.usesDedup]
  · split <;> simp [legSemiF_noDedupR _ _ _ rd hrd, legPosF, legPairsF_noDedup, legOnF, factOkF, Form.usesDedup,
      jtestF_noDedup, projF_noDedup, hrd]

theorem legsF_noDedupR (rd : String → Form) (hrd : ∀ ft, (rd ft).usesDedup = false) :
    ∀ (B : List Nat) (legs : List Leg), (legsF B legs rd).usesDedup = false
  | _, [] => rfl
  | B, l :: ls => by simp [legsF, Form.usesDedup, legForm_noDedupR B l rd hrd, legsF_noDedupR rd hrd (nextB B l) ls]

theorem outRowsF_noDedup (jr : JRule) (fs : List Form) (B : List Nat) (hf : ∀ f ∈ fs, f.usesDedup = false) :
    (outRowsF jr fs B).usesDedup = false := by
  simp [outRowsF, Form.usesDedup, listF_noDedup fs hf, passF_noDedup]

theorem compileFrom_noDedup (jr : JRule) (rd1 rd : String → Form) (h1 : ∀ ft, (rd1 ft).usesDedup = false)
    (hrd : ∀ ft, (rd ft).usesDedup = false) : (compileFrom jr rd1 rd).usesDedup = false := by
  unfold compileFrom
  split
  · rfl
  · split
    · rename_i fs hfs
      simp [Form.usesDedup, outRowsF_noDedup _ _ _ (outF_noDedup _ _ _ hfs), legsF_noDedupR rd hrd,
        legForm_noDedupR _ _ rd1 h1]
    · rfl

end JoinForm

/-! ### The uniqueness violations a write adds, from what it adds

A write adds a violation of a uniqueness constraint only with a fact of its fact type the table lacks: a pair of the
table's own facts offends it over the table alone. So the offending pairs over the closure that the table does not hold
both of are each fact over the closure paired with the facts over the closure the table lacks, where the table holds it,
and with every fact over the closure, where it does not. -/

theorem pairObj_inj {p q : List String × List String} (h : pairObj p = pairObj q) : p = q := by
  unfold pairObj at h
  injection h with h
  injection h with h1 h
  injection h with h2 _
  have e1 := beq_rows_eq p.1 q.1
  have e2 := beq_rows_eq p.2 q.2
  rw [h1, (DS.beq_iff _ _).mpr rfl] at e1
  rw [h2, (DS.beq_iff _ _).mpr rfl] at e2
  exact Prod.ext (of_decide_eq_true e1.symm) (of_decide_eq_true e2.symm)

theorem beq_pairs_eq (p q : List String × List String) : Obj.beq (pairObj p) (pairObj q) = decide (p = q) := by
  by_cases h : p = q
  · subst h
    rw [(DS.beq_iff _ _).mpr rfl, decide_eq_true rfl]
  · cases hb : Obj.beq (pairObj p) (pairObj q)
    · exact (decide_eq_false h).symm
    · exact absurd (pairObj_inj ((DS.beq_iff _ _).mp hb)) h

/-- Whether a pair of facts offends a uniqueness constraint over the positions ks: two facts that differ and agree,
each holding a value, at every position ks names (ucSpec's test). -/
def offends (ks : List Nat) (p : List String × List String) : Bool :=
  p.1 != p.2 && ks.all fun k => (p.1[k]?).isSome && p.1[k]? == p.2[k]?

theorem ucSpec_offends (P : List Fact) (ft : String) (ks : List Nat) :
    ucSpec P ft ks = ((ofType P ft).flatMap fun x => (ofType P ft).map fun y => (x, y)).filter (offends ks) := by
  simp only [ucSpec]
  apply List.filter_congr
  intro ⟨x, y⟩ _
  rfl

theorem mem_ucSpec {P : List Fact} {ft : String} {ks : List Nat} {x y : List String} :
    (x, y) ∈ ucSpec P ft ks ↔ x ∈ ofType P ft ∧ y ∈ ofType P ft ∧ offends ks (x, y) = true := by
  simp only [ucSpec_offends, List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, ht⟩
    exact ⟨ha, hb, ht⟩
  · rintro ⟨ha, hb, ht⟩
    exact ⟨⟨x, ha, y, hb, rfl, rfl⟩, ht⟩

/-- A pair offending a uniqueness constraint holds a value at every position it spans. -/
theorem offends_holds {ks : List Nat} {x y : List String} (hxy : offends ks (x, y) = true) :
    holdsAll ks x = true ∧ holdsAll ks y = true := by
  simp only [offends, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at hxy
  refine ⟨holdsAll_iff.mpr fun k hk => ?_, holdsAll_iff.mpr fun k hk => ?_⟩
  · obtain ⟨hs, -⟩ := hxy.2 k hk
    exact Classical.byContradiction fun hk' => by simp [List.getElem?_eq_none (Nat.le_of_not_lt hk')] at hs
  · obtain ⟨hs, he⟩ := hxy.2 k hk
    have hy : (y[k]?).isSome = true := by rw [← he]; exact hs
    exact Classical.byContradiction fun hk' => by simp [List.getElem?_eq_none (Nat.le_of_not_lt hk')] at hy

/-- The facts a fact over the closure is paired with: those of hC that rB lacks, where rB holds it, and every one of hC
where it does not. -/
def pickSpec (hC rB : List (List String)) (x : List String) : List (List String) :=
  if x ∈ rB then hC.filter (fun y => !decide (y ∈ rB)) else hC

/-- The pairs of facts of a uniqueness constraint's fact type over C that offend it and that B does not hold both of,
each fact over C that holds every position it spans paired as pickSpec says. -/
def ucNewSpec (C B : List Fact) (ft : String) (ks : List Nat) : List (List String × List String) :=
  (((ofType C ft).filter (holdsAll ks)).flatMap fun x =>
    (pickSpec ((ofType C ft).filter (holdsAll ks)) (ofType B ft) x).map fun y => (x, y)).filter (offends ks)

/-- Whether a pair offends a uniqueness constraint over ks and rB does not hold both its facts. -/
def offendsNew (ks : List Nat) (rB : List (List String)) (p : List String × List String) : Bool :=
  offends ks p && !(decide (p.1 ∈ rB) && decide (p.2 ∈ rB))

/-- They are the violations over C that are not violations over B, in the order ucSpec lists them. -/
theorem ucNewSpec_eq (C B : List Fact) (ft : String) (ks : List Nat) :
    except ((ucSpec C ft ks).map pairObj) ((ucSpec B ft ks).map pairObj) = (ucNewSpec C B ft ks).map pairObj := by
  rw [except_emb pairObj beq_pairs_eq]
  congr 1
  rw [ucSpec_offends C, List.filter_filter]
  refine Eq.trans (List.filter_congr (q := offendsNew ks (ofType B ft)) ?_) ?_
  · intro ⟨x, y⟩ _
    by_cases ht : offends ks (x, y) = true
    · by_cases hx : x ∈ ofType B ft <;> by_cases hy : y ∈ ofType B ft <;> simp [offendsNew, mem_ucSpec, hx, hy, ht]
    · simp [offendsNew, ht]
  rw [← pairs_filter (ofType C ft) (holdsAll ks) (offendsNew ks (ofType B ft))
    (fun x y h => offends_holds ((Bool.and_eq_true _ _).mp h).1)]
  simp only [ucNewSpec, List.filter_flatMap]
  congr 1
  funext x
  by_cases hx : x ∈ ofType B ft
  · simp only [pickSpec, hx, ↓reduceIte, List.filter_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro y _
    simp [offendsNew, hx, Bool.and_comm, Bool.and_assoc]
  · simp only [pickSpec, hx, ↓reduceIte]
    apply List.filter_congr
    intro p hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    simp [offendsNew, hx]

/-- Of ⟨fact, ⟨table's facts, facts the table lacks, facts⟩⟩: the fact paired with each fact the table lacks, where
the table holds it, and with each fact, where it does not. -/
def pickF : Form :=
  .cond (.comp (.prim "member") (.pair (.sel 1) (.comp (.sel 1) (.sel 2))))
    (.comp (.prim "distl") (.pair (.sel 1) (.comp (.sel 2) (.sel 2))))
    (.comp (.prim "distl") (.pair (.sel 1) (.comp (.sel 3) (.sel 2))))

theorem pickF_correct (x : List String) (hC rB : List (List String)) :
    evF pickF (.q [row x, .q [.q (rB.map row), .q ((hC.filter fun y => !decide (y ∈ rB)).map row),
      .q (hC.map row)]]) = some (.q ((pickSpec hC rB x).map fun y => pairObj (x, y))) := by
  generalize hE : Obj.q [.q (rB.map row), .q ((hC.filter fun y => !decide (y ∈ rB)).map row), .q (hC.map row)] = E
  have h1 : evF (.sel 1) (.q [row x, E]) = some (row x) := rfl
  have h2 : evF (.sel 2) (.q [row x, E]) = some E := rfl
  have e1 : evF (.sel 1) E = some (.q (rB.map row)) := by rw [← hE]; rfl
  have e2 : evF (.sel 2) E = some (.q ((hC.filter fun y => !decide (y ∈ rB)).map row)) := by rw [← hE]; rfl
  have e3 : evF (.sel 3) E = some (.q (hC.map row)) := by rw [← hE]; rfl
  have hm : evF (.comp (.prim "member") (.pair (.sel 1) (.comp (.sel 1) (.sel 2)))) (.q [row x, E]) =
      some (tv (decide (x ∈ rB))) := by
    rw [evF_comp, evF_pair, h1, evF_comp, h2]
    simp only [Option.bind_some]
    rw [e1]
    simp only [Option.bind_some]
    rw [evF_prim, prim_member, any_beq_emb row beq_rows_eq]
    by_cases h : x ∈ rB <;> simp [h]
  have hd : ∀ (ys : List (List String)) (k : Nat), evF (.sel k) E = some (.q (ys.map row)) →
      evF (.comp (.prim "distl") (.pair (.sel 1) (.comp (.sel k) (.sel 2)))) (.q [row x, E]) =
        some (.q (ys.map fun y => pairObj (x, y))) := by
    intro ys k hk
    rw [evF_comp, evF_pair, h1, evF_comp, h2]
    simp only [Option.bind_some]
    rw [hk]
    simp only [Option.bind_some]
    rw [evF_prim, prim_distl, List.map_map]
    rfl
  by_cases hx : x ∈ rB
  · rw [pickF, evF_cond_T _ _ _ _ (by rw [hm]; simp [hx, tv]), hd _ 2 e2]
    simp [pickSpec, hx]
  · rw [pickF, evF_cond_F _ _ _ _ (by rw [hm]; simp [hx, tv]), hd _ 3 e3]
    simp [pickSpec, hx]

/-- Over ⟨closure state, table state⟩: the pairs of facts over the closure that offend a uniqueness constraint over ft
and the positions ks it spans and that the table does not hold both of (ucNewSpec), each fact type's facts read by rd:
each fact over the closure that holds every spanned position, paired with those the table lacks (exceptF) where the
table holds it and with every one where it does not (pickF), each pair tested as ucViolF tests one. Its pairs number
the closure's facts of the fact type for each one the table lacks, where ucViolF's number their square. -/
def ucNewF (ft : String) (ks : List Nat) (rd : String → Form) : Form :=
  .comp (.filter (testF ks)) (.comp (.prim "concat") (.comp (.alpha pickF) (.comp (.prim "distr")
    (.comp (.pair (.sel 1) (listF [.sel 2, exceptF, .sel 1]))
      (.pair (.comp (holdRowsF ft ks rd) (.sel 1)) (.comp (rd ft) (.sel 2)))))))

theorem ucNewF_correct {rd : String → Form} {XC XB : Obj} {C B : List Fact} (hXC : Reads rd XC C)
    (hXB : Reads rd XB B) (ft : String) (ks : List Nat) :
    evF (ucNewF ft ks rd) (.q [XC, XB]) = some (.q ((ucNewSpec C B ft ks).map pairObj)) := by
  have hh : evF (.comp (holdRowsF ft ks rd) (.sel 1)) (.q [XC, XB]) =
      some (.q (((ofType C ft).filter (holdsAll ks)).map row)) := by
    rw [evF_comp, show evF (.sel 1) (.q [XC, XB]) = some XC from rfl, Option.bind_some, holdRows_reads hXC,
      holdRows_correct, ofType_keep]
  have hb : evF (.comp (rd ft) (.sel 2)) (.q [XC, XB]) = some (.q ((ofType B ft).map row)) := by
    rw [evF_comp, show evF (.sel 2) (.q [XC, XB]) = some XB from rfl, Option.bind_some, hXB ft]
  have hheld : ∀ x ∈ (ofType C ft).filter (holdsAll ks), holdsAll ks x = true := fun x hx => (List.mem_filter.mp hx).2
  simp only [ucNewSpec]
  generalize (ofType C ft).filter (holdsAll ks) = hC at hh hheld ⊢
  generalize ofType B ft = rB at hb ⊢
  have h0 : evF (.pair (.comp (holdRowsF ft ks rd) (.sel 1)) (.comp (rd ft) (.sel 2))) (.q [XC, XB]) =
      some (.q [.q (hC.map row), .q (rB.map row)]) := by
    rw [evF_pair, hh, hb]
    rfl
  have hE : evF (listF [.sel 2, exceptF, .sel 1]) (.q [.q (hC.map row), .q (rB.map row)]) =
      some (.q [.q (rB.map row), .q ((hC.filter fun y => !decide (y ∈ rB)).map row), .q (hC.map row)]) := by
    have ee : evF exceptF (.q [.q (hC.map row), .q (rB.map row)]) =
        some (.q ((hC.filter fun y => !decide (y ∈ rB)).map row)) := by
      rw [exceptF_correct, except_emb row beq_rows_eq]
      simp only [Option.some.injEq, Obj.q.injEq]
      congr 1
      apply List.filter_congr
      intro y _
      by_cases h : y ∈ rB <;> simp [h]
    rw [evF_listF]
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
    rw [show evF (.sel 2) (.q [.q (hC.map row), .q (rB.map row)]) = some (.q (rB.map row)) from rfl, ee,
      show evF (.sel 1) (.q [.q (hC.map row), .q (rB.map row)]) = some (.q (hC.map row)) from rfl]
    rfl
  have hP : evF (.pair (.sel 1) (listF [.sel 2, exceptF, .sel 1])) (.q [.q (hC.map row), .q (rB.map row)]) =
      some (.q [.q (hC.map row), .q [.q (rB.map row), .q ((hC.filter fun y => !decide (y ∈ rB)).map row),
        .q (hC.map row)]]) := by
    rw [evF_pair, show evF (.sel 1) (.q [.q (hC.map row), .q (rB.map row)]) = some (.q (hC.map row)) from rfl, hE]
    rfl
  have hal : ((hC.map row).map fun y => Obj.q [y, .q [.q (rB.map row),
      .q ((hC.filter fun y => !decide (y ∈ rB)).map row), .q (hC.map row)]]).mapM (evF pickF) =
        some (hC.map fun x => Obj.q ((pickSpec hC rB x).map fun y => pairObj (x, y))) := by
    rw [List.map_map, List.mapM_map]
    exact mapM_some _ _ hC fun x _ => pickF_correct x hC rB
  rw [ucNewF, evF_comp, evF_comp, evF_comp, evF_comp, evF_comp, h0, Option.bind_some, hP, Option.bind_some,
    evF_prim, prim_distr, Option.bind_some, evF_alpha, hal, Option.map_some, Option.bind_some, evF_prim,
    prim_concat_map, Option.bind_some]
  rw [evF_filter _ _ (by
    intro o ho
    obtain ⟨x, hx, ho'⟩ := List.mem_flatMap.mp ho
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho'
    have hy' : y ∈ hC := by
      unfold pickSpec at hy
      split at hy
      · exact (List.mem_filter.mp hy).1
      · exact hy
    have hall : ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      simp [List.getElem?_eq_getElem (holdsAll_iff.mp (hheld x hx) k hk),
        List.getElem?_eq_getElem (holdsAll_iff.mp (hheld y hy') k hk)]
    have := test_val x y ks
    simp only [hall, ↓reduceIte] at this
    rw [this]
    rfl)]
  congr 2
  have hp : (hC.flatMap fun x => (pickSpec hC rB x).map fun y => pairObj (x, y)) =
      (hC.flatMap fun x => (pickSpec hC rB x).map fun y => (x, y)).map pairObj := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  rw [hp, List.filter_map]
  congr 1
  apply List.filter_congr
  intro ⟨x, y⟩ _
  simp only [Function.comp, test_holds, offends]

theorem ucNewF_except {rd : String → Form} {XC XB : Obj} {C B : List Fact} (hXC : Reads rd XC C)
    (hXB : Reads rd XB B) (ft : String) (ks : List Nat) :
    evF (ucNewF ft ks rd) (.q [XC, XB]) =
      some (.q (except ((ucSpec C ft ks).map pairObj) ((ucSpec B ft ks).map pairObj))) := by
  rw [ucNewF_correct hXC hXB, ucNewSpec_eq]

/-! ### Closing from what a write adds, as forms

The state a closing round works on is ⟨table, added facts, pending⟩: the table B is read through rdS and rdA, and only
the added facts and the derived facts they lack are carried as facts. -/

/-- What a join from its first leg derives over ⟨table, added facts⟩, asked only where the added facts hold a fact of
its first leg's fact type. -/
def fromF (r : Join.JRule) : Form :=
  match r.legs with
  | [] => .const (.q [])
  | l :: _ => .cond (.comp (anyOfF [l.ft]) (.sel 2)) (JoinForm.compileFrom r rdA rdS) (.const (.q []))

theorem fromF_correct (L : Tbl) (A : List Fact) (r : Join.JRule) (hl : ∀ l ls, r.legs = l :: ls → l.neg = false) :
    evF (fromF r) (stT L A) = some (popObj (Join.deriveFrom (tblFacts L ++ A) A r)) := by
  have hj := JoinForm.compileFrom_correct (rdA_reads L A) (rdS_reads L A) r
  unfold fromF
  split
  · rename_i hr
    simp [Join.deriveFrom, hr, evF_const, popObj]
  · rename_i l ls hr
    have hg : evF (.comp (anyOfF [l.ft]) (.sel 2)) (stT L A) = some (tv (A.any fun x => [l.ft].contains x.1)) := by
      rw [evF_comp, show evF (.sel 2) (stT L A) = some (popObj A) from rfl, Option.bind_some, anyOfF_correct]
    cases h : A.any fun x => [l.ft].contains x.1
    · rw [h] at hg
      have hD : ofType A l.ft = [] := by
        simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
        intro f hf he
        simp only [List.any_eq_false, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at h
        exact h f hf he
      rw [evF_cond_F _ _ _ _ hg, evF_const, Join.deriveFrom_nil hr (hl l ls hr) hD]
      rfl
    · rw [h] at hg
      rw [evF_cond_T _ _ _ _ hg, hj]
      rfl

/-- What a join derives is of its fact type. -/
theorem deriveFrom_head {Q D : List Fact} {r : Join.JRule} {f : Fact} (h : f ∈ Join.deriveFrom Q D r) :
    f.1 = r.head := by
  unfold Join.deriveFrom at h
  split at h
  · cases h
  · obtain ⟨e, _, he⟩ := List.mem_filterMap.mp h
    split at he
    · cases hm : r.out.mapM (Join.inst e) with
      | none =>
        rw [hm] at he
        cases he
      | some vs =>
        rw [hm] at he
        simp only [Option.map_some, Option.some.injEq] at he
        subst he
        rfl
    · cases he

/-- What a rule's joins from its said legs derive from the added facts, as the rule derives each fact. -/
def fromSpec (B A : List Fact) (r : Join.JRule) : List Fact := (fromLegs r).flatMap (Join.deriveFrom (B ++ A) A)

/-- Of those, what the table and the added facts lack. -/
def freshRSpec (B A : List Fact) (r : Join.JRule) : List Fact :=
  (fromSpec B A r).filter fun f => !decide (f ∈ B ++ A)

theorem freshT_rules (R : List Join.JRule) (B A : List Fact) : freshT R B A = R.flatMap (freshRSpec B A) := by
  rw [freshT, List.filter_flatMap]
  rfl

/-- Over ⟨table, added facts⟩: what a rule's joins from its said legs derive from the added facts that the table and
the added facts lack. A fact the rule derives is of the rule's fact type, so whether the table or the added facts hold
it is asked of that fact type's rows alone, the rows shared by every such question. -/
def freshRF (r : Join.JRule) : Form :=
  .comp (.alpha (.sel 1))
    (.comp (.filter (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2)))))
      (.comp (.prim "distr") (.pair (catF ((fromLegs r).map fromF)) (rdS r.head))))

theorem notMemberRow (f : Fact) (rs : List (List String)) :
    evF (.comp (.prim "not") (.comp (.prim "member") (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2))))
      (.q [f.obj, .q (rs.map row)]) = some (tv !(decide (f.2 ∈ rs))) := by
  have h1 : evF (.comp (.prim "tl") (.sel 1)) (.q [f.obj, .q (rs.map row)]) = some (row f.2) := by
    rw [evF_comp, show evF (.sel 1) (.q [f.obj, .q (rs.map row)]) = some f.obj from rfl, Option.bind_some, Fact.obj,
      evF_prim, prim_tl]
    rfl
  rw [evF_comp, evF_comp, evF_pair, h1, show evF (.sel 2) (.q [f.obj, .q (rs.map row)]) = some (.q (rs.map row))
    from rfl]
  simp only [Option.bind_some]
  rw [evF_prim, prim_member, any_beq_emb row beq_rows_eq, Option.bind_some, evF_prim, prim_not]
  congr

theorem freshRF_correct (L : Tbl) (A : List Fact) (r : Join.JRule) :
    evF (freshRF r) (stT L A) = some (popObj (freshRSpec (tblFacts L) A r)) := by
  have hhead : ∀ f ∈ fromSpec (tblFacts L) A r, f.1 = r.head := by
    intro f hf
    obtain ⟨r', hr', hf'⟩ := List.mem_flatMap.mp hf
    obtain ⟨_, l, _, rfl⟩ := mem_fromLegs.mp hr'
    have h := deriveFrom_head hf'
    exact h
  have hc := cat_obj (stT L A) ((fromLegs r).map fun r' =>
      (fromF r', (Join.deriveFrom (tblFacts L ++ A) A r').map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hfv
      obtain ⟨_, l, hl, rfl⟩ := mem_fromLegs.mp hr'
      dsimp only
      refine fromF_correct L A _ (fun l' ls hl' => ?_)
      simp only [fromLeg, List.cons_append, List.cons.injEq] at hl'
      obtain ⟨rfl, -⟩ := hl'
      exact saidOf_said _ hl)
  have hfs : ((fromLegs r).map fun r' => (fromF r', (Join.deriveFrom (tblFacts L ++ A) A r').map Fact.obj)).map
      Prod.fst = (fromLegs r).map fromF := by simp [List.map_map, Function.comp_def]
  have hsnd : ((fromLegs r).map fun r' => (fromF r', (Join.deriveFrom (tblFacts L ++ A) A r').map Fact.obj)).flatMap
      Prod.snd = (fromSpec (tblFacts L) A r).map Fact.obj := by
    simp [fromSpec, List.flatMap_map, List.map_flatMap]
  rw [hfs, hsnd] at hc
  rw [freshRF, evF_comp, evF_comp, evF_comp, evF_pair, hc, rdS_reads L A r.head]
  simp only [Option.bind_some]
  rw [evF_prim, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
      intro y hy
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
      simp only [Function.comp_apply]
      rw [notMemberRow]
      rfl)]
  simp only [Option.bind_some]
  rw [List.filter_map, evF_alpha, List.mapM_map]
  have hs : ∀ f ∈ (fromSpec (tblFacts L) A r).filter ((fun y => holds (evF (.comp (.prim "not") (.comp (.prim "member")
      (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2)))) y)) ∘ (fun y => Obj.q [y, .q ((ofType (tblFacts L ++ A)
        r.head).map row)]) ∘ Fact.obj),
      (evF (.sel 1) ∘ ((fun y => Obj.q [y, .q ((ofType (tblFacts L ++ A) r.head).map row)]) ∘ Fact.obj)) f =
        some f.obj := by
    intro f _
    rfl
  rw [mapM_some _ _ _ hs]
  have hfl : (fromSpec (tblFacts L) A r).filter ((fun y => holds (evF (.comp (.prim "not") (.comp (.prim "member")
      (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2)))) y)) ∘ (fun y => Obj.q [y, .q ((ofType (tblFacts L ++ A)
        r.head).map row)]) ∘ Fact.obj) = freshRSpec (tblFacts L) A r := by
    rw [freshRSpec]
    apply List.filter_congr
    intro f hf
    simp only [Function.comp_apply, notMemberRow, holds_tv]
    have he : f = (r.head, f.2) := Prod.ext (hhead f hf) rfl
    have hm : f.2 ∈ ofType (tblFacts L ++ A) r.head ↔ f ∈ tblFacts L ++ A := by
      rw [mem_ofType, ← he]
    simp only [hm]
  rw [hfl]
  rfl

/-- Over ⟨table, added facts⟩: what every rule derives from the added facts that the table and the added facts lack,
rule by rule. -/
def freshTF (R : List Join.JRule) : Form := catF (R.map freshRF)

theorem freshTF_correct (L : Tbl) (A : List Fact) (R : List Join.JRule) :
    evF (freshTF R) (stT L A) = some (popObj (freshT R (tblFacts L) A)) := by
  have hc := cat_obj (stT L A) (R.map fun r => (freshRF r, (freshRSpec (tblFacts L) A r).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hfv
      exact freshRF_correct L A r)
  have hfs : (R.map fun r => (freshRF r, (freshRSpec (tblFacts L) A r).map Fact.obj)).map Prod.fst = R.map freshRF := by
    simp [List.map_map, Function.comp_def]
  rw [hfs] at hc
  rw [freshTF, hc, freshT_rules]
  simp [popObj, List.flatMap_map, List.map_flatMap]

theorem rdS_noDedup (ft : String) : (rdS ft).usesDedup = false := rfl
theorem rdA_noDedup (ft : String) : (rdA ft).usesDedup = false := rfl

theorem fromF_noDedup (r : Join.JRule) : (fromF r).usesDedup = false := by
  unfold fromF
  split
  · rfl
  · simp [Form.usesDedup, anyOfF, JoinForm.compileFrom_noDedup _ _ _ rdA_noDedup rdS_noDedup]

theorem freshRF_noDedup (r : Join.JRule) : (freshRF r).usesDedup = false := by
  have : (catF ((fromLegs r).map fromF)).usesDedup = false :=
    catF_noDedup _ (by intro f hf; obtain ⟨r', _, rfl⟩ := List.mem_map.mp hf; exact fromF_noDedup r')
  simp [freshRF, Form.usesDedup, this, rdS_noDedup]

theorem freshTF_noDedup (R : List Join.JRule) : (freshTF R).usesDedup = false :=
  catF_noDedup _ (by intro f hf; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact freshRF_noDedup r)

/-- Over ⟨table, added facts, pending⟩: whether a derived fact is pending. -/
def pendT : Form := .comp (.prim "not") (.comp (.prim "null") (.sel 3))

theorem pendT_correct (X : Obj) (A ds : List Fact) :
    evF pendT (.q [X, popObj A, popObj ds]) = some (tv !ds.isEmpty) := by
  rw [pendT, evF_comp, evF_comp, show evF (.sel 3) (.q [X, popObj A, popObj ds]) = some (popObj ds) from rfl,
    Option.bind_some, show popObj ds = Obj.q (ds.map Fact.obj) from rfl, evF_prim, prim_null, Option.bind_some,
    evF_prim, prim_not, List.isEmpty_map]

/-- The table and the added facts, with the derived facts they lack pending. -/
def withFreshTF (R : List Join.JRule) : Form := listF [.sel 1, .sel 2, freshTF R]

theorem withFreshTF_correct (L : Tbl) (A : List Fact) (R : List Join.JRule) :
    evF (withFreshTF R) (stT L A) = some (.q [tblObj L, popObj A, popObj (freshT R (tblFacts L) A)]) := by
  have h1 : evF (.sel 1) (stT L A) = some (tblObj L) := rfl
  have h2 : evF (.sel 2) (stT L A) = some (popObj A) := rfl
  rw [withFreshTF, evF_listF]
  simp [List.mapM_cons, h1, h2, freshTF_correct]

theorem withFreshTF_noDedup (R : List Join.JRule) : (withFreshTF R).usesDedup = false := by
  simp [withFreshTF, listF, Form.usesDedup, freshTF_noDedup]

/-- A closing round over ⟨table, added facts, the derived facts they and the table lack⟩: the added facts grown by
those facts, each once (addF), then the derived facts the grown ones and the table lack. -/
def roundTV (R : List Join.JRule) : V :=
  form "COMP" [(withFreshTF R).toV,
    form "CONS" [(Form.sel 1).toV, form "COMP" [addF.toV, form "CONS" [(Form.sel 2).toV, (Form.sel 3).toV]]]]

/-- Closing's rounds from what a write adds: lambda's WHILE over whether a derived fact is pending and the round. -/
def roundsTV (R : List Join.JRule) : V := form "WHILE" [pendT.toV, roundTV R]

/-- Closing from what a write adds, over ⟨table, added facts⟩: the derived facts they lack, the rounds, then the table
and the added facts. -/
def closeTV (R : List Join.JRule) : V :=
  form "COMP" [(Form.pair (.sel 1) (.sel 2)).toV, roundsTV R, (withFreshTF R).toV]

/-- The strata's closings from what a write adds, in order. -/
def closeStrataTV : List (List Join.JRule) → V
  | [] => .s "id"
  | [Rk] => closeTV Rk
  | Rk :: Rj :: rest => form "COMP" [closeStrataTV (Rj :: rest), closeTV Rk]

theorem newT_isEmpty (R : List Join.JRule) (B A : List Fact) : (newT R B A).isEmpty = (freshT R B A).isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, newT, mem_ddS]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hdd : DedupSpec defs reg)
include hd hdd

/-- The mu answers a closing round over ⟨table, added facts, the derived facts they lack⟩: the grown facts and the
derived facts they lack. -/
theorem roundTV_den (R : List Join.JRule) (L : Tbl) (A : List Fact) :
    Den defs reg (roundTV R) (Obj.q [tblObj L, popObj A, popObj (freshT R (tblFacts L) A)]).toV =
      some (Obj.q [tblObj L, popObj (A ++ newT R (tblFacts L) A),
        popObj (freshT R (tblFacts L) (A ++ newT R (tblFacts L) A))]).toV := by
  have hb := hd.base
  rw [roundTV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons2 hd.toBaseDefs, bridge_pure hd (.sel 1) rfl _ (tblObj L) (by rw [evF_sel]; rfl), Option.bind_some,
    Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons2 hd.toBaseDefs, bridge_pure hd (.sel 2) rfl _ (popObj A) (by rw [evF_sel]; rfl), Option.bind_some,
    bridge_pure hd (.sel 3) rfl _ (popObj (freshT R (tblFacts L) A)) (by rw [evF_sel]; rfl)]
  simp only [Option.map_some, Option.bind_some]
  have hq : V.q #[(popObj A).toV, (popObj (freshT R (tblFacts L) A)).toV] =
      (Obj.q [popObj A, popObj (freshT R (tblFacts L) A)]).toV := by simp [Obj.toV, Obj.toVL]
  rw [hq, addF_den hd hdd]
  simp only [Option.map_some, Option.bind_some]
  have hq2 : V.q #[(tblObj L).toV, (popObj (A ++ ddS (freshT R (tblFacts L) A))).toV] =
      (stT L (A ++ newT R (tblFacts L) A)).toV := by simp [stT, newT]
  rw [hq2, bridge_pure hd _ (withFreshTF_noDedup R) _ _ (withFreshTF_correct L _ R)]

/-- Where k rounds close the added facts, closing's rounds, run by the mu, answer the facts k rounds leave. -/
theorem roundsTV_den (R : List Join.JRule) (L : Tbl) :
    ∀ k A, (newT R (tblFacts L) (closeTN R (tblFacts L) k A)).isEmpty = true →
      Den defs reg (roundsTV R) (Obj.q [tblObj L, popObj A, popObj (freshT R (tblFacts L) A)]).toV =
        some (Obj.q [tblObj L, popObj (closeTN R (tblFacts L) k A),
          popObj (freshT R (tblFacts L) (closeTN R (tblFacts L) k A))]).toV
  | 0, A, h => by
    rw [roundsTV, Den_while defs reg hd.while_, bridge_pure hd _ rfl _ _ (pendT_correct (tblObj L) A _),
      Option.bind_some, isT_toV, holds_tv]
    simp only [closeTN] at h ⊢
    rw [newT_isEmpty] at h
    simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | k + 1, A, h => by
    rw [roundsTV, Den_while defs reg hd.while_, bridge_pure hd _ rfl _ _ (pendT_correct (tblObj L) A _),
      Option.bind_some, isT_toV, holds_tv]
    by_cases he : (newT R (tblFacts L) A).isEmpty = true
    · simp only [closeTN, he, ↓reduceIte] at h ⊢
      rw [newT_isEmpty] at he
      simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have hc : closeTN R (tblFacts L) (k + 1) A = closeTN R (tblFacts L) k (A ++ newT R (tblFacts L) A) := by
        simp [closeTN, he]
      rw [hc] at h ⊢
      rw [newT_isEmpty] at he
      simp only [Bool.not_eq_true] at he
      simp only [he, Bool.not_false, ↓reduceIte]
      rw [roundTV_den hd hdd R L A, Option.bind_some]
      exact roundsTV_den R L k _ h

/-- Where k rounds close the added facts, the mu answers closing from them as the rounds do. -/
theorem closeTV_den (R : List Join.JRule) (L : Tbl) (k : Nat) (A : List Fact)
    (h : (newT R (tblFacts L) (closeTN R (tblFacts L) k A)).isEmpty = true) :
    Den defs reg (closeTV R) (stT L A).toV = some (stT L (closeTN R (tblFacts L) k A)).toV := by
  have hb := hd.base
  rw [closeTV, Den_comp defs reg hb.comp, compL, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [bridge_pure hd _ (withFreshTF_noDedup R) _ _ (withFreshTF_correct L A R), Option.bind_some,
    roundsTV_den hd hdd R L k A h, Option.bind_some,
    bridge_pure hd (.pair (.sel 1) (.sel 2)) rfl _ (stT L (closeTN R (tblFacts L) k A)) (by
      simp [evF_pair, evF_sel, stT])]

end mu

/-! ### The violations a write adds, from what it adds

A write adds a violation only with a fact the table lacks, so each constraint's added violations are found from the
facts the write adds outward, never by listing the constraint's violations over the whole store: a uniqueness
constraint's from its fact type's added facts and the facts sharing their key, a mandatory constraint's from the role
players the write adds, a membership test's from the facts it derives from the added facts, and an external
uniqueness's from the rows its join derives from them and the rows sharing their key. None asks that the table hold no
violation: each lists, with the same members, the violations over the table and the added facts that the table alone
does not have. -/

/-- What a join from its first leg derives over ⟨table, added facts⟩, the literal facts Ls read in place of the facts of
their fact types, asked only where the added facts hold a fact of its first leg's fact type. -/
def fromLF (Ls : List Fact) (r : Join.JRule) : Form :=
  match r.legs with
  | [] => .const (.q [])
  | l :: _ => .cond (.comp (anyOfF [l.ft]) (.sel 2)) (JoinForm.compileFrom r (noLitRd Ls rdA) (litRd Ls rdS))
      (.const (.q []))

theorem fromLF_correct (Ls : List Fact) (L : Tbl) (A : List Fact) (r : Join.JRule)
    (hl : ∀ l ls, r.legs = l :: ls → l.neg = false) :
    evF (fromLF Ls r) (stT L A) =
      some (popObj (Join.deriveFrom (withLits Ls (tblFacts L ++ A)) (noLits Ls A) r)) := by
  have hj := JoinForm.compileFrom_correct (noLitRd_reads (rdA_reads L A) Ls) (litRd_reads (rdS_reads L A) Ls) r
  unfold fromLF
  split
  · rename_i hr
    simp [Join.deriveFrom, hr, evF_const, popObj]
  · rename_i l ls hr
    have hg : evF (.comp (anyOfF [l.ft]) (.sel 2)) (stT L A) = some (tv (A.any fun x => [l.ft].contains x.1)) := by
      rw [evF_comp, show evF (.sel 2) (stT L A) = some (popObj A) from rfl, Option.bind_some, anyOfF_correct]
    cases h : A.any fun x => [l.ft].contains x.1
    · rw [h] at hg
      have hD : ofType (noLits Ls A) l.ft = [] := by
        rw [ofType_noLits]
        split
        · rfl
        · simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
          intro f hf he
          simp only [List.any_eq_false, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at h
          exact h f hf he
      rw [evF_cond_F _ _ _ _ hg, evF_const, Join.deriveFrom_nil hr (hl l ls hr) hD]
      rfl
    · rw [h] at hg
      rw [evF_cond_T _ _ _ _ hg, hj]
      rfl

/-- Over ⟨xs, ys⟩, sequences of rows: the pairs of a row of xs with a row of ys that offend a uniqueness constraint over
the positions ks. -/
def crossF (ks : List Nat) : Form :=
  .comp (.filter (testF ks)) (.comp (.prim "concat") (.comp (.alpha (.prim "distl")) (.prim "distr")))

theorem crossF_correct (ks : List Nat) (xs ys : List (List String)) (hx : ∀ x ∈ xs, holdsAll ks x = true)
    (hy : ∀ y ∈ ys, holdsAll ks y = true) :
    evF (crossF ks) (.q [.q (xs.map row), .q (ys.map row)]) =
      some (.q (((xs.flatMap fun x => ys.map fun y => (x, y)).filter (offends ks)).map pairObj)) := by
  have hd : ∀ x : List String, evF (.prim "distl") (.q [row x, .q (ys.map row)]) =
      some (.q (ys.map fun y => pairObj (x, y))) := by
    intro x
    simp [evF_prim, prim_distl, pairObj, Function.comp_def]
  have hal : ((xs.map row).map fun x => Obj.q [x, .q (ys.map row)]).mapM (evF (.prim "distl")) =
      some (xs.map fun x => Obj.q (ys.map fun y => pairObj (x, y))) := by
    rw [List.map_map, List.mapM_map]
    exact mapM_some _ _ xs fun x _ => hd x
  rw [crossF, evF_comp, evF_comp, evF_comp, evF_prim, prim_distr, Option.bind_some, evF_alpha, hal,
    Option.map_some, Option.bind_some, evF_prim, prim_concat_map, Option.bind_some]
  rw [evF_filter _ _ (by
    intro o ho
    obtain ⟨x, hxm, ho'⟩ := List.mem_flatMap.mp ho
    obtain ⟨y, hym, rfl⟩ := List.mem_map.mp ho'
    have hall : ks.all (fun k => (x[k]?).isSome && (y[k]?).isSome) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      simp [List.getElem?_eq_getElem (holdsAll_iff.mp (hx x hxm) k hk),
        List.getElem?_eq_getElem (holdsAll_iff.mp (hy y hym) k hk)]
    have := test_val x y ks
    simp only [hall, ↓reduceIte] at this
    rw [this]
    rfl)]
  congr 2
  have hp : (xs.flatMap fun x => ys.map fun y => pairObj (x, y)) =
      (xs.flatMap fun x => ys.map fun y => (x, y)).map pairObj := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  rw [hp, List.filter_map]
  congr 1
  apply List.filter_congr
  intro ⟨x, y⟩ _
  simp only [Function.comp, test_holds, offends]

/-- The pairs offending a uniqueness constraint over ks of a row of N with a row of K, and of a row of K that N lacks
with a row of N. -/
def dPairs (ks : List Nat) (N K : List (List String)) : List (List String × List String) :=
  ((N.flatMap fun x => K.map fun y => (x, y)).filter (offends ks)) ++
    (((K.filter fun y => !decide (y ∈ N)).flatMap fun x => N.map fun y => (x, y)).filter (offends ks))

theorem mem_dPairs {ks : List Nat} {N K : List (List String)} {x y : List String} :
    (x, y) ∈ dPairs ks N K ↔ offends ks (x, y) = true ∧ ((x ∈ N ∧ y ∈ K) ∨ (x ∈ K ∧ x ∉ N ∧ y ∈ N)) := by
  simp only [dPairs, List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (⟨⟨a, ha, b, hb, rfl, rfl⟩, ht⟩ | ⟨⟨a, ⟨ha, hn⟩, b, hb, rfl, rfl⟩, ht⟩)
    · exact ⟨ht, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨ht, Or.inr ⟨ha, hn, hb⟩⟩
  · rintro ⟨ht, ⟨ha, hb⟩ | ⟨ha, hn, hb⟩⟩
    · exact Or.inl ⟨⟨x, ha, y, hb, rfl, rfl⟩, ht⟩
    · exact Or.inr ⟨⟨x, ⟨ha, hn⟩, y, hb, rfl, rfl⟩, ht⟩

theorem dPairs_nil (ks : List Nat) (K : List (List String)) : dPairs ks [] K = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ⟨x, y⟩ hp
  rcases (mem_dPairs.mp hp).2 with ⟨h, _⟩ | ⟨_, _, h⟩ <;> simp at h

/-- Over ⟨N, K⟩, sequences of rows: dPairs's pairs, those of N with K, then those of K less N with N. -/
def dPairsF (ks : List Nat) : Form :=
  catF [crossF ks, .comp (crossF ks) (.pair (.comp exceptF (.pair (.sel 2) (.sel 1))) (.sel 1))]

theorem dPairsF_correct (ks : List Nat) (N K : List (List String)) (hN : ∀ x ∈ N, holdsAll ks x = true)
    (hK : ∀ y ∈ K, holdsAll ks y = true) :
    evF (dPairsF ks) (.q [.q (N.map row), .q (K.map row)]) = some (.q ((dPairs ks N K).map pairObj)) := by
  have he : evF (.pair (.comp exceptF (.pair (.sel 2) (.sel 1))) (.sel 1)) (.q [.q (N.map row), .q (K.map row)]) =
      some (.q [.q ((K.filter fun y => !decide (y ∈ N)).map row), .q (N.map row)]) := by
    have ee : evF exceptF (.q [.q (K.map row), .q (N.map row)]) =
        some (.q ((K.filter fun y => !decide (y ∈ N)).map row)) := by
      rw [exceptF_correct, except_emb row beq_rows_eq]
      simp only [Option.some.injEq, Obj.q.injEq]
      congr 1
      apply List.filter_congr
      intro y _
      by_cases h : y ∈ N <;> simp [h]
    simp [evF_pair, evF_comp, evF_sel, ee]
  have e2 : evF (.comp (crossF ks) (.pair (.comp exceptF (.pair (.sel 2) (.sel 1))) (.sel 1)))
      (.q [.q (N.map row), .q (K.map row)]) = some (.q ((((K.filter fun y => !decide (y ∈ N)).flatMap fun x =>
        N.map fun y => (x, y)).filter (offends ks)).map pairObj)) := by
    rw [evF_comp, he, Option.bind_some]
    exact crossF_correct ks _ N (fun x hx => hK x (List.mem_filter.mp hx).1) hN
  have hc := cat_obj (.q [.q (N.map row), .q (K.map row)])
    [(crossF ks, ((N.flatMap fun x => K.map fun y => (x, y)).filter (offends ks)).map pairObj),
      (.comp (crossF ks) (.pair (.comp exceptF (.pair (.sel 2) (.sel 1))) (.sel 1)),
        ((((K.filter fun y => !decide (y ∈ N)).flatMap fun x => N.map fun y => (x, y)).filter (offends ks)).map
          pairObj))]
    (by
      intro fv hfv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
      rcases hfv with rfl | rfl
      · exact crossF_correct ks N K hN hK
      · exact e2)
  simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
  rw [dPairsF, hc, dPairs, List.map_append]

/-- The rows of a fact type among the added facts A that hold every position ks names and that B lacks. -/
def naSpec (B A : List Fact) (ft : String) (ks : List Nat) : List (List String) :=
  ((ofType A ft).filter (holdsAll ks)).filter fun x => !decide (x ∈ ofType B ft)

/-- The rows of a fact type over P that hold every position ks names. -/
def kSpec (P : List Fact) (ft : String) (ks : List Nat) : List (List String) := (ofType P ft).filter (holdsAll ks)

/-- A uniqueness constraint's added violations from the facts A a write adds to B: the offending pairs of the added rows
B lacks with the rows over B and A (dPairs). -/
def ucDSpec (B A : List Fact) (ft : String) (ks : List Nat) : List Obj :=
  (dPairs ks (naSpec B A ft ks) (kSpec (B ++ A) ft ks)).map pairObj

/-- Over ⟨table, added facts⟩: naSpec's rows. -/
def naF (ft : String) (ks : List Nat) : Form := .comp exceptF (.pair (holdRowsF ft ks rdA) (rdT ft))

/-- Over ⟨table, added facts⟩: ucDSpec's pairs, the rows over the table and the added facts read only where the added
facts hold a row the table lacks. -/
def ucDF (ft : String) (ks : List Nat) : Form :=
  ifSomeF (naF ft ks) (.comp (dPairsF ks) (.pair (.sel 1) (.comp (holdRowsF ft ks rdS) (.sel 2))))

theorem ucDF_correct (L : Tbl) (A : List Fact) (ft : String) (ks : List Nat) :
    evF (ucDF ft ks) (stT L A) = some (.q (ucDSpec (tblFacts L) A ft ks)) := by
  have hN : evF (naF ft ks) (stT L A) = some (.q ((naSpec (tblFacts L) A ft ks).map row)) := by
    rw [naF, evF_comp, evF_pair, holdRows_reads (rdA_reads L A), holdRows_correct, ofType_keep, rdT_reads L A ft]
    simp only [Option.bind_some]
    rw [exceptF_correct, except_emb row beq_rows_eq]
    simp only [Option.some.injEq, Obj.q.injEq, naSpec]
    congr 1
    apply List.filter_congr
    intro y _
    by_cases h : y ∈ ofType (tblFacts L) ft <;> simp [h]
  refine ifSomeF_correct hN (fun _ => ?_) (fun h => ?_)
  · have hK : evF (.comp (holdRowsF ft ks rdS) (.sel 2)) (.q [.q ((naSpec (tblFacts L) A ft ks).map row), stT L A]) =
        some (.q ((kSpec (tblFacts L ++ A) ft ks).map row)) := by
      rw [evF_comp, show evF (.sel 2) (.q [.q ((naSpec (tblFacts L) A ft ks).map row), stT L A]) = some (stT L A)
        from rfl, Option.bind_some, holdRows_reads (rdS_reads L A), holdRows_correct, ofType_keep]
      rfl
    rw [evF_comp, evF_pair, show evF (.sel 1) (.q [.q ((naSpec (tblFacts L) A ft ks).map row), stT L A]) =
      some (.q ((naSpec (tblFacts L) A ft ks).map row)) from rfl, hK]
    simp only [Option.bind_some]
    exact dPairsF_correct ks _ _ (fun x hx => (List.mem_filter.mp (List.mem_filter.mp hx).1).2)
      (fun y hy => (List.mem_filter.mp hy).2)
  · simp only [ucDSpec, List.map_eq_nil_iff.mp h, dPairs_nil, List.map_nil]

/-- The players of the roles plays over P, in order. -/
def playersOf (P : List Fact) (plays : List (String × Nat)) : List String :=
  plays.flatMap fun (f, p) => (ofType P f).filterMap (·[p]?)

/-- The players of the mandatory role, position k of ft, over P. -/
def mandCol (P : List Fact) (ft : String) (k : Nat) : List String := (ofType P ft).filterMap (·[k]?)

theorem mcSpec_eq (P : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat) :
    mcSpec P plays ft k = (playersOf P plays).filter fun x => !(mandCol P ft k).contains x := rfl

/-- A mandatory constraint's added violations from the facts A a write adds to B: the players of its roles among A that
do not play the mandatory role over B and A and that do not play its roles over B. -/
def mcDSpec (B A : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat) : List Obj :=
  except (except ((playersOf A plays).map .a) ((mandCol (B ++ A) ft k).map .a)) ((playersOf B plays).map .a)

/-- The players of the roles plays, the facts read by rd. -/
def playsF (plays : List (String × Nat)) (rd : String → Form) : Form := catF (plays.map fun (f, p) => colF f p rd)

theorem playsF_correct {rd : String → Form} {X : Obj} {P : List Fact} (hX : Reads rd X P)
    (plays : List (String × Nat)) (hp : ∀ fp ∈ plays, Arity P fp.1 fp.2) :
    evF (playsF plays rd) X = some (.q ((playersOf P plays).map .a)) := by
  have hc := cat_correct X (plays.map fun (f, p) => (colF f p rd, (ofType P f).filterMap (·[p]?)))
    (by
      intro fv hfv
      obtain ⟨⟨f, p⟩, hfp, rfl⟩ := List.mem_map.mp hfv
      exact col_correctR hX f p (hp (f, p) hfp))
  rw [List.map_map] at hc
  have hfst : (Prod.fst ∘ fun x : String × Nat => (colF x.1 x.2 rd, (ofType P x.1).filterMap (·[x.2]?))) =
      fun x : String × Nat => colF x.1 x.2 rd := rfl
  rw [hfst, List.flatMap_map] at hc
  have hpl : (plays.map fun (f, p) => colF f p rd) = plays.map fun x => colF x.1 x.2 rd := rfl
  rw [playsF, hpl, hc]
  rfl

/-- Over ⟨table, added facts⟩: mcDSpec's players, the mandatory role's players read only where the added facts hold a
player of the constraint's roles, and the table's players of its roles only where one of those does not play it. -/
def mcDF (plays : List (String × Nat)) (ft : String) (k : Nat) : Form :=
  ifSomeF (playsF plays rdA) (ifSomeF (.comp exceptF (.pair (.sel 1) (.comp (colF ft k rdS) (.sel 2))))
    (.comp exceptF (.pair (.sel 1) (.comp (playsF plays rdT) (.comp (.sel 2) (.sel 2))))))

theorem arity_right {B A : List Fact} {ft : String} {k : Nat} (h : Arity (B ++ A) ft k) : Arity A ft k :=
  fun r hr => h r (by rw [ofType_append]; exact List.mem_append_right _ hr)

theorem arity_left {B A : List Fact} {ft : String} {k : Nat} (h : Arity (B ++ A) ft k) : Arity B ft k :=
  fun r hr => h r (by rw [ofType_append]; exact List.mem_append_left _ hr)

theorem mcDF_correct (L : Tbl) (A : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat)
    (hp : ∀ fp ∈ plays, Arity (tblFacts L ++ A) fp.1 fp.2) (hk : Arity (tblFacts L ++ A) ft k) :
    evF (mcDF plays ft k) (stT L A) = some (.q (mcDSpec (tblFacts L) A plays ft k)) := by
  have hpa := playsF_correct (rdA_reads L A) plays (fun fp h => arity_right (hp fp h))
  have hpb := playsF_correct (rdT_reads L A) plays (fun fp h => arity_left (hp fp h))
  have hmc := col_correctR (rdS_reads L A) ft k hk
  refine ifSomeF_correct hpa (fun _ => ?_) (fun h => by rw [mcDSpec, h]; rfl)
  refine ifSomeF_correct (xs := except ((playersOf A plays).map .a) ((mandCol (tblFacts L ++ A) ft k).map .a))
    (by simp [evF_comp, evF_pair, evF_sel, hmc, exceptF_correct, mandCol]) (fun _ => ?_)
    (fun h => by rw [mcDSpec, h]; rfl)
  simp [evF_comp, evF_pair, evF_sel, hpb, exceptF_correct, mcDSpec]

/-- The facts of A of a fact type no literal fact is of are among the literal facts with B and A. -/
theorem noLits_sub (Ls B A : List Fact) : Sub (noLits Ls A) (withLits Ls (B ++ A)) := by
  intro f hf
  rw [mem_noLits] at hf
  rw [mem_withLits]
  exact Or.inl ⟨List.mem_append_right _ hf.1, hf.2⟩

/-- Over Q, holding B and held by B with the facts D it holds, what a join whose said legs come first derives from D
(fromLegs) less what of that it derives over B (heldR) is what it derives over Q and not over B. -/
theorem mem_newFrom {B Q D : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs) (hBQ : Sub B Q)
    (hQ : Sub Q (B ++ D)) (hDQ : Sub D Q) (f : Fact) :
    (f ∈ (fromLegs r).flatMap (Join.deriveFrom Q D) ∧
      f ∉ Join.deriveFrom B ((fromLegs r).flatMap (Join.deriveFrom Q D)) (heldR r)) ↔
      (f ∈ Join.derive Q r ∧ f ∉ Join.derive B r) := by
  constructor
  · rintro ⟨hc, hn⟩
    obtain ⟨r', hr', hf'⟩ := List.mem_flatMap.mp hc
    have hf := from_sound hsf hr' hDQ f hf'
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hf
    exact ⟨hf, fun hb => hn ((mem_heldR hsf hs f).mpr ⟨hb, hc⟩)⟩
  · rintro ⟨hf, hn⟩
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hf
    obtain ⟨r', hr', hf'⟩ := new_from hsf hBQ hQ hf hn
    have hc : f ∈ (fromLegs r).flatMap (Join.deriveFrom Q D) := List.mem_flatMap.mpr ⟨r', hr', hf'⟩
    exact ⟨hc, fun hh => hn ((mem_heldR hsf hs f).mp hh).1⟩

/-- A membership test's candidates from the facts A a write adds to B: what its joins from its said legs derive from the
facts of A of no literal fact's fact type, the literal facts read in place of the facts of their fact types. -/
def testCand (S : CSchema) (B A : List Fact) (q : Join.JRule) : List Fact :=
  (fromLegs q).flatMap (Join.deriveFrom (withLits (litsFor S q) (B ++ A)) (noLits (litsFor S q) A))

/-- A membership test's added violations from the facts A a write adds to B: where its said legs come first, its
candidates less those it derives over B (heldR), and otherwise what it derives over B and A less what it derives over
B. -/
def testDSpec (S : CSchema) (B A : List Fact) (q : Join.JRule) : List Obj :=
  if Join.saidFirst q.legs == q.legs then
    except ((testCand S B A q).map Fact.obj)
      ((Join.deriveFrom (withLits (litsFor S q) B) (testCand S B A q) (heldR q)).map Fact.obj)
  else except ((Join.derive (withLits S.lits (B ++ A)) q).map Fact.obj)
    ((Join.derive (withLits S.lits B) q).map Fact.obj)

/-- Over ⟨table, added facts⟩: testDSpec's facts, the table read only where there are candidates, and then only at
them. -/
def testDF (S : CSchema) (q : Join.JRule) : Form :=
  if Join.saidFirst q.legs == q.legs then
    ifSomeF (catF ((fromLegs q).map (fromLF (litsFor S q))))
      (.comp exceptF (.pair (.sel 1) (JoinForm.compileFrom (heldR q) (onF (.sel 1) rowsF)
        (onF (.sel 2) (litRd (litsFor S q) rdT)))))
  else .comp exceptF (.pair (testRF S q rdS) (testRF S q rdT))

theorem testDF_correct (S : CSchema) (q : Join.JRule) (L : Tbl) (A : List Fact) :
    evF (testDF S q) (stT L A) = some (.q (testDSpec S (tblFacts L) A q)) := by
  cases hq : Join.saidFirst q.legs == q.legs
  · simp only [testDF, testDSpec, hq, Bool.false_eq_true, ↓reduceIte]
    rw [evF_comp, evF_pair, testRF_correct S q (rdS_reads L A), testRF_correct S q (rdT_reads L A)]
    simp only [Option.bind_some]
    exact exceptF_correct _ _
  · simp only [testDF, testDSpec, hq, ↓reduceIte]
    have hc := cat_obj (stT L A) ((fromLegs q).map fun r' => (fromLF (litsFor S q) r',
        (Join.deriveFrom (withLits (litsFor S q) (tblFacts L ++ A)) (noLits (litsFor S q) A) r').map Fact.obj))
      (by
        intro fv hfv
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hfv
        obtain ⟨_, l, hl, rfl⟩ := mem_fromLegs.mp hr'
        dsimp only
        refine fromLF_correct _ L A _ (fun l' ls hl' => ?_)
        simp only [fromLeg, List.cons_append, List.cons.injEq] at hl'
        obtain ⟨rfl, -⟩ := hl'
        exact saidOf_said _ hl)
    have hfs : ((fromLegs q).map fun r' => (fromLF (litsFor S q) r', (Join.deriveFrom (withLits (litsFor S q)
        (tblFacts L ++ A)) (noLits (litsFor S q) A) r').map Fact.obj)).map Prod.fst =
        (fromLegs q).map (fromLF (litsFor S q)) := by simp [List.map_map, Function.comp_def]
    have hsnd : ((fromLegs q).map fun r' => (fromLF (litsFor S q) r', (Join.deriveFrom (withLits (litsFor S q)
        (tblFacts L ++ A)) (noLits (litsFor S q) A) r').map Fact.obj)).flatMap Prod.snd =
        (testCand S (tblFacts L) A q).map Fact.obj := by
      simp [testCand, List.flatMap_map, List.map_flatMap]
    rw [hfs, hsnd] at hc
    generalize testCand S (tblFacts L) A q = cand at hc ⊢
    refine ifSomeF_correct hc (fun _ => ?_) (fun h => by rw [h]; rfl)
    have h1 : Reads (onF (.sel 1) rowsF) (.q [.q (cand.map Fact.obj), stT L A]) cand :=
      onF_reads (Y := popObj cand) rfl (rows_reads cand)
    have h2 : Reads (onF (.sel 2) (litRd (litsFor S q) rdT)) (.q [.q (cand.map Fact.obj), stT L A])
        (withLits (litsFor S q) (tblFacts L)) :=
      onF_reads rfl (litRd_reads (rdT_reads L A) _)
    rw [evF_comp, evF_pair, show evF (.sel 1) (.q [.q (cand.map Fact.obj), stT L A]) =
      some (.q (cand.map Fact.obj)) from rfl, JoinForm.compileFrom_correct h1 h2]
    simp only [Option.bind_some]
    exact exceptF_correct _ _

/-- An external uniqueness's candidates from the facts A a write adds to B: what its joins from its said legs derive
from A. -/
def xCand (B A : List Fact) (x : Join.JRule) : List Fact := (fromLegs x).flatMap (Join.deriveFrom (B ++ A) A)

/-- An external uniqueness's rows over B and A that are not its rows over B: its candidates less those it derives over
B (heldR). -/
def xNew (B A : List Fact) (x : Join.JRule) : List Fact :=
  (xCand B A x).filter fun f => !decide (f ∈ Join.deriveFrom B (xCand B A x) (heldR x))

/-- An external uniqueness's rows over B and A whose values after the first are those of one of xNew's (keyedR). -/
def xKeyed (B A : List Fact) (x : Join.JRule) : List Fact :=
  Join.deriveFrom (B ++ A) ((xNew B A x).map fun f => (x.head, f.2.tail)) (keyedR x)

/-- An external uniqueness's added violations from the facts A a write adds to B: where its said legs come first and it
has a value, the offending pairs of its rows B lacks with its rows sharing their values after the first (dPairs);
otherwise the offending pairs of its rows over B and A less those of its rows over B. -/
def xucDSpec (B A : List Fact) (x : Join.JRule) : List Obj :=
  if (Join.saidFirst x.legs == x.legs && !x.out.isEmpty) then
    (dPairs (xucKs x) ((xNew B A x).map (·.2)) ((xKeyed B A x).map (·.2))).map pairObj
  else except ((ucSpec (Join.derive (B ++ A) x) x.head (xucKs x)).map pairObj)
    ((ucSpec (Join.derive B x) x.head (xucKs x)).map pairObj)

theorem mem_xNew {B A : List Fact} {x : Join.JRule} (hsf : Join.saidFirst x.legs = x.legs) (f : Fact) :
    f ∈ xNew B A x ↔ f ∈ Join.derive (B ++ A) x ∧ f ∉ Join.derive B x := by
  have h := mem_newFrom (B := B) (Q := B ++ A) (D := A) hsf (fun g hg => List.mem_append_left _ hg) (fun g hg => hg)
    (fun g hg => List.mem_append_right _ hg) f
  have e : f ∈ xNew B A x ↔ f ∈ xCand B A x ∧ f ∉ Join.deriveFrom B (xCand B A x) (heldR x) := by
    simp only [xNew, List.mem_filter, Bool.not_eq_true']
    exact and_congr_right fun _ => decide_eq_false_iff_not
  exact e.trans h

/-- A row of what an external uniqueness derives holds a value at every position its uniqueness spans. -/
theorem holds_xucKs {x : Join.JRule} {P : List Fact} {f : Fact} (hf : f ∈ Join.derive P x) :
    holdsAll (xucKs x) f.2 = true := by
  rw [holdsAll_iff]
  intro k hk
  rw [(derive_fst hf).2]
  exact List.mem_range.mp (List.mem_of_mem_tail hk)

/-- An object less its first member. -/
def tlObj : Obj → Obj
  | .q (_ :: xs) => .q xs
  | o => o

theorem tl_objs (F : List Fact) :
    evF (.alpha (.prim "tl")) (.q (F.map Fact.obj)) = some (.q ((F.map (·.2)).map row)) := by
  rw [evF_alpha, mapM_some (evF (.prim "tl")) tlObj]
  · simp only [Option.map_some, List.map_map]
    rfl
  · intro o ho
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp ho
    simp [Fact.obj, evF_prim, prim_tl, tlObj]

/-- The object of the fact of the fact type h whose values are those of the fact o is the object of, after its first. -/
def keyObj (h : String) : Obj → Obj
  | .q (_ :: _ :: xs) => .q (.a h :: xs)
  | .q [_] => .q [.a h]
  | o => o

theorem keyObj_obj (h : String) (f : Fact) : keyObj h f.obj = Fact.obj (h, f.2.tail) := by
  obtain ⟨n, vs⟩ := f
  cases vs <;> rfl

/-- Over a fact's object: the object of the fact of the fact type h whose values are the fact's after its first. -/
def xKeyF (h : String) : Form := .comp (.prim "apndl") (.pair (.const (.a h)) (.comp (.prim "tl") (.prim "tl")))

theorem xKeyF_correct (h : String) (f : Fact) (hf : f.2 ≠ []) :
    evF (xKeyF h) f.obj = some (Fact.obj (h, f.2.tail)) := by
  obtain ⟨n, vs⟩ := f
  cases vs with
  | nil => exact absurd rfl hf
  | cons v vs => simp [xKeyF, Fact.obj, evF_comp, evF_pair, evF_const, evF_prim, prim_tl, prim_apndl]

theorem key_objs (h : String) (F : List Fact) (hF : ∀ f ∈ F, f.2 ≠ []) :
    evF (.alpha (xKeyF h)) (.q (F.map Fact.obj)) = some (popObj (F.map fun f => (h, f.2.tail))) := by
  rw [evF_alpha, mapM_some (evF (xKeyF h)) (keyObj h)]
  · simp only [Option.map_some, List.map_map, popObj]
    congr 2
    apply List.map_congr_left
    intro f _
    exact keyObj_obj h f
  · intro o ho
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ho
    rw [xKeyF_correct h f (hF f hf), keyObj_obj]

/-- Over ⟨table, added facts⟩: xNew's rows as objects, the table read only where there are candidates, and then only at
them. -/
def xNewF (x : Join.JRule) : Form :=
  ifSomeF (catF ((fromLegs x).map fromF))
    (.comp exceptF (.pair (.sel 1) (JoinForm.compileFrom (heldR x) (onF (.sel 1) rowsF) (onF (.sel 2) rdT))))

theorem xNewF_correct (L : Tbl) (A : List Fact) (x : Join.JRule) :
    evF (xNewF x) (stT L A) = some (.q ((xNew (tblFacts L) A x).map Fact.obj)) := by
  have hc := cat_obj (stT L A) ((fromLegs x).map fun r' => (fromF r',
      (Join.deriveFrom (tblFacts L ++ A) A r').map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hfv
      obtain ⟨_, l, hl, rfl⟩ := mem_fromLegs.mp hr'
      dsimp only
      refine fromF_correct L A _ (fun l' ls hl' => ?_)
      simp only [fromLeg, List.cons_append, List.cons.injEq] at hl'
      obtain ⟨rfl, -⟩ := hl'
      exact saidOf_said _ hl)
  have hfs : ((fromLegs x).map fun r' => (fromF r', (Join.deriveFrom (tblFacts L ++ A) A r').map Fact.obj)).map
      Prod.fst = (fromLegs x).map fromF := by simp [List.map_map, Function.comp_def]
  have hsnd : ((fromLegs x).map fun r' => (fromF r', (Join.deriveFrom (tblFacts L ++ A) A r').map Fact.obj)).flatMap
      Prod.snd = (xCand (tblFacts L) A x).map Fact.obj := by simp [xCand, List.flatMap_map, List.map_flatMap]
  rw [hfs, hsnd] at hc
  rw [xNewF]
  refine ifSomeF_correct hc (fun _ => ?_) (fun h => by simp [xNew, List.map_eq_nil_iff.mp h])
  have h1 : Reads (onF (.sel 1) rowsF) (.q [.q ((xCand (tblFacts L) A x).map Fact.obj), stT L A])
      (xCand (tblFacts L) A x) := onF_reads (Y := popObj (xCand (tblFacts L) A x)) rfl (rows_reads _)
  have h2 : Reads (onF (.sel 2) rdT) (.q [.q ((xCand (tblFacts L) A x).map Fact.obj), stT L A]) (tblFacts L) :=
    onF_reads rfl (rdT_reads L A)
  rw [evF_comp, evF_pair, show evF (.sel 1) (.q [.q ((xCand (tblFacts L) A x).map Fact.obj), stT L A]) =
    some (.q ((xCand (tblFacts L) A x).map Fact.obj)) from rfl, JoinForm.compileFrom_correct h1 h2]
  simp only [Option.bind_some]
  rw [exceptF_correct, except_emb Fact.obj obj_beq_eq, xNew]
  simp only [Option.some.injEq, Obj.q.injEq]
  congr 1
  apply List.filter_congr
  intro y _
  by_cases h : y ∈ Join.deriveFrom (tblFacts L) (xCand (tblFacts L) A x) (heldR x) <;> simp [h]

/-- Over ⟨table, added facts⟩: xucDSpec's pairs, an external uniqueness's rows over the table and the added facts read
only where they share their values after the first with a row the table lacks. -/
def xucDF (x : Join.JRule) : Form :=
  if (Join.saidFirst x.legs == x.legs && !x.out.isEmpty) then
    ifSomeF (xNewF x) (.comp (dPairsF (xucKs x)) (.pair (.comp (.alpha (.prim "tl")) (.sel 1))
      (.comp (.alpha (.prim "tl")) (JoinForm.compileFrom (keyedR x)
        (onF (.comp (.alpha (xKeyF x.head)) (.sel 1)) rowsF) (onF (.sel 2) rdS)))))
  else .comp (ucNewF x.head (xucKs x) rowsF) (.pair (JoinForm.compileJR x rdS) (JoinForm.compileJR x rdT))

theorem xucDF_correct (L : Tbl) (A : List Fact) (x : Join.JRule) :
    evF (xucDF x) (stT L A) = some (.q (xucDSpec (tblFacts L) A x)) := by
  cases hd : (Join.saidFirst x.legs == x.legs && !x.out.isEmpty)
  · simp only [xucDF, xucDSpec, hd, Bool.false_eq_true, ↓reduceIte]
    rw [evF_comp, evF_pair, JoinForm.compileJR_correctR (rdS_reads L A), JoinForm.compileJR_correctR (rdT_reads L A)]
    simp only [Option.bind_some]
    exact ucNewF_except (rows_reads _) (rows_reads _) x.head (xucKs x)
  · simp only [xucDF, xucDSpec, hd, ↓reduceIte]
    have hsf : Join.saidFirst x.legs = x.legs := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      exact hd.1
    have hne : x.out ≠ [] := by
      intro h0
      simp [h0] at hd
    have hNd : ∀ f ∈ xNew (tblFacts L) A x, f ∈ Join.derive (tblFacts L ++ A) x :=
      fun f hf => ((mem_xNew hsf f).mp hf).1
    refine ifSomeF_correct (xNewF_correct L A x) (fun hN => ?_)
      (fun h => by simp only [List.map_eq_nil_iff.mp h, List.map_nil, dPairs_nil])
    rw [xKeyed]
    generalize xNew (tblFacts L) A x = NF at hN hNd ⊢
    obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil _ hN
    obtain ⟨g0, hg0, -⟩ := List.mem_map.mp hf0
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied (hNd g0 hg0)
    have hk : evF (.comp (.alpha (xKeyF x.head)) (.sel 1)) (.q [.q (NF.map Fact.obj), stT L A]) =
        some (popObj (NF.map fun f => (x.head, f.2.tail))) := by
      rw [evF_comp, show evF (.sel 1) (.q [.q (NF.map Fact.obj), stT L A]) = some (.q (NF.map Fact.obj)) from rfl,
        Option.bind_some]
      refine key_objs x.head NF (fun f hf h0 => hne ?_)
      have hl := (derive_fst (hNd f hf)).2
      rw [h0] at hl
      exact List.eq_nil_of_length_eq_zero hl.symm
    have h1 := onF_reads hk (rows_reads (NF.map fun f => (x.head, f.2.tail)))
    have hX : Reads (onF (.sel 2) rdS) (.q [.q (NF.map Fact.obj), stT L A]) (tblFacts L ++ A) :=
      onF_reads rfl (rdS_reads L A)
    have hp1 : evF (.comp (.alpha (.prim "tl")) (.sel 1)) (.q [.q (NF.map Fact.obj), stT L A]) =
        some (.q ((NF.map (·.2)).map row)) := by
      rw [evF_comp, show evF (.sel 1) (.q [.q (NF.map Fact.obj), stT L A]) = some (.q (NF.map Fact.obj)) from rfl,
        Option.bind_some, tl_objs]
    rw [evF_comp, evF_pair, hp1, evF_comp, JoinForm.compileFrom_correct h1 hX]
    simp only [Option.bind_some]
    rw [tl_objs]
    simp only [Option.bind_some]
    refine dPairsF_correct _ _ _ (fun r hr => ?_) (fun r hr => ?_)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      exact holds_xucKs (hNd f hf)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      exact holds_xucKs ((mem_keyedR hsf hs f).mp hf).1

/-- A list that holds only where b does. -/
def onlyIf (b : Bool) (xs : List Obj) : List Obj := if b then xs else []

/-- A join subset's added violations from the facts A a write adds to B: its violations over B and A less those over
B. -/
def subDSpec (B A : List Fact) (s : Join.JRule × Join.JRule) : List Obj :=
  except ((subViol (B ++ A) s).map Fact.obj) ((subViol B s).map Fact.obj)

/-- Over ⟨table, added facts⟩: subDSpec's violations, the join subset's violations read over the table with the added
facts less those read over the table alone. -/
def subDF (s : Join.JRule × Join.JRule) : Form :=
  .comp exceptF (.pair (subViolF s rdS) (subViolF s rdT))

theorem subDF_correct (L : Tbl) (A : List Fact) (s : Join.JRule × Join.JRule) :
    evF (subDF s) (stT L A) = some (.q (subDSpec (tblFacts L) A s)) := by
  rw [subDF, evF_comp, evF_pair, subViolF_correctR (rdS_reads L A) s, subViolF_correctR (rdT_reads L A) s]
  simp only [Option.bind_some]
  rw [exceptF_correct]
  rfl

/-- Each constraint's violations a write adds, from the facts A it adds to B, in the order newLSpec lists them, and none
of a constraint the guard g does not pick. -/
def newDSpec (S : CSchema) (g : List String → Bool) (B A : List Fact) : List (List Obj) :=
  (S.ucs.map fun u => onlyIf (g [u.1]) (ucDSpec B A u.1 u.2)) ++
    (S.mcs.map fun m => onlyIf (g (mcReads m)) (mcDSpec B A m.1 m.2.1 m.2.2)) ++
      (S.tests.map fun q => onlyIf (g (joinReads q)) (testDSpec S B A q)) ++
        (S.xucs.map fun x => onlyIf (g (joinReads x)) (xucDSpec B A x)) ++
          S.subs.map fun s => onlyIf (g (subReads s)) (subDSpec B A s)

/-- A constraint's added violations w over ⟨table, added facts⟩, asked where the input holds a fact of a fact type
among ts, and none otherwise; over ⟨⟨table, added facts⟩, input⟩. -/
def guardedOnF (ts : List String) (w : Form) : Form :=
  .cond (.comp (anyOfF ts) (.sel 2)) (.comp w (.sel 1)) (.const (.q []))

theorem guardedOnF_correct (ts : List String) (w : Form) (X : Obj) (I : List Fact) (zs : List Obj)
    (hw : evF w X = some (.q zs)) :
    evF (guardedOnF ts w) (.q [X, popObj I]) = some (.q (onlyIf (I.any fun x => ts.contains x.1) zs)) := by
  have hg : evF (.comp (anyOfF ts) (.sel 2)) (.q [X, popObj I]) = some (tv (I.any fun x => ts.contains x.1)) := by
    rw [evF_comp, show evF (.sel 2) (.q [X, popObj I]) = some (popObj I) from rfl, Option.bind_some, anyOfF_correct]
  cases h : I.any fun x => ts.contains x.1
  · rw [h] at hg
    rw [guardedOnF, evF_cond_F _ _ _ _ hg, evF_const]
    rfl
  · rw [h] at hg
    rw [guardedOnF, evF_cond_T _ _ _ _ hg, evF_comp, show evF (.sel 1) (.q [X, popObj I]) = some X from rfl,
      Option.bind_some, hw]
    rfl

/-- The added violations as one form over ⟨⟨table, added facts⟩, input⟩, each constraint's guarded as newLF guards it
and asked from the facts a write adds (ucDF, mcDF, testDF, xucDF, subDF). The table is computed once. -/
def newDF (S : CSchema) : Form :=
  let t := Touch.of (chTable S)
  listF ((S.ucs.map fun u => guardedOnF (t.at [u.1]) (ucDF u.1 u.2)) ++
    (S.mcs.map fun m => guardedOnF (t.at (mcReads m)) (mcDF m.1 m.2.1 m.2.2)) ++
      (S.tests.map fun q => guardedOnF (t.at (joinReads q)) (testDF S q)) ++
        (S.xucs.map fun x => guardedOnF (t.at (joinReads x)) (xucDF x)) ++
          S.subs.map fun s => guardedOnF (t.at (subReads s)) (subDF s))

theorem newDF_correct (S : CSchema) (L : Tbl) (A I : List Fact) (hP : PosOn S.mcPos (tblFacts L ++ A)) :
    evF (newDF S) (.q [stT L A, popObj I]) = some (.q ((newDSpec S (guardOf S I) (tblFacts L) A).map .q)) := by
  have ha := listF_correct (.q [stT L A, popObj I])
    ((S.ucs.map fun u => (guardedOnF (touchSet S [u.1]) (ucDF u.1 u.2),
        Obj.q (onlyIf (guardOf S I [u.1]) (ucDSpec (tblFacts L) A u.1 u.2)))) ++
      (S.mcs.map fun m => (guardedOnF (touchSet S (mcReads m)) (mcDF m.1 m.2.1 m.2.2),
        Obj.q (onlyIf (guardOf S I (mcReads m)) (mcDSpec (tblFacts L) A m.1 m.2.1 m.2.2)))) ++
        (S.tests.map fun q => (guardedOnF (touchSet S (joinReads q)) (testDF S q),
          Obj.q (onlyIf (guardOf S I (joinReads q)) (testDSpec S (tblFacts L) A q)))) ++
          (S.xucs.map fun x => (guardedOnF (touchSet S (joinReads x)) (xucDF x),
            Obj.q (onlyIf (guardOf S I (joinReads x)) (xucDSpec (tblFacts L) A x)))) ++
            (S.subs.map fun s => (guardedOnF (touchSet S (subReads s)) (subDF s),
              Obj.q (onlyIf (guardOf S I (subReads s)) (subDSpec (tblFacts L) A s)))))
    (by
      intro fv hfv
      rcases List.mem_append.mp hfv with hmx | hs
      rotate_left
      · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hs
        exact guardedOnF_correct _ _ _ I _ (subDF_correct L A s)
      rcases List.mem_append.mp hmx with humt | hx
      · rcases List.mem_append.mp humt with hum | ht
        · rcases List.mem_append.mp hum with hu | hm
          · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hu
            exact guardedOnF_correct _ _ _ I _ (ucDF_correct L A u.1 u.2)
          · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
            exact guardedOnF_correct _ _ _ I _ (mcDF_correct L A m.1 m.2.1 m.2.2
              (fun fp hfp => posOn_arity hP (mc_role_pos hm' hfp)) (posOn_arity hP (mc_pos hm')))
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
          exact guardedOnF_correct _ _ _ I _ (testDF_correct S q L A)
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
        exact guardedOnF_correct _ _ _ I _ (xucDF_correct L A x))
  simp only [List.map_append, List.map_map, Function.comp_def] at ha
  simp only [newDF, Touch.at_of]
  rw [show touchIn (chTable S) = touchSet S from rfl, ha]
  simp [newDSpec, guardOf, Function.comp_def]

/-! ### Forms that apply no dedup

The forms over a table and the facts a write adds apply no dedup where each reader they read through applies none, so
the mu answers what each answers (bridge_pure). -/

namespace JoinForm
open Join

theorem compileJR_noDedupR (jr : JRule) (rd : String → Form) (hrd : ∀ ft, (rd ft).usesDedup = false) :
    (compileJR jr rd).usesDedup = false := by
  unfold compileJR
  split
  · rename_i fs hfs
    simp [Form.usesDedup, listF_noDedup fs (outF_noDedup _ _ _ hfs), legsF_noDedupR rd hrd, passF_noDedup]
  · rfl

end JoinForm

theorem holdRowsF_noDedupR (ft : String) (ks : List Nat) {rd : String → Form}
    (hrd : ∀ ft, (rd ft).usesDedup = false) : (holdRowsF ft ks rd).usesDedup = false := by
  simp [holdRowsF, Form.usesDedup, holdF_noDedup, hrd]

theorem litRd_noDedup (Ls : List Fact) {rd : String → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) (ft : String) :
    (litRd Ls rd ft).usesDedup = false := by
  unfold litRd
  split
  · rfl
  · exact hrd ft

theorem testRF_noDedup (S : CSchema) (q : Join.JRule) {rd : String → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) :
    (testRF S q rd).usesDedup = false :=
  JoinForm.compileJR_noDedupR q _ (litRd_noDedup _ hrd)

theorem ucNewF_noDedup (ft : String) (ks : List Nat) {rd : String → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) :
    (ucNewF ft ks rd).usesDedup = false := by
  simp [ucNewF, pickF, Form.usesDedup, testF_noDedup, holdRowsF_noDedupR ft ks hrd, hrd, exceptF, listF]

theorem ifSomeF_noDedup {f g : Form} (hf : f.usesDedup = false) (hg : g.usesDedup = false) :
    (ifSomeF f g).usesDedup = false := by
  simp [ifSomeF, Form.usesDedup, hf, hg]

theorem onF_noDedup {p : Form} {rd : String → Form} (hp : p.usesDedup = false) (hrd : ∀ ft, (rd ft).usesDedup = false)
    (ft : String) : (onF p rd ft).usesDedup = false := by
  simp [onF, Form.usesDedup, hp, hrd]

theorem noLitRd_noDedup (Ls : List Fact) {rd : String → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) (ft : String) :
    (noLitRd Ls rd ft).usesDedup = false := by
  unfold noLitRd
  split
  · rfl
  · exact hrd ft

theorem rdT_noDedup (ft : String) : (rdT ft).usesDedup = false := rfl

theorem fromLF_noDedup (Ls : List Fact) (r : Join.JRule) : (fromLF Ls r).usesDedup = false := by
  unfold fromLF
  split
  · rfl
  · simp [Form.usesDedup, anyOfF, JoinForm.compileFrom_noDedup r (noLitRd Ls rdA) (litRd Ls rdS)
      (noLitRd_noDedup Ls rdA_noDedup) (litRd_noDedup Ls rdS_noDedup)]

theorem dPairsF_noDedup (ks : List Nat) : (dPairsF ks).usesDedup = false := by
  have hc : (crossF ks).usesDedup = false := by simp [crossF, Form.usesDedup, testF_noDedup]
  exact catF_noDedup _ (by simp [Form.usesDedup, hc, exceptF_noDedup])

theorem ucDF_noDedup (ft : String) (ks : List Nat) : (ucDF ft ks).usesDedup = false := by
  simp [ucDF, naF, ifSomeF, Form.usesDedup, holdRowsF_noDedupR ft ks rdA_noDedup,
    holdRowsF_noDedupR ft ks rdS_noDedup, rdT_noDedup, dPairsF_noDedup, exceptF_noDedup]

theorem playsF_noDedup (plays : List (String × Nat)) {rd : String → Form} (hrd : ∀ ft, (rd ft).usesDedup = false) :
    (playsF plays rd).usesDedup = false :=
  catF_noDedup _ (by
    intro f hf
    obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hf
    simp [colF, Form.usesDedup, hrd])

theorem mcDF_noDedup (plays : List (String × Nat)) (ft : String) (k : Nat) : (mcDF plays ft k).usesDedup = false := by
  simp [mcDF, ifSomeF, Form.usesDedup, playsF_noDedup plays rdA_noDedup, playsF_noDedup plays rdT_noDedup, colF,
    rdS_noDedup, exceptF_noDedup]

theorem testDF_noDedup (S : CSchema) (q : Join.JRule) : (testDF S q).usesDedup = false := by
  unfold testDF
  split
  · refine ifSomeF_noDedup (catF_noDedup _ ?_) ?_
    · intro f hf
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
      exact fromLF_noDedup _ r
    · simp [Form.usesDedup, exceptF_noDedup, JoinForm.compileFrom_noDedup (heldR q) (onF (.sel 1) rowsF)
        (onF (.sel 2) (litRd (litsFor S q) rdT)) (onF_noDedup rfl rowsF_noDedup)
        (onF_noDedup rfl (litRd_noDedup _ rdT_noDedup))]
  · simp [Form.usesDedup, exceptF_noDedup, testRF_noDedup S q rdS_noDedup, testRF_noDedup S q rdT_noDedup]

theorem xNewF_noDedup (x : Join.JRule) : (xNewF x).usesDedup = false := by
  unfold xNewF
  refine ifSomeF_noDedup (catF_noDedup _ ?_) ?_
  · intro f hf
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
    exact fromF_noDedup r
  · simp [Form.usesDedup, exceptF_noDedup, JoinForm.compileFrom_noDedup (heldR x) (onF (.sel 1) rowsF)
      (onF (.sel 2) rdT) (onF_noDedup rfl rowsF_noDedup) (onF_noDedup rfl rdT_noDedup)]

theorem xucDF_noDedup (x : Join.JRule) : (xucDF x).usesDedup = false := by
  unfold xucDF
  split
  · refine ifSomeF_noDedup (xNewF_noDedup x) ?_
    have hk : (Form.comp (.alpha (xKeyF x.head)) (.sel 1)).usesDedup = false := by simp [Form.usesDedup, xKeyF]
    simp [Form.usesDedup, dPairsF_noDedup, JoinForm.compileFrom_noDedup (keyedR x)
      (onF (.comp (.alpha (xKeyF x.head)) (.sel 1)) rowsF) (onF (.sel 2) rdS) (onF_noDedup hk rowsF_noDedup)
      (onF_noDedup rfl rdS_noDedup)]
  · simp [Form.usesDedup, ucNewF_noDedup _ _ rowsF_noDedup, JoinForm.compileJR_noDedupR x _ rdS_noDedup,
      JoinForm.compileJR_noDedupR x _ rdT_noDedup]

theorem subDF_noDedup (s : Join.JRule × Join.JRule) : (subDF s).usesDedup = false := by
  simp [subDF, subViolF, Form.usesDedup, exceptF_noDedup, JoinForm.compileJR_noDedupR s.1 _ rdS_noDedup,
    JoinForm.compileJR_noDedupR s.2 _ rdS_noDedup, JoinForm.compileJR_noDedupR s.1 _ rdT_noDedup,
    JoinForm.compileJR_noDedupR s.2 _ rdT_noDedup]

/-- The added violations apply no dedup: each constraint's are listed without one. -/
theorem newDF_noDedup (S : CSchema) : (newDF S).usesDedup = false := by
  simp only [newDF]
  apply listF_noDedup
  intro f hf
  simp only [List.mem_append, List.mem_map] at hf
  rcases hf with (((⟨u, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨q, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨s, _, rfl⟩
  · simp [guardedOnF, anyOfF, Form.usesDedup, ucDF_noDedup]
  · simp [guardedOnF, anyOfF, Form.usesDedup, mcDF_noDedup]
  · simp [guardedOnF, anyOfF, Form.usesDedup, testDF_noDedup]
  · simp [guardedOnF, anyOfF, Form.usesDedup, xucDF_noDedup]
  · simp [guardedOnF, anyOfF, Form.usesDedup, subDF_noDedup]

/-! ### The judged create from what a write adds -/

/-- The judged refusal over ⟨⟨table, added facts⟩, input⟩: the facts the write adds and T where the guarded constraints
add no violation (newDF), else no facts, F and each guarded constraint's added violations. -/
def refuseDF (S : CSchema) : Form :=
  .comp (.cond (.comp allNullF (.sel 1)) (.pair (.comp (.sel 2) (.comp (.sel 1) (.sel 2))) (.const T))
      (listF [.const (.q []), .const F, .sel 1]))
    (.pair (newDF S) (.prim "id"))

/-- What it answers over a table L, the facts A a write adds and the input I: A and T where the guarded constraints
add no violation from A (newDSpec), else no facts, F and the violations each adds. -/
def commitDSpec (S : CSchema) (L : Tbl) (A I : List Fact) : Obj :=
  if (newDSpec S (guardOf S I) (tblFacts L) A).all (·.isEmpty) then .q [popObj A, T]
  else .q [popObj [], F, .q ((newDSpec S (guardOf S I) (tblFacts L) A).map .q)]

/-- commitDSpec as the compiler runs it (`@[csimp]`): the table of the fact types each written fact type's change
reaches formed once for the guard of every constraint, and the added violations asked once. -/
def commitDSpecFast (S : CSchema) (L : Tbl) (A I : List Fact) : Obj :=
  let t := Touch.of (chTable S)
  let vs := newDSpec S (fun fs => I.any fun x => (t.at fs).contains x.1) (tblFacts L) A
  if vs.all (·.isEmpty) then .q [popObj A, T] else .q [popObj [], F, .q (vs.map .q)]

@[csimp] theorem commitDSpec_eq_commitDSpecFast : @commitDSpec = @commitDSpecFast := by
  funext S L A I
  have hg : (fun fs => I.any fun x => ((Touch.of (chTable S)).at fs).contains x.1) = guardOf S I := by
    funext fs
    simp only [Touch.at_of, guardOf, touchSet]
  simp only [commitDSpecFast, hg]
  rfl

theorem refuseD_correct (S : CSchema) (L : Tbl) (A I : List Fact) (hC : PosOn S.mcPos (tblFacts L ++ A)) :
    evF (refuseDF S) (.q [stT L A, popObj I]) = some (commitDSpec S L A I) := by
  have hn := newDF_correct S L A I hC
  have hx : evF (.pair (newDF S) (.prim "id")) (.q [stT L A, popObj I]) =
      some (.q [.q ((newDSpec S (guardOf S I) (tblFacts L) A).map .q), .q [stT L A, popObj I]]) := by
    rw [evF_pair, hn, evF_prim, prim_id]
    rfl
  rw [refuseDF, evF_comp, hx, Option.bind_some]
  have ha := allNullF_correct (newDSpec S (guardOf S I) (tblFacts L) A)
  cases hall : (newDSpec S (guardOf S I) (tblFacts L) A).all (·.isEmpty)
  · rw [hall] at ha
    rw [evF_cond_F _ _ _ _ (by rw [evF_comp, evF_sel]; exact ha), evF_listF]
    simp [commitDSpec, hall, evF_sel, evF_const, popObj]
  · rw [hall] at ha
    rw [evF_cond_T _ _ _ _ (by rw [evF_comp, evF_sel]; exact ha)]
    simp [commitDSpec, hall, evF_pair, evF_comp, evF_sel, evF_const, stT]

/-- The judged refusal applies no dedup. -/
theorem refuseDF_noDedup (S : CSchema) : (refuseDF S).usesDedup = false := by
  simp [refuseDF, Form.usesDedup, newDF_noDedup S, allNullF, listF]

/-- The judged create from what a write adds, over ⟨table, input⟩: the strata closed from the input over the table, then
judged by refuseDF from the facts that closing adds. -/
def createTV (S : CSchema) : V :=
  form "COMP" [(refuseDF S).toV, form "CONS" [closeStrataTV (strata S.rules), (Form.sel 2).toV]]

/-- What it answers over a table L and an input I: commitDSpec over the facts the strata's closings from I over L
add. -/
def createTSpec (S : CSchema) (L : Tbl) (I : List Fact) : Obj :=
  commitDSpec S L (closeStrataT (strata S.rules) (tblFacts L) I) I

/-! ### A write's facts fit the places the store keeps

A store keeps a place for each fact type a reading declares asserted, with as many columns as the fact type has roles;
a fact type declared derived only is computed, never kept. A fact fits a place where its fact type is the place's and
it has a value for each role. The check runs before closing, so the closing and the constraints read only facts that
fit, and a place that holds each position the mandatory constraints read (fitPlaces) gives each fact a value there. A
fact that fits no place is refused even where the table holds it, as it holds what a view derives: no row of it is the
store's to write. -/

/-- A place: the name of a fact type the store keeps and the number of its roles, as an object. -/
def placeObj (p : String × Nat) : Obj := .q [.a p.1, .n p.2]

/-- Whether a fact fits one of places P: its fact type's name with as many values as the fact has. -/
def fitsB (P : List (String × Nat)) (f : Fact) : Bool := decide ((f.1, f.2.length) ∈ P)

/-- The places P each holding every position the schema's mandatory constraints read of its fact type. -/
def fitPlaces (S : CSchema) (P : List (String × Nat)) : List (String × Nat) :=
  P.filter fun q => S.mcPos.all fun m => m.1 != q.1 || decide (m.2 < q.2)

/-- fitPlaces, the positions read of each fact type found by an index. -/
def fitPlacesFast (S : CSchema) (P : List (String × Nat)) : List (String × Nat) :=
  let read := byKey (·.1) S.mcPos
  P.filter fun q => (read.getD q.1 []).all fun m => decide (m.2 < q.2)

@[csimp] theorem fitPlaces_eq_fitPlacesFast : @fitPlaces = @fitPlacesFast := by
  funext S P
  simp only [fitPlaces, fitPlacesFast, byKey_all]
/-! ### Facts by the name of their fact type, found by key -/

/-- Rows each under its first value, as theta:keyed indexes them, formed once when the program is written. -/
def keyedIx (rows : List Obj) : Obj := (keyedP (.q [.n 1, .q rows])).getD (.q [])

/-- A row found by a name: fewer than 2^62 rows are indexed, and a name's rows come in their order. -/
theorem keyedIx_find {α : Type} (L : List α) (key : α → String) (rest : α → List Obj) (hn : L.length < 2 ^ 62)
    (k : String) :
    prim "theta:at_key" (.q [.a k, keyedIx (L.map fun d => .q (.a (key d) :: rest d))]) =
        some (.q ((L.filter fun d => key d == k).map fun d => .q (.a (key d) :: rest d))) ∧
      prim "theta:has_key" (.q [.a k, keyedIx (L.map fun d => .q (.a (key d) :: rest d))]) =
        some (tv (L.any fun d => key d == k)) := by
  obtain ⟨ix, hix, hk⟩ := Keyed.keyed_find (L.map fun d => .q (.a (key d) :: rest d))
    (fun r hr => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr; exact ⟨_, _, rfl⟩) (by simpa using hn)
  have he : keyedIx (L.map fun d => .q (.a (key d) :: rest d)) = ix := by rw [keyedIx, hix]; rfl
  rw [he, JoinForm.prim_atKey, JoinForm.prim_hasKey, (hk (.a k)).1, (hk (.a k)).2, List.filter_map, List.any_map]
  exact ⟨rfl, rfl⟩

/-- A fact to whether it fits none of places P: not∘member∘[[1, length∘tl], places of its fact type]. The places are
indexed by fact type when the program is written, so finding a fact's place costs the same however many there are. -/
def unfitTF (P : List (String × Nat)) : Form :=
  let places := if P.length < 2 ^ 62 then
      .comp (.prim "theta:at_key") (.pair (.sel 1) (.const (keyedIx (P.map placeObj))))
    else Form.const (.q (P.map placeObj))
  .comp (.prim "not") (.comp (.prim "member") (.pair (.pair (.sel 1) (.comp (.prim "length") (.prim "tl"))) places))

/-- ⟨table, input⟩ to the input's facts that fit none of places P. -/
def unfitF (P : List (String × Nat)) : Form := .comp (.filter (unfitTF P)) (.sel 2)

theorem unfitTF_usesDedup (P : List (String × Nat)) : (unfitTF P).usesDedup = false := by
  unfold unfitTF; split <;> rfl

theorem unfitF_usesDedup (P : List (String × Nat)) : (unfitF P).usesDedup = false := by
  simp [unfitF, Form.usesDedup, unfitTF_usesDedup]

/-- The judged create behind a check of places P: an input whose every fact fits one of them is createTV's, and any
other answers no facts, F and the facts that fit none, as one list. A fact of a fact type with no place, one declared
derived only or one no reading declares, or a fact with too few or too many values, is refused before anything reads
it. -/
def placedTV (P : List (String × Nat)) (S : CSchema) : V :=
  form "COND" [(Form.comp (.prim "null") (unfitF P)).toV, createTV S,
    (listF [.const (.q []), .const F, listF [unfitF P]]).toV]

/-- What it answers over a table L and an input I: createTSpec where every fact of I fits one of places P, else no
facts, F and those that fit none. -/
def placedTSpec (P : List (String × Nat)) (S : CSchema) (L : Tbl) (I : List Fact) : Obj :=
  if (I.filter (!fitsB P ·)).isEmpty then createTSpec S L I
  else .q [popObj [], F, .q [popObj (I.filter (!fitsB P ·))]]

theorem placeObj_beq (a b : String × Nat) : Obj.beq (placeObj a) (placeObj b) = decide (a = b) := by
  obtain ⟨s, j⟩ := a
  obtain ⟨t, k⟩ := b
  by_cases h1 : s = t <;> by_cases h2 : j = k <;> simp [placeObj, Obj.beq, Obj.beq.beqList, h1, h2]

theorem evF_unfitTF (P : List (String × Nat)) (f : Fact) : evF (unfitTF P) f.obj = some (tv (!fitsB P f)) := by
  have hp : evF (.pair (.sel 1) (.comp (.prim "length") (.prim "tl"))) f.obj = some (placeObj (f.1, f.2.length)) := by
    simp [evF_pair, evF_comp, evF_sel, evF_prim, Fact.obj, placeObj, prim]
  have hm (Q : List (String × Nat)) (hq : (f.1, f.2.length) ∈ Q ↔ (f.1, f.2.length) ∈ P) :
      ((prim "member" (.q [placeObj (f.1, f.2.length), .q (Q.map placeObj)])).bind (evF (.prim "not"))) =
        some (tv (!fitsB P f)) := by
    rw [prim_member, any_beq_emb placeObj placeObj_beq]
    simp only [Option.bind_some, evF_prim, prim_not, fitsB, hq]
  have hs : evF (.sel 1) f.obj = some (.a f.1) := by simp [evF_sel, Fact.obj]
  unfold unfitTF
  split
  · rename_i hn
    have hf := (keyedIx_find P Prod.fst (fun p => [.n p.2]) hn f.1).1
    rw [evF_comp, evF_comp, evF_pair, hp, evF_comp, evF_pair, hs, evF_const]
    simp only [Option.bind_some, evF_prim]
    rw [show (P.map placeObj) = P.map (fun d => .q (.a (Prod.fst d) :: [.n d.2])) from rfl, hf]
    simp only [Option.bind_some, evF_prim]
    exact hm (P.filter fun d => d.1 == f.1) (by simp)
  · rw [evF_comp, evF_comp, evF_pair, hp, evF_const]
    simp only [Option.bind_some, evF_prim]
    exact hm P Iff.rfl

theorem evF_unfitF (P : List (String × Nat)) (L : Tbl) (I : List Fact) :
    evF (unfitF P) (stT L I) = some (popObj (I.filter (!fitsB P ·))) := by
  have h2 : evF (.sel 2) (stT L I) = some (popObj I) := by
    rw [show stT L I = Obj.q [tblObj L, popObj I] from rfl, evF_sel]; rfl
  rw [unfitF, evF_comp, h2, Option.bind_some, popObj,
    evF_filter _ _ (fun y hy => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy; rw [evF_unfitTF]; rfl),
    List.filter_map, popObj]
  congr 2
  exact congrArg _ (List.filter_congr fun f _ => by simp only [Function.comp_apply, evF_unfitTF, holds_tv])

/-- The places fitPlaces keeps hold each position the mandatory constraints read of their fact type. -/
theorem fitPlaces_hold (S : CSchema) (P : List (String × Nat)) :
    ∀ q ∈ fitPlaces S P, ∀ m ∈ S.mcPos, m.1 = q.1 → m.2 < q.2 := by
  intro q hq m hm he
  have h := (List.all_eq_true.mp (List.mem_filter.mp hq).2) m hm
  simpa [he] using h

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs) (hdd : DedupSpec defs reg)
include hd hdd

/-- Over any table, the mu answers the strata's closings from the facts a write adds as closeStrataT says. -/
theorem closeStrataTV_den (L : Tbl) : ∀ (Rs : List (List Join.JRule)) (A : List Fact),
    Den defs reg (closeStrataTV Rs) (stT L A).toV = some (stT L (closeStrataT Rs (tblFacts L) A)).toV
  | [], A => Den_id' hd.toBaseDefs (stT L A)
  | [Rk], A => closeTV_den hd hdd Rk L _ A (closeT_closed Rk (tblFacts L) A)
  | Rk :: Rj :: rest, A => by
    have hb := hd.base
    rw [closeStrataTV, Den_comp defs reg hb.comp, compL, compL, compL]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [closeTV_den hd hdd Rk L _ A (closeT_closed Rk (tblFacts L) A), Option.bind_some]
    exact closeStrataTV_den L (Rj :: rest) _

/-- The judged create from what a write adds, under the mu: lambda's evaluator, running createTV, answers createTSpec
over any table, wherever the table and the input hold a value at each position the mandatory constraints read. -/
theorem createT_mu (S : CSchema) (hS : WF S) (L : Tbl) (I : List Fact) (h : PosOn S.mcPos (tblFacts L ++ I)) :
    Den defs reg (createTV S) (stT L I).toV = some (createTSpec S L I).toV := by
  have hb := hd.base
  have hC := closeStrataTV_den hd hdd L (strata S.rules) I
  have hPA := closeStrataT_posOn (Rs := strata S.rules) (fun _ hk r hr => hS.1 r (mem_strata.mpr ⟨_, hk, hr⟩))
    (tblFacts L) (A := I) fun f hf => h f (List.mem_append_right _ hf)
  rw [createTSpec]
  generalize closeStrataT (strata S.rules) (tblFacts L) I = A at hC hPA ⊢
  have hPC : PosOn S.mcPos (tblFacts L ++ A) := posOn_append (fun f hf => h f (List.mem_append_left _ hf)) hPA
  rw [createTV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [hC, show (stT L I).toV = (Obj.q [tblObj L, popObj I]).toV from rfl,
    bridge_pure hd (.sel 2) rfl _ (popObj I) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.pure_def, Option.map_some]
  have hq : V.q #[(stT L A).toV, (popObj I).toV] = (Obj.q [stT L A, popObj I]).toV := by simp [Obj.toV, Obj.toVL]
  rw [hq, bridge_pure hd (refuseDF S) (refuseDF_noDedup S) _ _ (refuseD_correct S L A I hPC)]

/-- Over places P each holding every position the mandatory constraints read of its fact type, and a table holding a
value at each of those positions, the mu answers the check of places, then the judged create from what the write adds,
as placedTSpec says. Nothing is asked of the input: a fact that fits a place has a value at each position the mandatory
constraints read, and one that fits none is refused. -/
theorem placedT_mu (S : CSchema) (hS : WF S) (L : Tbl) (I : List Fact) (P : List (String × Nat))
    (hP : ∀ q ∈ P, ∀ m ∈ S.mcPos, m.1 = q.1 → m.2 < q.2) (hL : PosOn S.mcPos (tblFacts L)) :
    Den defs reg (placedTV P S) (stT L I).toV = some (placedTSpec P S L I).toV := by
  have hb := hd.base
  have hc : evF (.comp (.prim "null") (unfitF P)) (stT L I) = some (tv (I.filter (!fitsB P ·)).isEmpty) := by
    rw [evF_comp, evF_unfitF, popObj, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  rw [placedTV, Den_cond defs reg hb.cond, bridge_pure hd ((Form.prim "null").comp (unfitF P)) (by simp [Form.usesDedup, unfitF_usesDedup]) _ _ hc]
  simp only [Option.bind_eq_bind, Option.bind_some, isT_toV, holds_tv, placedTSpec]
  cases he : (I.filter (!fitsB P ·)).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine bridge_pure hd _ (by simp [Form.usesDedup, listF, unfitF_usesDedup]) _ _ ?_
    simp [evF_listF, evF_const, evF_unfitF, popObj]
  · simp only [↓reduceIte]
    refine createT_mu hd hdd S hS L I (posOn_append hL fun f hf p hp => ?_)
    have hfit : fitsB P f = true := by
      cases hc' : fitsB P f
      · have hm : f ∈ I.filter (!fitsB P ·) := List.mem_filter.mpr ⟨hf, by simp [hc']⟩
        rw [List.isEmpty_iff.mp he] at hm
        exact absurd hm List.not_mem_nil
      · rfl
    exact hP _ (of_decide_eq_true hfit) _ hp rfl

end mu

/-! ### The judged create from what a write adds agrees with the judged create -/

/-- Two lists of lists of objects, list by list with the same members. -/
inductive SameLists : List (List Obj) → List (List Obj) → Prop
  | nil : SameLists [] []
  | cons {a b : List Obj} {G H : List (List Obj)} : (∀ o, o ∈ a ↔ o ∈ b) → SameLists G H →
      SameLists (a :: G) (b :: H)

theorem sameLists_map {α : Type} (f g : α → List Obj) :
    ∀ L : List α, (∀ a ∈ L, ∀ o, o ∈ f a ↔ o ∈ g a) → SameLists (L.map f) (L.map g)
  | [], _ => .nil
  | a :: L, h => .cons (h a List.mem_cons_self) (sameLists_map f g L fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sameLists_append {G H G' H' : List (List Obj)} (h : SameLists G H) (h' : SameLists G' H') :
    SameLists (G ++ G') (H ++ H') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

/-- Lists with the same members are empty alike, so two lists of them have every member empty alike. -/
theorem sameLists_all {G H : List (List Obj)} (h : SameLists G H) : G.all (·.isEmpty) = H.all (·.isEmpty) := by
  induction h with
  | nil => rfl
  | @cons a b _ _ hab _ ih =>
    have e : a.isEmpty = b.isEmpty := by
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cons y _ => exact absurd ((hab y).mpr List.mem_cons_self) (by simp)
      | cons x _ =>
        cases b with
        | nil => exact absurd ((hab x).mp List.mem_cons_self) (by simp)
        | cons _ _ => rfl
    simp only [List.all_cons, e, ih]

theorem mem_except {xs ys : List Obj} {o : Obj} : o ∈ except xs ys ↔ o ∈ xs ∧ o ∉ ys := by
  simp only [except, List.mem_filter, Bool.not_eq_true', List.any_eq_false, DS.beq_iff]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx, fun h => hy o h rfl⟩
  · rintro ⟨hx, hy⟩
    exact ⟨hx, fun y h e => hy (by rw [e]; exact h)⟩

theorem ofType_same {P Q : List Fact} (h : Same P Q) (ft : String) (x : List String) :
    x ∈ ofType P ft ↔ x ∈ ofType Q ft := by
  rw [mem_ofType, mem_ofType]
  exact h _

theorem ucSpec_same {P Q : List Fact} (h : Same P Q) (ft : String) (ks : List Nat) (p : List String × List String) :
    p ∈ ucSpec P ft ks ↔ p ∈ ucSpec Q ft ks := by
  obtain ⟨x, y⟩ := p
  rw [mem_ucSpec, mem_ucSpec, ofType_same h, ofType_same h]

theorem mcSpec_same {P Q : List Fact} (h : Same P Q) (plays : List (String × Nat)) (ft : String) (k : Nat)
    (x : String) : x ∈ mcSpec P plays ft k ↔ x ∈ mcSpec Q plays ft k := by
  have hc : ∀ (f : String) (p : Nat), x ∈ (ofType P f).filterMap (·[p]?) ↔ x ∈ (ofType Q f).filterMap (·[p]?) := by
    intro f p
    simp only [List.mem_filterMap]
    exact ⟨fun ⟨r, hr, e⟩ => ⟨r, (ofType_same h f r).mp hr, e⟩, fun ⟨r, hr, e⟩ => ⟨r, (ofType_same h f r).mpr hr, e⟩⟩
  have hm : ((ofType P ft).filterMap (·[k]?)).contains x = ((ofType Q ft).filterMap (·[k]?)).contains x := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact hc ft k
  simp only [mcSpec, List.mem_filter, List.mem_flatMap, hm]
  constructor
  · rintro ⟨⟨⟨f, p⟩, hfp, hx⟩, hn⟩
    exact ⟨⟨(f, p), hfp, (hc f p).mp hx⟩, hn⟩
  · rintro ⟨⟨⟨f, p⟩, hfp, hx⟩, hn⟩
    exact ⟨⟨(f, p), hfp, (hc f p).mpr hx⟩, hn⟩

theorem withLits_same {L P Q : List Fact} (h : Same P Q) : Same (withLits L P) (withLits L Q) := fun f => by
  rw [mem_withLits, mem_withLits, h f]

theorem map_same {α : Type} (g : α → Obj) {L L' : List α} (h : ∀ a, a ∈ L ↔ a ∈ L') (o : Obj) :
    o ∈ L.map g ↔ o ∈ L'.map g := by
  simp only [List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, (h a).mp ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, (h a).mpr ha, e⟩⟩

theorem newOf_same (b : Bool) {xs xs' ys ys' : List Obj} (hx : ∀ o, o ∈ xs ↔ o ∈ xs') (hy : ∀ o, o ∈ ys ↔ o ∈ ys')
    (o : Obj) : o ∈ newOf b xs ys ↔ o ∈ newOf b xs' ys' := by
  cases b
  · simp [newOf]
  · simp [newOf, mem_except, hx, hy]

/-- Each constraint's added violations have the same members over populations with the same facts. -/
theorem newLSpec_same (S : CSchema) (g : List String → Bool) {C C' B B' : List Fact} (hC : Same C C')
    (hB : Same B B') : SameLists (newLSpec S g C B) (newLSpec S g C' B') := by
  simp only [newLSpec]
  refine sameLists_append (sameLists_append (sameLists_append (sameLists_append ?_ ?_) ?_) ?_) ?_
  · exact sameLists_map _ _ S.ucs fun u _ => newOf_same _ (map_same pairObj (ucSpec_same hC u.1 u.2))
      (map_same pairObj (ucSpec_same hB u.1 u.2))
  · exact sameLists_map _ _ S.mcs fun m _ => newOf_same _ (map_same Obj.a (mcSpec_same hC m.1 m.2.1 m.2.2))
      (map_same Obj.a (mcSpec_same hB m.1 m.2.1 m.2.2))
  · exact sameLists_map _ _ S.tests fun q _ => newOf_same _
      (map_same Fact.obj fun f => derive_same (withLits_same hC) q f)
      (map_same Fact.obj fun f => derive_same (withLits_same hB) q f)
  · exact sameLists_map _ _ S.xucs fun x _ => newOf_same _
      (map_same pairObj (ucSpec_same (derive_same hC x) x.head (xucKs x)))
      (map_same pairObj (ucSpec_same (derive_same hB x) x.head (xucKs x)))
  · exact sameLists_map _ _ S.subs fun s _ => newOf_same _
      (map_same Fact.obj fun f => by rw [mem_subViol, mem_subViol, derive_same hC s.1 f, derive_same hC s.2 f])
      (map_same Fact.obj fun f => by rw [mem_subViol, mem_subViol, derive_same hB s.1 f, derive_same hB s.2 f])

theorem sameLists_trans {G H K : List (List Obj)} (h1 : SameLists G H) (h2 : SameLists H K) : SameLists G K := by
  induction h1 generalizing K with
  | nil => exact h2
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' => exact .cons (fun o => (hab o).trans (hbc o)) (ih h2')

theorem onlyIf_same (b : Bool) {xs ys zs : List Obj} (h : ∀ o, o ∈ xs ↔ o ∈ except ys zs) (o : Obj) :
    o ∈ onlyIf b xs ↔ o ∈ newOf b ys zs := by
  cases b
  · simp [onlyIf, newOf]
  · exact h o

theorem mem_naSpec {B A : List Fact} {ft : String} {ks : List Nat} {x : List String} :
    x ∈ naSpec B A ft ks ↔ (ft, x) ∈ A ∧ holdsAll ks x = true ∧ (ft, x) ∉ B := by
  simp only [naSpec, List.mem_filter, mem_ofType, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]

theorem mem_kSpec {P : List Fact} {ft : String} {ks : List Nat} {x : List String} :
    x ∈ kSpec P ft ks ↔ (ft, x) ∈ P ∧ holdsAll ks x = true := by
  simp only [kSpec, List.mem_filter, mem_ofType]

/-- The offending pairs of the added rows B lacks with the rows over B and A are the offending pairs over B and A that
are not offending pairs over B. -/
theorem ucDSpec_mem (B A : List Fact) (ft : String) (ks : List Nat) (x y : List String) :
    (x, y) ∈ dPairs ks (naSpec B A ft ks) (kSpec (B ++ A) ft ks) ↔
      (x, y) ∈ ucSpec (B ++ A) ft ks ∧ (x, y) ∉ ucSpec B ft ks := by
  simp only [mem_dPairs, mem_ucSpec, mem_naSpec, mem_kSpec, mem_ofType]
  constructor
  · rintro ⟨ho, ⟨⟨hxA, -, hxB⟩, hyP, -⟩ | ⟨⟨hxP, -⟩, -, hyA, -, hyB⟩⟩
    · exact ⟨⟨List.mem_append_right _ hxA, hyP, ho⟩, fun hb => hxB hb.1⟩
    · exact ⟨⟨hxP, List.mem_append_right _ hyA, ho⟩, fun hb => hyB hb.2.1⟩
  · rintro ⟨⟨hxP, hyP, ho⟩, hn⟩
    obtain ⟨hx, hy⟩ := offends_holds ho
    by_cases hxB : (ft, x) ∈ B
    · have hyB : (ft, y) ∉ B := fun hyB => hn ⟨hxB, hyB, ho⟩
      have hyA : (ft, y) ∈ A := (List.mem_append.mp hyP).resolve_left hyB
      exact ⟨ho, Or.inr ⟨⟨hxP, hx⟩, fun hN => hN.2.2 hxB, hyA, hy, hyB⟩⟩
    · have hxA : (ft, x) ∈ A := (List.mem_append.mp hxP).resolve_left hxB
      exact ⟨ho, Or.inl ⟨⟨hxA, hx, hxB⟩, hyP, hy⟩⟩

theorem ucDSpec_same (B A : List Fact) (ft : String) (ks : List Nat) (o : Obj) :
    o ∈ ucDSpec B A ft ks ↔ o ∈ except ((ucSpec (B ++ A) ft ks).map pairObj) ((ucSpec B ft ks).map pairObj) := by
  rw [except_emb pairObj beq_pairs_eq, ucDSpec]
  refine map_same pairObj (fun p => ?_) o
  obtain ⟨x, y⟩ := p
  rw [ucDSpec_mem, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

theorem mem_map_a' {L : List String} {x : String} : Obj.a x ∈ L.map Obj.a ↔ x ∈ L := by
  simp only [List.mem_map, Obj.a.injEq, exists_eq_right]

theorem mem_playersOf_append (B A : List Fact) (plays : List (String × Nat)) (x : String) :
    x ∈ playersOf (B ++ A) plays ↔ x ∈ playersOf B plays ∨ x ∈ playersOf A plays := by
  simp only [playersOf, List.mem_flatMap]
  constructor
  · rintro ⟨⟨f, p⟩, hfp, hx⟩
    simp only [ofType_append, List.filterMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl ⟨(f, p), hfp, hx⟩
    · exact Or.inr ⟨(f, p), hfp, hx⟩
  · rintro (⟨⟨f, p⟩, hfp, hx⟩ | ⟨⟨f, p⟩, hfp, hx⟩)
    · exact ⟨(f, p), hfp, by simp only [ofType_append, List.filterMap_append, List.mem_append]; exact Or.inl hx⟩
    · exact ⟨(f, p), hfp, by simp only [ofType_append, List.filterMap_append, List.mem_append]; exact Or.inr hx⟩

theorem mandCol_append (B A : List Fact) (ft : String) (k : Nat) :
    mandCol (B ++ A) ft k = mandCol B ft k ++ mandCol A ft k := by
  simp only [mandCol, ofType_append, List.filterMap_append]

/-- A player the added facts give a role of the constraint's, that plays none of its roles over B and does not play the
mandatory role over B and A, is a violation over B and A that is not one over B, and conversely. -/
theorem mcDSpec_same (B A : List Fact) (plays : List (String × Nat)) (ft : String) (k : Nat) (o : Obj) :
    o ∈ mcDSpec B A plays ft k ↔
      o ∈ except ((mcSpec (B ++ A) plays ft k).map .a) ((mcSpec B plays ft k).map .a) := by
  simp only [mcDSpec, mem_except]
  rw [mcSpec_eq (B ++ A), mcSpec_eq B]
  by_cases ho : ∃ x, o = .a x
  · obtain ⟨x, rfl⟩ := ho
    simp only [mem_map_a', List.mem_filter, mem_playersOf_append, mandCol_append, List.mem_append,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    constructor
    · rintro ⟨⟨hA, hM⟩, hB⟩
      exact ⟨⟨Or.inr hA, hM⟩, fun hb => hB hb.1⟩
    · rintro ⟨⟨hBA, hM⟩, hn⟩
      have hB : x ∉ playersOf B plays := fun hb =>
        hM (Or.inl (Classical.byContradiction fun hmb => hn ⟨hb, hmb⟩))
      exact ⟨⟨hBA.resolve_left hB, hM⟩, hB⟩
  · have hn : ∀ L : List String, o ∉ L.map Obj.a := fun L h => ho (by
      obtain ⟨x, _, e⟩ := List.mem_map.mp h
      exact ⟨x, e.symm⟩)
    simp [hn]

/-- A membership test's added violations have the members of what it derives over B and A that it does not derive over
B. -/
theorem testDSpec_same (S : CSchema) (B A : List Fact) (q : Join.JRule) (o : Obj) :
    o ∈ testDSpec S B A q ↔ o ∈ except ((Join.derive (withLits S.lits (B ++ A)) q).map Fact.obj)
      ((Join.derive (withLits S.lits B) q).map Fact.obj) := by
  unfold testDSpec
  cases hq : Join.saidFirst q.legs == q.legs
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_self]
  · have hsf : Join.saidFirst q.legs = q.legs := beq_iff_eq.mp hq
    simp only [↓reduceIte]
    rw [except_emb Fact.obj obj_beq_eq, except_emb Fact.obj obj_beq_eq]
    refine map_same Fact.obj (fun f => ?_) o
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [← derive_litsFor S q (B ++ A), ← derive_litsFor S q B]
    exact mem_newFrom hsf (withLits_sub_append (litsFor S q) B A) (withLits_append_sub (litsFor S q) B A)
      (noLits_sub (litsFor S q) B A) f

/-- The rows of facts all of the fact type h are the rows whose fact of h they hold. -/
theorem mem_map_snd {F : List Fact} {h : String} (hF : ∀ f ∈ F, f.1 = h) (r : List String) :
    r ∈ F.map (·.2) ↔ (h, r) ∈ F := by
  constructor
  · intro hr
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    rw [show f = (h, f.2) from Prod.ext (hF f hf) rfl] at hf
    exact hf
  · intro hr
    exact List.mem_map.mpr ⟨(h, r), hr, rfl⟩

/-- Rows of one length that offend a uniqueness over every position after the first agree after the first. -/
theorem tail_eq_of_offends {n : Nat} {r1 r2 : List String} (h1 : r1.length = n) (h2 : r2.length = n)
    (ho : offends (List.range n).tail (r1, r2) = true) : r1.tail = r2.tail := by
  simp only [offends, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ho
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_tail, List.getElem?_tail]
  by_cases hi : i + 1 < n
  · have hm : i + 1 ∈ (List.range n).tail := by
      cases n with
      | zero => omega
      | succ m =>
        rw [List.range_succ_eq_map, List.tail_cons]
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
    exact (ho.2 (i + 1) hm).2
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A row of xKeyed is a row an external uniqueness derives over B and A that shares its values after the first with a
row of xNew's. -/
theorem mem_xKeyed {B A : List Fact} {x : Join.JRule} (hsf : Join.saidFirst x.legs = x.legs) (r : List String) :
    r ∈ (xKeyed B A x).map (·.2) ↔
      (x.head, r) ∈ Join.derive (B ++ A) x ∧ ∃ g ∈ xNew B A x, g.2.tail = r.tail := by
  have hkey : ∀ v : List String, (x.head, v) ∈ (xNew B A x).map (fun f => (x.head, f.2.tail)) ↔
      ∃ g ∈ xNew B A x, g.2.tail = v := by
    intro v
    simp only [List.mem_map, Prod.mk.injEq, true_and]
  constructor
  · intro hr
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    have hne : xNew B A x ≠ [] := by
      intro h0
      rw [xKeyed, h0, List.map_nil, Join.deriveFrom_nil (Q := B ++ A) (D := []) (r := keyedR x)
        (l := ⟨x.head, x.out.tail, false⟩) rfl rfl rfl] at hf
      simp at hf
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ hne
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied ((mem_xNew hsf g).mp hg).1
    obtain ⟨hfd, hfk⟩ := (mem_keyedR hsf hs f).mp hf
    rw [show f = (x.head, f.2) from Prod.ext (derive_fst hfd).1 rfl] at hfd
    exact ⟨hfd, (hkey _).mp hfk⟩
  · rintro ⟨hd, hk⟩
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hd
    exact List.mem_map.mpr ⟨(x.head, r), (mem_keyedR hsf hs (x.head, r)).mpr ⟨hd, (hkey _).mpr hk⟩, rfl⟩

/-- The offending pairs of an external uniqueness's rows B lacks with its rows sharing their values after the first are
its offending pairs over B and A that are not offending pairs over B. -/
theorem xucD_mem {B A : List Fact} {x : Join.JRule} (hsf : Join.saidFirst x.legs = x.legs) (r1 r2 : List String) :
    (r1, r2) ∈ dPairs (xucKs x) ((xNew B A x).map (·.2)) ((xKeyed B A x).map (·.2)) ↔
      (r1, r2) ∈ ucSpec (Join.derive (B ++ A) x) x.head (xucKs x) ∧
        (r1, r2) ∉ ucSpec (Join.derive B x) x.head (xucKs x) := by
  have hNh : ∀ f ∈ xNew B A x, f.1 = x.head := fun f hf => (derive_fst ((mem_xNew hsf f).mp hf).1).1
  have hN : ∀ r, r ∈ (xNew B A x).map (·.2) ↔ (x.head, r) ∈ Join.derive (B ++ A) x ∧
      (x.head, r) ∉ Join.derive B x := fun r => (mem_map_snd hNh r).trans (mem_xNew hsf _)
  have hK := mem_xKeyed (B := B) (A := A) hsf
  simp only [mem_dPairs, mem_ucSpec, mem_ofType, hN, hK]
  constructor
  · rintro ⟨ho, ⟨⟨h1C, h1B⟩, h2C, -⟩ | ⟨⟨h1C, -⟩, -, h2C, h2B⟩⟩
    · exact ⟨⟨h1C, h2C, ho⟩, fun hb => h1B hb.1⟩
    · exact ⟨⟨h1C, h2C, ho⟩, fun hb => h2B hb.2.1⟩
  · rintro ⟨⟨h1C, h2C, ho⟩, hn⟩
    have ht : r1.tail = r2.tail := tail_eq_of_offends (derive_fst h1C).2 (derive_fst h2C).2 ho
    by_cases h1B : (x.head, r1) ∈ Join.derive B x
    · have h2B : (x.head, r2) ∉ Join.derive B x := fun h2B => hn ⟨h1B, h2B, ho⟩
      exact ⟨ho, Or.inr ⟨⟨h1C, (x.head, r2), (mem_xNew hsf _).mpr ⟨h2C, h2B⟩, ht.symm⟩, fun hb => hb.2 h1B,
        h2C, h2B⟩⟩
    · exact ⟨ho, Or.inl ⟨⟨h1C, h1B⟩, h2C, (x.head, r1), (mem_xNew hsf _).mpr ⟨h1C, h1B⟩, ht⟩⟩

theorem xucDSpec_same (B A : List Fact) (x : Join.JRule) (o : Obj) :
    o ∈ xucDSpec B A x ↔ o ∈ except ((ucSpec (Join.derive (B ++ A) x) x.head (xucKs x)).map pairObj)
      ((ucSpec (Join.derive B x) x.head (xucKs x)).map pairObj) := by
  unfold xucDSpec
  cases hd : (Join.saidFirst x.legs == x.legs && !x.out.isEmpty)
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_self]
  · have hsf : Join.saidFirst x.legs = x.legs := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      exact hd.1
    simp only [↓reduceIte]
    rw [except_emb pairObj beq_pairs_eq]
    refine map_same pairObj (fun p => ?_) o
    obtain ⟨r1, r2⟩ := p
    rw [xucD_mem hsf, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Each constraint's violations a write adds, from the facts A it adds to B, have the members of those newLSpec lists
over B and A against B. -/
theorem newDSpec_same (S : CSchema) (g : List String → Bool) (B A : List Fact) :
    SameLists (newDSpec S g B A) (newLSpec S g (B ++ A) B) := by
  simp only [newDSpec, newLSpec]
  refine sameLists_append (sameLists_append (sameLists_append (sameLists_append ?_ ?_) ?_) ?_) ?_
  · exact sameLists_map _ _ S.ucs fun u _ => onlyIf_same _ (ucDSpec_same B A u.1 u.2)
  · exact sameLists_map _ _ S.mcs fun m _ => onlyIf_same _ (mcDSpec_same B A m.1 m.2.1 m.2.2)
  · exact sameLists_map _ _ S.tests fun q _ => onlyIf_same _ (testDSpec_same S B A q)
  · exact sameLists_map _ _ S.xucs fun x _ => onlyIf_same _ (xucDSpec_same B A x)
  · exact sameLists_map _ _ S.subs fun s _ => onlyIf_same _ fun _ => Iff.rfl

/-- The judged create from what a write adds agrees with the judged create over the table's facts, over a table that
holds what each rule, its said legs first, derives over it: the table and the facts it commits hold the facts that
create's closure holds, each constraint's violations it lists from those facts have the members of create's added
violations, and so the two commit alike. -/
theorem createT_agrees (S : CSchema) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) (L : Tbl) (I : List Fact)
    (hB : ∀ r ∈ S.rules, Sub (Join.derive (tblFacts L) r) (tblFacts L)) :
    Same (tblFacts L ++ closeStrataT (strata S.rules) (tblFacts L) I) (stratSpec S.rules (tblFacts L ++ I)) ∧
    SameLists (newDSpec S (guardOf S I) (tblFacts L) (closeStrataT (strata S.rules) (tblFacts L) I))
      (newLSpec S (guardOf S I) (stratSpec S.rules (tblFacts L ++ I)) (stratSpec S.rules (tblFacts L))) ∧
    ((∃ A, createTSpec S L I = .q [popObj A, T]) ↔ ∃ C, createNSpec S (tblFacts L) I = .q [popObj C, T]) := by
  have hsf' : ∀ Rk ∈ strata S.rules, ∀ r ∈ Rk, Join.saidFirst r.legs = r.legs :=
    fun _ hk r hr => hsf r (mem_strata.mpr ⟨_, hk, hr⟩)
  have hB' : ∀ Rk ∈ strata S.rules, ∀ r ∈ Rk, Sub (Join.derive (tblFacts L) r) (tblFacts L) :=
    fun _ hk r hr => hB r (mem_strata.mpr ⟨_, hk, hr⟩)
  have hsame : Same (tblFacts L ++ closeStrataT (strata S.rules) (tblFacts L) I)
      (stratSpec S.rules (tblFacts L ++ I)) := closeStrataT_same (strata S.rules) hsf' hB' I
  have hcl : stratSpec S.rules (tblFacts L) = tblFacts L := closeStrata_closed (strata S.rules) hB'
  have hG := newLSpec_same S (guardOf S I) hsame (B := tblFacts L) (B' := stratSpec S.rules (tblFacts L))
    (by rw [hcl]; exact same_refl _)
  have hD := sameLists_trans (newDSpec_same S (guardOf S I) (tblFacts L)
    (closeStrataT (strata S.rules) (tblFacts L) I)) hG
  refine ⟨hsame, hD, ?_⟩
  have he := sameLists_all hD
  simp only [createTSpec, commitDSpec, createNSpec, commitNSpec]
  rw [he]
  cases (newLSpec S (guardOf S I) (stratSpec S.rules (tblFacts L ++ I)) (stratSpec S.rules (tblFacts L))).all
    (·.isEmpty)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨_, hA⟩
      simp at hA
    · rintro ⟨_, hC⟩
      simp at hC
  · simp only [↓reduceIte]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

/-- Beside the paper's results: a write over a store held as a table is judged from what it adds. Over a table L that
holds what each rule derives over it and an input I, where the table and the input hold a value at each position the
mandatory constraints read, lambda's evaluator answers the judged create from what a write adds (createTV over
⟨table, input⟩) as createTSpec says: the facts the strata's closings from I over L add and T where no constraint the
input's guard picks has a violation over the table and them that it does not have over the table, else no facts, F and
each such constraint's added violations, each listed from those facts and the table's rows they reach (newDSpec). The
table and those facts hold the facts the judged create's closure holds over the table's facts and the input, each
constraint's added violations have the members that create's do, and the two commit alike. Behind a check of the
places the store keeps, each holding the positions the mandatory constraints read (fitPlaces), the input need hold
nothing: the evaluator answers placedTV as placedTSpec says, refusing a fact that fits no place before anything reads
it, over any table holding a value at each of those positions. -/
def DeltaWrite (reg : Reg) (S : CSchema) : Prop :=
  (∀ (L : Tbl) (I : List Fact), (∀ r ∈ S.rules, Sub (Join.derive (tblFacts L) r) (tblFacts L)) →
    PosOn S.mcPos (tblFacts L ++ I) →
    Den dedupTable reg (createTV S) (stT L I).toV = some (createTSpec S L I).toV ∧
    Same (tblFacts L ++ closeStrataT (strata S.rules) (tblFacts L) I) (stratSpec S.rules (tblFacts L ++ I)) ∧
    SameLists (newDSpec S (guardOf S I) (tblFacts L) (closeStrataT (strata S.rules) (tblFacts L) I))
      (newLSpec S (guardOf S I) (stratSpec S.rules (tblFacts L ++ I)) (stratSpec S.rules (tblFacts L))) ∧
    ((∃ A, createTSpec S L I = .q [popObj A, T]) ↔ ∃ C, createNSpec S (tblFacts L) I = .q [popObj C, T])) ∧
  ∀ (P : List (String × Nat)) (L : Tbl) (I : List Fact), PosOn S.mcPos (tblFacts L) →
    Den dedupTable reg (placedTV (fitPlaces S P) S) (stT L I).toV = some (placedTSpec (fitPlaces S P) S L I).toV

theorem deltaWrite (reg : Reg) (S : CSchema) (hS : WF S) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) :
    DeltaWrite reg S :=
  ⟨fun L I hB h => ⟨createT_mu dedupTable_core (dedupSpec dedupTable_defs) S hS L I h, createT_agrees S hsf L I hB⟩,
    fun P L I hL => placedT_mu dedupTable_core (dedupSpec dedupTable_defs) S hS L I (fitPlaces S P) (fitPlaces_hold S P) hL⟩

end Core
