import LambdaHost.Core.Delta
/-
A write judged from what it adds is judged exactly where nothing it adds can falsify what the closing derived. A served
store is kept as the model of its entered facts (modelSpec), and a write's facts are closed over it by the strata of the
schema's levels, its aggregates among them (rulesA, closeStrataT). The closing only adds facts, while the model is not
monotone: a rule's denied leg stops a derivation once a fact of its fact type holds, and an aggregate's count changes
with the facts it reads. Two checks over what the closing adds find each such case: the facts of the table a rule stops
deriving once a denied leg reads a fact the write adds (killsSpec, each rule with that leg said and reading only what
the write adds that the table lacks), and the facts the write adds that the table lacks of a fact type an aggregate
reads (newOfSpec). Where both are empty, the table and what the closing adds are the model of the entered facts and the
write's (delta_exact): stratum by stratum, what the model held still holds, since no fact the write adds stops its
derivation (NoKill), every aggregate counts what it counted (NoAggChange, count_same), and each fact type a stratum
derives is derived by no later one (HeadsApart), so the closing over the table reaches the model exactly
(exact_strata). The verdict over what the closing adds is then the verdict over the model (delta_exact_judged). The
checks and the judged write run as one form under the mu (judgeTV, placedJV), the model as closeStrataAV (model_mu),
and DeltaExact states all of it for app_from_facts.
-/
namespace Core
open Finiteness Mu Algebra

/-- A fact type no stratum derives, by a rule or an aggregate. -/
def Free (ps : List (List Join.JRule × List Agg.ARule)) (g : String) : Prop :=
  ∀ p ∈ ps, (∀ r ∈ p.1, r.head ≠ g) ∧ ∀ a ∈ p.2, a.head ≠ g

/-- Each fact type a stratum derives no later stratum derives. -/
def HeadsApart : List (List Join.JRule × List Agg.ARule) → Prop
  | [] => True
  | p :: rest => (∀ g, ((∃ r ∈ p.1, r.head = g) ∨ ∃ a ∈ p.2, a.head = g) → Free rest g) ∧ HeadsApart rest

/-- No fact Q holds that L lacks kills a fact of L: where such a fact matches a rule's denied leg under an assignment
whose said legs L holds and that passes the rule's comparisons, L lacks the rule's consequent under it. -/
def NoKill (ps : List (List Join.JRule × List Agg.ARule)) (L Q : List Fact) : Prop :=
  ∀ p ∈ ps, ∀ r ∈ p.1, ∀ l ∈ r.legs, l.neg = true → Join.Safe { r with legs := saidOf r } → ∀ σ : Nat → String,
    (l.ft, l.args.map (Join.ev σ)) ∈ Q → (l.ft, l.args.map (Join.ev σ)) ∉ L →
    (∀ l' ∈ r.legs, l'.neg = false → (l'.ft, l'.args.map (Join.ev σ)) ∈ L) →
    (∀ c ∈ r.cmps, Join.holds c.op (Join.ev σ c.a) (Join.ev σ c.b) = true) →
    (r.head, r.out.map (Join.ev σ)) ∉ L

/-- Of each fact type an aggregate reads, Q holds no fact L lacks. -/
def NoAggChange (ps : List (List Join.JRule × List Agg.ARule)) (L Q : List Fact) : Prop :=
  ∀ p ∈ ps, ∀ a ∈ p.2, ∀ l ∈ a.jr.legs, ∀ v, (l.ft, v) ∈ Q → (l.ft, v) ∈ L

/-- Two assignments that agree on the variables of arguments give them the same values. -/
theorem map_ev_eq {σ τ : Nat → String} : ∀ {as : List Join.Arg}, (∀ i ∈ Join.vars as, τ i = σ i) →
    as.map (Join.ev τ) = as.map (Join.ev σ)
  | [], _ => rfl
  | .var i :: as, h => by
    have hi : τ i = σ i := h i (by simp [Join.vars])
    have hr := map_ev_eq (as := as) fun j hj => h j (by simp only [Join.vars, List.filterMap_cons] at hj ⊢; simp [hj])
    simp only [List.map_cons, Join.ev, hi, hr]
  | .val c :: as, h => by
    have hr := map_ev_eq (as := as) fun j hj => h j (by simpa [Join.vars] using hj)
    simp only [List.map_cons, Join.ev, hr]

/-- An aggregates' step leaves the facts of a fact type none of them derives as they were. -/
theorem ofType_aggStep (A : List Agg.ARule) (P : List Fact) {g : String} (hg : ∀ a ∈ A, a.head ≠ g) :
    ofType (aggStep A P) g = ofType P g := by
  have hn : ofType (A.flatMap (·.derive P)) g = [] := List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
    obtain ⟨a, ha, hf⟩ := List.mem_flatMap.mp (mem_ofType.mp hv)
    exact hg a ha (Agg.derive_head hf).symm
  rw [aggStep, ofType_append, hn, List.append_nil]

/-- A count answers the number of a group's values, whatever their order. -/
theorem evF_countF (xs : List Obj) : evF Agg.countF (.q xs) = prim "ntoa" (.n xs.length) := by
  rw [Agg.countF, evF_comp, evF_prim, prim_length, Option.bind_some, evF_prim]

/-- A count reads only which rows its join derives: over two populations its join derives the same facts over, it
derives the same facts. -/
theorem count_same {a : Agg.ARule} (hc : a.op = .count) {P Q : List Fact}
    (h : Same (Join.derive P a.jr) (Join.derive Q a.jr)) : Same (a.derive P) (a.derive Q) := by
  have hrows : (a.rows P).Perm (a.rows Q) := by
    refine (List.perm_ext_iff_of_nodup (nodup_ddS _) (nodup_ddS _)).mpr fun x => ?_
    simp only [mem_ddS, List.mem_map]
    exact ⟨fun ⟨f, hf, he⟩ => ⟨f, (h f).mp hf, he⟩, fun ⟨f, hf, he⟩ => ⟨f, (h f).mpr hf, he⟩⟩
  have hkeys : ∀ k, k ∈ a.keys P ↔ k ∈ a.keys Q := fun k => by
    simp only [Agg.ARule.keys, mem_ddS, List.mem_map]
    exact ⟨fun ⟨r, hr, he⟩ => ⟨r, hrows.mem_iff.mp hr, he⟩, fun ⟨r, hr, he⟩ => ⟨r, hrows.mem_iff.mpr hr, he⟩⟩
  have hfact : ∀ k, a.fact? P k = a.fact? Q k := fun k => by
    have hl : (a.vals P k).length = (a.vals Q k).length := ((hrows.filter _).filterMap _).length_eq
    simp only [Agg.ARule.fact?, Agg.ARule.fold, hc, Agg.AggOp.fold, evF_countF, List.length_map, hl]
  intro f
  simp only [Agg.ARule.derive, List.mem_filterMap]
  exact ⟨fun ⟨k, hk, hf⟩ => ⟨k, (hkeys k).mp hk, (hfact k) ▸ hf⟩,
    fun ⟨k, hk, hf⟩ => ⟨k, (hkeys k).mpr hk, (hfact k).symm ▸ hf⟩⟩

/-- Closing leaves the facts of a fact type none of its rules derives as they were. -/
theorem mem_closeSpec_of {R : List Join.JRule} {P : List Fact} {g : String} (hr : ∀ r ∈ R, r.head ≠ g)
    (v : List String) : (g, v) ∈ closeSpec R P ↔ (g, v) ∈ P := by
  rw [← mem_ofType, ← mem_ofType, ofType_closeSpec R P hr]

/-- A stratum leaves the facts of a fact type its rules and aggregates do not derive as they were. -/
theorem mem_closeSpec_aggStep {Rk : List Join.JRule} {Ak : List Agg.ARule} {P : List Fact} {g : String}
    (hr : ∀ r ∈ Rk, r.head ≠ g) (ha : ∀ a ∈ Ak, a.head ≠ g) (v : List String) :
    (g, v) ∈ closeSpec Rk (aggStep Ak P) ↔ (g, v) ∈ P := by
  rw [← mem_ofType, ← mem_ofType, ofType_closeSpec Rk _ hr, ofType_aggStep Ak P ha]

/-- Strata leave the facts of a fact type none of them derives as they were. -/
theorem mem_closeStrataA_of {ps : List (List Join.JRule × List Agg.ARule)} {P : List Fact} {g : String}
    (hg : Free ps g) (v : List String) : (g, v) ∈ closeStrataA ps P ↔ (g, v) ∈ P := by
  rw [← mem_ofType, ← mem_ofType, ofType_closeStrataA ps P hg]

/-- A fact type that is not left as it was by a stratum's rules and aggregates is derived by one of them. -/
theorem derived_of_not {Rk : List Join.JRule} {Ak : List Agg.ARule} {g : String}
    (h : ¬ ((∀ r ∈ Rk, r.head ≠ g) ∧ ∀ a ∈ Ak, a.head ≠ g)) : (∃ r ∈ Rk, r.head = g) ∨ ∃ a ∈ Ak, a.head = g := by
  rcases Classical.em (∃ r ∈ Rk, r.head = g) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Classical.byContradiction fun h2 => h ⟨fun r hr he => h1 ⟨r, hr, he⟩, fun a ha he => h2 ⟨a, ha, he⟩⟩)

/-- The strata from here, run over three populations: s, toward the model before the write (L); s', toward the model
after it; and q, toward the table and the input closed by the rules alone (Q). Where s' holds s, q holds s' and L, q
holds of each fact type no stratum from here derives only facts s' holds, and q's other facts are L's or s''s, and
where no fact Q holds that L lacks kills a fact of L and none is of a fact type an aggregate reads, the model after the
write holds L, Q holds it, and it holds Q. -/
theorem exact_strata : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (s s' q : List Fact),
    StrataAOK ps → HeadsApart ps → (∀ p ∈ ps, ∀ r ∈ p.1, Join.saidFirst r.legs = r.legs) →
    (∀ p ∈ ps, ∀ a ∈ p.2, a.op = .count) →
    NoKill ps (closeStrataA ps s) (closeStrata (ps.map Prod.fst) q) →
    NoAggChange ps (closeStrataA ps s) (closeStrata (ps.map Prod.fst) q) →
    Sub s s' → Sub s' q → Sub (closeStrataA ps s) q →
    (∀ g, Free ps g → ∀ v, (g, v) ∈ q → (g, v) ∈ s') →
    (∀ x ∈ q, ¬ Free ps x.1 → x ∈ closeStrataA ps s ∨ x ∈ s') →
    Sub (closeStrataA ps s) (closeStrataA ps s') ∧ Sub (closeStrataA ps s') (closeStrata (ps.map Prod.fst) q) ∧
      Sub (closeStrata (ps.map Prod.fst) q) (closeStrataA ps s')
  | [], _, _, _, _, _, _, _, _, _, hss, hsq, _, hfree, _ =>
    ⟨hss, hsq, fun x hx => hfree x.1 (fun _ hp => by cases hp) x.2 hx⟩
  | (Rk, Ak) :: rest, s, s', q, ⟨hread, haread, hneg, hok⟩, ⟨hapk, hap⟩, hsf, hcnt, hkill, hagg, hss, hsq, hLq,
      hfree, hnf => by
    -- the populations after this stratum, and the old model and Q, which the strata from here reach
    let s1 := closeSpec Rk (aggStep Ak s)
    let s1' := closeSpec Rk (aggStep Ak s')
    let q1 := closeSpec Rk q
    let L := closeStrataA rest s1
    let Q := closeStrata (rest.map Prod.fst) q1
    have hsL : Sub s L := fun x hx => sub_closeStrataA rest s1 x ((close_least Rk _).1 x (List.mem_append_left _ hx))
    have hqQ : Sub q Q := fun x hx => sub_closeStrata _ q1 x ((close_least Rk q).1 x hx)
    have hs's1' : Sub s' s1' := fun x hx => (close_least Rk _).1 x (List.mem_append_left _ hx)
    have hqq1 : Sub q q1 := (close_least Rk q).1
    have hmodel := closeStrataA_model ((Rk, Ak) :: rest) s ⟨hread, haread, hneg, hok⟩
    have hsf0 : ∀ r ∈ Rk, Join.saidFirst r.legs = r.legs := hsf _ List.mem_cons_self
    -- a fact type this stratum's rules deny or its aggregates read is derived from here by none
    have hfrN : ∀ r ∈ Rk, ∀ l ∈ r.legs, l.neg = true → Free ((Rk, Ak) :: rest) l.ft := fun r hr l hl hn p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hneg r hr l hl hn
      · exact hread l (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)) p hp
    have hfrA : ∀ a ∈ Ak, ∀ l ∈ a.jr.legs, Free ((Rk, Ak) :: rest) l.ft := fun a ha l hl p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact haread a ha l hl
      · exact hread l (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hl⟩)) p hp
    -- each aggregate derives the same facts over s, s' and L
    have hagg3 : ∀ a ∈ Ak, Same (a.derive s) (a.derive s') ∧ Same (a.derive s) (a.derive L) := by
      intro a ha
      have hon : ∀ l ∈ a.jr.legs, ∀ v, ((l.ft, v) ∈ s ↔ (l.ft, v) ∈ s') ∧ ((l.ft, v) ∈ s ↔ (l.ft, v) ∈ L) := by
        intro l hl v
        have hLs := mem_closeStrataA_of (P := s) (hfrA a ha l hl) v
        have hback : (l.ft, v) ∈ s' → (l.ft, v) ∈ s := fun h =>
          hLs.mp (hagg _ List.mem_cons_self a ha l hl v (hqQ _ (hsq _ h)))
        exact ⟨⟨fun h => hss _ h, hback⟩, ⟨hLs.mpr, hLs.mp⟩⟩
      have hd1 := Join.derive_on (r := a.jr) fun l hl v => (hon l hl v).1
      have hd2 := Join.derive_on (r := a.jr) fun l hl v => (hon l hl v).2
      exact ⟨count_same (hcnt _ List.mem_cons_self a ha) fun x => ⟨fun h => hd1.1 x h, fun h => hd1.2 x h⟩,
        count_same (hcnt _ List.mem_cons_self a ha) fun x => ⟨fun h => hd2.1 x h, fun h => hd2.2 x h⟩⟩
    -- (a) the stratum toward L lies in the one toward the model after the write: over the facts L holds as well,
    -- nothing a write adds kills a derivation
    have ha' : Sub s1 s1' := by
      let N := s1'.filter fun f => decide (f ∈ L)
      have hN : ∀ x, x ∈ N ↔ x ∈ s1' ∧ x ∈ L := fun x => by simp [N]
      suffices h : Sub s1 N from fun x hx => ((hN x).mp (h x hx)).1
      refine (close_least Rk (aggStep Ak s)).2.2.1 N ?_ ?_ ?_
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hN x).mpr ⟨hs's1' x (hss x hx), hsL x hx⟩
        · obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
          refine (hN x).mpr ⟨(close_least Rk _).1 x (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨a, ha, ((hagg3 a ha).1 x).mp hxa⟩)), hmodel.2 _ List.mem_cons_self a ha x (((hagg3 a ha).2 x).mp hxa)⟩
      · intro r hr l hl hn v hv
        exact List.mem_append_left _ ((mem_closeStrataA_of (hfrN r hr l hl hn) v).mp ((hN _).mp hv).2)
      · intro x hx
        rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hxr⟩
        · exact hx
        have hden : ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ L → (l.ft, v) ∈ N := fun l hl hn v hv =>
          (hN _).mpr ⟨hs's1' _ (hss _ ((mem_closeStrataA_of (hfrN r hr l hl hn) v).mp hv)), hv⟩
        have hxL : x ∈ L := hmodel.1 _ List.mem_cons_self r hr x
          (Join.derive_mono_on (fun l _ _ v hv => ((hN _).mp hv).2) hden x hxr)
        have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split (hsf0 r hr), saidOf_said, negLegs_denied,
          safe_of_derive (legs_split (hsf0 r hr)) saidOf_said negLegs_denied hxr⟩
        obtain ⟨σ, hsd, hdn, hcs, rfl⟩ := (mem_derive_saidFirst hq x).mp hxr
        refine (hN _).mpr ⟨(close_least Rk (aggStep Ak s')).2.1 _ (mem_stepSpec.mpr (Or.inr ⟨r, hr,
          (mem_derive_saidFirst hq _).mpr ⟨σ, fun l hl => ((hN _).mp (hsd l hl)).1, ?_, hcs, rfl⟩⟩)), hxL⟩
        intro l hl τ hτ hy
        obtain ⟨hlr, hln⟩ := List.mem_filter.mp hl
        have hfr := hfrN r hr l hlr hln
        have hyQ := hqQ _ (hsq _ ((mem_closeSpec_aggStep (hfr _ List.mem_cons_self).1
          (hfr _ List.mem_cons_self).2 _).mp hy))
        have hyL : (l.ft, l.args.map (Join.ev τ)) ∉ L := fun h => hdn l hl τ hτ ((hN _).mpr ⟨hy, h⟩)
        have hs := hq.2.2.2
        have hsaid : ∀ l' ∈ r.legs, l'.neg = false → (l'.ft, l'.args.map (Join.ev τ)) ∈ L := fun l' hl' hn' => by
          have hl's : l' ∈ saidOf r := List.mem_filter.mpr ⟨hl', by simp [hn']⟩
          rw [map_ev_eq fun i hi => hτ l' hl's i hi]
          exact ((hN _).mp (hsd l' hl's)).2
        have hcmp : ∀ c ∈ r.cmps, Join.holds c.op (Join.ev τ c.a) (Join.ev τ c.b) = true := fun c hc => by
          have he : [c.a, c.b].map (Join.ev τ) = [c.a, c.b].map (Join.ev σ) := map_ev_eq fun i hi => by
            obtain ⟨l', hl', hil⟩ := hs.2 c hc i hi
            exact hτ l' hl' i hil
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
          rw [he.1, he.2.1]
          exact hcs c hc
        have hout : r.out.map (Join.ev τ) = r.out.map (Join.ev σ) := map_ev_eq fun i hi => by
          obtain ⟨l', hl', hil⟩ := hs.1 i hi
          exact hτ l' hl' i hil
        exact hkill _ List.mem_cons_self r hr l hlr hln hs τ hyQ hyL hsaid hcmp (hout ▸ hxL)
    -- (b) the stratum from s' lies in q's: of each fact type the stratum denies, q holds only what s' holds
    have hb' : Sub s1' q1 := by
      refine (close_least Rk (aggStep Ak s')).2.2.1 q1 ?_ ?_ (close_least Rk q).2.1
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hqq1 x (hsq x hx)
        · obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
          exact hqq1 x (hLq x (hmodel.2 _ List.mem_cons_self a ha x
            (((hagg3 a ha).2 x).mp (((hagg3 a ha).1 x).mpr hxa))))
      · intro r hr l hl hn v hv
        have hfr := hfrN r hr l hl hn
        exact List.mem_append_left _
          (hfree l.ft hfr v ((mem_closeSpec_of (hfr _ List.mem_cons_self).1 v).mp hv))
    -- (c) q's stratum holds, of each fact type it derives, only facts the stratum from s' holds
    have hc' : ∀ g, Free rest g → ∀ v, (g, v) ∈ q1 → (g, v) ∈ s1' := by
      intro g hg v hv
      by_cases hd : (∀ r ∈ Rk, r.head ≠ g) ∧ ∀ a ∈ Ak, a.head ≠ g
      · have hfr : Free ((Rk, Ak) :: rest) g := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hd
          · exact hg p hp
        exact hs's1' _ (hfree g hfr v ((mem_closeSpec_of hd.1 v).mp hv))
      let pf : Fact → Bool := fun f => !(Rk.any (·.head == f.1) || Ak.any (·.head == f.1))
      have hpf : ∀ x, x ∈ q1.filter pf ↔ x ∈ q1 ∧ (∀ r ∈ Rk, r.head ≠ x.1) ∧ ∀ a ∈ Ak, a.head ≠ x.1 := fun x => by
        simp [pf]
      have hsub : Sub q1 (s1' ++ q1.filter pf) := by
        refine (close_least Rk q).2.2.1 _ ?_ ?_ ?_
        · intro x hx
          by_cases hdx : (∀ r ∈ Rk, r.head ≠ x.1) ∧ ∀ a ∈ Ak, a.head ≠ x.1
          · exact List.mem_append_right _ ((hpf x).mpr ⟨hqq1 x hx, hdx⟩)
          rcases hnf x hx (fun h => hdx (h _ List.mem_cons_self)) with h | h
          · exact List.mem_append_left _ (ha' x ((mem_closeStrataA_of (hapk x.1 (derived_of_not hdx)) x.2).mp h))
          · exact List.mem_append_left _ (hs's1' x h)
        · intro r hr l hl hn v hv
          have hfr := hfrN r hr l hl hn
          rcases List.mem_append.mp hv with hv | hv
          · exact hsq _ ((mem_closeSpec_aggStep (hfr _ List.mem_cons_self).1 (hfr _ List.mem_cons_self).2 v).mp hv)
          · exact (mem_closeSpec_of (hfr _ List.mem_cons_self).1 v).mp ((hpf _).mp hv).1
        · intro x hx
          rcases mem_stepSpec.mp hx with hx | ⟨r, hr, hxr⟩
          · exact hx
          refine List.mem_append_left _ ((close_least Rk (aggStep Ak s')).2.1 x
            (mem_stepSpec.mpr (Or.inr ⟨r, hr, ?_⟩)))
          refine Join.derive_mono_on (fun l hl _ v hv => ?_) (fun _ _ _ v hv => List.mem_append_left _ hv) x hxr
          rcases List.mem_append.mp hv with hv | hv
          · exact hv
          obtain ⟨hv1, hd1, hd2⟩ := (hpf _).mp hv
          have hfr : Free ((Rk, Ak) :: rest) l.ft := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨hd1, hd2⟩
            · exact hread l (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)) p hp
          exact hs's1' _ (hfree l.ft hfr v ((mem_closeSpec_of hd1 v).mp hv1))
      rcases List.mem_append.mp (hsub _ hv) with h | h
      · exact h
      · exact absurd ((hpf _).mp h).2 hd
    -- (d), (e): q's stratum holds L, and its other facts are L's or those of the stratum from s'
    have hd' : Sub L q1 := fun x hx => hqq1 x (hLq x hx)
    have he' : ∀ x ∈ q1, ¬ Free rest x.1 → x ∈ L ∨ x ∈ s1' := by
      intro x hx hnx
      by_cases hdx : (∀ r ∈ Rk, r.head ≠ x.1) ∧ ∀ a ∈ Ak, a.head ≠ x.1
      · rcases hnf x ((mem_closeSpec_of hdx.1 x.2).mp hx) (fun h => hnx fun p hp => h p (List.mem_cons_of_mem _ hp))
          with h | h
        · exact Or.inl h
        · exact Or.inr (hs's1' x h)
      · exact absurd (hapk x.1 (derived_of_not hdx)) hnx
    exact exact_strata rest s1 s1' q1 hok hap (fun p hp => hsf p (List.mem_cons_of_mem _ hp))
      (fun p hp => hcnt p (List.mem_cons_of_mem _ hp)) (fun p hp => hkill p (List.mem_cons_of_mem _ hp))
      (fun p hp => hagg p (List.mem_cons_of_mem _ hp)) ha' hb' hd' hc' he'

/-- Each fact type a stratum of strataA derives, no later stratum derives: a stratum holds one level's rules and
aggregates. -/
theorem headsApart_map (S : CSchema) : ∀ ks : List Nat, ks.Pairwise (· < ·) →
    HeadsApart (ks.map fun k => (S.rules.filter fun r => lvOf (levels S.lv) r.head == k,
      S.aggs.filter fun a => lvOf (levels S.lv) a.head == k))
  | [], _ => trivial
  | k :: ks, hp => by
    obtain ⟨hlt, hp⟩ := List.pairwise_cons.mp hp
    refine ⟨fun g hg p hp' => ?_, headsApart_map S ks hp⟩
    have hgk : lvOf (levels S.lv) g = k := by
      rcases hg with ⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩
      · simpa using (List.mem_filter.mp hr).2
      · simpa using (List.mem_filter.mp ha).2
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
    have hkj := hlt j hj
    refine ⟨fun r hr he => ?_, fun a ha he => ?_⟩
    · have h := (List.mem_filter.mp hr).2
      simp only [beq_iff_eq, he, hgk] at h
      omega
    · have h := (List.mem_filter.mp ha).2
      simp only [beq_iff_eq, he, hgk] at h
      omega

theorem headsApart_strataA (S : CSchema) : HeadsApart (strataA S) := headsApart_map S _ List.pairwise_lt_range

/-- Over the model of the entered facts E, a write of facts I none of which kills a fact the model derived and none of
which is a fact the model lacks of a fact type an aggregate reads: the rules' strata closed over the model and I hold
the model of E and I, and it holds them. -/
theorem exact_model (S : CSchema) (hs : Stratified S.lv) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hcnt : ∀ a ∈ S.aggs, a.op = .count) (E I : List Fact)
    (hkill : NoKill (strataA S) (modelSpec S E) (closeStrata ((strataA S).map Prod.fst) (modelSpec S E ++ I)))
    (hagg : NoAggChange (strataA S) (modelSpec S E) (closeStrata ((strataA S).map Prod.fst) (modelSpec S E ++ I))) :
    Same (modelSpec S (E ++ I)) (closeStrata ((strataA S).map Prod.fst) (modelSpec S E ++ I)) := by
  have hrS : ∀ p ∈ strataA S, ∀ r ∈ p.1, r ∈ S.rules := fun p hp r hr => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp hr).1
  have haS : ∀ p ∈ strataA S, ∀ a ∈ p.2, a ∈ S.aggs := fun p hp a ha => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp ha).1
  have hL := sub_closeStrataA (strataA S) E
  obtain ⟨-, h2, h3⟩ := exact_strata (strataA S) E (E ++ I) (modelSpec S E ++ I) (strataA_ok hs)
    (headsApart_strataA S) (fun p hp r hr => hsf r (hrS p hp r hr)) (fun p hp a ha => hcnt a (haS p hp a ha))
    hkill hagg (fun x hx => List.mem_append_left _ hx)
    (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hL x hx)
      · exact List.mem_append_right _ hx)
    (fun x hx => List.mem_append_left _ hx)
    (fun g hg v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ ((mem_closeStrataA_of hg v).mp hv)
      · exact List.mem_append_right _ hv)
    (fun x hx _ => by
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_append_right _ hx))
  exact fun x => ⟨fun h => h2 x h, fun h => h3 x h⟩

/-- A rule with its denied leg l said, before its said legs: what it derives from facts of l's fact type are the facts
such a fact stops the rule deriving. -/
def killR (r : Join.JRule) (l : Join.Leg) : Join.JRule := { r with legs := { l with neg := false } :: saidOf r }

/-- Each rule of the strata Rs with each of its denied legs. -/
def killPairs (Rs : List (List Join.JRule)) : List (Join.JRule × Join.Leg) :=
  Rs.flatMap fun Rk => Rk.flatMap fun r => (negLegs r).map (r, ·)

/-- What the rule r derives, its denied leg l said and reading the facts of A that B lacks and its said legs reading B
and A, of the facts B holds. -/
def killRSpec (B A : List Fact) (r : Join.JRule) (l : Join.Leg) : List Fact :=
  (Join.deriveFrom (B ++ A) (A.filter fun f => !decide (f ∈ B)) (killR r l)).filter fun f => decide (f ∈ B)

/-- The facts of B that the facts A adds can stop a rule deriving: for each rule of the strata Rs and each of its denied
legs, what the rule derives where that leg reads the facts of A that B lacks and its said legs read B and A, of the
facts B holds. -/
def killsSpec (Rs : List (List Join.JRule)) (B A : List Fact) : List Fact :=
  (killPairs Rs).flatMap fun p => killRSpec B A p.1 p.2

/-- The fact types the schema's aggregates read. -/
def aggReads (S : CSchema) : List String := S.aggs.flatMap fun a => a.jr.legs.map (·.ft)

/-- The facts of A that B lacks, of the fact types fts. -/
def newOfSpec (fts : List String) (B A : List Fact) : List Fact :=
  fts.flatMap fun t => (ofType (A.filter fun f => !decide (f ∈ B)) t).map (t, ·)

theorem mem_newOfSpec {fts : List String} {B A : List Fact} {f : Fact} :
    f ∈ newOfSpec fts B A ↔ f.1 ∈ fts ∧ f ∈ A ∧ f ∉ B := by
  constructor
  · intro h
    obtain ⟨t, ht, hf⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
    have h2 := List.mem_filter.mp (mem_ofType.mp hv)
    exact ⟨ht, h2.1, by simpa using h2.2⟩
  · rintro ⟨ht, hA, hB⟩
    exact List.mem_flatMap.mpr ⟨f.1, ht, List.mem_map.mpr ⟨f.2,
      mem_ofType.mpr (List.mem_filter.mpr ⟨hA, by simpa using hB⟩), rfl⟩⟩

theorem safe_killR {r : Join.JRule} (l : Join.Leg) (hs : Join.Safe { r with legs := saidOf r }) :
    Join.Safe { killR r l with legs := { l with neg := false } :: saidOf r } :=
  ⟨fun i hi => by obtain ⟨l', hl', hil⟩ := hs.1 i hi; exact ⟨l', List.mem_cons_of_mem _ hl', hil⟩,
    fun c hc i hi => by obtain ⟨l', hl', hil⟩ := hs.2 c hc i hi; exact ⟨l', List.mem_cons_of_mem _ hl', hil⟩⟩

/-- Where no rule of the strata, a denied leg of it reading what A adds that B lacks, derives a fact B holds: of what a
population holding no more than B and A holds, no fact L, the facts of B, lacks kills a fact of L. -/
theorem noKill_of_kills {ps : List (List Join.JRule × List Agg.ARule)} {B A L Q : List Fact}
    (hk : killsSpec (ps.map Prod.fst) B A = []) (hL : Same L B) (hQ : Sub Q (B ++ A)) : NoKill ps L Q := by
  intro p hp r hr l hl hn hs σ hyQ hyL hsaid hcmp hhead
  have hlB : (l.ft, l.args.map (Join.ev σ)) ∉ B := fun h => hyL ((hL _).mpr h)
  have hyD : (l.ft, l.args.map (Join.ev σ)) ∈ A.filter fun f => !decide (f ∈ B) := by
    rcases List.mem_append.mp (hQ _ hyQ) with h | h
    · exact absurd h hlB
    · exact List.mem_filter.mpr ⟨h, by simpa using hlB⟩
  have hq : SaidFirst (killR r l) ({ l with neg := false } :: saidOf r) [] :=
    ⟨(List.append_nil _).symm, fun l' hl' => by
      rcases List.mem_cons.mp hl' with rfl | hl'
      · rfl
      · exact saidOf_said l' hl', fun _ h => absurd h List.not_mem_nil, safe_killR l hs⟩
  have hd := deriveFrom_complete (Q := B ++ A) hq (σ := σ) hyD
    (fun l' hl' => List.mem_append_left _ ((hL _).mp (hsaid l' (List.mem_filter.mp hl').1
      (by simpa using (List.mem_filter.mp hl').2))))
    (fun _ h => absurd h List.not_mem_nil) hcmp
  have hm : (r.head, r.out.map (Join.ev σ)) ∈ killsSpec (ps.map Prod.fst) B A :=
    List.mem_flatMap.mpr ⟨(r, l), List.mem_flatMap.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩,
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, hn⟩, rfl⟩⟩⟩,
      List.mem_filter.mpr ⟨hd, by simpa using (hL _).mp hhead⟩⟩
  rw [hk] at hm
  exact List.not_mem_nil hm

/-- Where A adds no fact B lacks of a fact type an aggregate reads: of what a population holding no more than B and A
holds, of each fact type an aggregate of the strata reads, L, the facts of B, holds all. -/
theorem noAggChange_of_new {S : CSchema} {B A L Q : List Fact} (ha : newOfSpec (aggReads S) B A = [])
    (hL : Same L B) (hQ : Sub Q (B ++ A)) : NoAggChange (strataA S) L Q := by
  intro p hp a hap l hl v hv
  have haS : a ∈ S.aggs := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp hap).1
  refine (hL _).mpr ?_
  rcases List.mem_append.mp (hQ _ hv) with h | h
  · exact h
  · refine Classical.byContradiction fun hB => ?_
    have hm : (l.ft, v) ∈ newOfSpec (aggReads S) B A :=
      mem_newOfSpec.mpr ⟨List.mem_flatMap.mpr ⟨a, haS, List.mem_map.mpr ⟨l, hl, rfl⟩⟩, h, hB⟩
    rw [ha] at hm
    exact List.not_mem_nil hm

/-- The rules' strata at the schema's levels, aggregates among them: the partition a write's closing runs in. -/
def rulesA (S : CSchema) : List (List Join.JRule) := (strataA S).map Prod.fst

theorem rule_of_rulesA {S : CSchema} {Rk : List Join.JRule} {r : Join.JRule} (hk : Rk ∈ rulesA S) (hr : r ∈ Rk) :
    r ∈ S.rules := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  exact (List.mem_filter.mp hr).1

/-- A table B holding the facts of the model of the entered facts E holds what each rule of rulesA derives over it. -/
theorem closed_of_model {S : CSchema} (hs : Stratified S.lv) {E B : List Fact} (hB : Same B (modelSpec S E)) :
    ∀ Rk ∈ rulesA S, ∀ r ∈ Rk, Sub (Join.derive B r) B := fun Rk hk r hr x hx => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  exact (hB x).mpr ((closeStrataA_model (strataA S) E (strataA_ok hs)).1 p hp r hr x ((derive_same hB r x).mp hx))

/-- The write's facts I closed by rulesA over a table B that holds the model of the entered facts E: where they kill no
fact B holds and add no fact B lacks of a fact type an aggregate reads, B and what the closing adds are the model of E
and I. -/
theorem delta_exact (S : CSchema) (hs : Stratified S.lv) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hcnt : ∀ a ∈ S.aggs, a.op = .count) (E I B : List Fact) (hB : Same B (modelSpec S E))
    (hk : killsSpec (rulesA S) B (closeStrataT (rulesA S) B I) = [])
    (ha : newOfSpec (aggReads S) B (closeStrataT (rulesA S) B I) = []) :
    Same (B ++ closeStrataT (rulesA S) B I) (modelSpec S (E ++ I)) := by
  have hT := closeStrataT_same (rulesA S) (fun Rk hk r hr => hsf r (rule_of_rulesA hk hr)) (closed_of_model hs hB) I
  have hBI : Same (B ++ I) (modelSpec S E ++ I) := fun x => by simp only [List.mem_append, hB x]
  have hQ := same_trans hT (closeStrata_same _ hBI)
  have hsub : Sub (closeStrata (rulesA S) (modelSpec S E ++ I)) (B ++ closeStrataT (rulesA S) B I) :=
    fun x hx => (hQ x).mpr hx
  have he := exact_model S hs hsf hcnt E I (noKill_of_kills hk (same_symm hB) hsub)
    (noAggChange_of_new ha (same_symm hB) hsub)
  exact same_trans hQ (same_symm he)

/-- And the write is judged alike: each constraint's violations that the table and what the closing adds have and the
table does not are, member for member, those the model of E and I has and the model of E does not. -/
theorem delta_exact_judged (S : CSchema) (hs : Stratified S.lv) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hcnt : ∀ a ∈ S.aggs, a.op = .count) (g : List String → Bool) (E I B : List Fact) (hB : Same B (modelSpec S E))
    (hk : killsSpec (rulesA S) B (closeStrataT (rulesA S) B I) = [])
    (ha : newOfSpec (aggReads S) B (closeStrataT (rulesA S) B I) = []) :
    SameLists (newDSpec S g B (closeStrataT (rulesA S) B I)) (newLSpec S g (modelSpec S (E ++ I)) (modelSpec S E)) :=
  sameLists_trans (newDSpec_same S g B _) (newLSpec_same S g (delta_exact S hs hsf hcnt E I B hB hk ha) hB)

/-! ### The checks as forms -/

/-- ⟨row, rows⟩ to whether the rows lack the row: not∘member. -/
def lacksF : Form := .comp (.prim "not") (.comp (.prim "member") (.pair (.sel 1) (.sel 2)))

theorem evF_lacksF (v : List String) (rs : List (List String)) :
    evF lacksF (.q [row v, .q (rs.map row)]) = some (tv !(decide (v ∈ rs))) := by
  rw [lacksF, evF_comp, evF_comp, evF_pair, show evF (.sel 1) (.q [row v, .q (rs.map row)]) = some (row v) from rfl,
    show evF (.sel 2) (.q [row v, .q (rs.map row)]) = some (.q (rs.map row)) from rfl]
  simp only [Option.bind_some]
  rw [evF_prim, prim_member, any_beq_emb row beq_rows_eq, Option.bind_some, evF_prim, prim_not]
  congr

/-- ⟨fact, rows⟩ to whether the rows hold the fact's row: member∘[tl∘1, 2]. -/
def holdsRowF : Form := .comp (.prim "member") (.pair (.comp (.prim "tl") (.sel 1)) (.sel 2))

theorem evF_holdsRowF (f : Fact) (rs : List (List String)) :
    evF holdsRowF (.q [f.obj, .q (rs.map row)]) = some (tv (decide (f.2 ∈ rs))) := by
  have h1 : evF (.comp (.prim "tl") (.sel 1)) (.q [f.obj, .q (rs.map row)]) = some (row f.2) := by
    rw [evF_comp, show evF (.sel 1) (.q [f.obj, .q (rs.map row)]) = some f.obj from rfl, Option.bind_some, Fact.obj,
      evF_prim, prim_tl]
    rfl
  rw [holdsRowF, evF_comp, evF_pair, h1, show evF (.sel 2) (.q [f.obj, .q (rs.map row)]) = some (.q (rs.map row))
    from rfl]
  simp only [Option.bind_some]
  rw [evF_prim, prim_member, any_beq_emb row beq_rows_eq]
  congr

/-- Over ⟨table, added facts⟩: the rows of a fact type's added facts that the table lacks. -/
def rdN (ft : String) : Form :=
  .comp (.alpha (.sel 1)) (.comp (.filter lacksF) (.comp (.prim "distr") (.pair (rdA ft) (rdT ft))))

theorem ofType_filter (P : List Fact) (p : Fact → Bool) (ft : String) :
    ofType (P.filter p) ft = (ofType P ft).filter fun v => p (ft, v) := by
  simp only [ofType, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro f _
  by_cases h : f.1 = ft
  · have hf : f = (ft, f.2) := Prod.ext h rfl
    rw [hf]
    simp
  · have h' : (f.1 == ft) = false := by simpa using h
    simp [h']

theorem rdN_reads (L : Tbl) (A : List Fact) :
    Reads rdN (stT L A) (A.filter fun f => !decide (f ∈ tblFacts L)) := by
  intro ft
  have hp : evF (.pair (rdA ft) (rdT ft)) (stT L A) =
      some (.q [.q ((ofType A ft).map row), .q ((ofType (tblFacts L) ft).map row)]) := by
    rw [evF_pair, rdA_reads L A ft, rdT_reads L A ft]
    rfl
  rw [rdN, evF_comp, evF_comp, evF_comp, hp, Option.bind_some, evF_prim, prim_distr, Option.bind_some, List.map_map,
    evF_filter _ _ (by
      intro y hy
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
      simp only [Function.comp_apply]
      rw [evF_lacksF]
      rfl)]
  simp only [Option.bind_some]
  rw [List.filter_map, evF_alpha, List.mapM_map,
    mapM_some (evF (.sel 1) ∘ (fun y => Obj.q [y, .q ((ofType (tblFacts L) ft).map row)]) ∘ row) row _
      (fun v _ => rfl), ofType_filter]
  simp only [Option.map_some]
  congr 3
  apply List.filter_congr
  intro v _
  simp only [Function.comp_apply, evF_lacksF, holds_tv, mem_ofType]

/-- Over ⟨table, added facts⟩: what the rule r derives, its denied leg l said and reading the added facts the table
lacks and its said legs reading the table and the added facts, of the facts the table holds; nothing where no added
fact is of l's fact type. -/
def killRF (r : Join.JRule) (l : Join.Leg) : Form :=
  .cond (.comp (anyOfF [l.ft]) (.sel 2))
    (.comp (.alpha (.sel 1)) (.comp (.filter holdsRowF)
      (.comp (.prim "distr") (.pair (JoinForm.compileFrom (killR r l) rdN rdS) (rdT r.head)))))
    (.const (.q []))

theorem killRF_correct (L : Tbl) (A : List Fact) (r : Join.JRule) (l : Join.Leg) :
    evF (killRF r l) (stT L A) = some (popObj (killRSpec (tblFacts L) A r l)) := by
  have hg : evF (.comp (anyOfF [l.ft]) (.sel 2)) (stT L A) = some (tv (A.any fun x => [l.ft].contains x.1)) := by
    rw [evF_comp, show evF (.sel 2) (stT L A) = some (popObj A) from rfl, Option.bind_some, anyOfF_correct]
  cases h : A.any fun x => [l.ft].contains x.1
  · rw [h] at hg
    have hD : ofType (A.filter fun f => !decide (f ∈ tblFacts L)) l.ft = [] := by
      simp only [ofType, List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
      intro f hf he
      simp only [List.any_eq_false, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at h
      exact h f (List.mem_filter.mp hf).1 he
    rw [killRF, evF_cond_F _ _ _ _ hg, evF_const, killRSpec,
      Join.deriveFrom_nil (l := { l with neg := false }) (ls := saidOf r) rfl rfl hD]
    rfl
  · rw [h] at hg
    have hj := JoinForm.compileFrom_correct (rdN_reads L A) (rdS_reads L A) (killR r l)
    have hhead : ∀ f ∈ Join.deriveFrom (tblFacts L ++ A) (A.filter fun f => !decide (f ∈ tblFacts L)) (killR r l),
        f.1 = r.head := fun f hf => deriveFrom_head (r := killR r l) hf
    rw [killRF, evF_cond_T _ _ _ _ hg, evF_comp, evF_comp, evF_comp, evF_pair, hj, rdT_reads L A r.head]
    simp only [Option.bind_some]
    rw [evF_prim, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
        intro y hy
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
        simp only [Function.comp_apply]
        rw [evF_holdsRowF]
        rfl)]
    simp only [Option.bind_some]
    rw [List.filter_map, evF_alpha, List.mapM_map,
      mapM_some (evF (.sel 1) ∘ (fun y => Obj.q [y, .q ((ofType (tblFacts L) r.head).map row)]) ∘ Fact.obj)
        Fact.obj _ (fun f _ => rfl)]
    simp only [Option.map_some, killRSpec, popObj]
    congr 3
    apply List.filter_congr
    intro f hf
    simp only [Function.comp_apply, evF_holdsRowF, holds_tv]
    have he : f = (r.head, f.2) := Prod.ext (hhead f hf) rfl
    have hm : f.2 ∈ ofType (tblFacts L) r.head ↔ f ∈ tblFacts L := by rw [mem_ofType, ← he]
    simp only [hm]

/-- Over ⟨table, added facts⟩: what each rule of the strata Rs, each of its denied legs reading the added facts the
table lacks, derives of the facts the table holds. -/
def killsF (Rs : List (List Join.JRule)) : Form := catF ((killPairs Rs).map fun p => killRF p.1 p.2)

theorem killsF_correct (L : Tbl) (A : List Fact) (Rs : List (List Join.JRule)) :
    evF (killsF Rs) (stT L A) = some (popObj (killsSpec Rs (tblFacts L) A)) := by
  have hc := cat_obj (stT L A)
    ((killPairs Rs).map fun p => (killRF p.1 p.2, (killRSpec (tblFacts L) A p.1 p.2).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hfv
      exact killRF_correct L A p.1 p.2)
  have hfs : ((killPairs Rs).map fun p => (killRF p.1 p.2, (killRSpec (tblFacts L) A p.1 p.2).map Fact.obj)).map
      Prod.fst = (killPairs Rs).map fun p => killRF p.1 p.2 := by simp [List.map_map, Function.comp_def]
  rw [hfs] at hc
  rw [killsF, hc, killsSpec]
  simp [popObj, List.flatMap_map, List.map_flatMap]

/-- A row to the fact of fact type t with that row: apndl∘[t̄, id]. -/
def factOfF (t : String) : Form := .comp (.prim "apndl") (.pair (.const (.a t)) (.prim "id"))

theorem evF_factOfF (t : String) (v : List String) : evF (factOfF t) (row v) = some (Fact.obj (t, v)) := by
  simp only [factOfF, evF_comp, evF_pair, evF_const, evF_prim, prim_id, Option.bind_some, row, prim_apndl, Fact.obj]

/-- Over ⟨table, added facts⟩: the added facts the table lacks, of the fact types fts. -/
def newOfF (fts : List String) : Form := catF (fts.map fun t => .comp (.alpha (factOfF t)) (rdN t))

theorem newOfF_correct (L : Tbl) (A : List Fact) (fts : List String) :
    evF (newOfF fts) (stT L A) = some (popObj (newOfSpec fts (tblFacts L) A)) := by
  have hc := cat_obj (stT L A) (fts.map fun t => (Form.comp (.alpha (factOfF t)) (rdN t),
      ((ofType (A.filter fun f => !decide (f ∈ tblFacts L)) t).map (t, ·)).map Fact.obj))
    (by
      intro fv hfv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hfv
      rw [evF_comp, rdN_reads L A t, Option.bind_some, evF_alpha, List.mapM_map,
        mapM_some (evF (factOfF t) ∘ row) (fun v => Fact.obj (t, v)) _ (fun v _ => evF_factOfF t v)]
      simp [List.map_map, Function.comp_def])
  have hfs : (fts.map fun t => (Form.comp (.alpha (factOfF t)) (rdN t),
      ((ofType (A.filter fun f => !decide (f ∈ tblFacts L)) t).map (t, ·)).map Fact.obj)).map Prod.fst =
      fts.map fun t => Form.comp (.alpha (factOfF t)) (rdN t) := by simp [List.map_map, Function.comp_def]
  rw [hfs] at hc
  rw [newOfF, hc, newOfSpec]
  simp [popObj, List.flatMap_map, List.map_flatMap]

theorem rdN_noDedup (ft : String) : (rdN ft).usesDedup = false := rfl

theorem killRF_noDedup (r : Join.JRule) (l : Join.Leg) : (killRF r l).usesDedup = false := by
  simp [killRF, Form.usesDedup, anyOfF, holdsRowF, JoinForm.compileFrom_noDedup _ _ _ rdN_noDedup rdS_noDedup,
    rdT_noDedup]

theorem killsF_noDedup (Rs : List (List Join.JRule)) : (killsF Rs).usesDedup = false :=
  catF_noDedup _ (by intro f hf; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf; exact killRF_noDedup p.1 p.2)

theorem newOfF_noDedup (fts : List String) : (newOfF fts).usesDedup = false :=
  catF_noDedup _ (by
    intro f hf
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
    simp [Form.usesDedup, factOfF, rdN_noDedup])

/-- Over ⟨table, added facts⟩: both checks, ⟨kills, added facts of a fact type an aggregate reads⟩. -/
def checkF (S : CSchema) : Form := .pair (killsF (rulesA S)) (newOfF (aggReads S))

/-- What the checks answer over a table's facts B and the facts A a write's closing adds. -/
def checkSpec (S : CSchema) (B A : List Fact) : Obj :=
  .q [popObj (killsSpec (rulesA S) B A), popObj (newOfSpec (aggReads S) B A)]

theorem checkF_correct (S : CSchema) (L : Tbl) (A : List Fact) :
    evF (checkF S) (stT L A) = some (checkSpec S (tblFacts L) A) := by
  rw [checkF, evF_pair, killsF_correct, newOfF_correct]
  rfl

/-- Over ⟨⟨table, added facts⟩, input⟩: the judged commit or refusal and the checks. -/
def judgeF (S : CSchema) : Form := .pair (refuseDF S) (.comp (checkF S) (.sel 1))

theorem judgeF_noDedup (S : CSchema) : (judgeF S).usesDedup = false := by
  simp [judgeF, checkF, Form.usesDedup, refuseDF_noDedup S, killsF_noDedup, newOfF_noDedup]

/-- The judged write from what it adds, with its checks, over ⟨table, input⟩: the strata of rulesA closed from the
input over the table, then judged by refuseDF and checked by checkF over what that closing adds. -/
def judgeTV (S : CSchema) : V :=
  form "COMP" [(judgeF S).toV, form "CONS" [closeStrataTV (rulesA S), (Form.sel 2).toV]]

/-- What it answers over a table L and an input I: commitDSpec and checkSpec over what the closing adds. -/
def judgeTSpec (S : CSchema) (L : Tbl) (I : List Fact) : Obj :=
  .q [commitDSpec S L (closeStrataT (rulesA S) (tblFacts L) I) I,
    checkSpec S (tblFacts L) (closeStrataT (rulesA S) (tblFacts L) I)]

/-- The judged write behind a check of places P: an input whose every fact fits one of them is judgeTV's, and any
other answers no facts, F and the facts that fit none, with both checks empty. -/
def placedJV (P : List (String × Nat)) (S : CSchema) : V :=
  form "COND" [(Form.comp (.prim "null") (unfitF P)).toV, judgeTV S,
    (listF [listF [.const (.q []), .const F, listF [unfitF P]], .const (.q [.q [], .q []])]).toV]

def placedJVLambda (P : List (String × Nat)) (S : CSchema) : String := vLambda (placedJV P S)

/-- What it answers over a table L and an input I: judgeTSpec where every fact of I fits one of places P, else no
facts, F and those that fit none, with both checks empty. -/
def placedJSpec (P : List (String × Nat)) (S : CSchema) (L : Tbl) (I : List Fact) : Obj :=
  if (I.filter (!fitsB P ·)).isEmpty then judgeTSpec S L I
  else .q [.q [popObj [], F, .q [popObj (I.filter (!fitsB P ·))]], .q [.q [], .q []]]

section mu
variable {defs : Defs} {reg : Reg} (hd : CoreDefs defs)
include hd

/-- The judged write with its checks, under the mu: lambda's evaluator, running judgeTV, answers judgeTSpec over a
table holding what each rule of rulesA, its said legs first, derives over it, wherever the table and the input hold a
value at each position the mandatory constraints read. -/
theorem judgeT_mu (S : CSchema) (hS : WF S) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) (L : Tbl)
    (I : List Fact) (hB : ∀ Rk ∈ rulesA S, ∀ r ∈ Rk, Sub (Join.derive (tblFacts L) r) (tblFacts L))
    (h : PosOn S.mcPos (tblFacts L ++ I)) :
    Den defs reg (judgeTV S) (stT L I).toV = some (judgeTSpec S L I).toV := by
  have hb := hd.base
  have hsf' : ∀ Rk ∈ rulesA S, ∀ r ∈ Rk, Join.saidFirst r.legs = r.legs :=
    fun Rk hk r hr => hsf r (rule_of_rulesA hk hr)
  have hC := closeStrataTV_den (reg := reg) hd L (rulesA S) hsf' hB I
  have hsame := closeStrataT_same (rulesA S) hsf' hB I
  rw [judgeTSpec]
  generalize closeStrataT (rulesA S) (tblFacts L) I = A at hC hsame ⊢
  have hPC : PosOn S.mcPos (tblFacts L ++ A) := fun f hf p hp =>
    closeStrata_posOn (rulesA S) (fun Rk hk r hr => hS.1 r (rule_of_rulesA hk hr)) _ h f ((hsame f).mp hf) p hp
  have hJ : evF (judgeF S) (Obj.q [stT L A, popObj I]) =
      some (Obj.q [commitDSpec S L A I, checkSpec S (tblFacts L) A]) := by
    rw [judgeF, evF_pair, refuseD_correct S L A I hPC, evF_comp,
      show evF (.sel 1) (Obj.q [stT L A, popObj I]) = some (stT L A) from rfl]
    simp only [Option.bind_some]
    rw [checkF_correct]
    rfl
  rw [judgeTV, Den_comp defs reg hb.comp, compL, compL, compL]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Den_cons reg hb]
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind]
  rw [hC, show (stT L I).toV = (Obj.q [tblObj L, popObj I]).toV from rfl,
    bridge_pure hd (.sel 2) rfl _ (popObj I) (by rw [evF_sel]; rfl)]
  simp only [Option.bind_some, Option.pure_def, Option.map_some]
  have hq : V.q #[(stT L A).toV, (popObj I).toV] = (Obj.q [stT L A, popObj I]).toV := by simp [Obj.toV, Obj.toVL]
  rw [hq, bridge_pure hd (judgeF S) (judgeF_noDedup S) _ _ hJ]

/-- Over places P each holding every position the mandatory constraints read of its fact type, and a table holding a
value at each of those positions and what each rule of rulesA, its said legs first, derives over it, the mu answers the
check of places, then the judged write with its checks, as placedJSpec says. -/
theorem placedJ_mu (S : CSchema) (hS : WF S) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) (L : Tbl)
    (I : List Fact) (hB : ∀ Rk ∈ rulesA S, ∀ r ∈ Rk, Sub (Join.derive (tblFacts L) r) (tblFacts L))
    (P : List (String × Nat)) (hP : ∀ q ∈ P, ∀ m ∈ S.mcPos, m.1 = q.1 → m.2 < q.2)
    (hL : PosOn S.mcPos (tblFacts L)) :
    Den defs reg (placedJV P S) (stT L I).toV = some (placedJSpec P S L I).toV := by
  have hb := hd.base
  have hc : evF (.comp (.prim "null") (unfitF P)) (stT L I) = some (tv (I.filter (!fitsB P ·)).isEmpty) := by
    rw [evF_comp, evF_unfitF, popObj, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]
  rw [placedJV, Den_cond defs reg hb.cond, bridge_pure hd _ rfl _ _ hc]
  simp only [Option.bind_eq_bind, Option.bind_some, isT_toV, holds_tv, placedJSpec]
  cases he : (I.filter (!fitsB P ·)).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine bridge_pure hd _ rfl _ _ ?_
    simp [evF_listF, evF_const, evF_unfitF, popObj]
  · simp only [↓reduceIte]
    refine judgeT_mu hd S hS hsf L I hB (posOn_append hL fun f hf p hp => ?_)
    have hfit : fitsB P f = true := by
      cases hc' : fitsB P f
      · have hm : f ∈ I.filter (!fitsB P ·) := List.mem_filter.mpr ⟨hf, by simp [hc']⟩
        rw [List.isEmpty_iff.mp he] at hm
        exact absurd hm List.not_mem_nil
      · rfl
    exact hP _ (of_decide_eq_true hfit) _ hp rfl

/-- The model of a schema's rules and aggregates over a population, under the mu: lambda's evaluator, running
closeStrataAV over strataA, answers modelSpec wherever each aggregate's fold answers on each group it reads. -/
theorem model_mu (S : CSchema) (hS : WF S) (P : List Fact) (hA : answersSpec S P = true) :
    Den defs reg (closeStrataAV (strataA S)) (popObj P).toV = some (popObj (modelSpec S P)).toV :=
  closeStrataAV_den (reg := reg) hd (strataA S) P (fun _ hp a ha => (hS.2 a ((mem_strataA hp).2 a ha)).1) hA

end mu

/-! ### A write judged from what it adds is judged exactly -/

/-- Beside the paper's results: a write over a store kept as the model of its entered facts is judged from what it adds,
and exactly where two checks are empty. Lambda's evaluator answers placedJV over ⟨table, input⟩ as placedJSpec says: a
fact that fits no place the store keeps is refused before anything reads it; otherwise the strata of the schema's
levels, its aggregates among them (rulesA), are closed from the input over the table, the write is committed or
refused by the violations the constraints add (commitDSpec), and two checks read what the closing adds: the facts of
the table that a rule stops deriving where a denied leg reads what the write adds that the table lacks (killsSpec), and
the facts the write adds that the table lacks of a fact type an aggregate reads (newOfSpec). The evaluator answers the
model, closeStrataAV over strataA, as modelSpec says wherever each aggregate's fold answers. Over a table whose facts
are the model of entered facts E, where every aggregate counts, both checks empty mean that the table and what the
closing adds are the model of E and the input, and that each constraint's added violations are, member for member,
those of that model over the model of E: the write is judged as closing the model anew would judge it. A check that is
not empty names a fact the closing keeps that closing anew drops, or a fact a count reads that the write adds. -/
def DeltaExact (reg : Reg) (S : CSchema) : Prop :=
  (∀ (P : List (String × Nat)) (L : Tbl) (I : List Fact),
    (∀ Rk ∈ rulesA S, ∀ r ∈ Rk, Sub (Join.derive (tblFacts L) r) (tblFacts L)) → PosOn S.mcPos (tblFacts L) →
    Den dedupTable reg (placedJV (fitPlaces S P) S) (stT L I).toV = some (placedJSpec (fitPlaces S P) S L I).toV) ∧
  (∀ P : List Fact, answersSpec S P = true →
    Den dedupTable reg (closeStrataAV (strataA S)) (popObj P).toV = some (popObj (modelSpec S P)).toV) ∧
  ((∀ a ∈ S.aggs, a.op = .count) → ∀ (L : Tbl) (E I : List Fact), Same (tblFacts L) (modelSpec S E) →
    (∀ Rk ∈ rulesA S, ∀ r ∈ Rk, Sub (Join.derive (tblFacts L) r) (tblFacts L)) ∧
    (killsSpec (rulesA S) (tblFacts L) (closeStrataT (rulesA S) (tblFacts L) I) = [] →
      newOfSpec (aggReads S) (tblFacts L) (closeStrataT (rulesA S) (tblFacts L) I) = [] →
      Same (tblFacts L ++ closeStrataT (rulesA S) (tblFacts L) I) (modelSpec S (E ++ I)) ∧
      SameLists (newDSpec S (guardOf S I) (tblFacts L) (closeStrataT (rulesA S) (tblFacts L) I))
        (newLSpec S (guardOf S I) (modelSpec S (E ++ I)) (modelSpec S E))))

theorem deltaExact (reg : Reg) (S : CSchema) (hS : WF S) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hs : Stratified S.lv) : DeltaExact reg S :=
  ⟨fun P L I hB hL => placedJ_mu dedupTable_defs.toCoreDefs S hS hsf L I hB (fitPlaces S P) (fitPlaces_hold S P) hL,
    fun P hA => model_mu dedupTable_defs.toCoreDefs S hS P hA,
    fun hcnt _ E I hLE => ⟨closed_of_model hs hLE, fun hk ha =>
      ⟨delta_exact S hs hsf hcnt E I _ hLE hk ha, delta_exact_judged S hs hsf hcnt _ E I _ hLE hk ha⟩⟩⟩

end Core
