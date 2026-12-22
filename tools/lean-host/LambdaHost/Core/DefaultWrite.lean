import LambdaHost.Core.Default

/-! # A write over a store with defaults

A write that only adds is judged from what it adds: the strata closed over the table from the input alone. Every fact
that closing adds is founded, and the table and what it adds hold each rule's facts (closeStrataT_founded,
closeStrataT_holds), whatever the table holds. So wherever the keys of the fact types with a default hold in the
result, the table and what is added are the model of what was entered and the input (write_exact). Where a key breaks,
an entered value and a default stand in one place, and the change is judged by closing the model anew. -/
namespace Core
open Finiteness

/-- Over B and the facts A, a fact a join whose said legs come first derives it derives over B, or from the facts A of
one of its said legs, joined from that leg. -/
theorem from_or {B A : List Fact} {r : Join.JRule} (hsf : Join.saidFirst r.legs = r.legs) {f : Fact}
    (hf : f ∈ Join.derive (B ++ A) r) :
    f ∈ Join.derive B r ∨ ∃ r' ∈ fromLegs r, f ∈ Join.deriveFrom (B ++ A) A r' := by
  by_cases hB : f ∈ Join.derive B r
  · exact Or.inl hB
  · -- over a population that holds B and f besides, where f is no fact of A's
    have hs := safe_of_derive (legs_split hsf) saidOf_said negLegs_denied hf
    have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split hsf, saidOf_said, negLegs_denied, hs⟩
    obtain ⟨σ, hsd, hdn, hcs, rfl⟩ := (mem_derive_saidFirst hq f).mp hf
    have hex : ∃ l ∈ saidOf r, (l.ft, l.args.map (Join.ev σ)) ∈ A := by
      apply Classical.byContradiction
      intro hno
      refine hB ((mem_derive_saidFirst hq _).mpr ⟨σ, fun l hl => ?_,
        fun l hl τ hτ hm => hdn l hl τ hτ (List.mem_append_left _ hm), hcs, rfl⟩)
      rcases List.mem_append.mp (hsd l hl) with h | h
      · exact h
      · exact absurd ⟨l, hl, h⟩ hno
    obtain ⟨l, hl, hlA⟩ := hex
    refine Or.inr ⟨fromLeg r l, mem_fromLegs.mpr ⟨hs, l, hl, rfl⟩, ?_⟩
    have hm := fun x => (fromLeg_perm hl).mem_iff (a := x)
    exact deriveFrom_complete (fromLeg_saidFirst hl hs) hlA
      (fun l' hl' => hsd l' ((hm l').mp (List.mem_cons_of_mem _ hl')))
      (fun l' hl' τ hτ => hdn l' hl' τ fun l'' hl'' i hi => hτ l'' ((hm l'').mpr hl'') i hi) hcs

/-- What a closing over B from A adds to A is of fact types the rules derive. -/
theorem closeTN_adds (R : List Join.JRule) (B : List Fact) (k : Nat) (A : List Fact) :
    ∀ f ∈ closeTN R B k A, f ∈ A ∨ ∃ r ∈ R, r.head = f.1 :=
  closeTN_all (p := fun f => f ∈ A ∨ ∃ r ∈ R, r.head = f.1) (fun r hr _ _ _ _ _ h _ => Or.inr ⟨r, hr, h.symm⟩) k A
    fun _ h => Or.inl h

theorem sub_closeTN (R : List Join.JRule) (B : List Fact) : ∀ (k : Nat) (A : List Fact), Sub A (closeTN R B k A)
  | 0, _, _, h => h
  | k + 1, A, f, h => by
    simp only [closeTN]
    split
    · exact h
    · exact sub_closeTN R B k _ f (List.mem_append_left _ h)

theorem sub_closeStrataT : ∀ (Rs : List (List Join.JRule)) (B A : List Fact), Sub A (closeStrataT Rs B A)
  | [], _, _, _, h => h
  | Rk :: rest, B, A, f, h => sub_closeStrataT rest B _ f (sub_closeTN Rk B _ A f h)

theorem closeStrataT_adds (Rs : List (List Join.JRule)) (B A : List Fact) :
    ∀ f ∈ closeStrataT Rs B A, f ∈ A ∨ ∃ Rk ∈ Rs, ∃ r ∈ Rk, r.head = f.1 :=
  closeStrataT_all (p := fun f => f ∈ A ∨ ∃ Rk ∈ Rs, ∃ r ∈ Rk, r.head = f.1) Rs B A
    (fun Rk hk r hr _ _ _ _ _ h _ => Or.inr ⟨Rk, hk, r, hr, h.symm⟩) fun _ h => Or.inl h

/-- A closing over B from A holds, with B, what each of its rules derives over it, save what the rule derives over B
alone. -/
theorem closeT_holds {R : List Join.JRule} {B A : List Fact} {r : Join.JRule} (hr : r ∈ R)
    (hsf : Join.saidFirst r.legs = r.legs) {f : Fact} (hf : f ∈ Join.derive (B ++ closeTSpec R B A) r) :
    f ∈ Join.derive B r ∨ f ∈ B ++ closeTSpec R B A := by
  rcases from_or hsf hf with h | ⟨r', hr', h⟩
  · exact Or.inl h
  · refine Or.inr (Classical.byContradiction fun hn => ?_)
    have he := List.isEmpty_iff.mp (closeT_closed R B A)
    have : f ∈ newT R B (closeTSpec R B A) := by
      simp only [newT, mem_nubSpec, List.not_mem_nil, false_or, freshT, List.mem_filter, List.mem_flatMap,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨⟨r, hr, r', hr', h⟩, hn⟩
    rw [he] at this
    exact List.not_mem_nil this

/-- And so do the strata in order: no later stratum derives a fact type an earlier one reads. -/
theorem closeStrataT_holds : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (B A : List Fact), StrataAOK ps →
    (∀ p ∈ ps, ∀ r ∈ p.1, Join.saidFirst r.legs = r.legs) → ∀ p ∈ ps, ∀ r ∈ p.1,
      ∀ f ∈ Join.derive (B ++ closeStrataT (ps.map Prod.fst) B A) r,
        f ∈ Join.derive B r ∨ f ∈ B ++ closeStrataT (ps.map Prod.fst) B A
  | [], _, _, _, _, _, hp, _, _, _, _ => by cases hp
  | (Rk, Ak) :: rest, B, A, ⟨hread, _, _, hok⟩, hsf, p, hp, r, hr, f, hf => by
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [List.map_cons, closeStrataT] at hf ⊢
      have hsame : ∀ l ∈ r.legs, ∀ v, (l.ft, v) ∈ B ++ closeTSpec Rk B A ↔
          (l.ft, v) ∈ B ++ closeStrataT (rest.map Prod.fst) B (closeTSpec Rk B A) := fun l hl v => by
        simp only [List.mem_append]
        refine or_congr Iff.rfl ⟨fun h => sub_closeStrataT _ _ _ _ h, fun h => ?_⟩
        rcases closeStrataT_adds _ _ _ _ h with h | ⟨R, hR, r', hr', he⟩
        · exact h
        · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hR
          exact absurd he ((hread l (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)) p' hp').1 r' hr')
      rcases closeT_holds hr (hsf _ List.mem_cons_self r hr) ((Join.derive_on hsame).2 f hf) with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (sub_closeStrataT _ _ _ _ h)
    · exact closeStrataT_holds rest B (closeTSpec Rk B A) hok (fun q hq => hsf q (List.mem_cons_of_mem _ hq)) p hp r hr
        f hf

section
variable {S : CSchema} {D : List Dflt} {ρ : String → Nat}

/-- Rounds over B from A add only founded facts of ranks at most k, where the facts they start from of those ranks
are founded over N, which holds what they reach, and of each fact type the rules deny no more than what they start
from. held: an entered fact that agrees with a fact of N at a key is that fact. -/
theorem closeTN_founded {P N B : List Fact} {R : List Join.JRule} {k : Nat} (hρ : Ranked S ρ)
    (hR : ∀ r ∈ R, r ∈ S.rules) (hsf : ∀ r ∈ R, Join.saidFirst r.legs = r.legs)
    (held : ∀ f ∈ N, Holds D P f → f ∈ P) (hBN : Sub B N) : ∀ (j : Nat) (A : List Fact),
      (∀ f ∈ B ++ A, ρ f.1 ≤ k → Founded S D P N f) → Sub (closeTN R B j A) N →
      (∀ r ∈ R, ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ N → (l.ft, v) ∈ B ++ A) →
      ∀ f ∈ closeTN R B j A, ρ f.1 ≤ k → Founded S D P N f
  | 0, _, hs, _, _ => fun f hf hk => hs f (List.mem_append_right _ hf) hk
  | j + 1, A, hs, hN, hn => by
    simp only [closeTN] at hN ⊢
    split at hN
    · rename_i he
      simp only [he, ↓reduceIte]
      exact fun f hf hk => hs f (List.mem_append_right _ hf) hk
    · rename_i he
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hAN : Sub (A ++ newT R B A) N := fun x hx => hN x (sub_closeTN R B j _ x hx)
      refine closeTN_founded hρ hR hsf held hBN j (A ++ newT R B A) (fun f hf hk => ?_) hN
        fun r hr l hl hneg v hv => ?_
      · rcases List.mem_append.mp hf with hf | hf
        · exact hs f (List.mem_append_left _ hf) hk
        rcases List.mem_append.mp hf with hf | hf
        · exact hs f (List.mem_append_right _ hf) hk
        · have hfN := hAN f (List.mem_append_right _ hf)
          simp only [newT, mem_nubSpec, List.not_mem_nil, false_or, freshT, List.mem_filter, List.mem_flatMap] at hf
          obtain ⟨⟨r, hr, r', hr', hd⟩, -⟩ := hf
          have hd := from_sound (hsf r hr) hr' (fun y hy => List.mem_append_right _ hy) f hd
          by_cases hh : Holds D P f
          · exact .entered (held f hfN hh)
          obtain ⟨hhd, -⟩ := derive_shape hd
          refine .rule ((B ++ A).filter fun q => r.legs.any (·.ft == q.1)) (hR r hr) (fun q hq => ?_)
            (fun q hq => ?_) (fun l hl hneg v hv => ?_) (derive_reads hd) hh
          · obtain ⟨hq, hql⟩ := List.mem_filter.mp hq
            obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hql
            have := hρ.le r (hR r hr) l hl
            rw [beq_iff_eq.mp hle, ← hhd] at this
            exact hs q hq (Nat.le_trans this hk)
          · rcases List.mem_append.mp (List.mem_filter.mp hq).1 with h | h
            · exact hBN q h
            · exact hAN q (List.mem_append_left _ h)
          · exact List.mem_filter.mpr ⟨hn r hr l hl hneg v hv, List.any_eq_true.mpr ⟨l, hl, by simp⟩⟩
      · rcases List.mem_append.mp (hn r hr l hl hneg v hv) with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h)

/-- And so do the strata in order. -/
theorem closeStrataT_founded {P N B : List Fact} {k : Nat} (hρ : Ranked S ρ)
    (held : ∀ f ∈ N, Holds D P f → f ∈ P) (hBN : Sub B N) : ∀ (ps : List (List Join.JRule × List Agg.ARule))
      (A : List Fact), StrataAOK ps → (∀ p ∈ ps, ∀ r ∈ p.1, r ∈ S.rules ∧ Join.saidFirst r.legs = r.legs) →
      (∀ f ∈ B ++ A, ρ f.1 ≤ k → Founded S D P N f) → N = B ++ closeStrataT (ps.map Prod.fst) B A →
      ∀ f ∈ closeStrataT (ps.map Prod.fst) B A, ρ f.1 ≤ k → Founded S D P N f
  | [], _, _, _, hs, _ => fun f hf hk => hs f (List.mem_append_right _ hf) hk
  | (Rk, Ak) :: rest, A, ⟨hread, _, hneg, hok⟩, hR, hs, hN => by
    simp only [List.map_cons, closeStrataT] at hN ⊢
    have hin := hR _ List.mem_cons_self
    have hsub : Sub (closeTSpec Rk B A) N := fun x hx => by
      rw [hN]; exact List.mem_append_right _ (sub_closeStrataT _ _ _ _ hx)
    have hstep := closeTN_founded (k := k) hρ (fun r hr => (hin r hr).1) (fun r hr => (hin r hr).2) held hBN
      (rounds Rk (B ++ A)) A hs hsub fun r hr l hl hneg' v hv => by
        rw [hN] at hv
        rcases List.mem_append.mp hv with h | h
        · exact List.mem_append_left _ h
        · rcases closeStrataT_adds _ _ _ _ h with h | ⟨R, hR', r', hr', he⟩
          · rcases closeTN_adds _ _ _ _ _ h with h | ⟨r', hr', he⟩
            · exact List.mem_append_right _ h
            · exact absurd he ((hneg r hr l hl hneg').1 r' hr')
          · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hR'
            exact absurd he
              ((hread l (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)) p' hp').1 r' hr')
    refine closeStrataT_founded hρ held hBN rest (closeTSpec Rk B A) hok
      (fun p hp => hR p (List.mem_cons_of_mem _ hp)) (fun f hf hk => ?_) hN
    rcases List.mem_append.mp hf with hf | hf
    · exact hs f (List.mem_append_left _ hf) hk
    · exact hstep f hf hk

/-- A fact of B founded over what was entered before a write is founded over the write's population N, where N
holds what B does, nothing N holds that B lacks kills a fact of B, and N's facts of lower ranks are founded. -/
theorem kept_founded {E P N B : List Fact} {k : Nat} (hρ : Ranked S ρ)
    (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) (held : ∀ f ∈ N, Holds D P f → f ∈ P) (hEP : Sub E P)
    (hBN : Sub B N) (hkill : NoKill (strataA S) B N) (hagg : NoAggChange (strataA S) B N) (hsym : ∀ a ∈ S.aggs, a.Sym)
    (ih : ∀ j < k, ∀ f ∈ N, ρ f.1 ≤ j → Founded S D P N f) {f : Fact} (h : Founded S D E B f) (hfB : f ∈ B)
    (hk : ρ f.1 ≤ k) : Founded S D P N f := by
  induction h with
  | entered h => exact .entered (hEP _ h)
  | @rule r f Q hr _ hQB hn hfd _ ihQ =>
    by_cases hh : Holds D P f
    · exact .entered (held f (hBN f hfB) hh)
    obtain ⟨hhd, -⟩ := derive_shape hfd
    let Q' := (Q.filter fun q => r.legs.any (·.ft == q.1)) ++
      N.filter fun q => r.legs.any fun l => l.neg && l.ft == q.1
    refine .rule Q' hr (fun q hq => ?_) (fun q hq => ?_) (fun l hl hneg v hv => ?_) ?_ hh
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨hq, hql⟩ := List.mem_filter.mp hq
        obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hql
        have := hρ.le r hr l hl
        rw [beq_iff_eq.mp hle, ← hhd] at this
        exact ihQ q hq (hQB q hq) (Nat.le_trans this hk)
      · obtain ⟨hq, hql⟩ := List.mem_filter.mp hq
        obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hql
        simp only [Bool.and_eq_true, beq_iff_eq] at hle
        have := hρ.lt r hr l hl hle.1
        rw [hle.2, ← hhd] at this
        exact ih _ (Nat.lt_of_lt_of_le this hk) q hq (Nat.le_refl _)
    · rcases List.mem_append.mp hq with hq | hq
      · exact hBN q (hQB q (List.mem_filter.mp hq).1)
      · exact (List.mem_filter.mp hq).1
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr ⟨l, hl, by simp [hneg]⟩⟩)
    · -- the rule still derives it: a denied fact N holds that B lacks would kill it
      have hs := safe_of_derive (legs_split (hsf r hr)) saidOf_said negLegs_denied hfd
      have hq : SaidFirst r (saidOf r) (negLegs r) := ⟨legs_split (hsf r hr), saidOf_said, negLegs_denied, hs⟩
      obtain ⟨σ, hsd, hdn, hcs, rfl⟩ := (mem_derive_saidFirst hq f).mp hfd
      refine (mem_derive_saidFirst hq _).mpr ⟨σ, fun l hl => ?_, fun l hl τ hτ hm => ?_, hcs, rfl⟩
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hsd l hl,
          List.any_eq_true.mpr ⟨l, (List.mem_filter.mp hl).1, by simp⟩⟩)
      · obtain ⟨hlr, hneg⟩ := List.mem_filter.mp hl
        have hneg : l.neg = true := by simpa using hneg
        have hmN : (l.ft, l.args.map (Join.ev τ)) ∈ N := by
          rcases List.mem_append.mp hm with h | h
          · exact hBN _ (hQB _ (List.mem_filter.mp h).1)
          · exact (List.mem_filter.mp h).1
        have hmB : (l.ft, l.args.map (Join.ev τ)) ∉ B := fun h => hdn l hl τ hτ (hn l hlr hneg _ h)
        obtain ⟨p, hp, hrp⟩ := rule_mem_strataA hr
        have hout : r.out.map (Join.ev τ) = r.out.map (Join.ev σ) := map_ev_eq fun i hi => by
          obtain ⟨l', hl', hil⟩ := hs.1 i hi
          exact hτ l' hl' i hil
        refine hkill p hp r hrp l hlr hneg hs τ hmN hmB (fun l' hl' hn' => ?_) (fun c hc => ?_) (hout ▸ hfB)
        · have hl'' : l' ∈ saidOf r := List.mem_filter.mpr ⟨hl', by simp [hn']⟩
          rw [map_ev_eq fun i hi => hτ l' hl'' i hi]
          exact hQB _ (hsd l' hl'')
        · have : ∀ i ∈ Join.vars [c.a, c.b], τ i = σ i := fun i hi => by
            obtain ⟨l', hl', hil⟩ := hs.2 c hc i hi
            exact hτ l' hl' i hil
          have hab := map_ev_eq (as := [c.a, c.b]) this
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
          rw [hab.1, hab.2]
          exact hcs c hc
  | @agg a f ha hfd =>
    obtain ⟨p, hp, hap⟩ := agg_mem_strataA ha
    refine .agg ha ((Agg.derive_sym (hsym a ha) (fun x => ?_) f).mp hfd)
    have := Join.derive_on (P := B) (Q := N) (r := a.jr) fun l hl v =>
      ⟨fun h => hBN _ h, fun h => hagg p hp a hap l hl v h⟩
    exact ⟨this.1 x, this.2 x⟩

end

/-- Populations that hold the same facts stand alike over what was entered. -/
theorem stands_same {S : CSchema} {D : List Dflt} {P M N : List Fact} (hs : ∀ a ∈ S.aggs, a.Sym) (h : Same M N)
    (hM : Stands S D P M) : Stands S D P N := by
  refine ⟨fun f hf => (h f).mp (hM.base f hf), fun r hr f hf => ?_, fun a ha f hf => ?_, fun f hf => ?_⟩
  · exact (hM.rules r hr f ((derive_same h r f).mpr hf)).imp (h f).mp id
  · exact (h f).mp (hM.aggs a ha f ((Agg.derive_sym (hs a ha) (derive_same h a.jr) f).mpr hf))
  · have hsup := hM.least f ((h f).mpr hf)
    clear hf
    induction hsup with
    | entered he => exact .entered he
    | rule Q hr _ hQM hn hd hh ih =>
      exact .rule Q hr ih (fun q hq => (h q).mp (hQM q hq))
        (fun l hl hneg v hv => hn l hl hneg v ((h _).mpr hv)) hd hh
    | agg ha hd => exact .agg ha ((Agg.derive_sym (hs _ ha) (derive_same h _) _).mp hd)

/-- Over a store that stands over the entered facts E, a write of the facts I whose consequences leave every key of a
fact type with a default holding, kill no fact the store holds and change nothing an aggregate reads: the store and what
the write adds stand over E and I. -/
theorem write_stands {S : CSchema} {D : List Dflt} (hs : Stratified S.lv)
    (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) (hsym : ∀ a ∈ S.aggs, a.Sym) {E I B : List Fact}
    (hB : Stands S D E B) (hkey : KeysHold D (B ++ closeStrataT (rulesA S) B I))
    (hk : killsSpec (rulesA S) B (closeStrataT (rulesA S) B I) = [])
    (ha : newOfSpec (aggReads S) B (closeStrataT (rulesA S) B I) = []) :
    Stands S D (E ++ I) (B ++ closeStrataT (rulesA S) B I) := by
  have hρ := ranked_of hs
  have hkill := noKill_of_kills hk (same_refl B) (fun x hx => hx)
  have hagg := noAggChange_of_new ha (same_refl B) (fun x hx => hx)
  have hBN : Sub B (B ++ closeStrataT (rulesA S) B I) := fun x hx => List.mem_append_left _ hx
  have hEP : Sub E (E ++ I) := fun x hx => List.mem_append_left _ hx
  have hPN : Sub (E ++ I) (B ++ closeStrataT (rulesA S) B I) := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hBN x (hB.base x hx)
    · exact List.mem_append_right _ (sub_closeStrataT _ _ _ x hx)
  have held : ∀ f ∈ B ++ closeStrataT (rulesA S) B I, Holds D (E ++ I) f → f ∈ E ++ I := by
    rintro f hf ⟨d, hd, he, K, hK, g, hg, hgd, hag⟩
    rw [← hkey d hd K hK g (hPN g hg) f hf hgd he.symm hag]
    exact hg
  have hR : ∀ p ∈ strataA S, ∀ r ∈ p.1, r ∈ S.rules ∧ Join.saidFirst r.legs = r.legs := fun p hp r hr =>
    ⟨(mem_strataA hp).1 r hr, hsf r ((mem_strataA hp).1 r hr)⟩
  refine ⟨hPN, fun r hr f hf => ?_, fun a haS f hf => ?_, ?_⟩
  · obtain ⟨p, hp, hrp⟩ := rule_mem_strataA hr
    rcases closeStrataT_holds (strataA S) B I (strataA_ok hs) (fun p hp r hr => (hR p hp r hr).2) p hp r hrp f hf
      with h | h
    · rcases hB.rules r hr f h with h | ⟨d, hd, he, K, hK, g, hg, hgd, hag⟩
      · exact Or.inl (hBN f h)
      · exact Or.inr ⟨d, hd, he, K, hK, g, hEP g hg, hgd, hag⟩
    · exact Or.inl h
  · obtain ⟨p, hp, hap⟩ := agg_mem_strataA haS
    have hj := Join.derive_on (P := B) (Q := B ++ closeStrataT (rulesA S) B I) (r := a.jr) fun l hl v =>
      ⟨fun h => hBN _ h, fun h => hagg p hp a hap l hl v h⟩
    exact hBN f (hB.aggs a haS f ((Agg.derive_sym (hsym a haS) (fun x => ⟨hj.1 x, hj.2 x⟩) f).mpr hf))
  · have main : ∀ k, ∀ f ∈ B ++ closeStrataT (rulesA S) B I,
        (fun g => if g ∈ ruleHeads S.lv then lvOf (levels S.lv) g + 1 else 0) f.1 ≤ k →
          Founded S D (E ++ I) (B ++ closeStrataT (rulesA S) B I) f := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        have hBs : ∀ f ∈ B, _ → _ := fun f hf hk' =>
          kept_founded hρ hsf held hEP hBN hkill hagg hsym ih (hB.least f hf) hf hk'
        intro f hf hk'
        rcases List.mem_append.mp hf with hf | hf
        · exact hBs f hf hk'
        · refine closeStrataT_founded hρ held hBN (strataA S) I (strataA_ok hs) hR (fun g hg hgk => ?_) rfl f hf hk'
          rcases List.mem_append.mp hg with hg | hg
          · exact hBs g hg hgk
          · exact .entered (List.mem_append_right _ hg)
    exact fun f hf => main _ f hf (Nat.le_refl _)

/-- **A write over a store with defaults, judged from what it adds.** Where the store holds the model of the entered
facts E, a fact entered in a default's place standing, and the consequences of a write I leave every key of a fact type
with a default holding, kill no fact and change nothing an aggregate reads: the store and what the write adds are the
model of E and I. -/
theorem write_exact {S : CSchema} {D : List Dflt} (hs : Stratified S.lv)
    (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs) (hsym : ∀ a ∈ S.aggs, a.Sym) (hf : Fresh S D)
    {E I B : List Fact} (hE : Entries D E) (hI : Entries D I) (hB : Same B (defaultModel S D E))
    (hkey : KeysHold D (B ++ closeStrataT (rulesA S) B I))
    (hk : killsSpec (rulesA S) B (closeStrataT (rulesA S) B I) = [])
    (ha : newOfSpec (aggReads S) B (closeStrataT (rulesA S) B I) = []) :
    Same (B ++ closeStrataT (rulesA S) B I) (defaultModel S D (E ++ I)) := by
  have hms := stratified_marked hf hs
  refine stands_unique hs hsym (write_stands hs hsf hsym (stands_same hsym (same_symm hB)
    (defaultModel_stands hf hE hms)) hkey hk ha) (defaultModel_stands hf (fun f h => ?_) hms)
  rcases List.mem_append.mp h with h | h
  · exact hE f h
  · exact hI f h

/-- With no fact type with a default, nothing is marked. -/
theorem marked_nil (S : CSchema) : marked S [] = S := by
  have : S.rules.map (yield []) = S.rules := List.map_id'' (fun r => by simp [yield]) _
  simp only [marked, this, List.map_nil, List.append_nil]

theorem marks_nil (P : List Fact) : P.map (mark []) = P := List.map_id'' (fun f => by simp [mark]) _

/-- And the model is the schema's. -/
theorem defaultModel_nil (S : CSchema) (P : List Fact) : defaultModel S [] P = modelSpec S P := by
  rw [defaultModel, marked_nil, marks_nil]
  exact List.filter_eq_self.mpr fun f _ => by simp [isMark]

/-- Where the schema's own closing keeps the keys, the defaults change nothing. -/
theorem defaultModel_plain {S : CSchema} {D : List Dflt} (hs : Stratified S.lv) (hsym : ∀ a ∈ S.aggs, a.Sym)
    (hf : Fresh S D) {P : List Fact} (hP : Entries D P) (hk : KeysHold D (modelSpec S P)) :
    Same (defaultModel S D P) (modelSpec S P) := by
  refine stands_unique hs hsym (defaultModel_stands hf hP (stratified_marked hf hs)) ?_
  have hM := modelSpec_stands hs P
  have held : ∀ f ∈ modelSpec S P, Holds D P f → f ∈ P := by
    rintro f hf ⟨d, hd, he, K, hK, g, hg, hgd, ha⟩
    rw [← hk d hd K hK g (hM.base g hg) f hf hgd he.symm ha]
    exact hg
  refine ⟨hM.base, fun r hr f hf => Or.inl ((hM.rules r hr f hf).resolve_right fun ⟨_, hd, _⟩ => by cases hd), hM.aggs,
    fun f hf => ?_⟩
  have h := hM.least f hf
  induction h with
  | entered h => exact .entered h
  | @rule r f Q hr _ hQM hn hd _ ih =>
    by_cases hh : Holds D P f
    · exact .entered (held f hf hh)
    · exact .rule Q hr (fun q hq => ih q hq (hQM q hq)) hQM hn hd hh
  | agg ha hd => exact .agg ha hd

end Core
