import LambdaHost.Core.JoinSlice

/-! A new result of a join whose denials are unchanged has a positive
witness in the added facts. Denied legs are tested at their original
prefix assignments, even when later legs bind additional variables. -/
namespace Core.JoinDelta
open Join

private theorem trace {P Q : List Fact} : ∀ (legs : List Leg) (E : List Env),
    (∀ l ∈ legs, l.neg = true → ∀ xs, JoinSlice.Matches l xs → ((l.ft,xs) ∈ P ↔ (l.ft,xs) ∈ Q)) →
    ∀ e ∈ legs.foldl (step Q) E, ∃ start ∈ E, Ext start e ∧
      (∀ l ∈ legs, l.neg = false → (l.ft,l.args.map (ev (total e))) ∈ Q) ∧
      ∀ D : List Env, start ∈ D →
        (∀ l ∈ legs, l.neg = false → (l.ft,l.args.map (ev (total e))) ∈ P) →
        e ∈ legs.foldl (step P) D
  | [], _, _, e, he => ⟨e, he, Ext.refl e, by simp, fun _ h _ => h⟩
  | l :: ls, E, neg, e, he => by
    obtain ⟨mid, hm, hx, rest, replay⟩ := trace (P := P) (Q := Q) ls (step Q E l)
      (fun m h => neg m (List.mem_cons_of_mem _ h)) e he
    cases hn : l.neg with
    | false =>
      obtain ⟨start, hs, xs, hq, matched⟩ := (mem_step_pos hn).mp hm
      obtain ⟨ext, row⟩ := matchArgs_sound matched
      have values := map_ev_total (mapM_inst_ext hx row)
      refine ⟨start, hs, ext.trans hx, ?_, ?_⟩
      · intro m h pos
        rcases List.mem_cons.mp h with rfl | h
        · rw [values]; exact mem_ofType.mp hq
        · exact rest m h pos
      · intro D hd prior
        apply replay (step P D l) _ (fun m h => prior m (List.mem_cons_of_mem _ h))
        refine (mem_step_pos hn).mpr ⟨start, hd, xs, mem_ofType.mpr ?_, matched⟩
        rw [← values]
        exact prior l List.mem_cons_self hn
    | true =>
      simp only [step, hn, ↓reduceIte, List.mem_filter, List.all_eq_true] at hm
      refine ⟨mid, hm.1, hx, ?_, ?_⟩
      · intro m h pos
        rcases List.mem_cons.mp h with rfl | h
        · simp [hn] at pos
        · exact rest m h pos
      · intro D hd prior
        apply replay (step P D l) _ (fun m h => prior m (List.mem_cons_of_mem _ h))
        simp only [step, hn, ↓reduceIte, List.mem_filter, List.all_eq_true]
        refine ⟨hd, ?_⟩
        intro xs hp
        cases matched : matchArgs mid l.args xs with
        | none => rfl
        | some other =>
          have hq := (neg l List.mem_cons_self hn xs (JoinSlice.matches_of_match matched)).mp (mem_ofType.mp hp)
          exact matched ▸ hm.2 xs (mem_ofType.mpr hq)

theorem changed {r : Join.JRule} {P Q : List Fact} {f : Fact}
    (neg : ∀ l ∈ r.legs, l.neg = true → ∀ xs, JoinSlice.Matches l xs → ((l.ft,xs) ∈ P ↔ (l.ft,xs) ∈ Q))
    (fresh : f ∈ Join.derive Q r) (old : f ∉ Join.derive P r) :
    ∃ σ : Nat → String, f = (r.head,r.out.map (Join.ev σ)) ∧
      (∀ l ∈ r.legs, l.neg = false → (l.ft,l.args.map (Join.ev σ)) ∈ Q) ∧
      ∃ l ∈ r.legs, l.neg = false ∧ (l.ft,l.args.map (Join.ev σ)) ∉ P := by
  obtain ⟨e, he, output⟩ := List.mem_filterMap.mp fresh
  obtain ⟨_, start, _, observed, replay⟩ := trace r.legs [[]] neg e he
  refine ⟨total e, ?_, observed, ?_⟩
  · split at output
    · obtain ⟨_, values, rfl⟩ := Option.map_eq_some_iff.mp output
      rw [map_ev_total values]
    · cases output
  · apply Classical.byContradiction
    intro unchanged
    apply old
    refine List.mem_filterMap.mpr ⟨e, replay [[]] start ?_, output⟩
    intro l h pos
    exact Classical.byContradiction fun absent => unchanged ⟨l, h, pos, absent⟩

end Core.JoinDelta
