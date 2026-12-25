import LambdaHost.Core.Reach

/-! # What a derived fact comes of

A fact that a rule derives over a population comes of one assignment of values under which every said leg's row is
held there, and so does a fact that an aggregate folds. -/
namespace Core.Reach
open Finiteness Join

/-- The variables the said legs among these bind. -/
def saidVars (legs : List Leg) : List Nat := (legs.filter (!·.neg)).flatMap fun l => vars l.args

theorem mem_saidVars {legs : List Leg} {v : Nat} :
    v ∈ saidVars legs ↔ ∃ l ∈ legs, l.neg = false ∧ v ∈ vars l.args := by
  simp [saidVars, List.mem_flatMap, and_assoc]

theorem mem_vars {as : List Arg} {v : Nat} : v ∈ vars as ↔ Arg.var v ∈ as := by
  simp only [vars, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a <;> simp_all
  · intro h
    exact ⟨_, h, rfl⟩

/-- The row a leg states under an assignment. -/
def rowOf (σ : Nat → String) (l : Leg) : Fact := (l.ft, l.args.map (ev σ))

/-- A fact a leg sees under an assignment: it holds the values the leg states, and at each variable the legs before it
bind, the variable's value. A said leg sees the one row it states. -/
structure Sees (before : List Leg) (σ : Nat → String) (l : Leg) (f : Fact) : Prop where
  ft : f.1 = l.ft
  row : l.neg = false → f.2 = l.args.map (ev σ)
  width : f.2.length = l.args.length
  val : ∀ (i : Nat) (c : String), l.args[i]? = some (Arg.val c) → f.2[i]? = some c
  var : ∀ (i v : Nat), l.args[i]? = some (Arg.var v) → v ∈ saidVars before → f.2[i]? = some (σ v)

/-- An assignment under which every said leg's row is held. -/
def Live (σ : Nat → String) (legs : List Leg) (P : Fact → Prop) : Prop :=
  ∀ l ∈ legs, l.neg = false → P (rowOf σ l)

private def Binds (legs : List Leg) (e : Join.Env) : Prop := ∀ v ∈ saidVars legs, (e.lookup v).isSome

private theorem lookup_total {e : Join.Env} {v : Nat} (h : (e.lookup v).isSome) : e.lookup v = some (total e v) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  simp [total, hw]

private theorem inst_vars {e : Join.Env} : ∀ {as : List Arg} {xs : List String}, as.mapM (inst e) = some xs →
    ∀ v ∈ vars as, (e.lookup v).isSome
  | [], _, _, _, h => by simp [vars] at h
  | a :: as, xs, hx, v, h => by
    cases ha : inst e a with
    | none => simp [ha] at hx
    | some w =>
      cases ht : as.mapM (inst e) with
      | none => simp [ha, ht] at hx
      | some ws =>
        rcases List.mem_cons.mp (mem_vars.mp h) with rfl | hm
        · simp only [inst] at ha
          simp [ha]
        · exact inst_vars ht v (mem_vars.mpr hm)

private theorem trace {Q : List Fact} : ∀ (legs before : List Leg) (E : List Join.Env), (∀ e ∈ E, Binds before e) →
    ∀ e ∈ legs.foldl (step Q) E, ∃ start ∈ E, Ext start e ∧ Live (total e) legs (· ∈ Q) ∧
      ∀ (P : List Fact) (D : List Join.Env), start ∈ D → Live (total e) legs (· ∈ P) →
        (∀ mid l post, legs = mid ++ l :: post → l.neg = true → ∀ g, Sees (before ++ mid) (total e) l g →
          g ∈ P → g ∈ Q) →
        e ∈ legs.foldl (step P) D
  | [], _, _, _, e, he => ⟨e, he, Ext.refl e, by simp [Live], fun _ _ h _ _ => h⟩
  | l :: ls, before, E, hb, e, he => by
    cases hn : l.neg with
    | false =>
      have hb' : ∀ m ∈ step Q E l, Binds (before ++ [l]) m := by
        intro m hm v hv
        obtain ⟨s, hs, xs, _, matched⟩ := (mem_step_pos hn).mp hm
        obtain ⟨ext, row⟩ := matchArgs_sound matched
        obtain ⟨k, hk, hkn, hkv⟩ := mem_saidVars.mp hv
        rcases List.mem_append.mp hk with hk | hk
        · have := lookup_total (hb s hs v (mem_saidVars.mpr ⟨k, hk, hkn, hkv⟩))
          simp [ext _ _ this]
        · obtain rfl := List.mem_singleton.mp hk
          exact inst_vars row v hkv
      obtain ⟨mid, hm, hx, live, replay⟩ := trace ls (before ++ [l]) (step Q E l) hb' e he
      obtain ⟨start, hs, xs, hq, matched⟩ := (mem_step_pos hn).mp hm
      obtain ⟨ext, row⟩ := matchArgs_sound matched
      have values := map_ev_total (mapM_inst_ext hx row)
      refine ⟨start, hs, ext.trans hx, ?_, ?_⟩
      · intro m h pos
        rcases List.mem_cons.mp h with rfl | h
        · simp only [rowOf, values]; exact mem_ofType.mp hq
        · exact live m h pos
      · intro P D hd prior denied
        apply replay P (step P D l) _ (fun m h => prior m (List.mem_cons_of_mem _ h))
        · intro mid k post eq neg g seen
          refine denied (l :: mid) k post (by simp [eq]) neg g ?_
          simpa [List.append_assoc] using seen
        · refine (mem_step_pos hn).mpr ⟨start, hd, xs, mem_ofType.mpr ?_, matched⟩
          have := prior l List.mem_cons_self hn
          simpa only [rowOf, values] using this
    | true =>
      have hb' : ∀ m ∈ step Q E l, Binds (before ++ [l]) m := by
        intro m hm v hv
        simp only [step, hn, ↓reduceIte, List.mem_filter] at hm
        obtain ⟨k, hk, hkn, hkv⟩ := mem_saidVars.mp hv
        rcases List.mem_append.mp hk with hk | hk
        · exact hb m hm.1 v (mem_saidVars.mpr ⟨k, hk, hkn, hkv⟩)
        · obtain rfl := List.mem_singleton.mp hk
          simp [hn] at hkn
      obtain ⟨mid, hm, hx, live, replay⟩ := trace ls (before ++ [l]) (step Q E l) hb' e he
      simp only [step, hn, ↓reduceIte, List.mem_filter, List.all_eq_true] at hm
      refine ⟨mid, hm.1, hx, ?_, ?_⟩
      · intro m h pos
        rcases List.mem_cons.mp h with rfl | h
        · simp [hn] at pos
        · exact live m h pos
      · intro P D hd prior denied
        apply replay P (step P D l) _ (fun m h => prior m (List.mem_cons_of_mem _ h))
        · intro mid k post eq neg g seen
          refine denied (l :: mid) k post (by simp [eq]) neg g ?_
          simpa [List.append_assoc] using seen
        · simp only [step, hn, ↓reduceIte, List.mem_filter, List.all_eq_true]
          refine ⟨hd, fun xs hp => ?_⟩
          cases matched : matchArgs mid l.args xs with
          | none => rfl
          | some other =>
            obtain ⟨ext, row⟩ := matchArgs_sound matched
            have values := map_ev_total row
            have seen : Sees (before ++ []) (total e) l (l.ft, xs) := {
              ft := rfl
              row := by simp [hn]
              width := by simp [← values]
              val := fun i c hi => by simp [← values, hi, ev]
              var := fun i v hi hv => by
                have h1 := lookup_total (hb mid hm.1 v (by simpa using hv))
                have h2 : total e v = total mid v := by simp [total, hx _ _ h1]
                have h3 : total other v = total mid v := by simp [total, ext _ _ h1]
                simp [← values, hi, ev, h2, h3] }
            have := denied [] l ls rfl hn _ seen (mem_ofType.mp hp)
            exact matched ▸ hm.2 xs (mem_ofType.mpr this)

/-- A conclusion comes of an assignment under which every said leg's row is held, and another population holding those
rows gives it too where its facts the denied legs see are held here. -/
theorem derived {r : JRule} {Q : List Fact} {f : Fact} (h : f ∈ derive Q r) :
    ∃ σ : Nat → String, f = (r.head, r.out.map (ev σ)) ∧ Live σ r.legs (· ∈ Q) ∧
      ∀ P : List Fact, Live σ r.legs (· ∈ P) →
        (∀ before l post, r.legs = before ++ l :: post → l.neg = true → ∀ g, Sees before σ l g → g ∈ P → g ∈ Q) →
        f ∈ derive P r := by
  obtain ⟨e, he, output⟩ := List.mem_filterMap.mp h
  obtain ⟨_, start, _, live, replay⟩ := trace r.legs [] [[]] (by simp [Binds, saidVars]) e he
  refine ⟨total e, ?_, live, ?_⟩
  · split at output
    · obtain ⟨_, values, rfl⟩ := Option.map_eq_some_iff.mp output
      rw [map_ev_total values]
    · cases output
  · intro P said denied
    exact List.mem_filterMap.mpr ⟨e, replay P [[]] start said (by simpa using denied), output⟩

/-- What a rule says under an assignment. -/
def says (r : JRule) (σ : Nat → String) : Fact := (r.head, r.out.map (ev σ))

/-! ## Aggregates -/

/-- The key of the group an assignment falls in. -/
def groupOf (a : Agg.ARule) (σ : Nat → String) : List String := (a.jr.out.map (ev σ)).take a.nkey

theorem mem_rows {a : Agg.ARule} {P : List Fact} {row : List String} :
    row ∈ a.rows P ↔ (a.jr.head, row) ∈ derive P a.jr := by
  simp only [Agg.ARule.rows, mem_ddS, List.mem_map]
  constructor
  · rintro ⟨⟨h, v⟩, hf, rfl⟩
    obtain rfl : h = a.jr.head := (derive_fst hf).1
    exact hf
  · exact fun h => ⟨_, h, rfl⟩

/-- An aggregate's fact comes of an assignment under which every said leg's row is held, as its join's conclusion with
what it folds to. -/
theorem aggregate_live {a : Agg.ARule} {P : List Fact} {f : Fact} (h : f ∈ a.derive P) :
    ∃ σ v, f = (a.head, a.place (groupOf a σ) v) ∧ Live σ a.jr.legs (· ∈ P) := by
  obtain ⟨k, hk, he⟩ := Agg.mem_derive.mp h
  obtain ⟨v, rfl⟩ := Agg.facts_place he
  simp only [Agg.ARule.keys, mem_ddS, List.mem_map] at hk
  obtain ⟨row, hr, rfl⟩ := hk
  obtain ⟨σ, hs, live, _⟩ := derived (mem_rows.mp hr)
  refine ⟨σ, v, ?_, live⟩
  rw [groupOf, ← show row = a.jr.out.map (ev σ) from congrArg Prod.snd hs]

/-- What an aggregate says as a rule under an assignment: its group's fact, folded to the value of a variable of its
own. -/
theorem says_grouped (a : Agg.ARule) (σ : Nat → String) :
    says (grouped a) σ = (a.head, a.place (groupOf a σ) (σ (nextVar a.jr))) := by
  simp [says, grouped, Agg.ARule.place, groupOf, List.map_take, List.map_drop, ev]

/-! ## An aggregate read as a rule -/

private theorem lt_next {r : JRule} {i : Nat} (h : i ∈ vars r.out ∨ ∃ l ∈ r.legs, i ∈ vars l.args) : i < nextVar r := by
  refine Nat.lt_succ_of_le (le_maxL ?_)
  rcases h with h | ⟨l, hl, h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, h⟩)

/-- An assignment with the variable a rule does not use set to a value. -/
private def setting' (r : JRule) (σ : Nat → String) (v : String) : Nat → String :=
  fun i => if i = nextVar r then v else σ i

private theorem ev_set {r : JRule} {σ : Nat → String} {v : String} {as : List Arg}
    (h : ∀ i ∈ vars as, i < nextVar r) : as.map (ev (setting' r σ v)) = as.map (ev σ) := by
  refine List.map_congr_left fun a ha => ?_
  cases a with
  | val c => rfl
  | var i =>
    have := h i (mem_vars.mpr ha)
    simp [ev, setting', Nat.ne_of_lt this]

private theorem live_set {r : JRule} {σ : Nat → String} {v : String} {A : Fact → Prop} (h : Live σ r.legs A) :
    Live (setting' r σ v) r.legs A := by
  intro l hl hn
  have := h l hl hn
  rwa [rowOf, ← ev_set (v := v) (fun i hi => lt_next (.inr ⟨l, hl, hi⟩))] at this

private theorem says_set (a : Agg.ARule) (σ : Nat → String) (v : String) :
    says (grouped a) (setting' a.jr σ v) = (a.head, a.place (groupOf a σ) v) := by
  have same : groupOf a (setting' a.jr σ v) = groupOf a σ := by
    rw [groupOf, groupOf, ev_set (r := a.jr) (fun i hi => lt_next (.inl hi))]
  rw [says_grouped, same]
  simp [setting']

/-- An aggregate's fact is what the aggregate says as a rule under an assignment that every said leg's row is held of. -/
theorem aggregated {a : Agg.ARule} {P : List Fact} {f : Fact} (h : f ∈ a.derive P) :
    ∃ σ : Nat → String, f = says (grouped a) σ ∧ Live σ (grouped a).legs (· ∈ P) := by
  obtain ⟨σ, v, rfl, live⟩ := aggregate_live h
  exact ⟨setting' a.jr σ v, (says_set a σ v).symm, live_set live⟩

end Core.Reach
