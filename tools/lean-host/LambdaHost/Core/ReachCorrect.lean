import LambdaHost.Core.Reach
import LambdaHost.Core.RepairRounds

/-! # A change judged over what it reaches

Two populations that differ only in covered facts have models that differ only in covered facts, where every rule
carries what covers a fact it sees to what it concludes. And where every fact a rule sees in giving a conclusion asked
for is loaded, the rules limited to the conclusions asked for give each of them over the loaded facts exactly where
the whole population does. -/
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

theorem sees_rowOf (before : List Leg) (σ : Nat → String) {l : Leg} (_ : l.neg = false) :
    Sees before σ l (rowOf σ l) where
  ft := rfl
  row := fun _ => rfl
  width := by simp [rowOf]
  val := fun i c hi => by simp [rowOf, hi, ev]
  var := fun i v hi _ => by simp [rowOf, hi, ev]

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

/-! ## One stratum -/

/-- Under each assignment whose said rows are held in one of the populations, a covered fact a leg sees covers what
the join concludes. -/
def Spreads (A C : Fact → Prop) (legs : List Leg) (K : (Nat → String) → Prop) : Prop :=
  ∀ σ, Live σ legs A → ∀ before l post, legs = before ++ l :: post → ∀ g, Sees before σ l g → A g → C g → K σ

/-- Under each such assignment whose conclusion is asked for, every stored fact a leg sees is loaded. -/
def Supported (A O L : Fact → Prop) (legs : List Leg) (K : (Nat → String) → Prop) : Prop :=
  ∀ σ, Live σ legs A → K σ → ∀ before l post, legs = before ++ l :: post → ∀ g, Sees before σ l g → O g → L g

/-- What a rule says under an assignment. -/
def says (r : JRule) (σ : Nat → String) : Fact := (r.head, r.out.map (ev σ))

private theorem mem_split {legs : List Leg} {l : Leg} (h : l ∈ legs) : ∃ before post, legs = before ++ l :: post :=
  List.append_of_mem h

/-- A rule gives an uncovered conclusion over one population where it does over another that agrees with it on the
uncovered facts it sees. -/
theorem derive_uncovered {A C : Fact → Prop} {r : JRule} {K : (Nat → String) → Prop} (spread : Spreads A C r.legs K)
    {P Q : List Fact} (hP : ∀ f ∈ P, A f) (hQ : ∀ f ∈ Q, A f)
    (said : ∀ l ∈ r.legs, l.neg = false → ∀ f ∈ P, f.1 = l.ft → ¬C f → f ∈ Q)
    (denied : ∀ l ∈ r.legs, l.neg = true → ∀ f ∈ Q, f.1 = l.ft → ¬C f → f ∈ P)
    {f : Fact} (hf : f ∈ derive P r) (hc : ∀ σ, f = says r σ → ¬K σ) : f ∈ derive Q r := by
  obtain ⟨σ, rfl, live, replay⟩ := derived hf
  have hc := hc σ rfl
  have liveA : Live σ r.legs A := fun l hl hn => hP _ (live l hl hn)
  refine replay Q (fun l hl hn => ?_) (fun before l post eq hn g seen hg => ?_)
  · obtain ⟨before, post, eq⟩ := mem_split hl
    exact said l hl hn _ (live l hl hn) rfl fun h =>
      hc (spread σ liveA before l post eq _ (sees_rowOf before σ hn) (hP _ (live l hl hn)) h)
  · exact denied l (by simp [eq]) hn g hg seen.ft fun h => hc (spread σ liveA before l post eq g seen (hQ _ hg) h)

private theorem next_population (R : List JRule) : ∀ (k : Nat) (P : List Fact),
    closeN R (k + 1) P = closeN R k P ∨ closeN R (k + 1) P = growSpec R (closeN R k P)
  | 0, P => by simp only [closeN]; split <;> simp
  | k + 1, P => by
    simp only [closeN]
    split
    · exact Or.inl rfl
    · exact next_population R k _

/-- Facts by the rounds that give them. -/
private theorem closing {R : List JRule} {P : List Fact} {K : Fact → Prop} (start : ∀ f ∈ P, K f)
    (round : ∀ s, Sub P s → Sub s (closeSpec R P) → (∀ f ∈ s, K f) → ∀ r ∈ R, ∀ f ∈ derive s r, K f) :
    ∀ f ∈ closeSpec R P, K f := by
  have grows : ∀ k, Sub (closeN R k P) (closeN R (k + 1) P) := fun k => by
    rcases next_population R k P with h | h
    · rw [h]; exact Sub.refl _
    · rw [h]; exact fun x hx => List.mem_append_left _ hx
  have reach : ∀ k j, Sub (closeN R k P) (closeN R (k + j) P) := fun k j => by
    induction j with
    | zero => exact Sub.refl _
    | succ j ih => exact fun x hx => grows (k + j) x (ih x hx)
  have within : ∀ k, k ≤ rounds R P → Sub (closeN R k P) (closeSpec R P) := fun k hk => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    rw [closeSpec, hj]
    exact reach k j
  have all : ∀ k, k ≤ rounds R P → ∀ f ∈ closeN R k P, K f := by
    intro k
    induction k with
    | zero => exact fun _ => start
    | succ k ih =>
      intro hk
      have ih := ih (Nat.le_of_succ_le hk)
      rcases next_population R k P with h | h
      · rw [h]; exact ih
      rw [h]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
      exact round _ (sub_closeN R k P) (within k (Nat.le_of_succ_le hk)) ih r hr x hx
  exact all _ (Nat.le_refl _)

/-- Populations that agree on the uncovered facts have closures that do. -/
theorem close_uncovered {R : List JRule} (fixed : DeniedFixed R) {A C : Fact → Prop} {P Q : List Fact}
    (hP : ∀ f ∈ closeSpec R P, A f) (hQ : ∀ f ∈ closeSpec R Q, A f)
    (spread : ∀ r ∈ R, Spreads A C r.legs fun σ => C (says r σ))
    (same : ∀ f, ¬C f → (f ∈ P ↔ f ∈ Q)) : ∀ f, ¬C f → (f ∈ closeSpec R P ↔ f ∈ closeSpec R Q) := by
  have half : ∀ {P Q : List Fact}, (∀ f ∈ closeSpec R P, A f) → (∀ f ∈ closeSpec R Q, A f) →
      (∀ f, ¬C f → (f ∈ P ↔ f ∈ Q)) → ∀ f ∈ closeSpec R P, ¬C f → f ∈ closeSpec R Q := by
    intro P Q hP hQ same
    have least := close_least R Q
    apply closing
    · exact fun f hf hc => least.1 f ((same f hc).mp hf)
    intro s start sub ih r hr f hf hc
    refine least.2.1 f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩))
    refine derive_uncovered (spread r hr) (fun g hg => hP g (sub g hg)) hQ (fun _ _ _ g hg _ hc => ih g hg hc) ?_ hf
      (fun σ he => he ▸ hc)
    intro l hl hn g hg he hc
    obtain ⟨k, v⟩ := g
    obtain rfl : k = l.ft := he
    exact start _ ((same _ hc).mpr (least.2.2.2 fixed r hr l hl hn v hg))
  exact fun f hc => ⟨fun h => half hP hQ same f h hc, fun h => half hQ hP (fun g hg => (same g hg).symm) f h hc⟩

/-- The rules limited to what is asked for: each gives what a rule gives of it, over a population stating what is
asked for, and each rule that can give any of it is among them. -/
structure Limits (Asks : List Fact → Prop) (U : Fact → Prop) (R D : List JRule) : Prop where
  heads : ∀ r' ∈ D, ∃ r ∈ R, r'.head = r.head
  sound : ∀ r' ∈ D, ∃ r ∈ R, ∀ s, Asks s → ∀ f ∈ derive s r', f ∈ derive s r ∧ U f
  complete : ∀ r ∈ R, ∀ s, Asks s → ∀ f ∈ derive s r, U f → ∃ r' ∈ D, f ∈ derive s r'
  kept : ∀ s t, Asks s → (∀ f ∈ t, f ∈ s ∨ ∃ r ∈ R, f.1 = r.head) → Sub s t → Asks t

/-- What the loaded facts must hold: every stored fact asked for, and in the place of the rest what stands there. -/
structure Loaded (O C U L : Fact → Prop) (R : List JRule) (P F B : List Fact) : Prop where
  own : ∀ f, U f → O f → L f
  covers : ∀ f, C f → (∃ r ∈ R, f.1 = r.head) → U f
  sound : ∀ f ∈ B, f ∈ F ∨ ∀ r ∈ R, ∀ l ∈ r.legs, l.ft ≠ f.1
  base : ∀ f ∈ P, C f ∨ L f → f ∈ B
  stable : ∀ f ∈ F, ¬U f → C f ∨ L f → f ∈ B

/-- Over the loaded facts the limited rules give each fact asked for, covered or loaded exactly where the rules do
over the whole population, and nothing a rule reads that they do not. -/
theorem close_asked {R D : List JRule} (fixed : DeniedFixed R) {Asks : List Fact → Prop} {A O C U L : Fact → Prop}
    (limits : Limits Asks U R D) {P B : List Fact} (asks : Asks B)
    (hF : ∀ f ∈ closeSpec R P, A f) (changed : ∀ f, A f → O f ∨ C f)
    (support : ∀ r ∈ R, Supported A O L r.legs fun σ => U (says r σ))
    (loaded : Loaded O C U L R P (closeSpec R P) B) :
    (∀ f ∈ closeSpec D B, f ∈ closeSpec R P ∨ f ∈ B ∧ ∀ r ∈ R, ∀ l ∈ r.legs, l.ft ≠ f.1) ∧
      ∀ f ∈ closeSpec R P, U f ∨ C f ∨ L f → f ∈ closeSpec D B := by
  have full := close_least R P
  have slice := close_least D B
  have held : ∀ g, A g → (O g → L g) → C g ∨ L g := fun g ha h => (changed g ha).elim (fun o => .inr (h o)) .inl
  have heads : ∀ s, Sub s (closeSpec D B) → ∀ f ∈ s, f ∈ B ∨ ∃ r ∈ R, f.1 = r.head := by
    intro s hs f hf
    rcases closeN_heads D _ B f (hs f hf) with h | ⟨r', hr', he⟩
    · exact .inl h
    · obtain ⟨r, hr, h⟩ := limits.heads r' hr'
      exact .inr ⟨r, hr, he.trans h⟩
  have sound : ∀ f ∈ closeSpec D B, f ∈ closeSpec R P ∨ f ∈ B ∧ ∀ r ∈ R, ∀ l ∈ r.legs, l.ft ≠ f.1 := by
    apply closing fun f hf => (loaded.sound f hf).imp_right fun h => ⟨hf, h⟩
    intro s start sub ih r' hr' f hf
    left
    obtain ⟨r, hr, hs⟩ := limits.sound r' hr'
    obtain ⟨hd, hu⟩ := hs s (limits.kept B s asks (heads s sub) start) f hf
    obtain ⟨σ, rfl, live, replay⟩ := derived hd
    have read : ∀ l ∈ r.legs, ∀ g ∈ s, g.1 = l.ft → g ∈ closeSpec R P := fun l hl g hg he =>
      (ih g hg).resolve_right fun h => h.2 r hr l hl he.symm
    have liveF : Live σ r.legs (· ∈ closeSpec R P) := fun l hl hn => read l hl _ (live l hl hn) rfl
    have liveA : Live σ r.legs A := fun l hl hn => hF _ (liveF l hl hn)
    refine full.2.1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, replay _ liveF ?_⟩))
    intro before l post eq hn g seen hg
    have hl : l ∈ r.legs := by simp [eq]
    obtain ⟨k, v⟩ := g
    obtain rfl : k = l.ft := seen.ft
    exact start _ (loaded.base _ (full.2.2.2 fixed r hr l hl hn v hg)
      (held _ (hF _ hg) (support r hr σ liveA hu before l post eq _ seen)))
  refine ⟨sound, ?_⟩
  apply closing
  · intro f hf need
    have ha := hF f (full.1 f hf)
    refine slice.1 f (loaded.base f hf ?_)
    rcases need with hu | h
    · exact held f ha (loaded.own f hu)
    · exact h
  intro s start sub ih r hr f hf need
  by_cases hu : U f
  · obtain ⟨σ, rfl, live, replay⟩ := derived hf
    have liveA : Live σ r.legs A := fun l hl hn => hF _ (sub _ (live l hl hn))
    have hv : says r σ ∈ derive (closeSpec D B) r := by
      refine replay _ (fun l hl hn => ?_) (fun before l post eq hn g seen hg => ?_)
      · obtain ⟨before, post, eq⟩ := mem_split hl
        have hg := live l hl hn
        exact ih _ hg (.inr (held _ (hF _ (sub _ hg)) (support r hr σ liveA hu before l post eq _ (sees_rowOf before σ hn))))
      · have hl : l ∈ r.legs := by simp [eq]
        have hf := (sound g hg).resolve_right fun h => h.2 r hr l hl seen.ft.symm
        obtain ⟨k, v⟩ := g
        obtain rfl : k = l.ft := seen.ft
        exact start _ (full.2.2.2 fixed r hr l hl hn v hf)
    obtain ⟨r', hr', hd⟩ := limits.complete r hr _ (limits.kept B _ asks (heads _ (Sub.refl _)) slice.1) _ hv hu
    exact slice.2.1 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r', hr', hd⟩))
  · have hF' : f ∈ closeSpec R P := full.2.1 f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, by
      refine derive_mono_denied sub (fun l hl hn v hv => start _ (full.2.2.2 fixed r hr l hl hn v hv)) f hf⟩))
    exact slice.1 f (loaded.stable f hF' hu (need.resolve_left hu))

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

/-- Two aggregates with one fold and one key give a group the same facts where their joins give it the same rows. -/
theorem group_same {a b : Agg.ARule} (ha : a.Sym) (head : b.head = a.head) (nkey : b.nkey = a.nkey)
    (pos : b.pos = a.pos) (op : b.op = a.op) {P Q : List Fact} {k : List String}
    (rows : ∀ row : List String, row.take a.nkey = k → (row ∈ b.rows P ↔ row ∈ a.rows Q)) :
    (∀ f, f ∈ b.facts P k ↔ f ∈ a.facts Q k) ∧ (k ∈ b.keys P ↔ k ∈ a.keys Q) := by
  have hf : b.fold = a.fold := by simp only [Agg.ARule.fold, op]
  constructor
  · intro f
    unfold Agg.ARule.facts
    rw [op]
    split
    · have hr : b.rowFact? = a.rowFact? := by
        funext r
        simp only [Agg.ARule.rowFact?, hf, head, Agg.ARule.place, pos, nkey]
      simp only [List.mem_filterMap, List.mem_filter, decide_eq_true_eq, hr, nkey]
      exact ⟨fun ⟨r, ⟨h, hk⟩, he⟩ => ⟨r, ⟨(rows r hk.symm).mp h, hk⟩, he⟩,
        fun ⟨r, ⟨h, hk⟩, he⟩ => ⟨r, ⟨(rows r hk.symm).mpr h, hk⟩, he⟩⟩
    rename_i hn
    have hp : (b.vals P k).Perm (a.vals Q k) := by
      simp only [Agg.ARule.vals, nkey]
      refine List.Perm.filterMap _ ((List.perm_ext_iff_of_nodup ((nodup_ddS _).filter _) ((nodup_ddS _).filter _)).mpr
        fun row => ?_)
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => ⟨(rows row h.2.symm).mp h.1, h.2⟩, fun h => ⟨(rows row h.2.symm).mpr h.1, h.2⟩⟩
    simp only [Agg.ARule.fact?, hf, ha (by simpa using hn) _ _ hp, head, Agg.ARule.place, pos]
  · simp only [Agg.ARule.keys, mem_ddS, List.mem_map, nkey]
    exact ⟨fun ⟨row, hr, he⟩ => ⟨row, (rows row he).mp hr, he⟩, fun ⟨row, hr, he⟩ => ⟨row, (rows row he).mpr hr, he⟩⟩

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

/-- An aggregate gives an uncovered fact over one population where it does over another that agrees with it on the
uncovered facts it folds. -/
theorem aggregate_uncovered {a : Agg.ARule} (ha : a.Sym) {A C : Fact → Prop}
    (spread : Spreads A C a.jr.legs fun σ => ∀ v, C (a.head, a.place (groupOf a σ) v))
    {P Q : List Fact} (hP : ∀ f ∈ P, A f) (hQ : ∀ f ∈ Q, A f)
    (same : ∀ l ∈ a.jr.legs, ∀ f, f.1 = l.ft → ¬C f → (f ∈ P ↔ f ∈ Q))
    {f : Fact} (hf : f ∈ a.derive P) (hc : ¬C f) : f ∈ a.derive Q := by
  obtain ⟨k, hk, he⟩ := Agg.mem_derive.mp hf
  obtain ⟨v, rfl⟩ := Agg.facts_place he
  have none' : ∀ row : List String, row.take a.nkey = k → ∀ σ, (a.jr.head, row) = says a.jr σ →
      ¬∀ v, C (a.head, a.place (groupOf a σ) v) := by
    intro row hr σ hs h
    have : row = a.jr.out.map (ev σ) := congrArg Prod.snd hs
    have hv := h v
    rw [groupOf, ← this, hr] at hv
    exact hc hv
  have rows : ∀ row : List String, row.take a.nkey = k → (row ∈ a.rows P ↔ row ∈ a.rows Q) := fun row hr => by
    rw [mem_rows, mem_rows]
    exact ⟨fun h => derive_uncovered spread hP hQ (fun l hl _ g hg he hc => (same l hl g he hc).mp hg)
        (fun l hl _ g hg he hc => (same l hl g he hc).mpr hg) h (none' row hr),
      fun h => derive_uncovered spread hQ hP (fun l hl _ g hg he hc => (same l hl g he hc).mpr hg)
        (fun l hl _ g hg he hc => (same l hl g he hc).mp hg) h (none' row hr)⟩
  obtain ⟨h1, h2⟩ := group_same ha rfl rfl rfl rfl rows
  exact Agg.mem_derive.mpr ⟨k, h2.mp hk, (h1 _).mp he⟩

/-- An aggregate limited to the groups asked for. -/
structure Narrow (Asks : List Fact → Prop) (U : Fact → Prop) (a b : Agg.ARule) : Prop where
  head : b.head = a.head
  nkey : b.nkey = a.nkey
  pos : b.pos = a.pos
  op : b.op = a.op
  rows : ∀ s, Asks s → ∀ row : List String, row ∈ b.rows s ↔
    row ∈ a.rows s ∧ ∃ v, U (a.head, a.place (row.take a.nkey) v)

/-- Over the loaded facts a limited aggregate gives each fact asked for exactly where the aggregate does over the whole
population, and no other. -/
theorem aggregate_asked {a b : Agg.ARule} (ha : a.Sym) {Asks : List Fact → Prop} {A O C U L : Fact → Prop}
    (narrow : Narrow Asks U a b) (silent : ∀ σ v w, U (a.head, a.place (groupOf a σ) v) → U (a.head, a.place (groupOf a σ) w))
    {X Y : List Fact} (asks : Asks X) (hY : ∀ f ∈ Y, A f) (changed : ∀ f, A f → O f ∨ C f)
    (support : Supported A O L a.jr.legs fun σ => ∃ v, U (a.head, a.place (groupOf a σ) v))
    (sound : ∀ f ∈ X, f ∈ Y ∨ ∀ l ∈ a.jr.legs, l.ft ≠ f.1) (complete : ∀ f ∈ Y, C f ∨ L f → f ∈ X) (f : Fact) :
    f ∈ b.derive X ↔ f ∈ a.derive Y ∧ U f := by
  have held : ∀ g, A g → (O g → L g) → C g ∨ L g := fun g ha h => (changed g ha).elim (fun o => .inr (h o)) .inl
  have rows : ∀ k v, U (a.head, a.place k v) → ∀ row : List String, row.take a.nkey = k →
      (row ∈ b.rows X ↔ row ∈ a.rows Y) := by
    intro k v hu row hr
    rw [narrow.rows X asks row, mem_rows, mem_rows]
    have key : ∀ σ, (a.jr.head, row) = says a.jr σ → ∃ v, U (a.head, a.place (groupOf a σ) v) := fun σ hs => by
      have : row = a.jr.out.map (ev σ) := congrArg Prod.snd hs
      exact ⟨v, by rw [groupOf, ← this, hr]; exact hu⟩
    constructor
    · rintro ⟨h, _⟩
      obtain ⟨σ, hs, live, replay⟩ := derived h
      have read : ∀ l ∈ a.jr.legs, ∀ g ∈ X, g.1 = l.ft → g ∈ Y := fun l hl g hg he =>
        (sound g hg).resolve_right fun h => h l hl he.symm
      have liveY : Live σ a.jr.legs (· ∈ Y) := fun l hl hn => read l hl _ (live l hl hn) rfl
      have liveA : Live σ a.jr.legs A := fun l hl hn => hY _ (liveY l hl hn)
      exact replay Y liveY fun before l post eq hn g seen hg =>
        complete g hg (held g (hY g hg) (support σ liveA (key σ hs) before l post eq g seen))
    · intro h
      obtain ⟨σ, hs, live, replay⟩ := derived h
      have liveA : Live σ a.jr.legs A := fun l hl hn => hY _ (live l hl hn)
      refine ⟨replay X (fun l hl hn => ?_) (fun before l post eq hn g seen hg => ?_), v, hr ▸ hu⟩
      · obtain ⟨before, post, eq⟩ := mem_split hl
        have hg := live l hl hn
        exact complete _ hg (held _ (hY _ hg) (support σ liveA (key σ hs) before l post eq _ (sees_rowOf before σ hn)))
      · exact (sound g hg).resolve_right fun h => h l (by simp [eq]) seen.ft.symm
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := Agg.mem_derive.mp h
    obtain ⟨v, hv⟩ := Agg.facts_place he
    rw [narrow.head, Agg.ARule.place, narrow.pos] at hv
    change f = (a.head, a.place k v) at hv
    obtain ⟨row, hr, ht⟩ : ∃ row ∈ b.rows X, row.take a.nkey = k := by
      simpa [Agg.ARule.keys, mem_ddS, narrow.nkey] using hk
    obtain ⟨hr, w, hw⟩ := (narrow.rows X asks row).mp hr
    obtain ⟨σ, hs, -⟩ := derived (mem_rows.mp hr)
    have hg : groupOf a σ = k := by rw [groupOf, ← show row = a.jr.out.map (ev σ) from congrArg Prod.snd hs, ht]
    have hu : U (a.head, a.place k v) := hg ▸ silent σ w v (hg ▸ ht ▸ hw)
    obtain ⟨h1, h2⟩ := group_same ha narrow.head narrow.nkey narrow.pos narrow.op (rows k v hu)
    exact ⟨Agg.mem_derive.mpr ⟨k, h2.mp hk, (h1 _).mp he⟩, hv ▸ hu⟩
  · rintro ⟨h, hu⟩
    obtain ⟨k, hk, he⟩ := Agg.mem_derive.mp h
    obtain ⟨v, rfl⟩ := Agg.facts_place he
    obtain ⟨h1, h2⟩ := group_same ha narrow.head narrow.nkey narrow.pos narrow.op (rows k v hu)
    exact Agg.mem_derive.mpr ⟨k, h2.mpr hk, (h1 _).mpr he⟩

/-! ## The whole model -/

abbrev Stratum := List JRule × List Agg.ARule

def Heads (ps : List Stratum) (k : String) : Prop :=
  ∃ p ∈ ps, (∃ r ∈ p.1, k = r.head) ∨ ∃ a ∈ p.2, k = a.head

/-- Every rule and aggregate of the strata carries what covers a fact it sees to what it concludes. -/
def AllSpread (A C : Fact → Prop) (ps : List Stratum) : Prop :=
  ∀ p ∈ ps, (∀ r ∈ p.1, Spreads A C r.legs fun σ => C (says r σ)) ∧
    ∀ a ∈ p.2, a.Sym ∧ Spreads A C a.jr.legs fun σ => ∀ v, C (a.head, a.place (groupOf a σ) v)

private theorem fixed_of {Rk : List JRule} {Ak : List Agg.ARule}
    (h : ∀ r ∈ Rk, ∀ l ∈ r.legs, l.neg = true → (∀ r' ∈ Rk, r'.head ≠ l.ft) ∧ ∀ a ∈ Ak, a.head ≠ l.ft) :
    DeniedFixed Rk := fun r hr l hl hn r' hr' => (h r hr l hl hn).1 r' hr'

private theorem mem_aggStep {Ak : List Agg.ARule} {P : List Fact} {f : Fact} :
    f ∈ aggStep Ak P ↔ f ∈ P ∨ ∃ a ∈ Ak, f ∈ a.derive P := by
  simp [aggStep, List.mem_flatMap]

/-- A stratum's rules and aggregates limited to what is asked for. -/
structure Narrowed (Asks : List Fact → Prop) (U : Fact → Prop) (p d : Stratum) : Prop where
  rules : Limits Asks U p.1 d.1
  sound : ∀ b ∈ d.2, ∃ a ∈ p.2, Narrow Asks U a b
  complete : ∀ a ∈ p.2, ∀ k v, U (a.head, a.place k v) → ∃ b ∈ d.2, Narrow Asks U a b

/-- A closure from a population that agrees with another on the uncovered facts holds only facts the other's does and
covered ones. -/
theorem close_within {R : List JRule} (fixed : DeniedFixed R) {O C : Fact → Prop} {P Q : List Fact}
    (hP : ∀ f ∈ closeSpec R P, O f) (spread : ∀ r ∈ R, Spreads (fun f => O f ∨ C f) C r.legs fun σ => C (says r σ))
    (same : ∀ f, ¬C f → (f ∈ P ↔ f ∈ Q)) : ∀ f ∈ closeSpec R Q, O f ∨ C f := by
  have least := close_least R P
  have all : ∀ f ∈ closeSpec R Q, f ∈ closeSpec R P ∨ C f := by
    apply closing
    · intro f hf
      by_cases hc : C f
      · exact .inr hc
      · exact .inl (least.1 f ((same f hc).mpr hf))
    intro s start _ ih r hr f hf
    by_cases hc : C f
    · exact .inr hc
    refine .inl (least.2.1 f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩)))
    refine derive_uncovered (spread r hr) (fun g hg => (ih g hg).imp_left (hP g)) (fun g hg => .inl (hP g hg))
      (fun _ _ _ g hg _ hc => (ih g hg).resolve_right hc) ?_ hf (fun σ he => he ▸ hc)
    intro l hl hn g hg he hc
    obtain ⟨k, v⟩ := g
    obtain rfl : k = l.ft := he
    exact start _ ((same _ hc).mp (least.2.2.2 fixed r hr l hl hn v hg))
  exact fun f hf => (all f hf).imp_left (hP f)

/-- The same across the strata: every fact of the later model is one of the earlier's or covered. -/
theorem model_within {O C : Fact → Prop} : ∀ (ps : List Stratum) (P Q : List Fact), StrataAOK ps →
    (∀ f ∈ closeStrataA ps P, O f) → AllSpread (fun f => O f ∨ C f) C ps → (∀ f, ¬C f → (f ∈ P ↔ f ∈ Q)) →
    ∀ f ∈ closeStrataA ps Q, O f ∨ C f
  | [], _, _, _, hP, _, same, f, hf => by
    by_cases hc : C f
    · exact .inr hc
    · exact .inl (hP f ((same f hc).mpr hf))
  | (Rk, Ak) :: rest, P, Q, ⟨_, _, hden, hok⟩, hP, spread, same, f, hf => by
    have here := spread _ List.mem_cons_self
    have hP0 : ∀ f ∈ P, O f ∨ C f := fun f hf => .inl (hP f (sub_closeStrataA ((Rk, Ak) :: rest) _ f hf))
    have hQ0 : ∀ f ∈ Q, O f ∨ C f := fun f hf => by
      by_cases hc : C f
      · exact .inr hc
      · exact hP0 f ((same f hc).mpr hf)
    have step : ∀ f, ¬C f → (f ∈ aggStep Ak P ↔ f ∈ aggStep Ak Q) := by
      intro f hc
      rw [mem_aggStep, mem_aggStep]
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · exact .inl ((same f hc).mp h)
        · exact .inr ⟨a, ha, aggregate_uncovered (here.2 a ha).1 (here.2 a ha).2 hP0 hQ0
            (fun _ _ g _ hc => same g hc) h hc⟩
      · rintro (h | ⟨a, ha, h⟩)
        · exact .inl ((same f hc).mpr h)
        · exact .inr ⟨a, ha, aggregate_uncovered (here.2 a ha).1 (here.2 a ha).2 hQ0 hP0
            (fun _ _ g _ hc => (same g hc).symm) h hc⟩
    have hP' : ∀ f ∈ closeSpec Rk (aggStep Ak P), O f := fun f hf => hP f (sub_closeStrataA rest _ f hf)
    have hQ' := close_within (fixed_of hden) hP' here.1 step
    exact model_within rest _ _ hok hP (fun p hp => spread p (List.mem_cons_of_mem _ hp))
      (close_uncovered (fixed_of hden) (fun f hf => .inl (hP' f hf)) hQ' here.1 step) f hf

/-- Two lists matched one for one. -/
inductive Matched {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Matched R [] []
  | cons {a b as bs} : R a b → Matched R as bs → Matched R (a :: as) (b :: bs)

/-- What is asked for, covered and loaded, of a model O and the facts it reads. -/
structure Asked (Asks : List Fact → Prop) (O C U L : Fact → Prop) (ps : List Stratum) : Prop where
  own : ∀ f, U f → O f → L f
  old : ∀ f, L f → O f
  covers : ∀ f, C f → Heads ps f.1 → U f
  silent : ∀ p ∈ ps, ∀ a ∈ p.2, ∀ σ v w, U (a.head, a.place (groupOf a σ) v) → U (a.head, a.place (groupOf a σ) w)
  kept : ∀ s t, Asks s → (∀ f ∈ t, f ∈ s ∨ Heads ps f.1) → Sub s t → Asks t

/-- Every stored fact a rule or an aggregate sees in giving what is asked for is loaded. -/
def AllSupported (A O U L : Fact → Prop) (ps : List Stratum) : Prop :=
  ∀ p ∈ ps, (∀ r ∈ p.1, Supported A O L r.legs fun σ => U (says r σ)) ∧
    ∀ a ∈ p.2, Supported A O L a.jr.legs fun σ => ∃ v, U (a.head, a.place (groupOf a σ) v)

/-- The slice a stratum starts from: what the strata before it give, beside the stored facts of the later ones that
are not asked for and what is said of no fact type at all (`N`). -/
structure Slice (O C U L N : Fact → Prop) (ps : List Stratum) (Q X : List Fact) : Prop where
  sound : ∀ f ∈ X, f ∈ Q ∨ (O f ∧ ¬U f ∧ Heads ps f.1) ∨ N f
  complete : ∀ f ∈ Q, U f ∨ C f ∨ L f → f ∈ X
  stay : ∀ f, L f → ¬U f → ¬C f → f ∈ X

theorem model_asked {Asks : List Fact → Prop} {A O C U L N : Fact → Prop} (changed : ∀ f, A f → O f ∨ C f) :
    ∀ (ps ds : List Stratum) (P Q X : List Fact), Matched (Narrowed Asks U) ps ds → StrataAOK ps →
      (∀ f, O f ↔ f ∈ closeStrataA ps P) → (∀ f ∈ closeStrataA ps P, A f) → (∀ f ∈ closeStrataA ps Q, A f) →
      (∀ f, ¬C f → (f ∈ P ↔ f ∈ Q)) → AllSpread A C ps → AllSupported A O U L ps → Asked Asks O C U L ps →
      (∀ p ∈ ps, (∀ r ∈ p.1, ∀ l ∈ r.legs, ∀ f, N f → l.ft ≠ f.1) ∧
        ∀ a ∈ p.2, ∀ l ∈ a.jr.legs, ∀ f, N f → l.ft ≠ f.1) →
      Asks X → Slice O C U L N ps Q X →
      (∀ f ∈ closeStrataA ds X, f ∈ closeStrataA ps Q ∨ N f) ∧
        ∀ f ∈ closeStrataA ps Q, U f ∨ C f ∨ L f → f ∈ closeStrataA ds X
  | [], _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, slice =>
    ⟨fun f hf => (slice.sound f hf).imp_right fun h => h.resolve_left fun h => by simp [Heads] at h,
      slice.complete⟩
  | (Rk, Ak) :: rest, (Dk, Bk) :: ds, P, Q, X, .cons narrowed tail, ⟨hread, haread, hden, hok⟩, hO, hP, hQ, same,
      spread, support, asked, apart, asks, slice => by
    have fixed := fixed_of hden
    have here := spread _ List.mem_cons_self
    have supp := support _ List.mem_cons_self
    have away := apart _ List.mem_cons_self
    let P' := closeSpec Rk (aggStep Ak P)
    let Q' := closeSpec Rk (aggStep Ak Q)
    have hP' : ∀ f ∈ P', A f := fun f hf => hP f (sub_closeStrataA rest _ f hf)
    have hQ' : ∀ f ∈ Q', A f := fun f hf => hQ f (sub_closeStrataA rest _ f hf)
    have hQ0 : ∀ f ∈ Q, A f := fun f hf => hQ f (sub_closeStrataA ((Rk, Ak) :: rest) _ f hf)
    have hP0 : ∀ f ∈ P, A f := fun f hf => hP f (sub_closeStrataA ((Rk, Ak) :: rest) _ f hf)
    have stepSame : ∀ f, ¬C f → (f ∈ aggStep Ak P ↔ f ∈ aggStep Ak Q) := by
      intro f hc
      rw [mem_aggStep, mem_aggStep]
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · exact .inl ((same f hc).mp h)
        · exact .inr ⟨a, ha, aggregate_uncovered (here.2 a ha).1 (here.2 a ha).2 hP0 hQ0
            (fun _ _ g _ hc => same g hc) h hc⟩
      · rintro (h | ⟨a, ha, h⟩)
        · exact .inl ((same f hc).mpr h)
        · exact .inr ⟨a, ha, aggregate_uncovered (here.2 a ha).1 (here.2 a ha).2 hQ0 hP0
            (fun _ _ g _ hc => (same g hc).symm) h hc⟩
    have same' : ∀ f, ¬C f → (f ∈ P' ↔ f ∈ Q') := close_uncovered fixed hP' hQ' here.1 stepSame
    have uncovered : ∀ f, ¬U f → Heads ((Rk, Ak) :: rest) f.1 → ¬C f := fun f hu hh hc => hu (asked.covers f hc hh)
    -- a stored fact no later stratum gives is there once this one is closed
    have settled : ∀ f, O f → ¬C f → ¬Heads rest f.1 → f ∈ Q' := by
      intro f ho hc hh
      refine (same' f hc).mp ?_
      have h := (hO f).mp ho
      have : ofType (closeStrataA rest P') f.1 = ofType P' f.1 := ofType_closeStrataA rest _ fun p hp =>
        ⟨fun r hr he => hh ⟨p, hp, .inl ⟨r, hr, he.symm⟩⟩, fun a ha he => hh ⟨p, hp, .inr ⟨a, ha, he.symm⟩⟩⟩
      obtain ⟨k, v⟩ := f
      exact mem_ofType.mp (this ▸ mem_ofType.mpr h)
    have later : ∀ l ∈ Rk.flatMap (·.legs) ++ Ak.flatMap (·.jr.legs), ¬Heads rest l.ft := by
      rintro l hl ⟨p, hp, ⟨r, hr, he⟩ | ⟨a, ha, he⟩⟩
      · exact (hread l hl p hp).1 r hr he.symm
      · exact (hread l hl p hp).2 a ha he.symm
    have ruleLeg : ∀ r ∈ Rk, ∀ l ∈ r.legs, l ∈ Rk.flatMap (·.legs) ++ Ak.flatMap (·.jr.legs) := fun r hr l hl =>
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)
    have aggLeg : ∀ a ∈ Ak, ∀ l ∈ a.jr.legs, l ∈ Rk.flatMap (·.legs) ++ Ak.flatMap (·.jr.legs) := fun a ha l hl =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hl⟩)
    -- the aggregates over the slice
    have aggs : ∀ a ∈ Ak, ∀ b, Narrow Asks U a b → ∀ f, f ∈ b.derive X ↔ f ∈ a.derive Q ∧ U f := by
      intro a ha b nb f
      refine aggregate_asked (here.2 a ha).1 nb (asked.silent _ List.mem_cons_self a ha) asks hQ0 changed
        (supp.2 a ha) ?_ (fun g hg h => slice.complete g hg (.inr h)) f
      intro g hg
      rcases slice.sound g hg with h | ⟨_, _, hh⟩ | h
      · exact .inl h
      · refine .inr fun l hl he => ?_
        obtain ⟨p, hp, hh⟩ := hh
        rcases List.mem_cons.mp hp with rfl | hp
        · rcases hh with ⟨r, hr, e⟩ | ⟨a', ha', e⟩
          · exact (haread a ha l hl).1 r hr (e.symm.trans he.symm)
          · exact (haread a ha l hl).2 a' ha' (e.symm.trans he.symm)
        · exact later l (aggLeg a ha l hl) ⟨p, hp, he ▸ hh⟩
      · exact .inr fun l hl => away.2 a ha l hl g h
    have asks' : Asks (aggStep Bk X) := asked.kept X _ asks (fun f hf => by
      rcases mem_aggStep.mp hf with h | ⟨b, hb, h⟩
      · exact .inl h
      · obtain ⟨a, ha, nb⟩ := narrowed.sound b hb
        exact .inr ⟨_, List.mem_cons_self, .inr ⟨a, ha, (Agg.derive_head h).trans nb.head⟩⟩)
      fun f hf => mem_aggStep.mpr (.inl hf)
    have stays : ∀ f, L f → ¬U f → ¬C f → f ∈ aggStep Bk X := fun f hl hu hc =>
      mem_aggStep.mpr (.inl (slice.stay f hl hu hc))
    have base : ∀ f ∈ aggStep Ak Q, C f ∨ L f → f ∈ aggStep Bk X := by
      intro f hf h
      rcases mem_aggStep.mp hf with hf | ⟨a, ha, hf⟩
      · exact mem_aggStep.mpr (.inl (slice.complete f hf (.inr h)))
      · have hh : Heads ((Rk, Ak) :: rest) f.1 :=
          ⟨_, List.mem_cons_self, .inr ⟨a, ha, Agg.derive_head hf⟩⟩
        by_cases hu : U f
        · obtain ⟨k, _, he⟩ := Agg.mem_derive.mp hf
          obtain ⟨v, rfl⟩ := Agg.facts_place he
          obtain ⟨b, hb, nb⟩ := narrowed.complete a ha k v hu
          exact mem_aggStep.mpr (.inr ⟨b, hb, (aggs a ha b nb _).mpr ⟨hf, hu⟩⟩)
        · exact stays f (h.resolve_left (uncovered f hu hh)) hu (uncovered f hu hh)
    have loaded : Loaded O C U L Rk (aggStep Ak Q) Q' (aggStep Bk X) := {
      own := asked.own
      covers := fun f hc ⟨r, hr, he⟩ => asked.covers f hc ⟨_, List.mem_cons_self, .inl ⟨r, hr, he⟩⟩
      base := base
      sound := by
        intro f hf
        have start := (close_least Rk (aggStep Ak Q)).1
        rcases mem_aggStep.mp hf with hf | ⟨b, hb, hf⟩
        · rcases slice.sound f hf with h | ⟨ho, hu, hh⟩ | h
          · exact .inl (start f (mem_aggStep.mpr (.inl h)))
          · by_cases hr : Heads rest f.1
            · exact .inr fun r hr' l hl he => later l (ruleLeg r hr' l hl) (he ▸ hr)
            · exact .inl (settled f ho (uncovered f hu hh) hr)
          · exact .inr fun r hr l hl => away.1 r hr l hl f h
        · obtain ⟨a, ha, nb⟩ := narrowed.sound b hb
          exact .inl (start f (mem_aggStep.mpr (.inr ⟨a, ha, ((aggs a ha b nb f).mp hf).1⟩)))
      stable := by
        intro f hf hu h
        rcases closeN_heads Rk _ _ f hf with hb | ⟨r, hr, he⟩
        · exact base f hb h
        · have hc := uncovered f hu ⟨_, List.mem_cons_self, .inl ⟨r, hr, he⟩⟩
          exact stays f (h.resolve_left hc) hu hc }
    have closed := close_asked fixed narrowed.rules asks' hQ' changed supp.1 loaded
    have least := close_least Dk (aggStep Bk X)
    have asks'' : Asks (closeSpec Dk (aggStep Bk X)) := narrowed.rules.kept _ _ asks' (fun f hf => by
      rcases closeN_heads Dk _ _ f hf with h | ⟨r', hr', he⟩
      · exact .inl h
      · obtain ⟨r, hr, h⟩ := narrowed.rules.heads r' hr'
        exact .inr ⟨r, hr, he.trans h⟩) least.1
    refine model_asked changed rest ds P' Q' _ tail hok hO hP hQ same'
      (fun p hp => spread p (List.mem_cons_of_mem _ hp)) (fun p hp => support p (List.mem_cons_of_mem _ hp))
      { own := asked.own
        old := asked.old
        covers := fun f hc ⟨p, hp, h⟩ => asked.covers f hc ⟨p, List.mem_cons_of_mem _ hp, h⟩
        silent := fun p hp => asked.silent p (List.mem_cons_of_mem _ hp)
        kept := fun s t hs h => asked.kept s t hs fun f hf => (h f hf).imp_right fun ⟨p, hp, h⟩ =>
          ⟨p, List.mem_cons_of_mem _ hp, h⟩ }
      (fun p hp => apart p (List.mem_cons_of_mem _ hp)) asks''
      { sound := ?_
        complete := closed.2
        stay := fun f hl hu hc => least.1 f (stays f hl hu hc) }
    intro f hf
    rcases closed.1 f hf with h | ⟨hb, _⟩
    · exact .inl h
    · rcases mem_aggStep.mp hb with hb | ⟨b, hb, h⟩
      · rcases slice.sound f hb with h | ⟨ho, hu, hh⟩ | h
        · exact .inl ((close_least Rk _).1 f (mem_aggStep.mpr (.inl h)))
        · by_cases hr : Heads rest f.1
          · exact .inr (.inl ⟨ho, hu, hr⟩)
          · exact .inl (settled f ho (uncovered f hu hh) hr)
        · exact .inr (.inr h)
      · obtain ⟨a, ha, nb⟩ := narrowed.sound b hb
        exact .inl ((close_least Rk _).1 f (mem_aggStep.mpr (.inr ⟨a, ha, ((aggs a ha b nb f).mp h).1⟩)))

end Core.Reach
