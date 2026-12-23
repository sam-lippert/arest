import LambdaHost.Core.DefaultForms

/-! # What a served store holds, and a write judged from what it adds

A served store holds the model of what was entered, an entered value taking the place of the default a rule gives
(Stands). DeltaExact states the four things a store is served by: the model as lambda's evaluator closes it, what was
entered as it is asked of a store that keeps no record of it, that closing what is asked gives the model again, and a
write judged from what it adds.

The closing of a write adds only facts of the fact types the write changes (closing_changed), so the judged write reads
each uniqueness constraint over one of them (guard_closing). Where it lists no violation of a key of a fact type with a
default, the store and what the write adds hold that key (keysHold_write), which is all write_exact asks. -/
namespace Core
open Finiteness Mu Algebra

/-! ### What the closing of a write adds -/

/-- The fact types a write changes are closed under the rules. -/
theorem chClosed_chU (S : CSchema) (F : List String) : ChClosed S (chU S F) := fun r hr h => by
  obtain ⟨g, hg, hm, hsg⟩ := saysIn_chU hr h
  exact chOf_sub_chU hg hm _ ((chOf_ok S g).2 r hr hsg)

/-- Each fact the closing of a write ends with is of a fact type the write changes. -/
theorem closing_changed (S : CSchema) (B I : List Fact) :
    ∀ f ∈ closeStrataT (rulesA S) B I, f.1 ∈ chU S (I.map (·.1)) :=
  closeStrataT_all (p := fun f => f.1 ∈ chU S (I.map (·.1))) (rulesA S) B I
    (fun _ hk r hr l hl _ hv f hf _ => by
      rw [hf]
      exact chClosed_chU S _ r (rule_of_rulesA hk hr) ⟨l, (List.mem_filter.mp hl).1, saidOf_said l hl, hv⟩)
    fun _ hf => List.mem_append_left _ (List.mem_map_of_mem hf)

/-- So the judged write reads each uniqueness constraint of a fact type the closing ends with a fact of. -/
theorem guard_closing {S : CSchema} {B I : List Fact} {u : String × List Nat} (hu : u ∈ S.ucs) {f : Fact}
    (hf : f ∈ closeStrataT (rulesA S) B I) (h : f.1 = u.1) : guardOf S I [u.1] = true := by
  have hr : [u.1] ∈ S.readLists := by
    simp only [CSchema.readLists, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨u, hu, rfl⟩)))
  have ht : touch (chU S (I.map (·.1))) [u.1] = true :=
    touch_iff.mpr ⟨u.1, List.mem_singleton_self _, h ▸ closing_changed S B I f hf⟩
  rw [touch_chU S _ hr, List.any_map] at ht
  exact ht

/-- And each is an entry: under no name a mark closes under, one of a fact type with a default holding a value for each
role. -/
theorem entries_closing {S : CSchema} {D : List Dflt} (hf : Fresh S D) {B I : List Fact} (hI : Entries D I) :
    Entries D (closeStrataT (rulesA S) B I) :=
  closeStrataT_all (p := fun f => ∀ d ∈ D, f.1 ≠ d.mark ∧ (f.1 = d.ft → f.2.length = d.n)) (rulesA S) B I
    (fun _ hk r hr _ _ _ _ _ h1 h2 d hd =>
      ⟨h1 ▸ (hf.free d hd r (rule_lv (rule_of_rulesA hk hr))).1, fun he =>
        h2.trans (hf.arity d hd r (rule_of_rulesA hk hr) (h1 ▸ he))⟩) hI

/-- **The keys of the defaults, read off the verdict.** Where a store holds them and the judged write lists no violation
of one, the store and what the write adds hold them. -/
theorem keysHold_write {S : CSchema} {D : List Dflt} {B I : List Fact}
    (hD : ∀ d ∈ D, ∀ K ∈ d.keys, (d.ft, K) ∈ S.ucs ∧ ∀ i ∈ K, i < d.n)
    (hE : Entries D (B ++ closeStrataT (rulesA S) B I)) (hB : KeysHold D B)
    (h : ∀ d ∈ D, ∀ K ∈ d.keys,
      onlyIf (guardOf S I [d.ft]) (ucDSpec B (closeStrataT (rulesA S) B I) d.ft K) = []) :
    KeysHold D (B ++ closeStrataT (rulesA S) B I) := by
  intro d hd K hK f hf g hg hfd hgd hag
  obtain ⟨k, x⟩ := f
  obtain ⟨k', y⟩ := g
  obtain rfl : k = d.ft := hfd
  obtain rfl : k' = d.ft := hgd
  apply Classical.byContradiction
  intro hne
  obtain ⟨hu, hlt⟩ := hD d hd K hK
  have ho : offends K (x, y) = true := by
    simp only [offends, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq]
    refine ⟨fun he => hne (by rw [he]), fun i hi => ⟨?_, agreeB_iff.mp hag i hi⟩⟩
    have hx : i < x.length := (((hE _ hf d hd).2 rfl).symm ▸ hlt i hi)
    simp [hx]
  have hnB : ¬ ((d.ft, x) ∈ B ∧ (d.ft, y) ∈ B) := fun hb => hne (hB d hd K hK _ hb.1 _ hb.2 rfl rfl hag)
  have hgu : guardOf S I [d.ft] = true := by
    by_cases hxB : (d.ft, x) ∈ B
    · exact guard_closing hu ((List.mem_append.mp hg).resolve_left fun hyB => hnB ⟨hxB, hyB⟩) rfl
    · exact guard_closing hu ((List.mem_append.mp hf).resolve_left hxB) rfl
  have hm := (ucDSpec_mem B (closeStrataT (rulesA S) B I) d.ft K x y).mpr
    ⟨mem_ucSpec.mpr ⟨mem_ofType.mpr hf, mem_ofType.mpr hg, ho⟩, fun hb => by
      obtain ⟨h1, h2, -⟩ := mem_ucSpec.mp hb
      exact hnB ⟨mem_ofType.mp h1, mem_ofType.mp h2⟩⟩
  have he := h d hd K hK
  rw [hgu, onlyIf, ucDSpec] at he
  simp only [↓reduceIte, List.map_eq_nil_iff] at he
  rw [he] at hm
  exact absurd hm List.not_mem_nil

/-! ### The same facts, in any order -/

/-- What stands over entered facts stands over the same facts in another order. -/
theorem stands_input {S : CSchema} {D : List Dflt} {P Q M : List Fact} (h : Same P Q) (hM : Stands S D P M) :
    Stands S D Q M := by
  have hold : ∀ {A B : List Fact}, Same A B → ∀ f, Holds D A f → Holds D B f :=
    fun hs _ ⟨d, hd, he, K, hK, g, hg, hr⟩ => ⟨d, hd, he, K, hK, g, (hs g).mp hg, hr⟩
  refine ⟨fun f hf => hM.base f ((h f).mpr hf), fun r hr f hf => (hM.rules r hr f hf).imp id (hold h f), hM.aggs,
    fun f hm => ?_⟩
  induction hM.least f hm with
  | entered hf => exact .entered ((h _).mp hf)
  | rule Q' hr _ hQM hn hd hh ih =>
    exact .rule Q' hr (fun q hq => ih q hq (hQM q hq)) hQM hn hd fun hq => hh (hold (same_symm h) _ hq)
  | agg ha hd => exact .agg ha hd

/-- The same entered facts have the same model. -/
theorem defaultModel_same {S : CSchema} {D : List Dflt} (hs : Stratified S.lv) (hsym : ∀ a ∈ S.aggs, a.Sym)
    (hf : Fresh S D) {P Q : List Fact} (hP : Entries D P) (h : Same P Q) :
    Same (defaultModel S D P) (defaultModel S D Q) :=
  have hms := stratified_marked hf hs
  stands_unique hs hsym (stands_input h (defaultModel_stands hf hP hms))
    (defaultModel_stands hf (fun f hq => hP f ((h f).mpr hq)) hms)

/-- What was entered is read back the same from the same facts. -/
theorem readBack_same {S : CSchema} {D : List Dflt} {I : List String} {M N : List Fact} (h : Same M N) :
    Same (readBack S D I M) (readBack S D I N) := fun f => by
  have hg : ∀ g, g ∈ given S M ↔ g ∈ given S N := fun g => by
    simp only [mem_given]
    exact exists_congr fun r => and_congr_right fun _ => derive_same h r g
  have hi : isDefault S D M f = isDefault S D N f := by
    rw [Bool.eq_iff_iff, isDefault_iff, isDefault_iff]
    simp only [hg]
  rw [mem_readBack, mem_readBack, h f, hi]

/-! ### What was entered, as a compile carries it -/

/-- A store's facts of the fact types that take input and have no default, and what is asked of those that have one. -/
def enteredSpec (S : CSchema) (P : List (String × Nat)) (D : List Dflt) (M : List Fact) : List Fact :=
  (M.filter fun f => (P.map (·.1)).contains f.1 && !hasDefault D f.1) ++ askedSpec S D (D.map (·.ft)) M

/-- It is what was entered, read back. -/
theorem enteredSpec_same {S : CSchema} {P : List (String × Nat)} {D : List Dflt} {M : List Fact} (h : Defaulted S P D)
    (hE : Entries D M) (hu : Unasked D M) : Same (enteredSpec S P D M) (readBack S D (P.map (·.1)) M) := fun f => by
  rw [enteredSpec, List.mem_append, mem_askedSpec h.fresh h.askable hE hu, mem_readBack, List.mem_filter]
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true']
  constructor
  · rintro (⟨hM, hI, hn⟩ | ⟨hM, hT, -, hn⟩)
    · refine ⟨hM, hI, Bool.eq_false_iff.mpr fun hi => ?_⟩
      obtain ⟨d, hd, he, -⟩ := isDefault_iff.mp hi
      have : hasDefault D f.1 = true := List.any_eq_true.mpr ⟨d, hd, by simp [he]⟩
      rw [hn] at this
      cases this
    · obtain ⟨d, hd, he⟩ := List.mem_map.mp hT
      exact ⟨hM, he ▸ List.mem_map_of_mem (f := Prod.fst) (h.keyed d hd).1, hn⟩
  · rintro ⟨hM, hI, hn⟩
    cases hd : hasDefault D f.1
    · exact Or.inl ⟨hM, hI, rfl⟩
    · obtain ⟨d, hd', he⟩ := List.any_eq_true.mp hd
      exact Or.inr ⟨hM, List.mem_map.mpr ⟨d, hd', by simpa using he⟩, rfl, hn⟩

/-! ### The statement -/

/-- Beside the paper's results: what a served store holds, and a write judged from what it adds.

Lambda's evaluator answers placedJV over ⟨table, input⟩ as placedJSpec says, over any table: a fact that fits no place
the store keeps is refused before anything reads it; otherwise the strata of the schema's levels, its aggregates among
them (rulesA), are closed from the input over the table, the write is committed or refused by the violations the
constraints add (commitDSpec), and two checks read what the closing adds: the facts of the table that a rule stops
deriving where a denied leg reads what the write adds that the table lacks (killsSpec), and the facts the write adds
that the table lacks of a fact type an aggregate reads (newOfSpec).

A fact type that a rule derives and a place takes as input has a default, what its rules give (dfltsOf). The evaluator
answers the model of entered facts (defaultModel) wherever each aggregate's fold answers, and what is asked of a store
about the fact types with a default (askedSpec); and a change's facts of such a fact type as the marks they are entered
under (entersF), beside its others (othersF). The model stands over what was entered: it holds each entered fact, a
rule of a fact type with a default gives its value only where no entered fact agrees with it at a key, and it holds
nothing else without a derivation (Stands). Where each aggregate folds a group's values to one answer in any order, as
a count does, it is the one population that does, and it is the schema's own model (modelSpec) where that one keeps
the keys.

Over a table that holds the model of entered facts E and keeps the keys, what the store is asked for beside its other
input gives the same model again, so a store needs no record of what was entered. And where both checks of a write are
empty and it lists no violation of a key of a fact type with a default, the table and what the closing adds are the
model of E and the input, and each constraint's added violations are, member for member, those of that model over the
model of E: the write is judged as closing the model anew would judge it. A check that is not empty names a fact the
closing keeps that closing anew drops, or a fact an aggregate reads that the write adds; a key that breaks may set an
entered value beside the default it takes the place of. -/
def DeltaExact (reg : Reg) (S : CSchema) : Prop :=
  (∀ (P : List (String × Nat)) (L : Tbl) (I : List Fact), PosOn S.mcPos (tblFacts L) →
    Den dedupTable reg (placedJV (fitPlaces S P) S) (stT L I).toV = some (placedJSpec (fitPlaces S P) S L I).toV) ∧
  ∀ (P : List (String × Nat)) (skip : List String), let D := dfltsOf S P skip
    (∀ E, defaultAnswers S D E = true →
      Den dedupTable reg (defaultModelV S D) (popObj E).toV = some (popObj (defaultModel S D E)).toV) ∧
    (∀ T M, Den dedupTable reg (askedV S D) (Obj.q [popObj M, atoms T]).toV = some (popObj (askedSpec S D T M)).toV) ∧
    (∀ I, Den dedupTable reg (entersF D).toV (popObj I).toV =
        some (popObj ((I.filter fun f => hasDefault D f.1).map (mark D))).toV ∧
      Den dedupTable reg (othersF D).toV (popObj I).toV = some (popObj (I.filter fun f => !hasDefault D f.1)).toV) ∧
    ∀ E, (∀ f ∈ E, (f.1, f.2.length) ∈ P) → Stands S D E (defaultModel S D E) ∧
      ((∀ a ∈ S.aggs, a.Sym) →
        (∀ M, Stands S D E M → Same M (defaultModel S D E)) ∧
        (KeysHold D (modelSpec S E) → Same (defaultModel S D E) (modelSpec S E)) ∧
        ∀ L, Same (tblFacts L) (defaultModel S D E) → KeysHold D (tblFacts L) →
          Same (defaultModel S D (enteredSpec S P D (tblFacts L))) (defaultModel S D E) ∧
          ∀ I, (∀ f ∈ I, (f.1, f.2.length) ∈ P) → let A := closeStrataT (rulesA S) (tblFacts L) I
            killsSpec (rulesA S) (tblFacts L) A = [] → newOfSpec (aggReads S) (tblFacts L) A = [] →
            (∀ d ∈ D, ∀ K ∈ d.keys, onlyIf (guardOf S I [d.ft]) (ucDSpec (tblFacts L) A d.ft K) = []) →
            KeysHold D (tblFacts L ++ A) ∧ Same (tblFacts L ++ A) (defaultModel S D (E ++ I)) ∧
            SameLists (newDSpec S (guardOf S I) (tblFacts L) A)
              (newLSpec S (guardOf S I) (defaultModel S D (E ++ I)) (defaultModel S D E)))

theorem deltaExact (reg : Reg) (S : CSchema) (hS : WF S) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hs : Stratified S.lv) : DeltaExact reg S := by
  refine ⟨fun P L I hL => placedJ_mu dedupTable_core (dedupSpec dedupTable_defs) S hS L I (fitPlaces S P) (fitPlaces_hold S P) hL,
    fun P skip => ?_⟩
  have h := dfltsOf_ok hs P skip
  generalize dfltsOf S P skip = D at h
  refine ⟨fun E hA => defaultModelV_den dedupTable_core (dedupSpec dedupTable_defs) hS h.size E hA,
    fun T M => askedV_den dedupTable_core (dedupSpec dedupTable_defs) h.fresh h.askable h.size T M,
    fun I => ⟨bridge_pure dedupTable_core _ (entersF_noDedup D) _ _ (entersF_correct h.size I),
      bridge_pure dedupTable_core _ (othersF_noDedup D) _ _ (othersF_correct h.size I)⟩, fun E hE => ?_⟩
  obtain ⟨he, -⟩ := h.entries hE
  have hst := defaultModel_stands h.fresh he (stratified_marked h.fresh hs)
  refine ⟨hst, fun hsym => ⟨fun M hM => stands_unique hs hsym hM hst,
    fun hk => defaultModel_plain hs hsym h.fresh he hk, fun L hL hk => ?_⟩⟩
  obtain ⟨hme, hmu⟩ := h.model hs hE
  have hLe : Entries D (tblFacts L) := fun f hf => hme f ((hL f).mp hf)
  have hLu : Unasked D (tblFacts L) := fun f hf => hmu f ((hL f).mp hf)
  refine ⟨?_, fun I hI => ?_⟩
  · obtain ⟨hρ, hb⟩ := ranks_of_denying h.ranks
    have hkM : KeysHold D (defaultModel S D E) := fun d hd K hK f hf g hg =>
      hk d hd K hK f ((hL f).mpr hf) g ((hL g).mpr hg)
    have hr := same_trans (enteredSpec_same h hLe hLu) (readBack_same (I := P.map (·.1)) hL)
    exact same_trans (defaultModel_same hs hsym h.fresh
      (fun f hf => hLe f (mem_readBack.mp ((enteredSpec_same h hLe hLu f).mp hf)).1) hr)
      (readBack_exact hs hsym h.fresh he hρ hb hkM fun f hf => List.mem_map_of_mem (f := Prod.fst) (hE f hf))
  · intro A hkill hagg hkeys
    have hIe := (h.entries hI).1
    have hkey : KeysHold D (tblFacts L ++ A) := keysHold_write (fun d hd => (h.keyed d hd).2)
      (fun f hf => (List.mem_append.mp hf).elim (hLe f) (entries_closing h.fresh hIe f)) hk hkeys
    have hsame := write_exact hs hsf hsym h.fresh he hIe hL hkey hkill hagg
    exact ⟨hkey, hsame, sameLists_trans (newDSpec_same S _ _ _) (newLSpec_same S _ hsame hL)⟩

end Core
