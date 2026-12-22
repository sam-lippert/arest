import LambdaHost.Core.Exact

/-! # What stands over what was entered

A model said once, whatever closes it: the one population that holds what was entered, is closed under the rules and the
aggregates, and holds nothing else without a derivation (Stands, stands_unique). The schema's model stands
(modelSpec_stands).

A fact type whose facts are entered or derived has a default: an entered value stands in its place, and what the rules
give fills the place while nothing is entered there. So the definition takes the fact types with a default (Dflt), and
a rule of one yields to an entered fact that agrees with its value at a key (Holds). -/
namespace Core
open Finiteness

/-- A fact type whose rules give its default: its name, the name its entered facts close under, how many roles it has,
and the roles of each of its keys. -/
structure Dflt where
  ft : String
  mark : String
  n : Nat
  keys : List (List Nat)
deriving DecidableEq, Repr

/-- Whether two facts' values agree at the roles K. -/
def agreeB (K : List Nat) (x y : List String) : Bool := K.all fun i => x[i]? == y[i]?

theorem agreeB_iff {K : List Nat} {x y : List String} : agreeB K x y = true ↔ ∀ i ∈ K, x[i]? = y[i]? := by
  simp [agreeB, List.all_eq_true]

theorem agreeB_symm {K : List Nat} {x y : List String} (h : agreeB K x y = true) : agreeB K y x = true :=
  agreeB_iff.mpr fun i hi => (agreeB_iff.mp h i hi).symm

/-- A fact entered holds the place of the fact f: f is of a fact type with a default, and the entered fact is of the
same fact type and agrees with f at one of its keys. -/
def Holds (D : List Dflt) (P : List Fact) (f : Fact) : Prop :=
  ∃ d ∈ D, d.ft = f.1 ∧ ∃ K ∈ d.keys, ∃ g ∈ P, g.1 = d.ft ∧ agreeB K g.2 f.2 = true

/-- A fact with a derivation from the entered facts P over M: entered; or derived by a rule from facts that have one,
its denied legs reading what M holds, where no entered fact holds its place; or derived by an aggregate over M. -/
inductive Founded (S : CSchema) (D : List Dflt) (P M : List Fact) : Fact → Prop
  | entered {f : Fact} (h : f ∈ P) : Founded S D P M f
  | rule {r : Join.JRule} {f : Fact} (Q : List Fact) (hr : r ∈ S.rules) (hQ : ∀ q ∈ Q, Founded S D P M q)
      (hM : Sub Q M) (hn : ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ M → (l.ft, v) ∈ Q)
      (hf : f ∈ Join.derive Q r) (hh : ¬ Holds D P f) : Founded S D P M f
  | agg {a : Agg.ARule} {f : Fact} (ha : a ∈ S.aggs) (hf : f ∈ a.derive M) : Founded S D P M f

/-- M is the model of the entered facts P, a rule of a fact type with a default giving a value only where none is
entered: M holds P; it holds what each rule derives over it, save where an entered fact holds the place; it holds what
each aggregate derives over it; and each of its facts is founded. -/
structure Stands (S : CSchema) (D : List Dflt) (P M : List Fact) : Prop where
  base : Sub P M
  rules : ∀ r ∈ S.rules, ∀ f ∈ Join.derive M r, f ∈ M ∨ Holds D P f
  aggs : ∀ a ∈ S.aggs, Sub (a.derive M) M
  least : ∀ f ∈ M, Founded S D P M f

/-- Ranks of the fact types: a rule's head ranks no lower than what it reads, and above what it denies; an aggregate's
above everything it reads. -/
structure Ranked (S : CSchema) (ρ : String → Nat) : Prop where
  le : ∀ r ∈ S.rules, ∀ l ∈ r.legs, ρ l.ft ≤ ρ r.head
  lt : ∀ r ∈ S.rules, ∀ l ∈ r.legs, l.neg = true → ρ l.ft < ρ r.head
  agg : ∀ a ∈ S.aggs, ∀ l ∈ a.jr.legs, ρ l.ft < ρ a.head

/-- The rank stratified rules give a fact type: one more than its level where a rule derives it, and none where none
does. -/
def rankOf (R : List Join.JRule) (g : String) : Nat := if g ∈ ruleHeads R then lvOf (levels R) g + 1 else 0

/-- A rule's head ranks no lower than what a leg reads, and above it where the leg is denied. -/
theorem rankOf_leg {R : List Join.JRule} (hs : Stratified R) {r : Join.JRule} (hr : r ∈ R) {l : Join.Leg}
    (hl : l ∈ r.legs) : rankOf R l.ft + (if l.neg then 1 else 0) ≤ rankOf R r.head := by
  have hh : r.head ∈ ruleHeads R := List.mem_map_of_mem hr
  have h := hs r hr l hl
  simp only [rankOf, hh, ↓reduceIte]
  by_cases hm : l.ft ∈ ruleHeads R
  · rw [legLv_of_mem hm] at h
    simp only [hm, ↓reduceIte]
    omega
  · simp only [hm, ↓reduceIte]
    split <;> omega

/-- A stratified schema's fact types are ranked by its levels. -/
theorem ranked_of {S : CSchema} (hs : Stratified S.lv) : Ranked S (rankOf S.lv) := by
  refine ⟨fun r h l hl => ?_, fun r h l hl hn => ?_, fun a h l hl => ?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) (rankOf_leg hs (rule_lv h) hl)
  · have := rankOf_leg hs (rule_lv h) hl
    simp only [hn, ↓reduceIte] at this
    omega
  · exact rankOf_leg hs (stand_lv h) (l := { l with neg := true }) (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- Two populations closed and founded over the same entered facts hold the same facts of each fact type, rank by
rank. -/
theorem stands_sub {S : CSchema} {D : List Dflt} {ρ : String → Nat} (hρ : Ranked S ρ) (hs : ∀ a ∈ S.aggs, a.Sym)
    {P : List Fact} : ∀ (k : Nat) {M N : List Fact}, Stands S D P M → Stands S D P N → ∀ f ∈ M, ρ f.1 ≤ k → f ∈ N := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro M N hM hN f hf hk
    -- facts of a lower rank are the same in both
    have hlow : ∀ g v, ρ g < k → ((g, v) ∈ M ↔ (g, v) ∈ N) := fun g v h =>
      ⟨fun hx => ih _ h hM hN _ hx (Nat.le_refl _), fun hx => ih _ h hN hM _ hx (Nat.le_refl _)⟩
    have h := hM.least f hf
    clear hf
    induction h with
    | entered h => exact hN.base _ h
    | @rule r f Q hr _ hQM hn hfd hh ihQ =>
      obtain ⟨he, -⟩ := derive_shape hfd
      rw [he] at hk
      have hd : f ∈ Join.derive N r := Join.derive_mono_on (P := Q)
        (fun l hl _ v hv => ihQ _ hv (Nat.le_trans (hρ.le r hr l hl) hk))
        (fun l hl hneg v hv => hn l hl hneg v ((hlow _ v (Nat.lt_of_lt_of_le (hρ.lt r hr l hl hneg) hk)).mpr hv)) f hfd
      exact (hN.rules r hr f hd).resolve_right hh
    | @agg a f ha hfd =>
      rw [Agg.derive_head hfd] at hk
      have hsame := Join.derive_on (P := M) (Q := N) (r := a.jr) fun l hl v =>
        hlow _ v (Nat.lt_of_lt_of_le (hρ.agg a ha l hl) hk)
      exact hN.aggs a ha f ((Agg.derive_sym (hs a ha) (fun x => ⟨hsame.1 x, hsame.2 x⟩) f).mp hfd)

/-- One population is closed and founded over given entered facts. -/
theorem stands_unique {S : CSchema} {D : List Dflt} (hst : Stratified S.lv) (hs : ∀ a ∈ S.aggs, a.Sym)
    {P M N : List Fact} (hM : Stands S D P M) (hN : Stands S D P N) : Same M N := fun f =>
  ⟨fun h => stands_sub (ranked_of hst) hs _ hM hN f h (Nat.le_refl _),
    fun h => stands_sub (ranked_of hst) hs _ hN hM f h (Nat.le_refl _)⟩

/-! ### The model a schema closes to stands -/

/-- What a stratum's rounds add to founded facts is founded, over a population that holds them and, of each fact
type the stratum denies, no more than what it starts from. -/
theorem closeN_founded {S : CSchema} {P M : List Fact} {Rk : List Join.JRule} (hR : ∀ r ∈ Rk, r ∈ S.rules) :
    ∀ (k : Nat) (s : List Fact), (∀ f ∈ s, Founded S [] P M f) → Sub (closeN Rk k s) M →
      (∀ r ∈ Rk, ∀ l ∈ r.legs, l.neg = true → ∀ v, (l.ft, v) ∈ M → (l.ft, v) ∈ s) →
      ∀ f ∈ closeN Rk k s, Founded S [] P M f
  | 0, _, hs, _, _ => hs
  | k + 1, s, hs, hM, hn => by
    simp only [closeN] at hM ⊢
    split at hM
    · rename_i he; simp only [he, ↓reduceIte]; exact hs
    · rename_i he
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      have hsM : Sub s M := fun x hx => hM x (sub_closeN Rk k _ x (List.mem_append_left _ hx))
      refine closeN_founded hR k (growSpec Rk s) (fun f hf => ?_) hM
        fun r hr l hl hneg v hv => List.mem_append_left _ (hn r hr l hl hneg v hv)
      rcases List.mem_append.mp hf with hf | hf
      · exact hs f hf
      · obtain ⟨r, hr, hfr⟩ := List.mem_flatMap.mp (mem_newSpec.mp hf).1
        exact .rule s (hR r hr) hs hsM (hn r hr) hfr fun ⟨_, hd, _⟩ => by cases hd

/-- The strata closed in order from founded facts reach only founded facts. -/
theorem closeStrataA_founded {S : CSchema} {P : List Fact} : ∀ (ps : List (List Join.JRule × List Agg.ARule))
    (s : List Fact), StrataAOK ps → (∀ p ∈ ps, (∀ r ∈ p.1, r ∈ S.rules) ∧ ∀ a ∈ p.2, a ∈ S.aggs) →
    ∀ M, M = closeStrataA ps s → (∀ f ∈ s, Founded S [] P M f) → ∀ f ∈ M, Founded S [] P M f
  | [], s, _, _, M, hM, hs => by subst hM; exact hs
  | (Rk, Ak) :: rest, s, ⟨hread, haread, hneg, hok⟩, hsub, M, hM, hs => by
    have hin := hsub _ List.mem_cons_self
    -- M holds what the stratum reaches, and of a fact type it denies or its aggregates read only what it starts from
    have hkeep : ∀ g, (∀ r ∈ Rk, r.head ≠ g) → (∀ a ∈ Ak, a.head ≠ g) →
        (∀ p ∈ rest, (∀ r ∈ p.1, r.head ≠ g) ∧ ∀ a ∈ p.2, a.head ≠ g) → ofType M g = ofType s g := fun g h1 h2 h3 => by
      rw [hM]
      exact ofType_closeStrataA ((Rk, Ak) :: rest) s fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨h1, h2⟩
        · exact h3 p hp
    have hup : Sub (closeSpec Rk (aggStep Ak s)) M := by
      rw [hM]; exact sub_closeStrataA rest _
    have hagg : ∀ f ∈ aggStep Ak s, Founded S [] P M f := fun f hf => by
      rcases List.mem_append.mp hf with hf | hf
      · exact hs f hf
      · obtain ⟨a, ha, hfa⟩ := List.mem_flatMap.mp hf
        have hj : Join.derive M a.jr = Join.derive s a.jr := Join.derive_congr fun l hl =>
          hkeep l.ft (haread a ha l hl).1 (haread a ha l hl).2
            (hread l (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hl⟩)))
        exact .agg (hin.2 a ha) ((agg_congr hj).1 ▸ hfa)
    refine closeStrataA_founded rest _ hok (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) M hM ?_
    exact closeN_founded hin.1 _ _ hagg hup fun r hr l hl hn v hv => by
      have hl' := hneg r hr l hl hn
      have := hkeep l.ft hl'.1 hl'.2 (hread l (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩)))
      exact List.mem_append_left _ (mem_ofType.mp (this ▸ mem_ofType.mpr hv))

/-- The model a stratified schema closes a population to is the one population closed and founded over it. -/
theorem modelSpec_stands {S : CSchema} (hst : Stratified S.lv) (P : List Fact) : Stands S [] P (modelSpec S P) := by
  obtain ⟨hb, hr, ha⟩ := modelSpec_model hst P
  exact ⟨hb, fun r h f hf => Or.inl (hr f (mem_stepSpec.mpr (Or.inr ⟨r, h, hf⟩))), ha,
    closeStrataA_founded (strataA S) P (strataA_ok hst) (fun _ hp => mem_strataA hp) _ rfl fun _ hf => .entered hf⟩

end Core
