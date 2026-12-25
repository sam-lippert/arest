import LambdaHost.Core.DefaultForms

/-! # What a served store holds, and a write judged from what it adds

A served store holds the model of what was entered (Stands). DeltaExact states what a store is served by: the model as
lambda's evaluator closes it, and a write judged from what it adds. -/
namespace Core
open Finiteness Mu Algebra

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

/-! ### The statement -/

/-- Beside the paper's results: what a served store holds, and a write judged from what it adds.

Lambda's evaluator answers placedJV over ⟨table, input⟩ as placedJSpec says, over any table: a fact that fits no place
the store keeps is refused before anything reads it; otherwise the strata of the schema's levels, its aggregates among
them (rulesA), are closed from the input over the table, the write is committed or refused by the violations the
constraints add (commitDSpec), and two checks read what the closing adds: the facts of the table that a rule stops
deriving where a denied leg reads what the write adds that the table lacks (killsSpec), and the facts the write adds
that the table lacks of a fact type an aggregate reads (newOfSpec).

The evaluator answers the model of entered facts (modelSpec) wherever each aggregate's fold answers. The model stands
over what was entered: it holds each entered fact and each fact a rule gives, and nothing else without a derivation
(Stands). Where each aggregate folds a group's values to one answer in any order, as a count does, it is the one
population that does.

Over a table that holds the model of entered facts E, where both checks of a write are empty, the table and what the
closing adds are the model of E and the input, and each constraint's added violations are, member for member, those of
that model over the model of E: the write is judged as closing the model anew would judge it. A check that is not empty
names a fact the closing keeps that closing anew drops, or a fact an aggregate reads that the write adds. -/
def DeltaExact (reg : Reg) (S : CSchema) : Prop :=
  (∀ (P : List (String × Nat)) (L : Tbl) (I : List Fact), PosOn S.mcPos (tblFacts L) →
    Den dedupTable reg (placedJV (fitPlaces S P) S) (stT L I).toV = some (placedJSpec (fitPlaces S P) S L I).toV) ∧
  ∀ E, (answersSpec S E = true →
      Den dedupTable reg (closeStrataAV (strataA S)) (popObj E).toV = some (popObj (modelSpec S E)).toV) ∧
    Stands S [] E (modelSpec S E) ∧
    ((∀ a ∈ S.aggs, a.Sym) → (∀ M, Stands S [] E M → Same M (modelSpec S E)) ∧
      ∀ L, Same (tblFacts L) (modelSpec S E) → ∀ I, let A := closeStrataT (rulesA S) (tblFacts L) I
        killsSpec (rulesA S) (tblFacts L) A = [] → newOfSpec (aggReads S) (tblFacts L) A = [] →
        Same (tblFacts L ++ A) (modelSpec S (E ++ I)) ∧
        SameLists (newDSpec S (guardOf S I) (tblFacts L) A)
          (newLSpec S (guardOf S I) (modelSpec S (E ++ I)) (modelSpec S E)))

theorem deltaExact (reg : Reg) (S : CSchema) (hS : WF S) (hsf : ∀ r ∈ S.rules, Join.saidFirst r.legs = r.legs)
    (hs : Stratified S.lv) : DeltaExact reg S := by
  refine ⟨fun P L I hL => placedJ_mu dedupTable_core (dedupSpec dedupTable_defs) S hS L I (fitPlaces S P)
    (fitPlaces_hold S P) hL, fun E => ⟨fun hA => ?_, modelSpec_stands hs E, fun hsym => ⟨fun M hM => ?_, ?_⟩⟩⟩
  · exact closeStrataAV_den dedupTable_core (dedupSpec dedupTable_defs) (strataA S) E
      (fun p hp a ha => (hS.2 a ((mem_strataA hp).2 a ha)).1) hA
  · exact stands_unique hs hsym hM (modelSpec_stands hs E)
  · intro L hL I A hkill hagg
    have hf : Fresh S [] := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    have hsame := write_exact hs hsf hsym hf (E := E) (I := I) (B := tblFacts L) (fun _ _ _ => nofun)
      (fun _ _ _ => nofun) (by rw [defaultModel_nil]; exact hL) (fun _ => nofun) hkill hagg
    rw [defaultModel_nil] at hsame
    exact ⟨hsame, sameLists_trans (newDSpec_same S _ _ _) (newLSpec_same S _ hsame hL)⟩

end Core
