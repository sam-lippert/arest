import LambdaHost.Finiteness

/-
INCREMENTAL INSTALL: A READINGS CHANGE APPLIED TO THE OLD STORE GIVES EXACTLY THE STORE A FULL INSTALL GIVES.

The source is Gupta, Mumick and Subrahmanian 1993, Maintaining Views Incrementally: its DRed (delete and rederive)
algorithm keeps a stratified recursive view under insertions and deletions of base facts and of rules, in three steps
(overestimate the deletions, put back what has another derivation, then insert), stratum by stratum. This module proves
it in the paper's Lemma 1's terms (LambdaHost.Finiteness): a population is a list read as a set, a stratum's least
model is Lemma 1's lfp, and strata are taken in order (Finiteness.stratified).

What is modelled. A stratum is given by its ground clauses (Clause: a head and a body of facts), the shape any
Datalog stratum takes once grounded over the finite candidates U. DRed needs this much: 'a derivation uses a deleted
fact' means a clause fires with that fact in its body, which an operator given only as a monotone function does not
say. The clauses' operator (progOp) is Lemma 1's Operator, monotone by construction, and the full install of a stratum
is its lfp from the base facts (model). Equal stores are equal as sets (Same); written out in the candidates' order
(inOrder) they are equal lists.

Proved.
(1) Insertion. For any Operator of Lemma 1, the least model over P ++ D is the least model iterated from the old least
model with D added, and the old one lies inside it (lfp_insert). Over the clauses, the semi-naive iteration from the
old store with D added, which fires only clauses one of whose premises is new in the round before (snNew), reaches
exactly the full install (insert_correct) and only adds (insert_adds). Over strata in order: where each stratum reads
the strata below it monotonically (no negation), an insertion only adds (stratified_insert_adds), and each stratum's new
result is its lfp from its old result plus its new input (stratum_insert_incremental). With negation it is false: an
insertion below can delete above (insertion_can_delete_above, on Finiteness's own two-stratum example).
(2) Deletion, DRed. The overestimate (overestimate) is the old model's facts that a deleted base fact or a removed
clause starts, closed along the old clauses whose bodies hold in the old model; it lies in the old model
(overestimate_sub) and holds every fact the change loses (lost_sub_overestimate). The rederive step (rederive) is the
least set above (old model minus overestimate) and the overestimated facts still asserted, closed under the new
clauses whose heads are overestimated. Where the change only deletes (facts and clauses), the rederived store is
already exactly the new model (shrink_rederive_exact; delete_correct for base facts alone). In general a third step
(insertion, semi-naive from the inserted base facts and the heads of added clauses) closes it, and the result is
exactly the full install over the new program and base facts (dred_correct), for any old store that is the old least
model (IsModel; model_isModel).
(3) A readings change. Rules added are an insertion into the operator and rules removed a deletion of what they derived
(its overestimate, then rederive), both carried by the same DRed (Change, applyChange, applyChange_correct,
rules_correct). Over strata with negation (Rule: positive and negated premises; reduct: the clauses whose negated
premises the frozen input lacks; install, the Finiteness.stratified install), a change to a lower stratum is a change to
the next stratum's input: its facts are that stratum's base facts, and through negation deletions below enable clauses
above and insertions below disable them (reduct_antitone). Taking each stratum's change by DRed, in order
(incStages, incInstall), gives exactly the full install over the new program and base facts (incInstall_correct), and
every stratum's store along the way (incStages_correct).
(4) The cone. The cone (cone) is the facts reachable from the changed base facts and the heads of the changed clauses
along the derivation dependency (body fact to head, through the old and the new clauses), and it is exactly that
(mem_cone_iff, Reach). Every fact DRed examines, the overestimate and every fact its insertion step adds, lies in the
cone (examined_in_cone); outside the cone the incremental store and the old store agree (unchanged_outside_cone), and so
do the full install and the old store (full_unchanged_outside_cone).
(5) Executable. Every procedure is a computable function over lists, and the exhibits are checked by `decide`: an
insertion, a deletion whose lost fact is rederived through another path, a rule removed, and two strata with negation
where a deletion below becomes an insertion above.

Hypotheses, exactly. The base facts lie among the candidates (Sub B U, Sub B' U); the old store is the old least model
(IsModel, which model_isModel supplies); the clauses are monotone (by construction: a clause fires when its whole body
is present). Strata: negation reads the frozen input of its stratum, as Finiteness.stratified does, so incremental and
full install agree with no further hypothesis; where negation reads only completed lower strata (NegBelow: no stratum
negates a fact it or a stratum above it derives), that frozen read is the read of the final store
(negBelow_reads_final).

What changed from the task as phrased. (i) 'An insertion only adds' holds per stratum and over strata without
negation; over strata with negation it is false, and what holds is incremental = full with each stratum's change taken
by DRed. (ii) The rederive step alone gives the new model only for changes that delete; where the change also inserts,
an overestimated fact may come back only through an inserted fact or an added clause, so the closing step (3) is the
insertion step, semi-naive. (iii) 'The facts only a removed rule derived' cannot be told without rederiving: what is
deleted is every fact the removed clause derived and their consequences (its overestimate), then rederived.
(iv) 'Exactly the store' is equality as sets; as lists, in the candidates' order (inOrder). (v) 'Examined' is the facts
the procedure may change (overestimate, insertions); the rederive and insertion steps read premises outside the cone,
but change nothing there.
-/

namespace Incremental
open Finiteness

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

/-! ## Sets as lists -/

/-- Equal as sets: each holds every fact of the other. -/
def Same (s t : List α) : Prop := Sub s t ∧ Sub t s

/-- A store is the same as itself. -/
theorem Same.refl (s : List α) : Same s s := ⟨Sub.refl s, Sub.refl s⟩
/-- Same either way round. -/
theorem Same.symm {s t : List α} (h : Same s t) : Same t s := ⟨h.2, h.1⟩
/-- Same, through a third store. -/
theorem Same.trans {s t u : List α} (h1 : Same s t) (h2 : Same t u) : Same s u :=
  ⟨Sub.trans h1.1 h2.1, Sub.trans h2.2 h1.2⟩

/-- Two lists inside a third: so is the one after the other. -/
theorem sub_append {s t u : List α} (h1 : Sub s u) (h2 : Sub t u) : Sub (s ++ t) u := fun x hx => by
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-- A list lies in itself followed by another. -/
theorem sub_append_left (s t : List α) : Sub s (s ++ t) := fun _ h => List.mem_append_left _ h
/-- A list lies in another followed by it. -/
theorem sub_append_right (s t : List α) : Sub t (s ++ t) := fun _ h => List.mem_append_right _ h

/-- Nothing lies in everything. -/
theorem sub_nil (s : List α) : Sub [] s := fun _ h => by simp at h

/-- What a filter keeps lies in what it filters. -/
theorem sub_filter (s : List α) (p : α → Bool) : Sub (s.filter p) s := fun _ h => (List.mem_filter.mp h).1

/-- A store written out in the candidates' order. -/
def inOrder (U s : List α) : List α := U.filter fun x => decide (x ∈ s)

/-- Stores equal as sets are equal lists once written out in the candidates' order. -/
theorem inOrder_eq {U s t : List α} (h : Same s t) : inOrder U s = inOrder U t := by
  unfold inOrder
  apply List.filter_congr
  intro x _
  exact decide_eq_decide.mpr ⟨h.1 x, h.2 x⟩

/-- One of two holding makes the check of either true. -/
theorem or_decide {p q : Prop} [Decidable p] [Decidable q] (h : p ∨ q) : (decide p || decide q) = true := by
  rcases h with h | h <;> simp [h]

/-- Checking every member of l is in s is l inside s. -/
theorem all_mem_iff {l s : List α} : (l.all fun x => decide (x ∈ s)) = true ↔ Sub l s := by
  simp [Finiteness.Sub, List.all_eq_true]

/-- Checking some member of l is in s is some member of l in s. -/
theorem any_mem_iff {l s : List α} : (l.any fun x => decide (x ∈ s)) = true ↔ ∃ x ∈ l, x ∈ s := by
  simp [List.any_eq_true]

/-! ## (1) Insertion, for any operator of Lemma 1 -/

section Operator
variable {U : List α} (O : Operator U)

/-- Lemma 1's least model lies in every closed set holding its base facts. -/
theorem lfp_least {P Q : List α} (hP : Sub P U) (hPQ : Sub P Q) (hQ : Fixed O Q) : Sub (lfp O P) Q :=
  (lfp_spec O P hP).2.2.2 Q hPQ hQ

/-- More base facts give no smaller least model. -/
theorem lfp_mono_base {P Q : List α} (hQ : Sub Q U) (hPQ : Sub P Q) : Sub (lfp O P) (lfp O Q) :=
  lfp_least O (Sub.trans hPQ hQ) (Sub.trans hPQ (lfp_spec O Q hQ).2.1) (lfp_spec O Q hQ).1

/-- Starting anywhere between P and P's least model reaches P's least model. -/
theorem lfp_between {P X : List α} (hP : Sub P U) (hPX : Sub P X) (hX : Sub X (lfp O P)) :
    Same (lfp O X) (lfp O P) := by
  have hXU : Sub X U := Sub.trans hX (lfp_spec O P hP).2.2.1
  exact ⟨lfp_least O hXU hX (lfp_spec O P hP).1,
    lfp_least O hP (Sub.trans hPX (lfp_spec O X hXU).2.1) (lfp_spec O X hXU).1⟩

/-- Insertion, for one stratum: the least model over P with D inserted is what iterating from the old least model with
D added reaches, and the old least model lies inside it, so an insertion only adds. -/
theorem lfp_insert {P D : List α} (hP : Sub P U) (hD : Sub D U) :
    Sub (lfp O P) (lfp O (P ++ D)) ∧ Same (lfp O (lfp O P ++ D)) (lfp O (P ++ D)) := by
  have hPD : Sub (P ++ D) U := sub_append hP hD
  have hmono : Sub (lfp O P) (lfp O (P ++ D)) := lfp_mono_base O hPD (sub_append_left P D)
  refine ⟨hmono, lfp_between O hPD ?_ ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ ((lfp_spec O P hP).2.1 x hx)
    · exact List.mem_append_right _ hx
  · exact sub_append hmono (Sub.trans (sub_append_right P D) (lfp_spec O (P ++ D) hPD).2.1)

end Operator

/-- A stratum reads the frozen state below it monotonically: more facts below never take a consequence away. A stratum
with no negation does; one that negates a fact below does not. -/
def MonotoneBelow {U : List α} (St : Stratum U) : Prop :=
  ∀ L L' s, Sub L L' → Sub ((St L).F s) ((St L').F s)

/-- Insertion, one stratum among strata: a stratum that reads below monotonically gives, from more facts, a result
holding all it gave before. -/
theorem stratum_insert_adds {U : List α} (St : Stratum U) (hSt : MonotoneBelow St) {P P' : List α}
    (hP' : Sub P' U) (h : Sub P P') : Sub (lfp (St P) P) (lfp (St P') P') := by
  have hs := lfp_spec (St P') P' hP'
  exact lfp_least (St P) (Sub.trans h hP') (Sub.trans h hs.2.1) (Sub.trans (hSt P P' _ h) hs.1)

/-- Insertion, one stratum among strata, incrementally: its new result is its least model iterated from its old
result with its new input added. -/
theorem stratum_insert_incremental {U : List α} (St : Stratum U) (hSt : MonotoneBelow St) {P P' : List α}
    (hP' : Sub P' U) (h : Sub P P') : Same (lfp (St P') (lfp (St P) P ++ P')) (lfp (St P') P') :=
  lfp_between (St P') hP' (sub_append_right _ _)
    (sub_append (stratum_insert_adds St hSt hP' h) (lfp_spec (St P') P' hP').2.1)

/-- Insertion over strata in order: where every stratum reads below monotonically, an insertion only adds. -/
theorem stratified_insert_adds {U : List α} :
    ∀ (strata : List (Stratum U)), (∀ St ∈ strata, MonotoneBelow St) → ∀ {P P' : List α}, Sub P' U → Sub P P' →
      Sub (stratified strata P) (stratified strata P')
  | [], _, _, _, _, h => h
  | St :: rest, hm, P, P', hP', h =>
    stratified_insert_adds rest (fun S hS => hm S (List.mem_cons_of_mem _ hS)) (lfp_spec (St P') P' hP').2.2.1
      (stratum_insert_adds St (hm St (by simp)) hP' h)

/-- The corrected statement: with negation across strata an insertion does not only add. On Finiteness's example
(verified iff checked and not falls short), inserting 'falls short' below deletes 'verified' above. -/
theorem insertion_can_delete_above :
    ¬ ∀ P D : List Fact, Sub (stratified strata0 P) (stratified strata0 (P ++ D)) := by
  intro h
  have h1 := h [Fact.runAt 1 1] [Fact.short 1] (Fact.verified 1) (by decide)
  exact absurd h1 (by decide)

/-! ## Programs of clauses -/

/-- A ground clause: its head is derived when every fact of its body holds. -/
structure Clause (α : Type) where
  head : α
  body : List α
deriving DecidableEq, Repr

/-- Whether a clause fires in s: its head is a candidate and its body is in s. -/
def fires (U s : List α) (c : Clause α) : Bool := decide (c.head ∈ U) && c.body.all fun x => decide (x ∈ s)

/-- A clause fires in s when its head is a candidate and its body is in s. -/
theorem fires_iff {U s : List α} {c : Clause α} : fires U s c = true ↔ c.head ∈ U ∧ Sub c.body s := by
  simp [fires, Finiteness.Sub, List.all_eq_true]

/-- The immediate consequences of the clauses in s. -/
def conseq (U : List α) (R : List (Clause α)) (s : List α) : List α := (R.filter (fires U s)).map Clause.head

/-- An immediate consequence is the head of a clause that fires. -/
theorem mem_conseq {U s : List α} {R : List (Clause α)} {x : α} :
    x ∈ conseq U R s ↔ ∃ c ∈ R, (c.head ∈ U ∧ Sub c.body s) ∧ c.head = x := by
  simp only [conseq, List.mem_map, List.mem_filter, fires_iff, and_assoc]

/-- More facts fire no fewer clauses. -/
theorem conseq_mono (U : List α) (R : List (Clause α)) : ∀ s t, Sub s t → Sub (conseq U R s) (conseq U R t) := by
  intro s t h x hx
  obtain ⟨c, hc, ⟨hU, hb⟩, rfl⟩ := mem_conseq.mp hx
  exact mem_conseq.mpr ⟨c, hc, ⟨hU, Sub.trans hb h⟩, rfl⟩

/-- Immediate consequences are candidates. -/
theorem conseq_bounded (U : List α) (R : List (Clause α)) : ∀ s, Sub (conseq U R s) U := by
  intro s x hx
  obtain ⟨c, _, ⟨hU, _⟩, rfl⟩ := mem_conseq.mp hx
  exact hU

/-- A stratum's clauses as Lemma 1's Operator: inflationary, monotone, among the candidates. -/
def progOp (U : List α) (R : List (Clause α)) : Operator U :=
  ofRule U (conseq U R) (conseq_mono U R) (conseq_bounded U R)

/-- The full install of a stratum: Lemma 1's least model of its clauses over the base facts. -/
def model (U : List α) (R : List (Clause α)) (B : List α) : List α := lfp (progOp U R) B

/-- Closed under the clauses: every clause that fires in s has its head in s. -/
def ClosedUnder (U : List α) (R : List (Clause α)) (s : List α) : Prop :=
  ∀ c ∈ R, c.head ∈ U → Sub c.body s → c.head ∈ s

/-- An operator made from a rule adds nothing to s when the rule derives nothing outside s. -/
theorem fixed_ofRule {U : List α} {r : List α → List α} {hm : ∀ s t, Sub s t → Sub (r s) (r t)}
    {hb : ∀ s, Sub (r s) U} {s : List α} : Fixed (ofRule U r hm hb) s ↔ Sub (r s) s :=
  ⟨fun h x hx => h x (List.mem_append_right _ hx), fun h => sub_append (Sub.refl s) h⟩

/-- The clauses' operator adds nothing to s exactly when s is closed under the clauses. -/
theorem fixed_iff_closed {U : List α} {R : List (Clause α)} {s : List α} :
    Fixed (progOp U R) s ↔ ClosedUnder U R s := by
  refine fixed_ofRule.trans ⟨?_, ?_⟩
  · intro h c hc hU hb
    exact h _ (mem_conseq.mpr ⟨c, hc, ⟨hU, hb⟩, rfl⟩)
  · intro h x hx
    obtain ⟨c, hc, ⟨hU, hb⟩, rfl⟩ := mem_conseq.mp hx
    exact h c hc hU hb

/-- M is the least model of the clauses over B: it holds B, it is closed, and it lies in every closed set holding B. -/
structure IsModel (U : List α) (R : List (Clause α)) (B M : List α) : Prop where
  base : Sub B M
  closed : ClosedUnder U R M
  least : ∀ Q, Sub B Q → ClosedUnder U R Q → Sub M Q

/-- The full install is the least model. -/
theorem model_isModel {U B : List α} (R : List (Clause α)) (hB : Sub B U) : IsModel U R B (model U R B) := by
  have h := lfp_spec (progOp U R) B hB
  exact ⟨h.2.1, fixed_iff_closed.mp h.1, fun Q hBQ hQ => h.2.2.2 Q hBQ (fixed_iff_closed.mpr hQ)⟩

/-- The full install stays among the candidates. -/
theorem model_sub_U {U B : List α} (R : List (Clause α)) (hB : Sub B U) : Sub (model U R B) U :=
  (lfp_spec (progOp U R) B hB).2.2.1

variable {U : List α} {R R' : List (Clause α)}

/-- A least model over candidate base facts stays among the candidates. -/
theorem IsModel.sub_U {B M : List α} (h : IsModel U R B M) (hB : Sub B U) : Sub M U :=
  Sub.trans (h.least _ (model_isModel R hB).base (model_isModel R hB).closed) (model_sub_U R hB)

/-- Two least models of the same clauses over the same facts are the same store. -/
theorem IsModel.same {B M M' : List α} (h : IsModel U R B M) (h' : IsModel U R B M') : Same M M' :=
  ⟨h.least _ h'.base h'.closed, h'.least _ h.base h.closed⟩

/-- A store the same as a least model is a least model. -/
theorem IsModel.of_same {B M M' : List α} (h : IsModel U R B M) (hs : Same M M') : IsModel U R B M' where
  base := Sub.trans h.base hs.1
  closed := fun c hc hU hb => hs.1 _ (h.closed c hc hU (Sub.trans hb hs.2))
  least := fun Q hBQ hQ => Sub.trans hs.2 (h.least Q hBQ hQ)

/-- A least model over B is one over any base facts the same as B. -/
theorem IsModel.of_same_base {B B' M : List α} (h : IsModel U R B M) (hs : Same B B') : IsModel U R B' M where
  base := Sub.trans hs.2 h.base
  closed := h.closed
  least := fun Q hBQ hQ => h.least Q (Sub.trans hs.1 hBQ) hQ

/-- The full install depends on the base facts only as a set. -/
theorem model_same_base {B B' : List α} (hB : Sub B U) (hs : Same B B') : Same (model U R B) (model U R B') :=
  ((model_isModel R hB).of_same_base hs).same (model_isModel R (Sub.trans hs.2 hB))

/-! ## (1) Insertion over clauses, semi-naive -/

/-- One semi-naive round: the heads, not yet in S, of the clauses that fire in S with at least one premise among the
facts new in the round before (Δ). Only consequences that use something new. -/
def snNew (U : List α) (R : List (Clause α)) (S Δ : List α) : List α :=
  (R.filter fun c => fires U S c && c.body.any (fun x => decide (x ∈ Δ)) && decide (c.head ∉ S)).map Clause.head

/-- n semi-naive rounds: the store and the facts the last round added. -/
def snIter (U : List α) (R : List (Clause α)) : Nat → List α → List α → List α × List α
  | 0, S, Δ => (S, Δ)
  | n + 1, S, Δ => snIter U R n (S ++ snNew U R S Δ) (snNew U R S Δ)

/-- Semi-naive iteration from S with Δ new, as many rounds as there are candidates and one more. -/
def seminaive (U : List α) (R : List (Clause α)) (S Δ : List α) : List α := (snIter U R (U.length + 1) S Δ).1

/-- A semi-naive round derives the head of a clause that fires, has a new premise, and whose head is not yet held. -/
theorem mem_snNew {S Δ : List α} {x : α} :
    x ∈ snNew U R S Δ ↔ ∃ c ∈ R, (((c.head ∈ U ∧ Sub c.body S) ∧ ∃ b ∈ c.body, b ∈ Δ) ∧ c.head ∉ S) ∧ c.head = x := by
  simp only [snNew, List.mem_map, List.mem_filter, Bool.and_eq_true, fires_iff, any_mem_iff, decide_eq_true_eq,
    and_assoc]

/-- With nothing new, a semi-naive round derives nothing. -/
theorem snNew_nil {S : List α} : snNew U R S [] = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨_, _, ⟨⟨_, ⟨_, _, h⟩⟩, _⟩, _⟩ := mem_snNew.mp hx
  simp at h

/-- With nothing new, the semi-naive iteration stays where it is. -/
theorem snIter_nil : ∀ (n : Nat) (S : List α), snIter U R n S [] = (S, [])
  | 0, _ => rfl
  | n + 1, S => by
    show snIter U R n (S ++ snNew U R S []) (snNew U R S []) = (S, [])
    rw [snNew_nil, List.append_nil]
    exact snIter_nil n S

/-- What the semi-naive iteration still owes: every clause that fires in S has its head in S or a premise among the new
facts Δ. -/
def SnInv (U : List α) (R : List (Clause α)) (S Δ : List α) : Prop :=
  ∀ c ∈ R, c.head ∈ U → Sub c.body S → c.head ∈ S ∨ ∃ b ∈ c.body, b ∈ Δ

/-- A semi-naive round keeps what is owed covered by the facts it adds. -/
theorem snInv_step {S Δ : List α} (h : SnInv U R S Δ) : SnInv U R (S ++ snNew U R S Δ) (snNew U R S Δ) := by
  intro c hc hU hb
  rcases Classical.em (Sub c.body S) with hbS | hbS
  · rcases h c hc hU hbS with h1 | ⟨b, hb1, hb2⟩
    · exact Or.inl (List.mem_append_left _ h1)
    · rcases Classical.em (c.head ∈ S) with hhS | hhS
      · exact Or.inl (List.mem_append_left _ hhS)
      · exact Or.inl (List.mem_append_right _ (mem_snNew.mpr ⟨c, hc, ⟨⟨⟨hU, hbS⟩, b, hb1, hb2⟩, hhS⟩, rfl⟩))
  · right
    have : ∃ b ∈ c.body, b ∉ S := by
      apply Classical.byContradiction
      intro hno
      apply hbS
      intro b hb'
      apply Classical.byContradiction
      intro hn
      exact hno ⟨b, hb', hn⟩
    obtain ⟨b, hb1, hb2⟩ := this
    rcases List.mem_append.mp (hb b hb1) with h' | h'
    · exact absurd h' hb2
    · exact ⟨b, hb1, h'⟩

/-- Every round keeps what is owed covered by the last round's facts. -/
theorem snIter_inv : ∀ (n : Nat) (S Δ : List α), SnInv U R S Δ →
    SnInv U R (snIter U R n S Δ).1 (snIter U R n S Δ).2
  | 0, _, _, h => h
  | n + 1, _, _, h => snIter_inv n _ _ (snInv_step h)

/-- The semi-naive iteration only adds. -/
theorem snIter_sup : ∀ (n : Nat) (S Δ : List α), Sub S (snIter U R n S Δ).1
  | 0, S, _ => Sub.refl S
  | n + 1, S, Δ => Sub.trans (sub_append_left _ _) (snIter_sup n (S ++ snNew U R S Δ) (snNew U R S Δ))

/-- Started inside a closed set, the semi-naive iteration stays inside it. -/
theorem snIter_sub {N : List α} (hN : ClosedUnder U R N) :
    ∀ (n : Nat) (S Δ : List α), Sub S N → Sub (snIter U R n S Δ).1 N
  | 0, _, _, h => h
  | n + 1, S, Δ, h => by
    apply snIter_sub hN n
    apply sub_append h
    intro x hx
    obtain ⟨c, hc, ⟨⟨⟨hU, hb⟩, _⟩, _⟩, rfl⟩ := mem_snNew.mp hx
    exact hN c hc hU (Sub.trans hb h)

/-- A round that derives something holds one more candidate than before. -/
theorem cnt_lt_of_new {S Δ : List α} (hN : snNew U R S Δ ≠ []) : cnt U S < cnt U (S ++ snNew U R S Δ) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ snNew U R S Δ := by
    cases h : snNew U R S Δ with
    | nil => exact absurd h hN
    | cons x _ => exact ⟨x, by simp⟩
  obtain ⟨c, _, ⟨⟨⟨hU, _⟩, _⟩, hnS⟩, rfl⟩ := mem_snNew.mp hx
  unfold cnt
  apply filter_len_lt U _ _ (fun z _ hz => by
    simp only [decide_eq_true_eq] at hz ⊢
    exact List.mem_append_left _ hz) c.head hU
  · simp [hx]
  · simp [hnS]

/-- Each round that adds something adds a candidate the store did not hold. -/
theorem snIter_count : ∀ (n : Nat) (S Δ : List α),
    (snIter U R n S Δ).2 = [] ∨ n + cnt U S ≤ cnt U (snIter U R n S Δ).1
  | 0, _, _ => Or.inr (by simp [snIter])
  | n + 1, S, Δ => by
    show (snIter U R n (S ++ snNew U R S Δ) (snNew U R S Δ)).2 = [] ∨
      n + 1 + cnt U S ≤ cnt U (snIter U R n (S ++ snNew U R S Δ) (snNew U R S Δ)).1
    by_cases hN : snNew U R S Δ = []
    · left
      rw [hN, snIter_nil]
    · rcases snIter_count n (S ++ snNew U R S Δ) (snNew U R S Δ) with h | h
      · exact Or.inl h
      · right
        have := cnt_lt_of_new hN
        omega

/-- The semi-naive iteration ends: within as many rounds as there are candidates, and one more, no round adds
anything. -/
theorem seminaive_done (S Δ : List α) : (snIter U R (U.length + 1) S Δ).2 = [] := by
  rcases snIter_count (U := U) (R := R) (U.length + 1) S Δ with h | h
  · exact h
  · have := cnt_le_length U (snIter U R (U.length + 1) S Δ).1
    omega

/-- The semi-naive iteration's result is closed under the clauses. -/
theorem seminaive_closed {S Δ : List α} (h : SnInv U R S Δ) : ClosedUnder U R (seminaive U R S Δ) := by
  intro c hc hU hb
  have hi := snIter_inv (U.length + 1) S Δ h c hc hU hb
  rw [seminaive_done] at hi
  rcases hi with hi | ⟨_, _, hi⟩
  · exact hi
  · simp at hi

/-- The semi-naive iteration's result is exactly the least model, wherever it starts between the base facts and the
least model with nothing owed but what its new facts may fire. -/
theorem seminaive_spec {B S Δ N : List α} (hInv : SnInv U R S Δ) (hN : IsModel U R B N) (hBS : Sub B S)
    (hSN : Sub S N) : Same (seminaive U R S Δ) N :=
  ⟨snIter_sub hN.closed _ S Δ hSN, hN.least _ (Sub.trans hBS (snIter_sup _ S Δ)) (seminaive_closed hInv)⟩

/-- Facts depend along the clauses: a clause one of whose premises is in C has its head in C. -/
def DepClosed (U : List α) (R : List (Clause α)) (C : List α) : Prop :=
  ∀ c ∈ R, c.head ∈ U → ∀ b ∈ c.body, b ∈ C → c.head ∈ C

/-- What the semi-naive iteration adds lies in any set closed along the clauses that holds its new facts. -/
theorem snIter_cone {X C : List α} (hC : DepClosed U R C) :
    ∀ (n : Nat) (S Δ : List α), Sub Δ C → (∀ x ∈ S, x ∈ X ∨ x ∈ C) →
      ∀ x ∈ (snIter U R n S Δ).1, x ∈ X ∨ x ∈ C
  | 0, _, _, _, hS => hS
  | n + 1, S, Δ, hΔ, hS => by
    have hnew : Sub (snNew U R S Δ) C := by
      intro x hx
      obtain ⟨c, hc, ⟨⟨⟨hU, _⟩, b, hb, hbΔ⟩, _⟩, rfl⟩ := mem_snNew.mp hx
      exact hC c hc hU b hb (hΔ b hbΔ)
    apply snIter_cone hC n _ _ hnew
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hS x hx
    · exact Or.inr (hnew x hx)

/-- Insertion, incrementally: the semi-naive iteration from the old store with the inserted facts added, those facts
new. -/
def insertInc (U : List α) (R : List (Clause α)) (M D : List α) : List α := seminaive U R (M ++ D) D

/-- Insertion over clauses: from the old least model, the semi-naive iteration with D new reaches exactly the full
install over the base facts with D inserted. -/
theorem insert_correct {B M D : List α} (hB : Sub B U) (hD : Sub D U) (hM : IsModel U R B M) :
    Same (insertInc U R M D) (model U R (B ++ D)) := by
  have hN := model_isModel R (sub_append hB hD)
  apply seminaive_spec (B := B ++ D)
  · intro c hc hU hb
    rcases Classical.em (∃ b ∈ c.body, b ∈ D) with hd | hd
    · exact Or.inr hd
    · left
      apply List.mem_append_left
      apply hM.closed c hc hU
      intro b hb'
      rcases List.mem_append.mp (hb b hb') with h | h
      · exact h
      · exact absurd ⟨b, hb', h⟩ hd
  · exact hN
  · exact fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hM.base x hx)
      · exact List.mem_append_right _ hx
  · apply sub_append
    · exact hM.least _ (Sub.trans (sub_append_left B D) hN.base) hN.closed
    · exact Sub.trans (sub_append_right B D) hN.base

/-- An insertion only adds: the old store lies inside the incremental one. -/
theorem insert_adds (M D : List α) : Sub M (insertInc U R M D) :=
  Sub.trans (sub_append_left M D) (snIter_sup _ _ _)

/-! ## Least sets from seeds, along a step -/

/-- The seed and what the step derives from s, kept to the candidates. -/
def seeded (U seed : List α) (f : List α → List α) (s : List α) : List α :=
  (seed ++ f s).filter fun x => decide (x ∈ U)

/-- The seeded step's facts are the seed's and the step's that are candidates. -/
theorem mem_seeded {seed s : List α} {f : List α → List α} {x : α} :
    x ∈ seeded U seed f s ↔ (x ∈ seed ∨ x ∈ f s) ∧ x ∈ U := by
  simp [seeded, or_and_right]

/-- The seeded step is monotone where the step is. -/
theorem seeded_mono (U seed : List α) {f : List α → List α} (hf : ∀ s t, Sub s t → Sub (f s) (f t)) :
    ∀ s t, Sub s t → Sub (seeded U seed f s) (seeded U seed f t) := by
  intro s t h x hx
  rcases mem_seeded.mp hx with ⟨hx | hx, hU⟩
  · exact mem_seeded.mpr ⟨Or.inl hx, hU⟩
  · exact mem_seeded.mpr ⟨Or.inr (hf s t h x hx), hU⟩

/-- The seeded step stays among the candidates. -/
theorem seeded_bounded (U seed : List α) (f : List α → List α) : ∀ s, Sub (seeded U seed f s) U :=
  fun _ _ hx => (mem_seeded.mp hx).2

/-- The least set holding the seed's candidates and closed along the step: Lemma 1's lfp from nothing. -/
def seededLfp (U seed : List α) (f : List α → List α) (hf : ∀ s t, Sub s t → Sub (f s) (f t)) : List α :=
  lfp (ofRule U (seeded U seed f) (seeded_mono U seed hf) (seeded_bounded U seed f)) []

section Seeded
variable {seed : List α} {f : List α → List α} {hf : ∀ s t, Sub s t → Sub (f s) (f t)}

/-- The least set adds nothing under the seeded step. -/
theorem seededLfp_fixed : Sub (seeded U seed f (seededLfp U seed f hf)) (seededLfp U seed f hf) :=
  fixed_ofRule.mp (lfp_spec _ [] (sub_nil U)).1

/-- The seed's candidates are in the least set. -/
theorem seededLfp_seed {x : α} (hx : x ∈ seed) (hU : x ∈ U) : x ∈ seededLfp U seed f hf :=
  seededLfp_fixed x (mem_seeded.mpr ⟨Or.inl hx, hU⟩)

/-- What the step derives from the least set, among the candidates, is in it. -/
theorem seededLfp_step {x : α} (hx : x ∈ f (seededLfp U seed f hf)) (hU : x ∈ U) : x ∈ seededLfp U seed f hf :=
  seededLfp_fixed x (mem_seeded.mpr ⟨Or.inr hx, hU⟩)

/-- The least set lies in any set holding the seed's candidates and closed along the step. -/
theorem seededLfp_least {C : List α} (hseed : ∀ x ∈ seed, x ∈ U → x ∈ C) (hstep : ∀ x ∈ f C, x ∈ U → x ∈ C) :
    Sub (seededLfp U seed f hf) C := by
  apply lfp_least _ (sub_nil U) (sub_nil C)
  apply fixed_ofRule.mpr
  intro x hx
  rcases mem_seeded.mp hx with ⟨hx | hx, hU⟩
  · exact hseed x hx hU
  · exact hstep x hx hU

/-- Induction over the least set: a property of the seed's candidates that the step carries holds of all of it. -/
theorem seededLfp_induct (P : α → Prop) (hseed : ∀ x ∈ seed, x ∈ U → P x)
    (hstep : ∀ s : List α, (∀ y ∈ s, P y) → ∀ x ∈ f s, x ∈ U → P x) : ∀ x ∈ seededLfp U seed f hf, P x := by
  have : ∀ n, ∀ x ∈ iter (ofRule U (seeded U seed f) (seeded_mono U seed hf) (seeded_bounded U seed f)).F n [],
      P x := by
    intro n
    induction n with
    | zero => intro x hx; simp [iter] at hx
    | succ n ih =>
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · rcases mem_seeded.mp hx with ⟨hx | hx, hU⟩
        · exact hseed x hx hU
        · exact hstep _ ih x hx hU
  exact this _

end Seeded

/-- The heads of the clauses passing the guard one of whose premises is in s. -/
def stepFrom (R : List (Clause α)) (g : Clause α → Bool) (s : List α) : List α :=
  (R.filter fun c => g c && c.body.any fun x => decide (x ∈ s)).map Clause.head

/-- The step derives the head of a clause passing the guard with a premise in s. -/
theorem mem_stepFrom {g : Clause α → Bool} {s : List α} {x : α} :
    x ∈ stepFrom R g s ↔ ∃ c ∈ R, (g c = true ∧ ∃ b ∈ c.body, b ∈ s) ∧ c.head = x := by
  simp only [stepFrom, List.mem_map, List.mem_filter, Bool.and_eq_true, any_mem_iff, and_assoc]

/-- More facts give the step no fewer heads. -/
theorem stepFrom_mono (R : List (Clause α)) (g : Clause α → Bool) :
    ∀ s t, Sub s t → Sub (stepFrom R g s) (stepFrom R g t) := by
  intro s t h x hx
  obtain ⟨c, hc, ⟨hg, b, hb, hbs⟩, rfl⟩ := mem_stepFrom.mp hx
  exact mem_stepFrom.mpr ⟨c, hc, ⟨hg, b, hb, h b hbs⟩, rfl⟩

/-! ## (2) Deletion, and (3) rules changed: DRed

The old program R over the old base facts B has the old store M; the new program R' over the new base facts B'. What
changed is read off the four lists: base facts deleted (in B, not B'), inserted (in B', not B), clauses removed (in R,
not R'), added (in R', not R). -/

/-- The overestimate's seeds: the old store's base facts that are deleted, and the heads of the removed clauses that
fire in the old store. -/
def overSeed (U : List α) (R : List (Clause α)) (B M : List α) (R' : List (Clause α)) (B' : List α) : List α :=
  M.filter (fun x => decide (x ∈ B) && decide (x ∉ B')) ++
    ((R.filter fun c => decide (c ∉ R') && fires U M c).map Clause.head)

/-- Step 1, the overestimate: from its seeds, closed along the old clauses that fire in the old store, through any
premise already overestimated. Every fact some derivation in the old store uses a deleted fact or a removed clause
in. -/
def overestimate (U : List α) (R : List (Clause α)) (B M : List α) (R' : List (Clause α)) (B' : List α) : List α :=
  seededLfp U (overSeed U R B M R' B') (stepFrom R (fires U M)) (stepFrom_mono R (fires U M))

/-- The rederive step's seeds: the old store minus the overestimate, and the overestimated facts still asserted. -/
def rdSeed (M O B' : List α) : List α :=
  M.filter (fun x => decide (x ∉ O)) ++ O.filter (fun x => decide (x ∈ B'))

/-- Step 2, rederive: the least model, above its seeds, of the new clauses whose heads are overestimated. -/
def rederive (U : List α) (R : List (Clause α)) (B M : List α) (R' : List (Clause α)) (B' : List α) : List α :=
  model U (R'.filter fun c => decide (c.head ∈ overestimate U R B M R' B'))
    (rdSeed M (overestimate U R B M R' B') B')

/-- Step 3's new facts: the inserted base facts not yet held, and the heads of the added clauses that fire. -/
def insSeed (U : List α) (R R' : List (Clause α)) (B' Rd : List α) : List α :=
  B'.filter (fun x => decide (x ∉ Rd)) ++
    ((R'.filter fun c => decide (c ∉ R) && fires U Rd c && decide (c.head ∉ Rd)).map Clause.head)

/-- DRed: overestimate, rederive, then insert semi-naively under the new clauses from step 3's new facts. -/
def dred (U : List α) (R : List (Clause α)) (B M : List α) (R' : List (Clause α)) (B' : List α) : List α :=
  seminaive U R' (rederive U R B M R' B' ++ insSeed U R R' B' (rederive U R B M R' B'))
    (insSeed U R R' B' (rederive U R B M R' B'))

section DRed
variable {B M B' : List α}

/-- The overestimate's seeds: a deleted base fact of the old store, or the head of a removed clause that fires there. -/
theorem mem_overSeed {x : α} :
    x ∈ overSeed U R B M R' B' ↔
      (x ∈ M ∧ x ∈ B ∧ x ∉ B') ∨ ∃ c ∈ R, (c ∉ R' ∧ c.head ∈ U ∧ Sub c.body M) ∧ c.head = x := by
  simp only [overSeed, List.mem_append, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq,
    fires_iff, and_assoc]

/-- A deleted base fact of the old store is overestimated. -/
theorem over_seedFact {x : α} (hxM : x ∈ M) (hxB : x ∈ B) (hxB' : x ∉ B') (hU : x ∈ U) :
    x ∈ overestimate U R B M R' B' :=
  seededLfp_seed (mem_overSeed.mpr (Or.inl ⟨hxM, hxB, hxB'⟩)) hU

/-- The head of a removed clause that fires in the old store is overestimated. -/
theorem over_seedRule {c : Clause α} (hc : c ∈ R) (hc' : c ∉ R') (hU : c.head ∈ U) (hb : Sub c.body M) :
    c.head ∈ overestimate U R B M R' B' :=
  seededLfp_seed (mem_overSeed.mpr (Or.inr ⟨c, hc, ⟨hc', hU, hb⟩, rfl⟩)) hU

/-- The head of an old clause firing in the old store with an overestimated premise is overestimated. -/
theorem over_step {c : Clause α} (hc : c ∈ R) (hU : c.head ∈ U) (hb : Sub c.body M) {b : α} (hbc : b ∈ c.body)
    (hbO : b ∈ overestimate U R B M R' B') : c.head ∈ overestimate U R B M R' B' :=
  seededLfp_step (mem_stepFrom.mpr ⟨c, hc, ⟨fires_iff.mpr ⟨hU, hb⟩, b, hbc, hbO⟩, rfl⟩) hU

/-- The overestimate deletes only what was there: it lies in the old store. -/
theorem overestimate_sub (hM : ClosedUnder U R M) : Sub (overestimate U R B M R' B') M := by
  apply seededLfp_least
  · intro x hx _
    rcases mem_overSeed.mp hx with ⟨hxM, _⟩ | ⟨c, hc, ⟨_, hU, hb⟩, rfl⟩
    · exact hxM
    · exact hM c hc hU hb
  · intro x hx _
    obtain ⟨c, hc, ⟨hg, _⟩, rfl⟩ := mem_stepFrom.mp hx
    obtain ⟨hU, hb⟩ := fires_iff.mp hg
    exact hM c hc hU hb

/-- The overestimate is one: every fact of the old store outside it is in the new least model. A fact the change loses
is overestimated. -/
theorem kept_in_new {N : List α} (hBU : Sub B U) (hM : IsModel U R B M) (hN : IsModel U R' B' N) :
    ∀ x ∈ M, x ∉ overestimate U R B M R' B' → x ∈ N := by
  have hMU := hM.sub_U hBU
  let O := overestimate U R B M R' B'
  let Q := M.filter fun x => decide (x ∈ O) || decide (x ∈ N)
  have hQ : Sub M Q := by
    apply hM.least
    · intro x hx
      have hxM := hM.base x hx
      apply List.mem_filter.mpr
      refine ⟨hxM, ?_⟩
      rcases Classical.em (x ∈ B') with h | h
      · exact or_decide (Or.inr (hN.base x h))
      · exact or_decide (Or.inl (over_seedFact hxM hx h (hMU x hxM)))
    · intro c hc hU hb
      have hbM : Sub c.body M := Sub.trans hb (sub_filter M _)
      apply List.mem_filter.mpr
      refine ⟨hM.closed c hc hU hbM, ?_⟩
      rcases Classical.em (c ∈ R') with hc' | hc'
      · rcases Classical.em (∃ b ∈ c.body, b ∈ O) with ⟨b, hbc, hbO⟩ | hno
        · exact or_decide (Or.inl (over_step hc hU hbM hbc hbO))
        · have hbN : Sub c.body N := by
            intro b hbc
            have := (List.mem_filter.mp (hb b hbc)).2
            simp only [Bool.or_eq_true, decide_eq_true_eq] at this
            rcases this with h | h
            · exact absurd ⟨b, hbc, h⟩ hno
            · exact h
          exact or_decide (Or.inr (hN.closed c hc' hU hbN))
      · exact or_decide (Or.inl (over_seedRule hc hc' hU hbM))
  intro x hx hxO
  have := (List.mem_filter.mp (hQ x hx)).2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · exact absurd h hxO
  · exact h

/-- What the change loses is overestimated: a fact of the old store missing from the full install over the new program
and base facts is in the overestimate. -/
theorem lost_sub_overestimate (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) {x : α} (hx : x ∈ M)
    (hn : x ∉ model U R' B') : x ∈ overestimate U R B M R' B' := by
  apply Classical.byContradiction
  intro hO
  exact hn (kept_in_new hBU hM (model_isModel R' hB'U) x hx hO)

/-- The rederived store is the least model of the new clauses with overestimated heads over its seeds. -/
theorem rederive_isModel (hBU : Sub B U) (hM : IsModel U R B M) :
    IsModel U (R'.filter fun c => decide (c.head ∈ overestimate U R B M R' B'))
      (rdSeed M (overestimate U R B M R' B') B') (rederive U R B M R' B') := by
  apply model_isModel
  have hMU := hM.sub_U hBU
  apply sub_append
  · exact Sub.trans (sub_filter M _) hMU
  · exact Sub.trans (sub_filter _ _) (Sub.trans (overestimate_sub hM.closed) hMU)

/-- Closed under the clauses is closed under any of them. -/
theorem closed_filter {s : List α} {p : Clause α → Bool} (h : ClosedUnder U R s) : ClosedUnder U (R.filter p) s :=
  fun c hc hU hb => h c (List.mem_filter.mp hc).1 hU hb

/-- The rederived store lies in the old store. -/
theorem rederive_sub_old (hBU : Sub B U) (hM : IsModel U R B M) : Sub (rederive U R B M R' B') M := by
  apply (rederive_isModel hBU hM).least
  · exact sub_append (sub_filter M _) (Sub.trans (sub_filter _ _) (overestimate_sub hM.closed))
  · intro c hc _ _
    have := (List.mem_filter.mp hc).2
    simp only [decide_eq_true_eq] at this
    exact overestimate_sub hM.closed _ this

/-- The rederived store lies in the new least model. -/
theorem rederive_sub_new {N : List α} (hBU : Sub B U) (hM : IsModel U R B M) (hN : IsModel U R' B' N) :
    Sub (rederive U R B M R' B') N := by
  apply (rederive_isModel hBU hM).least
  · apply sub_append
    · intro x hx
      obtain ⟨hxM, hxO⟩ := List.mem_filter.mp hx
      simp only [decide_eq_true_eq] at hxO
      exact kept_in_new hBU hM hN x hxM hxO
    · intro x hx
      obtain ⟨_, hxB⟩ := List.mem_filter.mp hx
      simp only [decide_eq_true_eq] at hxB
      exact hN.base x hxB
  · exact closed_filter hN.closed

/-- A kept clause (in the old program and the new) that fires in the rederived store has its head there. -/
theorem rederive_closed_kept (hBU : Sub B U) (hM : IsModel U R B M) {c : Clause α} (hc : c ∈ R) (hc' : c ∈ R')
    (hU : c.head ∈ U) (hb : Sub c.body (rederive U R B M R' B')) : c.head ∈ rederive U R B M R' B' := by
  have hRd := rederive_isModel (R' := R') (B' := B') hBU hM
  have hhM : c.head ∈ M := hM.closed c hc hU (Sub.trans hb (rederive_sub_old hBU hM))
  rcases Classical.em (c.head ∈ overestimate U R B M R' B') with hO | hO
  · exact hRd.closed c (List.mem_filter.mpr ⟨hc', by simp [hO]⟩) hU hb
  · exact hRd.base _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hhM, by simp [hO]⟩))

/-- Deletion, the rederive step suffices: where the change only deletes base facts and removes clauses, the old store
minus the overestimate plus what is rederived is exactly the new least model. -/
theorem shrink_rederive_exact (hBU : Sub B U) (hM : IsModel U R B M) (hR : ∀ c ∈ R', c ∈ R) (hB : Sub B' B) :
    Same (rederive U R B M R' B') (model U R' B') := by
  have hB'U : Sub B' U := Sub.trans hB hBU
  have hN := model_isModel R' hB'U
  refine ⟨rederive_sub_new hBU hM hN, hN.least _ ?_ ?_⟩
  · intro x hx
    have hxM := hM.base x (hB x hx)
    apply (rederive_isModel hBU hM).base
    rcases Classical.em (x ∈ overestimate U R B M R' B') with hO | hO
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hO, by simp [hx]⟩)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hxM, by simp [hO]⟩)
  · intro c hc hU hb
    exact rederive_closed_kept hBU hM (hR c hc) hc hU hb

/-- Step 3's new facts: an asserted fact not yet held, or the head of an added clause that fires and is not yet held. -/
theorem mem_insSeed {Rd : List α} {x : α} :
    x ∈ insSeed U R R' B' Rd ↔
      (x ∈ B' ∧ x ∉ Rd) ∨ ∃ c ∈ R', (c ∉ R ∧ (c.head ∈ U ∧ Sub c.body Rd) ∧ c.head ∉ Rd) ∧ c.head = x := by
  simp only [insSeed, List.mem_append, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq,
    fires_iff, and_assoc]

/-- Step 3 owes nothing but what its new facts fire: every new clause firing in the rederived store plus step 3's new
facts has its head there, or a premise among the new facts. -/
theorem insSeed_inv (hBU : Sub B U) (hM : IsModel U R B M) :
    SnInv U R' (rederive U R B M R' B' ++ insSeed U R R' B' (rederive U R B M R' B'))
      (insSeed U R R' B' (rederive U R B M R' B')) := by
  intro c hc hU hb
  let Rd := rederive U R B M R' B'
  rcases Classical.em (∃ b ∈ c.body, b ∈ insSeed U R R' B' Rd) with hd | hd
  · exact Or.inr hd
  · left
    have hbRd : Sub c.body Rd := by
      intro b hbc
      rcases List.mem_append.mp (hb b hbc) with h | h
      · exact h
      · exact absurd ⟨b, hbc, h⟩ hd
    rcases Classical.em (c ∈ R) with hcR | hcR
    · exact List.mem_append_left _ (rederive_closed_kept hBU hM hcR hc hU hbRd)
    · rcases Classical.em (c.head ∈ Rd) with hh | hh
      · exact List.mem_append_left _ hh
      · exact List.mem_append_right _ (mem_insSeed.mpr (Or.inr ⟨c, hc, ⟨hcR, ⟨hU, hbRd⟩, hh⟩, rfl⟩))

/-- DRed is exact: from the old least model, overestimating, rederiving and inserting semi-naively gives exactly the
full install over the new program and the new base facts, whatever the change: base facts deleted or inserted, clauses
removed or added. -/
theorem dred_correct (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) :
    Same (dred U R B M R' B') (model U R' B') := by
  have hN := model_isModel R' hB'U
  have hRdN : Sub (rederive U R B M R' B') (model U R' B') := rederive_sub_new hBU hM hN
  apply seminaive_spec (insSeed_inv hBU hM) hN
  · intro x hx
    rcases Classical.em (x ∈ rederive U R B M R' B') with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (mem_insSeed.mpr (Or.inl ⟨hx, h⟩))
  · apply sub_append hRdN
    intro x hx
    rcases mem_insSeed.mp hx with ⟨hx, _⟩ | ⟨c, hc, ⟨_, ⟨hU, hb⟩, _⟩, rfl⟩
    · exact hN.base x hx
    · exact hN.closed c hc hU (Sub.trans hb hRdN)

/-- Deletion: deleting base facts D from the old least model by DRed gives exactly the full install over what
remains. -/
theorem delete_correct (hBU : Sub B U) (hM : IsModel U R B M) (D : List α) :
    Same (dred U R B M R (B.filter fun x => decide (x ∉ D))) (model U R (B.filter fun x => decide (x ∉ D))) :=
  dred_correct hBU (Sub.trans (sub_filter B _) hBU) hM

/-- Rules changed, base facts kept: DRed over the old store gives exactly the full install of the new program. -/
theorem rules_correct (hBU : Sub B U) (hM : IsModel U R B M) (R' : List (Clause α)) :
    Same (dred U R B M R' B) (model U R' B) :=
  dred_correct hBU hBU hM

end DRed

/-- A change: base facts deleted and inserted, clauses removed and added (a reading's rules, ground). -/
structure Change (α : Type) where
  delFacts : List α := []
  insFacts : List α := []
  delRules : List (Clause α) := []
  insRules : List (Clause α) := []

/-- The base facts after the change: the deleted ones gone, the inserted ones added. -/
def Change.base (ch : Change α) (B : List α) : List α := B.filter (fun x => decide (x ∉ ch.delFacts)) ++ ch.insFacts

/-- The program after the change: the removed clauses gone, the added ones added. -/
def Change.prog (ch : Change α) (R : List (Clause α)) : List (Clause α) :=
  R.filter (fun c => decide (c ∉ ch.delRules)) ++ ch.insRules

/-- Apply a change to the old store by DRed. -/
def applyChange (U : List α) (R : List (Clause α)) (B M : List α) (ch : Change α) : List α :=
  dred U R B M (ch.prog R) (ch.base B)

/-- A readings change, incrementally: applied to the old least model, it gives exactly the full install over the new
program and base facts. -/
theorem applyChange_correct {B M : List α} (ch : Change α) (hBU : Sub B U) (hI : Sub ch.insFacts U)
    (hM : IsModel U R B M) : Same (applyChange U R B M ch) (model U (ch.prog R) (ch.base B)) :=
  dred_correct hBU (sub_append (Sub.trans (sub_filter B _) hBU) hI) hM

/-! ## (4) The cone -/

/-- The base facts that changed: deleted or inserted. -/
def changedFacts (B B' : List α) : List α :=
  B.filter (fun x => decide (x ∉ B')) ++ B'.filter (fun x => decide (x ∉ B))

/-- The clauses that changed: removed or added. -/
def changedRules (R R' : List (Clause α)) : List (Clause α) :=
  R.filter (fun c => decide (c ∉ R')) ++ R'.filter (fun c => decide (c ∉ R))

/-- The cone of a change: the changed base facts and the heads of the changed clauses, closed along the derivation
dependency of the old and the new clauses (a premise to its clause's head). -/
def cone (U : List α) (R : List (Clause α)) (B : List α) (R' : List (Clause α)) (B' : List α) : List α :=
  seededLfp U (changedFacts B B' ++ (changedRules R R').map Clause.head) (stepFrom (R ++ R') fun _ => true)
    (stepFrom_mono (R ++ R') fun _ => true)

/-- Reachable from the change along the derivation dependency: a changed base fact; the head of a changed clause; the
head of an old or a new clause one of whose premises is reachable. -/
inductive Reach (U : List α) (R : List (Clause α)) (B : List α) (R' : List (Clause α)) (B' : List α) : α → Prop
  | fact {x : α} : x ∈ changedFacts B B' → x ∈ U → Reach U R B R' B' x
  | rule {c : Clause α} : c ∈ changedRules R R' → c.head ∈ U → Reach U R B R' B' c.head
  | dep {c : Clause α} {x : α} : Reach U R B R' B' x → c ∈ R ++ R' → x ∈ c.body → c.head ∈ U →
      Reach U R B R' B' c.head

section Cone
variable {B M B' : List α}

/-- The cone is exactly what the change reaches along the derivation dependency. -/
theorem mem_cone_iff {x : α} : x ∈ cone U R B R' B' ↔ Reach U R B R' B' x := by
  constructor
  · intro hx
    apply seededLfp_induct (fun x => Reach U R B R' B' x) _ _ x hx
    · intro y hy hU
      rcases List.mem_append.mp hy with hy | hy
      · exact Reach.fact hy hU
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        exact Reach.rule hc hU
    · intro s ih y hy hU
      obtain ⟨c, hc, ⟨_, b, hb, hbs⟩, rfl⟩ := mem_stepFrom.mp hy
      exact Reach.dep (ih b hbs) hc hb hU
  · intro h
    induction h with
    | fact hx hU => exact seededLfp_seed (List.mem_append_left _ hx) hU
    | rule hc hU => exact seededLfp_seed (List.mem_append_right _ (List.mem_map_of_mem hc)) hU
    | dep _ hc hb hU ih => exact seededLfp_step (mem_stepFrom.mpr ⟨_, hc, ⟨rfl, _, hb, ih⟩, rfl⟩) hU

/-- The cone is closed along the new clauses' dependency. -/
theorem cone_dep : DepClosed U R' (cone U R B R' B') := by
  intro c hc hU b hb hbC
  exact seededLfp_step (mem_stepFrom.mpr ⟨c, List.mem_append_right _ hc, ⟨rfl, b, hb, hbC⟩, rfl⟩) hU

/-- The overestimate lies in the cone. -/
theorem overestimate_sub_cone : Sub (overestimate U R B M R' B') (cone U R B R' B') := by
  apply seededLfp_least
  · intro x hx hU
    rcases mem_overSeed.mp hx with ⟨_, hxB, hxB'⟩ | ⟨c, hc, ⟨hc', _, _⟩, rfl⟩
    · exact seededLfp_seed (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hxB, by simp [hxB']⟩))) hU
    · exact seededLfp_seed (List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_filter.mpr ⟨hc, by simp [hc']⟩)))) hU
  · intro x hx hU
    obtain ⟨c, hc, ⟨_, b, hb, hbC⟩, rfl⟩ := mem_stepFrom.mp hx
    exact seededLfp_step (mem_stepFrom.mpr ⟨c, List.mem_append_left _ hc, ⟨rfl, b, hb, hbC⟩, rfl⟩) hU

/-- The facts DRed examines: the overestimate (which the rederived facts lie in) and every fact its insertion step
adds. -/
def examined (U : List α) (R : List (Clause α)) (B M : List α) (R' : List (Clause α)) (B' : List α) : List α :=
  overestimate U R B M R' B' ++
    (dred U R B M R' B').filter fun x => decide (x ∉ rederive U R B M R' B')

/-- Step 3's new facts lie in the cone: an inserted base fact, or the head of an added clause. -/
theorem insSeed_sub_cone (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) :
    Sub (insSeed U R R' B' (rederive U R B M R' B')) (cone U R B R' B') := by
  intro x hx
  rcases mem_insSeed.mp hx with ⟨hxB', hxRd⟩ | ⟨c, hc, ⟨hcR, ⟨hU, _⟩, _⟩, rfl⟩
  · rcases Classical.em (x ∈ B) with hxB | hxB
    · -- an old base fact not rederived is impossible: it is kept or rederived
      exfalso
      apply hxRd
      apply (rederive_isModel hBU hM).base
      rcases Classical.em (x ∈ overestimate U R B M R' B') with hO | hO
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hO, by simp [hxB']⟩)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hM.base x hxB, by simp [hO]⟩)
    · exact seededLfp_seed (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hxB', by simp [hxB]⟩)))
        (hB'U x hxB')
  · exact seededLfp_seed (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_append_right _ (List.mem_filter.mpr ⟨hc, by simp [hcR]⟩)))) hU

/-- What the insertion step's store holds beyond the rederived store lies in the cone. -/
theorem dred_sub_rederive_cone (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) :
    ∀ x ∈ dred U R B M R' B', x ∈ rederive U R B M R' B' ∨ x ∈ cone U R B R' B' := by
  apply snIter_cone cone_dep _ _ _ (insSeed_sub_cone hBU hB'U hM)
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (insSeed_sub_cone hBU hB'U hM x hx)

/-- The work is bounded by the change's cone: every fact DRed examines is reachable from the changed base facts and
clauses along the derivation dependency. A change that touches nothing a fact depends on leaves it unexamined. -/
theorem examined_in_cone (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) :
    ∀ x ∈ examined U R B M R' B', Reach U R B R' B' x := by
  intro x hx
  apply mem_cone_iff.mp
  rcases List.mem_append.mp hx with hx | hx
  · exact overestimate_sub_cone x hx
  · obtain ⟨hxD, hxRd⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq] at hxRd
    rcases dred_sub_rederive_cone hBU hB'U hM x hxD with h | h
    · exact absurd h hxRd
    · exact h

/-- Outside the cone the incremental store is the old store: a fact the change cannot reach is neither lost nor
gained. -/
theorem unchanged_outside_cone (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) {x : α}
    (hx : ¬ Reach U R B R' B' x) : x ∈ dred U R B M R' B' ↔ x ∈ M := by
  have hxC : x ∉ cone U R B R' B' := fun h => hx (mem_cone_iff.mp h)
  constructor
  · intro h
    rcases dred_sub_rederive_cone hBU hB'U hM x h with h | h
    · exact rederive_sub_old hBU hM x h
    · exact absurd h hxC
  · intro h
    have hxO : x ∉ overestimate U R B M R' B' := fun h' => hxC (overestimate_sub_cone x h')
    apply snIter_sup
    apply List.mem_append_left
    exact (rederive_isModel hBU hM).base _ (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxO]⟩))

/-- And so for the full install: outside the cone the new least model holds exactly what the old one held. -/
theorem full_unchanged_outside_cone (hBU : Sub B U) (hB'U : Sub B' U) (hM : IsModel U R B M) {x : α}
    (hx : ¬ Reach U R B R' B' x) : x ∈ model U R' B' ↔ x ∈ M := by
  have h := dred_correct (R' := R') hBU hB'U hM
  rw [← unchanged_outside_cone hBU hB'U hM hx]
  exact ⟨h.2 x, h.1 x⟩

end Cone

/-! ## (2), (3) over strata, with negation -/

/-- A rule of a stratum: its head is derived when its positive premises hold and its negated premises do not, the
negated ones read from the frozen input of the stratum (the completed strata below). -/
structure Rule (α : Type) where
  head : α
  pos : List α
  neg : List α := []
deriving DecidableEq, Repr

/-- Whether the frozen input lacks every negated premise. -/
def enabled (L : List α) (r : Rule α) : Bool := r.neg.all fun x => decide (x ∉ L)

def Rule.clause (r : Rule α) : Clause α := ⟨r.head, r.pos⟩

/-- The stratum's clauses over a frozen input: the rules it enables, with their negated premises discharged. -/
def reduct (L : List α) (rs : List (Rule α)) : List (Clause α) := (rs.filter (enabled L)).map Rule.clause

/-- A stratum of rules as Finiteness's Stratum: for each frozen input, the Operator of its clauses. -/
def stratumOf (U : List α) (rs : List (Rule α)) : Stratum U := fun L => progOp U (reduct L rs)

/-- The full install of a stratified program: Finiteness's strata in order. -/
def install (U : List α) (prog : List (List (Rule α))) (P : List α) : List α :=
  stratified (prog.map (stratumOf U)) P

/-- Each stratum's store in the full install. -/
def installStages (U : List α) (prog : List (List (Rule α))) (P : List α) : List (List α) :=
  stages (prog.map (stratumOf U)) P

/-- A rule is enabled over L when L lacks every negated premise. -/
theorem enabled_iff {L : List α} {r : Rule α} : enabled L r = true ↔ ∀ x ∈ r.neg, x ∉ L := by
  simp [enabled, List.all_eq_true]

/-- The stratum's clauses over L are the clauses of the rules L enables. -/
theorem mem_reduct {L : List α} {rs : List (Rule α)} {c : Clause α} :
    c ∈ reduct L rs ↔ ∃ r ∈ rs, (∀ x ∈ r.neg, x ∉ L) ∧ r.clause = c := by
  simp only [reduct, List.mem_map, List.mem_filter, enabled_iff, and_assoc]

/-- A stratum reads its input under negation only at its negated premises. -/
theorem reduct_congr {L L' : List α} {rs : List (Rule α)} (h : ∀ r ∈ rs, ∀ x ∈ r.neg, x ∈ L ↔ x ∈ L') :
    reduct L rs = reduct L' rs := by
  unfold reduct
  congr 1
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [enabled_iff, enabled_iff]
  exact ⟨fun h' x hx hxL' => h' x hx ((h r hr x hx).2 hxL'), fun h' x hx hxL => h' x hx ((h r hr x hx).1 hxL)⟩

/-- Inputs the same as sets enable the same rules. -/
theorem reduct_same {L L' : List α} (rs : List (Rule α)) (h : Same L L') : reduct L rs = reduct L' rs :=
  reduct_congr fun _ _ x _ => ⟨h.1 x, h.2 x⟩

/-- A change below is a change of rules above: where the input only loses facts (deletions below), the stratum only
gains clauses (insertions above); where it only gains facts (insertions below), the stratum only loses clauses
(deletions above). -/
theorem reduct_antitone {L L' : List α} (rs : List (Rule α)) (h : Sub L L') : Sub (reduct L' rs) (reduct L rs) := by
  intro c hc
  obtain ⟨r, hr, hen, rfl⟩ := mem_reduct.mp hc
  exact mem_reduct.mpr ⟨r, hr, fun x hx hxL => hen x hx (h x hxL), rfl⟩

/-- Stores stratum by stratum, equal as sets. -/
def SameStages : List (List α) → List (List α) → Prop
  | [], [] => True
  | s :: l, t :: l' => Same s t ∧ SameStages l l'
  | _, _ => False

/-- The last stage, or d where there is none. -/
def lastOr : List (List α) → List α → List α
  | [], d => d
  | s :: l, _ => lastOr l s

/-- Finiteness's stratified install is the last stratum's store. -/
theorem stratified_eq_lastOr {U : List α} : ∀ (strata : List (Stratum U)) (P : List α),
    stratified strata P = lastOr (stages strata P) P
  | [], _ => rfl
  | St :: rest, P => stratified_eq_lastOr rest (lfp (St P) P)

/-- Stores the same stratum by stratum have the same last store. -/
theorem lastOr_same : ∀ {l l' : List (List α)} {d d' : List α}, SameStages l l' → Same d d' →
    Same (lastOr l d) (lastOr l' d')
  | [], [], _, _, _, h => h
  | _ :: l, _ :: l', _, _, ⟨hs, hl⟩, _ => lastOr_same (l := l) (l' := l') hl hs
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

/-- The full install's first stratum is the least model of its clauses over the input, and the rest start from it. -/
theorem installStages_cons (prog : List (List (Rule α))) (rs : List (Rule α)) (L : List α) :
    installStages U (rs :: prog) L =
      model U (reduct L rs) L :: installStages U prog (model U (reduct L rs) L) := rfl

/-- The full install depends on its input only as a set, stratum by stratum. -/
theorem installStages_same : ∀ (prog : List (List (Rule α))) {L L' : List α}, Sub L U → Same L L' →
    SameStages (installStages U prog L) (installStages U prog L')
  | [], _, _, _, _ => trivial
  | rs :: prog, L, L', hL, h => by
    rw [installStages_cons, installStages_cons, ← reduct_same rs h]
    exact ⟨model_same_base hL h, installStages_same prog (model_sub_U _ hL) (model_same_base hL h)⟩

/-- The incremental install, stratum by stratum: each stratum takes the change of its input (base facts deleted and
inserted, and through negation clauses enabled and disabled) and its program's change, by DRed over its old store; its
new store is the next stratum's new input. Strata the old install lacks are installed in full. -/
def incStages (U : List α) : List (List (Rule α)) → List (List (Rule α)) → List α → List α → List (List α) →
    List (List α)
  | rs :: rest, rs' :: rest', L, L', M :: olds =>
    dred U (reduct L rs) L M (reduct L' rs') L' ::
      incStages U rest rest' M (dred U (reduct L rs) L M (reduct L' rs') L') olds
  | _, prog', _, L', _ => installStages U prog' L'

/-- The incremental install of a readings change: the old program over the old input, its stores stratum by stratum,
the new program over the new input. -/
def incInstall (U : List α) (prog prog' : List (List (Rule α))) (P P' : List α) : List α :=
  lastOr (incStages U prog prog' P P' (installStages U prog P)) P'

/-- Stratum by stratum, the incremental install's stores are the full install's. -/
theorem incStages_correct : ∀ (prog prog' : List (List (Rule α))) {L L' L₀' : List α}, Sub L U → Sub L₀' U →
    Same L' L₀' → SameStages (incStages U prog prog' L L' (installStages U prog L)) (installStages U prog' L₀')
  | [], prog', L, L', L₀', _, hL₀', h => by
    show SameStages (installStages U prog' L') _
    exact installStages_same prog' (Sub.trans h.1 hL₀') h
  | _ :: _, [], _, _, _, _, _, _ => trivial
  | rs :: rest, rs' :: rest', L, L', L₀', hL, hL₀', h => by
    rw [installStages_cons, installStages_cons]
    show SameStages (dred U (reduct L rs) L (model U (reduct L rs) L) (reduct L' rs') L' :: _) _
    have hL' : Sub L' U := Sub.trans h.1 hL₀'
    have hM := model_isModel (reduct L rs) hL
    have hstage : Same (dred U (reduct L rs) L (model U (reduct L rs) L) (reduct L' rs') L')
        (model U (reduct L₀' rs') L₀') := by
      rw [← reduct_same rs' h]
      exact (dred_correct hL hL' hM).trans (model_same_base hL' h)
    exact ⟨hstage, incStages_correct rest rest' (model_sub_U _ hL) (model_sub_U _ hL₀') hstage⟩

/-- A readings change over a stratified program, incrementally: from the old install, taking each stratum's change by
DRed in order gives exactly the full install of the new program over the new input. -/
theorem incInstall_correct (prog prog' : List (List (Rule α))) {P P' : List α} (hP : Sub P U) (hP' : Sub P' U) :
    Same (incInstall U prog prog' P P') (install U prog' P') := by
  unfold incInstall install
  rw [stratified_eq_lastOr]
  exact lastOr_same (incStages_correct prog prog' hP hP' (Same.refl P')) (Same.refl P')

/-- Exactly the store: written out in the candidates' order, the incremental install is the full install's list. -/
theorem incInstall_inOrder (prog prog' : List (List (Rule α))) {P P' : List α} (hP : Sub P U) (hP' : Sub P' U) :
    inOrder U (incInstall U prog prog' P P') = inOrder U (install U prog' P') :=
  inOrder_eq (incInstall_correct prog prog' hP hP')

/-- Without negation an insertion only adds, over strata in order. -/
theorem install_insert_adds (prog : List (List (Rule α))) (hpos : ∀ rs ∈ prog, ∀ r ∈ rs, r.neg = [])
    {P P' : List α} (hP' : Sub P' U) (h : Sub P P') : Sub (install U prog P) (install U prog P') := by
  apply stratified_insert_adds _ _ hP' h
  intro St hSt L L' s _
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp hSt
  have : reduct L rs = reduct L' rs := reduct_congr fun r hr x hx => by simp [hpos rs hrs r hr] at hx
  show Sub (s ++ conseq U (reduct L rs) s) (s ++ conseq U (reduct L' rs) s)
  rw [this]
  exact Sub.refl _

/-! ### Negation only below -/

/-- The heads a stratum's rules derive. -/
def heads (rs : List (Rule α)) : List α := rs.map Rule.head

/-- Negation only below: no stratum negates a fact that it or a stratum above it derives. -/
def NegBelow : List (List (Rule α)) → Prop
  | [] => True
  | rs :: rest => (∀ r ∈ rs, ∀ x ∈ r.neg, ∀ rs' ∈ rs :: rest, x ∉ heads rs') ∧ NegBelow rest

/-- Negation only below, as a check. -/
def negBelowB : List (List (Rule α)) → Bool
  | [] => true
  | rs :: rest =>
    (rs.all fun r => r.neg.all fun x => (rs :: rest).all fun rs' => decide (x ∉ heads rs')) && negBelowB rest

/-- The check holds exactly when negation is only below. -/
theorem negBelowB_iff : ∀ (prog : List (List (Rule α))), negBelowB prog = true ↔ NegBelow prog
  | [] => by simp [negBelowB, NegBelow]
  | rs :: rest => by
    simp only [negBelowB, NegBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, negBelowB_iff rest]

/-- Each stratum reads under negation from its frozen input what it would read from the final store. -/
def ReadsFinal (U : List α) : List (List (Rule α)) → List α → Prop
  | [], _ => True
  | rs :: rest, L => reduct L rs = reduct (install U (rs :: rest) L) rs ∧ ReadsFinal U rest (model U (reduct L rs) L)

/-- A stratum adds only the heads of its rules. -/
theorem model_sub_heads {L : List α} (rs : List (Rule α)) (hL : Sub L U) :
    Sub (model U (reduct L rs) L) (L ++ heads rs) := by
  apply (model_isModel _ hL).least _ (sub_append_left _ _)
  intro c hc _ _
  obtain ⟨r, hr, _, rfl⟩ := mem_reduct.mp hc
  exact List.mem_append_right _ (List.mem_map_of_mem hr)

/-- The install adds only the heads of its strata's rules. -/
theorem install_sub_heads : ∀ (prog : List (List (Rule α))) {L : List α}, Sub L U →
    ∀ x ∈ install U prog L, x ∈ L ∨ ∃ rs ∈ prog, x ∈ heads rs
  | [], _, _, x, hx => Or.inl hx
  | rs :: rest, L, hL, x, hx => by
    rcases install_sub_heads rest (model_sub_U _ hL) x hx with h | ⟨rs', hrs', h⟩
    · rcases List.mem_append.mp (model_sub_heads rs hL x h) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rs, by simp, h⟩
    · exact Or.inr ⟨rs', List.mem_cons_of_mem _ hrs', h⟩

/-- Negation only below makes the frozen read the final one: where no stratum negates a fact it or a stratum above it
derives, every stratum's rules are enabled over its input exactly as over the final store. -/
theorem negBelow_reads_final : ∀ (prog : List (List (Rule α))) {L : List α}, NegBelow prog → Sub L U →
    ReadsFinal U prog L
  | [], _, _, _ => trivial
  | rs :: rest, L, ⟨hneg, hrest⟩, hL => by
    refine ⟨reduct_congr fun r hr x hx => ⟨fun h => P_sub_stratified _ L hL x h, fun h => ?_⟩,
      negBelow_reads_final rest hrest (model_sub_U _ hL)⟩
    rcases install_sub_heads (rs :: rest) hL x h with h | ⟨rs', hrs', h'⟩
    · exact h
    · exact absurd h' (hneg r hr x hx rs' hrs')

/-! ## (5) Exhibits, checked by `decide` -/

namespace Exhibit

inductive Node | a | b | c | d
deriving DecidableEq, Repr

/-- Facts: a link from x to y, a path from x to y, x is a node, x is cut off from a. -/
inductive F
  | link (x y : Node)
  | path (x y : Node)
  | node (x : Node)
  | cut (x : Node)
deriving DecidableEq, Repr

open Node F

/-- The candidates. -/
def U1 : List F :=
  [link a b, link b d, link a c, link c d, path a b, path b d, path a c, path c d, path a d, node d, cut d]

/-- Paths, ground over these links: a link is a path; a path then a link is a path. a reaches d two ways, through b
and through c. -/
def paths : List (Clause F) :=
  [⟨path a b, [link a b]⟩, ⟨path b d, [link b d]⟩, ⟨path a c, [link a c]⟩, ⟨path c d, [link c d]⟩,
   ⟨path a d, [path a b, link b d]⟩, ⟨path a d, [path a c, link c d]⟩]

def viaB : List F := [link a b, link b d]
def both : List F := [link a b, link b d, link a c, link c d]

/- An insertion: the route through c is added to the route through b. The semi-naive round fires only clauses with
a new premise: it derives the paths over the new links, not path a d again. -/
set_option maxRecDepth 100000 in
example : snNew U1 paths (model U1 paths viaB ++ [link a c, link c d]) [link a c, link c d] = [path a c, path c d] := by
  decide
set_option maxRecDepth 100000 in
example : inOrder U1 (insertInc U1 paths (model U1 paths viaB) [link a c, link c d]) =
    inOrder U1 (model U1 paths (viaB ++ [link a c, link c d])) := by decide
set_option maxRecDepth 100000 in
example : inOrder U1 (insertInc U1 paths (model U1 paths viaB) [link a c, link c d]) =
    [link a b, link b d, link a c, link c d, path a b, path b d, path a c, path c d, path a d] := by decide

/- A deletion, with a fact rederived through another path (the case DRed exists for): deleting link a b
overestimates path a b and path a d; path a d is rederived through c; path a b is gone. -/
def delAB : List F := both.filter fun x => decide (x ∉ [link a b])

set_option maxRecDepth 100000 in
example : path a d ∈ overestimate U1 paths both (model U1 paths both) paths delAB ∧
    path a b ∈ overestimate U1 paths both (model U1 paths both) paths delAB ∧
    path c d ∉ overestimate U1 paths both (model U1 paths both) paths delAB := by decide
set_option maxRecDepth 100000 in
example : path a d ∈ rederive U1 paths both (model U1 paths both) paths delAB ∧
    path a b ∉ rederive U1 paths both (model U1 paths both) paths delAB := by decide
set_option maxRecDepth 100000 in
example : inOrder U1 (dred U1 paths both (model U1 paths both) paths delAB) = inOrder U1 (model U1 paths delAB) := by
  decide
set_option maxRecDepth 100000 in
example : inOrder U1 (dred U1 paths both (model U1 paths both) paths delAB) =
    [link b d, link a c, link c d, path b d, path a c, path c d, path a d] := by decide

/- A rule removed: dropping the clause for path a d through b overestimates path a d, which is rederived through c;
dropping both clauses for path a d deletes it. -/
def noViaB : List (Clause F) := paths.filter fun c => decide (c ≠ ⟨path a d, [path a b, link b d]⟩)
def noAD : List (Clause F) := paths.filter fun c => decide (c.head ≠ path a d)

set_option maxRecDepth 100000 in
example : path a d ∈ overestimate U1 paths both (model U1 paths both) noViaB both ∧
    path a d ∈ dred U1 paths both (model U1 paths both) noViaB both := by decide
set_option maxRecDepth 100000 in
example : inOrder U1 (dred U1 paths both (model U1 paths both) noViaB both) = inOrder U1 (model U1 noViaB both) := by
  decide
set_option maxRecDepth 100000 in
example : path a d ∉ dred U1 paths both (model U1 paths both) noAD both ∧
    inOrder U1 (dred U1 paths both (model U1 paths both) noAD both) = inOrder U1 (model U1 noAD both) := by decide

/- The same change as a readings change: remove a clause and delete a base fact at once. -/
set_option maxRecDepth 100000 in
example : inOrder U1 (applyChange U1 paths both (model U1 paths both)
      { delFacts := [link a c], delRules := [⟨path a d, [path a b, link b d]⟩] }) =
    inOrder U1 (model U1 (noViaB) (both.filter fun x => decide (x ∉ [link a c]))) := by decide

/- The cone: deleting link a c reaches path a c and path a d, not path a b or path b d. -/
set_option maxRecDepth 100000 in
example : path a d ∈ cone U1 paths both paths (both.filter fun x => decide (x ∉ [link a c])) ∧
    path a b ∉ cone U1 paths both paths (both.filter fun x => decide (x ∉ [link a c])) ∧
    path b d ∉ cone U1 paths both paths (both.filter fun x => decide (x ∉ [link a c])) := by decide

/- Two strata with negation. Below, the paths; above, d is cut off from a when d is a node and there is no path from
a to d. -/
def pathRules : List (Rule F) := paths.map fun c => { head := c.head, pos := c.body }
def cutRules : List (Rule F) := [{ head := cut d, pos := [node d], neg := [path a d] }]
def prog2 : List (List (Rule F)) := [pathRules, cutRules]

def before : List F := [link a b, link b d, node d]
def after : List F := [link b d, node d]

set_option maxRecDepth 100000 in
example : NegBelow prog2 := (negBelowB_iff prog2).mp (by decide)

/- Deleting link a b below deletes path a b and path a d there, and so above inserts the clause 'cut d if node d':
a deletion below is an insertion above. -/
set_option maxRecDepth 100000 in
example : reduct (model U1 (reduct before pathRules) before) cutRules = [] ∧
    reduct (model U1 (reduct after pathRules) after) cutRules = [⟨cut d, [node d]⟩] := by decide
set_option maxRecDepth 100000 in
example : cut d ∉ install U1 prog2 before ∧ cut d ∈ incInstall U1 prog2 prog2 before after := by decide
set_option maxRecDepth 100000 in
example : inOrder U1 (incInstall U1 prog2 prog2 before after) = inOrder U1 (install U1 prog2 after) := by decide
set_option maxRecDepth 100000 in
example : inOrder U1 (incInstall U1 prog2 prog2 before after) = [link b d, path b d, node d, cut d] := by decide

/- And the reverse: inserting link a b below deletes cut d above. -/
set_option maxRecDepth 100000 in
example : cut d ∈ install U1 prog2 after ∧ cut d ∉ incInstall U1 prog2 prog2 after before ∧
    inOrder U1 (incInstall U1 prog2 prog2 after before) = inOrder U1 (install U1 prog2 before) := by decide

end Exhibit

end Incremental
