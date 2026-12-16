/-
The paper's Lemma 1 (Finiteness), for the derivation of one stratum and then of strata taken in order.

A population is a finite set of facts, held here as a list read as a set (membership and inclusion, not order or
repetition). The candidates U are the typed candidate fact space G_S(A) of the paper's equation (candidates): finite
because the schema has finitely many fact types of finite arity and A is finite. Within a stratum the
immediate-consequence operator F is inflationary (it keeps what it is given), monotone (more facts derive no fewer),
and stays among the candidates. Then iterating F from a population P inside U reaches a fixed point within |U| steps,
that fixed point lies above P, and it is below every F-closed set above P: the least fixed point, reached by
iteration in finitely many steps (Knaster-Tarski and Kleene, for a finite lattice).

Strata are evaluated in order. A stratum's operator may read the completed lower strata in any way, negation
included, since those are frozen while the stratum is evaluated; it is required to be inflationary, monotone and
bounded only in the facts it is building, for each frozen lower state. The whole derivation then ends within
(number of strata) * |U| steps, and each stratum's result is its least model above the stratum before.

What is assumed rather than proved here is how U is had: that the value-introducing rules lie on no cycle, so that
the values they add, and with them the candidates, are finite (the first paragraph of the paper's proof).
-/
namespace Finiteness

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

/-- s ⊆ t as sets. -/
def Sub (s t : List α) : Prop := ∀ x ∈ s, x ∈ t

theorem Sub.refl (s : List α) : Sub s s := fun _ h => h
theorem Sub.trans {s t u : List α} (h1 : Sub s t) (h2 : Sub t u) : Sub s u := fun x h => h2 x (h1 x h)

/-- What a stratum's operator must be: inflationary, monotone, and inside the candidates. -/
structure Operator (U : List α) where
  F : List α → List α
  inflationary : ∀ s, Sub s (F s)
  monotone : ∀ s t, Sub s t → Sub (F s) (F t)
  bounded : ∀ s, Sub s U → Sub (F s) U

/-- F applied n times. -/
def iter (F : List α → List α) : Nat → List α → List α
  | 0, s => s
  | n + 1, s => F (iter F n s)

/-- How many candidates a population holds. -/
def cnt (U s : List α) : Nat := (U.filter fun x => decide (x ∈ s)).length

theorem filter_len_le (U : List α) (p q : α → Bool) (h : ∀ x ∈ U, p x = true → q x = true) :
    (U.filter p).length ≤ (U.filter q).length := by
  induction U with
  | nil => simp
  | cons y U ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    cases hp : p y <;> cases hq : q y <;> simp [hp, hq] <;> try omega
    exact absurd (h y (by simp) hp) (by simp [hq])

theorem filter_len_lt (U : List α) (p q : α → Bool) (h : ∀ x ∈ U, p x = true → q x = true)
    (x : α) (hx : x ∈ U) (hqx : q x = true) (hpx : p x = false) :
    (U.filter p).length < (U.filter q).length := by
  induction U with
  | nil => simp at hx
  | cons y U ih =>
    have hle := filter_len_le U p q (fun z hz => h z (by simp [hz]))
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [hqx, hpx]; omega
    · have ih' := ih (fun z hz => h z (by simp [hz])) hx
      cases hp : p y <;> cases hq : q y <;> simp [hp, hq] <;> try omega
      exact absurd (h y (by simp) hp) (by simp [hq])

theorem cnt_le_length (U s : List α) : cnt U s ≤ U.length := List.length_filter_le _ _

section OneStratum
variable {U : List α} (O : Operator U)

theorem iter_sub_U {P : List α} (hP : Sub P U) : ∀ n, Sub (iter O.F n P) U
  | 0 => hP
  | n + 1 => O.bounded _ (iter_sub_U hP n)

theorem P_sub_iter (P : List α) : ∀ n, Sub P (iter O.F n P)
  | 0 => Sub.refl P
  | n + 1 => Sub.trans (P_sub_iter P n) (O.inflationary _)

/-- Fixed as a set: F adds nothing. -/
def Fixed (s : List α) : Prop := Sub (O.F s) s

theorem fixed_persists {s : List α} (h : Fixed O s) : Fixed O (O.F s) :=
  O.monotone _ _ h

theorem fixed_from (P : List α) (k : Nat) (h : Fixed O (iter O.F k P)) :
    ∀ n, k ≤ n → Fixed O (iter O.F n P) := by
  intro n hn
  induction n with
  | zero => have : k = 0 := by omega
            subst this; exact h
  | succ n ih =>
    by_cases hk : k = n + 1
    · subst hk; exact h
    · exact fixed_persists O (ih (by omega))

/-- Each step that adds a fact adds a candidate the population did not hold. -/
theorem cnt_grows (P : List α) (hP : Sub P U) :
    ∀ n, (∀ k, k < n → ¬ Fixed O (iter O.F k P)) → n ≤ cnt U (iter O.F n P) := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
    intro hnot
    have h1 := ih (fun k hk => hnot k (by omega))
    have hn := hnot n (by omega)
    have : ∃ x, x ∈ O.F (iter O.F n P) ∧ x ∉ iter O.F n P := by
      apply Classical.byContradiction
      intro hno
      apply hn
      intro x hx
      apply Classical.byContradiction
      intro hxn
      exact hno ⟨x, hx, hxn⟩
    obtain ⟨x, hxF, hxs⟩ := this
    have hxU : x ∈ U := O.bounded _ (iter_sub_U O hP n) x hxF
    have hlt : cnt U (iter O.F n P) < cnt U (iter O.F (n + 1) P) := by
      unfold cnt
      apply filter_len_lt U _ _ (fun z _ hz => by
        simp only [decide_eq_true_eq] at hz ⊢
        exact O.inflationary _ z hz) x hxU
      · exact decide_eq_true hxF
      · simp [hxs]
    omega

/-- Iteration from a population inside the candidates is fixed within |U| steps. -/
theorem fixed_at_length (P : List α) (hP : Sub P U) : Fixed O (iter O.F U.length P) := by
  have : ∃ k, k ≤ U.length ∧ Fixed O (iter O.F k P) := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ k, k < U.length + 1 → ¬ Fixed O (iter O.F k P) :=
      fun k hk hf => hno ⟨k, by omega, hf⟩
    have h1 := cnt_grows O P hP (U.length + 1) hall
    have h2 := cnt_le_length U (iter O.F (U.length + 1) P)
    omega
  obtain ⟨k, hk, hf⟩ := this
  exact fixed_from O P k hf U.length hk

/-- The least fixed point above P, by iteration. -/
def lfp (P : List α) : List α := iter O.F U.length P

/-- Lemma 1 for one stratum: the iteration's result is a fixed point above P, reached within |U| steps, and below
every F-closed set above P. -/
theorem lfp_spec (P : List α) (hP : Sub P U) :
    Fixed O (lfp O P) ∧ Sub P (lfp O P) ∧ Sub (lfp O P) U ∧
      ∀ Q, Sub P Q → Fixed O Q → Sub (lfp O P) Q := by
  refine ⟨fixed_at_length O P hP, P_sub_iter O P _, iter_sub_U O hP _, ?_⟩
  intro Q hPQ hQ
  have : ∀ n, Sub (iter O.F n P) Q := by
    intro n
    induction n with
    | zero => exact hPQ
    | succ n ih => exact Sub.trans (O.monotone _ _ ih) hQ
  exact this _

end OneStratum

/-! ## Strata in order -/

/-- A stratum: for each frozen state of the strata below it, an operator on the facts it builds. It may read the
frozen state in any way, negation included. -/
abbrev Stratum (U : List α) := List α → Operator U

/-- The strata evaluated in order: each from the state the ones below it left, that state frozen while it runs. -/
def stratified {U : List α} : List (Stratum U) → List α → List α
  | [], P => P
  | St :: rest, P => stratified rest (lfp (St P) P)

/-- The steps the stratified derivation takes: |U| for each stratum. -/
def steps {U : List α} (strata : List (Stratum U)) : Nat := strata.length * U.length

/-- Each stratum's result, starting from what the strata below it left. -/
def stages {U : List α} : List (Stratum U) → List α → List (List α)
  | [], _ => []
  | St :: rest, P => lfp (St P) P :: stages rest (lfp (St P) P)

theorem stratified_sub_U {U : List α} (strata : List (Stratum U)) (P : List α) (hP : Sub P U) :
    Sub (stratified strata P) U := by
  induction strata generalizing P with
  | nil => exact hP
  | cons St rest ih => exact ih _ ((lfp_spec (St P) P hP).2.2.1)

/-- Lemma 1 for strata in order: from a population inside the candidates, the stratified derivation ends inside the
candidates within (number of strata) * |U| steps, it holds P, and each stratum's result is a fixed point of that
stratum's operator (for the state below it, frozen) that lies below every closed set above that state: the
stratified least model. -/
theorem stratified_spec {U : List α} (St : Stratum U) (rest : List (Stratum U)) (P : List α) (hP : Sub P U) :
    let R := lfp (St P) P
    Fixed (St P) R ∧ Sub P R ∧ (∀ Q, Sub P Q → Fixed (St P) Q → Sub R Q) ∧
      Sub (stratified (St :: rest) P) U ∧ stratified (St :: rest) P = stratified rest R := by
  have h := lfp_spec (St P) P hP
  exact ⟨h.1, h.2.1, h.2.2.2, stratified_sub_U _ P hP, rfl⟩

theorem P_sub_stratified {U : List α} (strata : List (Stratum U)) (P : List α) (hP : Sub P U) :
    Sub P (stratified strata P) := by
  induction strata generalizing P with
  | nil => exact Sub.refl P
  | cons St rest ih =>
    have h := lfp_spec (St P) P hP
    exact Sub.trans h.2.1 (ih _ h.2.2.1)

/-! ## Operators from rules -/

/-- A stratum's operator from its rules: what the rules derive from s, added to s. A rule (or the union of a stratum's
rules) only has to be monotone and to stay among the candidates; the operator is then inflationary by construction. -/
def ofRule (U : List α) (r : List α → List α) (hm : ∀ s t, Sub s t → Sub (r s) (r t))
    (hb : ∀ s, Sub (r s) U) :
    Operator U where
  F s := s ++ r s
  inflationary s := fun x hx => List.mem_append.mpr (Or.inl hx)
  monotone s t h := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append.mpr (Or.inl (h x hx))
    · exact List.mem_append.mpr (Or.inr (hm s t h x hx))
  bounded s hs := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hs x hx
    · exact hb s x hx

/-! ## Theorem 1 (State-transfer semantics), over Lemma 1 -/

/-- A constraint: the bindings that offend it in a population, and whether it is alethic (it rejects the commit) or
deontic (it warns and commits). -/
structure Constraint (α β : Type) where
  offends : List α → List β
  alethic : Bool

/-- What a schema gives the command: its candidates, its strata, its constraints. -/
structure Schema (α β : Type) [DecidableEq α] where
  U : List α
  strata : List (Stratum U)
  constraints : List (Constraint α β)

variable {β : Type}

/-- The violations of a population: each constraint with the bindings that offend it. -/
def violations (S : Schema α β) (P : List α) : List (Constraint α β × List β) :=
  S.constraints.map fun c => (c, c.offends P)

/-- Whether some alethic constraint is offended. -/
def rejects (S : Schema α β) (P : List α) : Bool :=
  S.constraints.any fun c => c.alethic && !(c.offends P).isEmpty

/-- create_S: resolve adds the input's facts to the state, derive runs the strata to their fixed points, validate
takes the violations, and the state is the derived population when no alethic constraint is offended and the state
as it was otherwise. The output is the derived population and its violations. -/
def create (S : Schema α β) (I D : List α) : (List α × List (Constraint α β × List β)) × List α :=
  let P' := D ++ I
  let P'' := stratified S.strata P'
  ((P'', violations S P''), if rejects S P'' then D else P'')

/-- Theorem 1: from a state and an input inside the candidates, create's next state is the stratified derivation of
the resolved population when it offends no alethic constraint, the state unchanged otherwise; the derivation holds
the resolved facts and stays among the candidates; and a deontic constraint never blocks the commit. -/
theorem create_spec (S : Schema α β) (I D : List α) (hD : Sub D S.U) (hI : Sub I S.U) :
    let P'' := stratified S.strata (D ++ I)
    (create S I D).2 = (if rejects S P'' then D else P'') ∧
      Sub (D ++ I) P'' ∧ Sub P'' S.U ∧
      ((∀ c ∈ S.constraints, c.alethic = false) → (create S I D).2 = P'') := by
  have hP : Sub (D ++ I) S.U := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · exact hI x hx
  refine ⟨rfl, P_sub_stratified _ _ hP, stratified_sub_U _ _ hP, ?_⟩
  intro hdeon
  have : rejects S (stratified S.strata (D ++ I)) = false := by
    unfold rejects
    rw [List.any_eq_false]
    intro c hc
    simp [hdeon c hc]
  simp [create, this]

/-- Rejection leaves the state as it was. -/
theorem create_rejected (S : Schema α β) (I D : List α) (h : rejects S (stratified S.strata (D ++ I)) = true) :
    (create S I D).2 = D := by
  simp [create, h]

/-! ## Rules that map facts, and an example with negation across strata -/

/-- A rule that derives a fact from each fact it maps, kept to the candidates: monotone and bounded by
construction. -/
def mapRule (U : List α) (f : α → Option α) (s : List α) : List α :=
  (s.filterMap f).filter (fun x => decide (x ∈ U))

theorem mapRule_mono (U : List α) (f : α → Option α) :
    ∀ s t, Sub s t → Sub (mapRule U f s) (mapRule U f t) := by
  intro s t h x hx
  simp only [mapRule, List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at hx ⊢
  obtain ⟨⟨y, hy, hfy⟩, hxU⟩ := hx
  exact ⟨⟨y, h y hy, hfy⟩, hxU⟩

theorem mapRule_bounded (U : List α) (f : α → Option α) : ∀ s, Sub (mapRule U f s) U := by
  intro s x hx
  simp only [mapRule, List.mem_filter, decide_eq_true_eq] at hx
  exact hx.2

def mapOp (U : List α) (f : α → Option α) : Operator U :=
  ofRule U (mapRule U f) (mapRule_mono U f) (mapRule_bounded U f)

/-! ## A subset constraint and a derivation rule are one sentence read two ways

"If some A R some B then that A S that B" and "A S B if A R B" both say that what the antecedent's path reaches,
projected onto the consequent's roles, is among the consequent's facts. Read as a constraint, a binding the
population lacks is a violation; read as a rule, it is derived. With one rule r for the path and its projection: the
constraint's violations are the facts r derives that the population does not hold, the population is closed under
the rule exactly when the constraint has none, and the derived population never has any. An equality constraint is
the closure under both directions' rules. -/

/-- The subset constraint of a rule: the facts the rule would derive that the population does not hold. -/
def subsetViolations (r : List α → List α) (P : List α) : List α := (r P).filter fun x => decide (x ∉ P)

/-- Closed under the rule exactly when the subset constraint is satisfied. -/
theorem fixed_iff_no_violations (U : List α) (r : List α → List α) (hm : ∀ s t, Sub s t → Sub (r s) (r t))
    (hb : ∀ s, Sub (r s) U) (P : List α) :
    Fixed (ofRule U r hm hb) P ↔ subsetViolations r P = [] := by
  constructor
  · intro hf
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    simp only [subsetViolations, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2 (hf x (List.mem_append.mpr (Or.inr hx.1)))
  · intro hv x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hx
    · apply Classical.byContradiction
      intro hn
      have : x ∈ subsetViolations r P := by
        simp only [subsetViolations, List.mem_filter, decide_eq_true_eq]
        exact ⟨hx, hn⟩
      rw [hv] at this
      simp at this

/-- Deriving discharges the subset constraint: the stratum's least model violates none of it. -/
theorem lfp_satisfies_subset (U : List α) (r : List α → List α) (hm : ∀ s t, Sub s t → Sub (r s) (r t))
    (hb : ∀ s, Sub (r s) U) (P : List α) (hP : Sub P U) :
    subsetViolations r (lfp (ofRule U r hm hb) P) = [] :=
  (fixed_iff_no_violations U r hm hb _).mp (lfp_spec (ofRule U r hm hb) P hP).1

/-- The least model of a rule is the least population above P that satisfies its subset constraint: the derived
fact type holds exactly what the constraint requires and nothing more. -/
theorem lfp_least_satisfying (U : List α) (r : List α → List α) (hm : ∀ s t, Sub s t → Sub (r s) (r t))
    (hb : ∀ s, Sub (r s) U) (P Q : List α) (hP : Sub P U) (hPQ : Sub P Q) (hQ : subsetViolations r Q = []) :
    Sub (lfp (ofRule U r hm hb) P) Q :=
  (lfp_spec (ofRule U r hm hb) P hP).2.2.2 Q hPQ ((fixed_iff_no_violations U r hm hb Q).mpr hQ)

/-- An equality constraint is the subset constraint both ways: satisfied exactly when the population is closed
under both directions' rules. -/
theorem equality_iff_closed_both (U : List α) (r₁ r₂ : List α → List α)
    (hm₁ : ∀ s t, Sub s t → Sub (r₁ s) (r₁ t)) (hb₁ : ∀ s, Sub (r₁ s) U)
    (hm₂ : ∀ s t, Sub s t → Sub (r₂ s) (r₂ t)) (hb₂ : ∀ s, Sub (r₂ s) U) (P : List α) :
    (subsetViolations r₁ P = [] ∧ subsetViolations r₂ P = []) ↔
      (Fixed (ofRule U r₁ hm₁ hb₁) P ∧ Fixed (ofRule U r₂ hm₂ hb₂) P) := by
  rw [fixed_iff_no_violations, fixed_iff_no_violations]

/-! ## One sentence, two enforcements

A derivation is an alethic constraint that fills from the source facts where a constraint on an asserted fact type
rejects: the sentence is the same, and which it does is said by its consequent fact type (derived, or asserted), not
by the sentence. A schema's sentences are each a rule over the populations (what the antecedent's path reaches,
projected onto the consequent's roles) and a mark of whether the consequent is derived. The derived ones fill, as one
stratum; the asserted ones check, as alethic constraints. Then every sentence holds in every state create commits,
whichever its enforcement, and the filling ones never reject. -/

structure Sentence (U : List α) where
  rule : List α → List α
  monotone : ∀ s t, Sub s t → Sub (rule s) (rule t)
  bounded : ∀ s, Sub (rule s) U
  /-- whether the consequent fact type is derived: then the sentence fills, else it checks -/
  derived : Bool

/-- What every filling sentence derives from s. -/
def fillRule (U : List α) (ss : List (Sentence U)) (s : List α) : List α :=
  (ss.filter (·.derived)).flatMap fun x => x.rule s

theorem fillRule_monotone (U : List α) (ss : List (Sentence U)) :
    ∀ s t, Sub s t → Sub (fillRule U ss s) (fillRule U ss t) := by
  intro s t h x hx
  simp only [fillRule, List.mem_flatMap] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, y.monotone s t h x hxy⟩

theorem fillRule_bounded (U : List α) (ss : List (Sentence U)) : ∀ s, Sub (fillRule U ss s) U := by
  intro s x hx
  simp only [fillRule, List.mem_flatMap] at hx
  obtain ⟨y, _, hxy⟩ := hx
  exact y.bounded s x hxy

/-- The schema a list of sentences gives: the filling ones as one stratum, the checking ones as alethic
constraints whose violations are the subset constraint's. -/
def sentenceSchema (U : List α) (ss : List (Sentence U)) : Schema α α where
  U := U
  strata := [fun _ => ofRule U (fillRule U ss) (fillRule_monotone U ss) (fillRule_bounded U ss)]
  constraints := (ss.filter (fun x => !x.derived)).map fun x => ⟨subsetViolations x.rule, true⟩

/-- Every sentence holds in every state create commits, whether it fills or checks. -/
theorem sentences_hold (U : List α) (ss : List (Sentence U)) (I D : List α) (hD : Sub D U) (hI : Sub I U)
    (hc : rejects (sentenceSchema U ss) (stratified (sentenceSchema U ss).strata (D ++ I)) = false) :
    ∀ x ∈ ss, subsetViolations x.rule (create (sentenceSchema U ss) I D).2 = [] := by
  have hP : Sub (D ++ I) U := fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact hD y hy
    · exact hI y hy
  have hstate : (create (sentenceSchema U ss) I D).2 = stratified (sentenceSchema U ss).strata (D ++ I) := by
    simp [create, hc]
  intro x hx
  rw [hstate]
  cases hd : x.derived with
  | true =>
    -- a filling sentence: the stratum's least model is closed under every filling rule, this one among them
    have hfix := (lfp_spec (ofRule U (fillRule U ss) (fillRule_monotone U ss) (fillRule_bounded U ss))
      (D ++ I) hP).1
    simp only [sentenceSchema, stratified]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    simp only [subsetViolations, List.mem_filter, decide_eq_true_eq] at hy
    apply hy.2
    apply hfix y
    apply List.mem_append.mpr
    right
    simp only [fillRule, List.mem_flatMap, List.mem_filter]
    exact ⟨x, ⟨hx, hd⟩, hy.1⟩
  | false =>
    -- a checking sentence: create committed, so no alethic constraint is offended, this one among them
    simp only [rejects, List.any_eq_false] at hc
    have := hc ⟨subsetViolations x.rule, true⟩ (by
      simp only [sentenceSchema, List.mem_map, List.mem_filter]
      exact ⟨x, ⟨hx, by simp [hd]⟩, rfl⟩)
    simpa using this

/-- A filling sentence never rejects: none of the schema's constraints is a filling sentence's, so whether create
commits is decided by the checking sentences alone. -/
theorem fill_never_rejects (U : List α) (ss : List (Sentence U)) (P : List α)
    (h : ∀ x ∈ ss, x.derived = false → subsetViolations x.rule P = []) :
    rejects (sentenceSchema U ss) P = false := by
  simp only [rejects, List.any_eq_false]
  intro c hc
  simp only [sentenceSchema, List.mem_map, List.mem_filter] at hc
  obtain ⟨x, ⟨hx, hd⟩, rfl⟩ := hc
  simp [h x hx (by simpa using hd)]

/-! ## Corollary 1 (The graph hypotheses are queries)

Lemma 1 assumes the rules are stratified (no dependency cycle through a negative edge) and that no value-introducing
rule lies on a cycle. Both are decided by reachability in the dependency graph, and reachability is itself a derivation:
the transitive closure of the edges, the least fixed point of a monotone rule over the finite pairs of nodes, which
Lemma 1 says the iteration reaches. So the hypotheses are queries: the computed closure holds exactly the pairs a path
joins, and each hypothesis holds exactly when its query says so. The queries run the closure as closureD, each of whose
steps keeps only the pairs it adds, where the operator's step appends all it derives and so doubles what it holds; it
holds the closure's pairs (mem_closureD). -/

section Graph
variable {ν : Type} [DecidableEq ν]

/-- A path along the edges: an edge, or a path then an edge. -/
inductive Path (edges : List (ν × ν)) : ν → ν → Prop
  | edge {a b} : (a, b) ∈ edges → Path edges a b
  | step {a b c} : Path edges a b → (b, c) ∈ edges → Path edges a c

/-- Every pair of nodes: the candidates of the closure. -/
def pairs (nodes : List ν) : List (ν × ν) := nodes.flatMap fun a => nodes.map fun b => (a, b)

/-- One step of the closure: the edges, and each pair extended by an edge, kept to the candidates. -/
def closeRule (nodes : List ν) (edges : List (ν × ν)) (s : List (ν × ν)) : List (ν × ν) :=
  (edges ++ s.flatMap fun p => edges.filterMap fun e => if e.1 = p.2 then some (p.1, e.2) else none).filter
    fun q => decide (q ∈ pairs nodes)

theorem closeRule_mono (nodes : List ν) (edges : List (ν × ν)) :
    ∀ s t, Sub s t → Sub (closeRule nodes edges s) (closeRule nodes edges t) := by
  intro s t h q hq
  simp only [closeRule, List.mem_filter, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    decide_eq_true_eq] at hq ⊢
  obtain ⟨hq | ⟨p, hp, e, he, hpe⟩, hU⟩ := hq
  · exact ⟨Or.inl hq, hU⟩
  · exact ⟨Or.inr ⟨p, h p hp, e, he, hpe⟩, hU⟩

theorem closeRule_bounded (nodes : List ν) (edges : List (ν × ν)) :
    ∀ s, Sub (closeRule nodes edges s) (pairs nodes) := by
  intro s q hq
  simp only [closeRule, List.mem_filter, decide_eq_true_eq] at hq
  exact hq.2

/-- The transitive closure of the edges, by Lemma 1's iteration from nothing. -/
def closure (nodes : List ν) (edges : List (ν × ν)) : List (ν × ν) :=
  lfp (ofRule (pairs nodes) (closeRule nodes edges) (closeRule_mono nodes edges) (closeRule_bounded nodes edges)) []

theorem mem_pairs {nodes : List ν} {a b : ν} : (a, b) ∈ pairs nodes ↔ a ∈ nodes ∧ b ∈ nodes := by
  simp [pairs]

/-- The edges join nodes of the graph. -/
def Closed (nodes : List ν) (edges : List (ν × ν)) : Prop := ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2 ∈ nodes

/-- Every pair the iteration reaches is joined by a path. -/
theorem iter_sound (nodes : List ν) (edges : List (ν × ν)) :
    ∀ n q, q ∈ iter (ofRule (pairs nodes) (closeRule nodes edges) (closeRule_mono nodes edges)
      (closeRule_bounded nodes edges)).F n [] → Path edges q.1 q.2 := by
  intro n
  induction n with
  | zero => intro q hq; simp [iter] at hq
  | succ n ih =>
    intro q hq
    simp only [iter, ofRule, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ih q hq
    · simp only [closeRule, List.mem_filter, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hq
      obtain ⟨hq | ⟨p, hp, e, he, hpe⟩, _⟩ := hq
      · exact Path.edge hq
      · split at hpe
        · rename_i heq
          simp only [Option.some.injEq] at hpe
          subst hpe
          exact Path.step (ih p hp) (by rw [← heq]; exact he)
        · simp at hpe

/-- The closure holds exactly the pairs a path joins. -/
theorem closure_iff (nodes : List ν) (edges : List (ν × ν)) (hc : Closed nodes edges) (a b : ν) :
    (a, b) ∈ closure nodes edges ↔ Path edges a b := by
  constructor
  · intro h; exact iter_sound nodes edges _ (a, b) h
  · intro h
    have hfix := (lfp_spec (ofRule (pairs nodes) (closeRule nodes edges) (closeRule_mono nodes edges)
      (closeRule_bounded nodes edges)) [] (fun _ h => by simp at h)).1
    -- the closure is closed under the rule, so it holds every path
    have hstep : ∀ q, q ∈ closeRule nodes edges (closure nodes edges) → q ∈ closure nodes edges :=
      fun q hq => hfix q (List.mem_append.mpr (Or.inr hq))
    induction h with
    | edge he =>
      apply hstep
      simp only [closeRule, List.mem_filter, List.mem_append, decide_eq_true_eq, mem_pairs]
      exact ⟨Or.inl he, (hc _ he).1, (hc _ he).2⟩
    | step hab hbc ih =>
      apply hstep
      simp only [closeRule, List.mem_filter, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        decide_eq_true_eq, mem_pairs]
      have hb := (lfp_spec (ofRule (pairs nodes) (closeRule nodes edges) (closeRule_mono nodes edges)
        (closeRule_bounded nodes edges)) [] (fun _ h => by simp at h)).2.2.1 _ ih
      exact ⟨Or.inr ⟨_, ih, _, hbc, by simp⟩, (mem_pairs.mp hb).1, (hc _ hbc).2⟩

/-- One step of the closure as it is run: the pairs so far, and once each, those the step adds that they lack. -/
def closeStepD (nodes : List ν) (edges : List (ν × ν)) (s : List (ν × ν)) : List (ν × ν) :=
  s ++ ((closeRule nodes edges s).filter fun q => !decide (q ∈ s)).eraseDups

/-- The closure as it is run: each step keeps only the pairs it adds, so no step holds more pairs than there are
candidates, where the operator's step, which appends all it derives, doubles what it holds. -/
def closureD (nodes : List ν) (edges : List (ν × ν)) : List (ν × ν) :=
  iter (closeStepD nodes edges) (pairs nodes).length []

theorem mem_closeRule_congr {nodes : List ν} {edges : List (ν × ν)} {s t : List (ν × ν)} (h : ∀ x, x ∈ s ↔ x ∈ t)
    (q : ν × ν) : q ∈ closeRule nodes edges s ↔ q ∈ closeRule nodes edges t :=
  ⟨fun hq => closeRule_mono nodes edges s t (fun x hx => (h x).mp hx) q hq,
    fun hq => closeRule_mono nodes edges t s (fun x hx => (h x).mpr hx) q hq⟩

/-- The closure as it is run holds the closure's pairs. -/
theorem mem_closureD (nodes : List ν) (edges : List (ν × ν)) (q : ν × ν) :
    q ∈ closureD nodes edges ↔ q ∈ closure nodes edges := by
  have key : ∀ n, ∀ x, x ∈ iter (closeStepD nodes edges) n [] ↔
      x ∈ iter (ofRule (pairs nodes) (closeRule nodes edges) (closeRule_mono nodes edges)
        (closeRule_bounded nodes edges)).F n [] := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      simp only [iter, closeStepD, ofRule, List.mem_append, List.mem_eraseDups, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      rw [ih x, mem_closeRule_congr ih x]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · by_cases hx : x ∈ iter (ofRule (pairs nodes) (closeRule nodes edges) (closeRule_mono nodes edges)
            (closeRule_bounded nodes edges)).F n []
          · exact Or.inl hx
          · exact Or.inr ⟨h, hx⟩
  exact key _ q

/-- Stratified, as a query: no negative edge lies on a cycle, which is to say none returns to its own source. -/
def stratifiedB (nodes : List ν) (edges negative : List (ν × ν)) : Bool :=
  let c := closureD nodes edges
  negative.all fun e => !(e.1 == e.2) && !decide ((e.2, e.1) ∈ c)

/-- Corollary 1, stratification: the query holds exactly when no negative edge lies on a dependency cycle. -/
theorem stratifiedB_iff (nodes : List ν) (edges negative : List (ν × ν)) (hc : Closed nodes edges) :
    stratifiedB nodes edges negative = true ↔ ∀ e ∈ negative, e.1 ≠ e.2 ∧ ¬ Path edges e.2 e.1 := by
  simp only [stratifiedB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decide_eq_false_iff_not, mem_closureD, closure_iff nodes edges hc]

/-- No value-introducing rule on a cycle, as a query: none of them reaches itself. -/
def acyclicValuesB (nodes : List ν) (edges : List (ν × ν)) (valueRules : List ν) : Bool :=
  let c := closureD nodes edges
  valueRules.all fun v => !decide ((v, v) ∈ c)

/-- Corollary 1, value introduction: the query holds exactly when no value-introducing rule lies on a cycle. -/
theorem acyclicValuesB_iff (nodes : List ν) (edges : List (ν × ν)) (valueRules : List ν)
    (hc : Closed nodes edges) :
    acyclicValuesB nodes edges valueRules = true ↔ ∀ v ∈ valueRules, ¬ Path edges v v := by
  simp only [acyclicValuesB, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, mem_closureD,
    closure_iff nodes edges hc]

end Graph

/- A verification model's rules: verified depends on checked and, negatively, on falls short; falls short
depends negatively on holds. Stratified. -/
set_option maxRecDepth 20000 in
example : stratifiedB ["verified", "checked", "fallsShort", "holds"]
    [("verified", "checked"), ("verified", "fallsShort"), ("fallsShort", "holds")]
    [("verified", "fallsShort"), ("fallsShort", "holds")] = true := by decide

/- Positive recursion is stratified: descends from depends on itself, positively. -/
set_option maxRecDepth 20000 in
example : stratifiedB ["descends", "follows"] [("descends", "follows"), ("descends", "descends")] [] = true := by decide

/- A cycle through a negative edge is caught: verified iff not falls short, falls short iff not verified. -/
set_option maxRecDepth 20000 in
example : stratifiedB ["verified", "fallsShort"] [("verified", "fallsShort"), ("fallsShort", "verified")]
    [("verified", "fallsShort"), ("fallsShort", "verified")] = false := by decide

/- A value-introducing rule on a cycle is caught; one off every cycle passes. -/
set_option maxRecDepth 20000 in
example : acyclicValuesB ["total", "line", "next"] [("total", "line"), ("next", "next")] ["total"] = true := by decide
set_option maxRecDepth 20000 in
example : acyclicValuesB ["total", "line", "next"] [("total", "line"), ("next", "next")] ["next"] = false := by decide

section Example

/-- Facts of the example: Suite Run r is at Commit c, Commit c is checked, Commit c falls short, Commit c is
verified. -/
inductive Fact where
  | runAt (r c : Nat)
  | checked (c : Nat)
  | short (c : Nat)
  | verified (c : Nat)
deriving DecidableEq

open Fact

/-- The candidates for one commit and two suite runs. -/
def U0 : List Fact := [runAt 1 1, runAt 2 1, checked 1, short 1, verified 1]

/-- Commit1 is checked iff Suite Run1 is at Commit1. -/
def checkedRule : Fact → Option Fact
  | runAt _ c => some (checked c)
  | _ => none

/-- Commit1 is verified iff Commit1 is checked and it is not true that Commit1 falls short: it reads the stratum
below under negation, which is frozen while this stratum runs. -/
def verifiedOp (L : List Fact) : Operator U0 :=
  mapOp U0 fun
    | checked c => if decide (short c ∈ L) then none else some (verified c)
    | _ => none

def strata0 : List (Stratum U0) := [fun _ => mapOp U0 checkedRule, verifiedOp]

example : verified 1 ∈ stratified strata0 [runAt 1 1] := by decide
example : checked 1 ∈ stratified strata0 [runAt 1 1, runAt 2 1] := by decide
/-- Where the commit falls short, it is checked and not verified. -/
example : verified 1 ∉ stratified strata0 [runAt 1 1, short 1] := by decide
example : checked 1 ∈ stratified strata0 [runAt 1 1, short 1] := by decide
/-- Read as a subset constraint ("if some Suite Run is at some Commit then that Commit is checked"), the checked
rule is violated by a run at a commit not yet checked, and satisfied once the rule has derived it. -/
example : subsetViolations (mapRule U0 checkedRule) [runAt 1 1] = [checked 1] := by decide
example : subsetViolations (mapRule U0 checkedRule) (lfp (mapOp U0 checkedRule) [runAt 1 1]) = [] := by decide
/-- A commit no run is at is neither checked nor verified. -/
example : checked 1 ∉ stratified strata0 [] := by decide

end Example

end Finiteness
