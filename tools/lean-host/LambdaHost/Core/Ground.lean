import LambdaHost.Core.Csdp
import LambdaHost.Core.Hypotheses
import LambdaHost.Explain
import LambdaHost.DeltaCost

/-
THE APP'S RULES AS GROUND CLAUSES: THEOREM 1'S CLOSURE IS THE LEAST MODEL OF A PROGRAM OF CLAUSES, SO THE INCREMENTAL
INSTALL AND THE EXPLANATIONS ARE OF THE APP.

LambdaHost.Incremental (the incremental install, after Gupta, Mumick and Subrahmanian's DRed) and LambdaHost.Explain
(abduction and induction over the least model) are stated of ground clauses over finite candidates; the app derives by
its rules' joins (Core.Join.derive). This module reads the one as the other.

A monotone round over finite candidates U is a program of ground clauses (clausesOf): for each sublist T of U and each
candidate the round derives from T, the clause that derives it from T. A clause fires in a set exactly where its body
lies in it, and the round is monotone, so the clauses' consequences in a set are what the round derives from it. The
least model of a family of such rounds' clauses over B is any M that holds B, is closed under every round, and lies
below every set of candidates that holds B and is closed under every round (isModel_clausesAll).

Each rule of a stratum, every fact type the stratum's rules deny read from P (Core.Fixpoint.freeze), is such a round
over P's candidates, and the clauses of the stratum's rules (groundAt) have the stratum's closure as their least model
over P (groundAt_isModel), wherever no rule of the stratum derives a fact type one of them denies (Join.DeniedFixed,
which each stratum meets): Theorem 1's closure is the least model of a program of ground clauses. For rules that deny
nothing, the clauses over any candidates U (groundOn) do not depend on the facts: their least model over any facts B
whose candidates lie in U is the closure over B (groundOn_isModel), one program for every population, and the program
of rules and further rules is the two programs together (groundOn_append).

So, for a schema with no aggregate whose rules deny nothing: "follows from" and "is consistent with", as AREST says them
of a schema (Core.Csdp), are Explain's relations over that program (followsFrom_ground, consistentWith_ground); the
facts an abduction posits, and the rules an induction posits, make the observations follow over a world the schema's
constraints hold of, wherever they explain them (explainsF_ground, explainsR_ground); and DRed, run over the closure
before a write or a readings change, gives exactly the closure after it (dred_ground), as the semi-naive insertion does
for a write that only adds facts (insert_ground), whose closure is also what closing again from the closure before it,
the inserted facts added, reaches (closeSpec_insert).

Of a round's clauses, those with no premise to spare (clausesMin: whose head no shorter sublist of the body derives) are
closed under by exactly the sets the round's clauses are, since under every clause lies one of them (exists_clausesMin),
so they have the same least model (isModel_minAll_iff); of a rule's, a fact of a fact type no leg of the rule says is a
premise of none (notMem_body_groundMin). Over the rules' (groundMin), the semi-naive insertion gives exactly the closure
after a write that only adds facts (insert_groundMin), and LambdaHost.DeltaCost's count of a round's work, the clauses
with a premise among the facts the round before made new, counts none for a fact of a fact type no rule reads
(deg_groundMin_unread).

With denied legs and aggregates, a stratum over candidates U is a list of ground rules with denied premises
(groundStratum): for each sublist T of U and each candidate a rule derives from T, the rule that derives it from T
wherever the stratum's input holds no candidate of a denied fact type that T lacks (groundRules); and for each sublist T
of the candidates of the fact types its aggregates read, and each candidate an aggregate derives from T, the rule that
derives it from T wherever the input holds no such candidate that T lacks (groundAggs), so an aggregate folds its whole
group. Over its input L, the clauses of the ground rules L enables (Incremental.reduct) have as their least model above
L the stratum's closure over L with its aggregates' facts (groundStratum_isModel), wherever each aggregate's fold
answers the same over any order of its group's values (Agg.ARule.Sym). So over candidates holding the facts and, along
the closing, each stratum's candidates (CandOK, candsA), the schema's model is Incremental's stratified install of its
strata's ground rules (install_model); no ground rule of a stratum denies a fact the stratum or a later one derives
(negBelow_ground), so each reads its denied facts, and the facts its aggregates fold, as the final store holds them
(readsFinal_ground); and a change of facts and of the schema, installed stratum by stratum by DRed from the install
before it, gives exactly the changed schema's model (incInstall_model). An insertion below a denial can retract a fact
above it (insert_retracts_above).
-/

namespace Core.Ground
open Finiteness

variable {α : Type} [DecidableEq α]

/-- The facts of B less those of D: what retracting D leaves. -/
def without (B D : List α) : List α := B.filter fun x => decide (x ∉ D)

/-- Every sublist of a list. -/
def subs : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

theorem sub_of_mem_subs : ∀ {U T : List α}, T ∈ subs U → Sub T U
  | [], T, h => by
    simp only [subs, List.mem_singleton] at h
    subst h
    exact Incremental.sub_nil _
  | x :: xs, T, h => by
    simp only [subs, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨T', hT', rfl⟩
    · exact fun y hy => List.mem_cons_of_mem x (sub_of_mem_subs h y hy)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons_of_mem x (sub_of_mem_subs hT' y hy)

omit [DecidableEq α] in
/-- What a list holds of any test is a sublist of it. -/
theorem filter_mem_subs (p : α → Bool) : ∀ U : List α, U.filter p ∈ subs U
  | [] => by simp [subs]
  | x :: xs => by
    have ih := filter_mem_subs p xs
    simp only [subs]
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · rw [List.filter_cons_of_neg hx]
      exact List.mem_append_left _ ih

/-- A round over the candidates U as ground clauses: for each sublist T of U and each candidate the round derives from
T, the clause that derives it from T. -/
def clausesOf (U : List α) (g : List α → List α) : List (Incremental.Clause α) :=
  (subs U).flatMap fun T => ((g T).filter fun x => decide (x ∈ U)).map fun x => ⟨x, T⟩

theorem mem_clausesOf {U : List α} {g : List α → List α} {c : Incremental.Clause α} :
    c ∈ clausesOf U g ↔ c.body ∈ subs U ∧ c.head ∈ g c.body ∧ c.head ∈ U := by
  constructor
  · intro h
    simp only [clausesOf, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨T, hT, x, ⟨hx, hU⟩, rfl⟩ := h
    exact ⟨hT, hx, hU⟩
  · rintro ⟨hT, hx, hU⟩
    simp only [clausesOf, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨c.body, hT, c.head, ⟨hx, hU⟩, rfl⟩

/-- A family of rounds over U as ground clauses, each round's in turn. -/
def clausesAll (U : List α) (gs : List (List α → List α)) : List (Incremental.Clause α) := gs.flatMap (clausesOf U)

/-- The least model of a family of monotone rounds' clauses over B is any M that holds B, is closed under every round,
and lies below every set of candidates that holds B and is closed under every round. -/
theorem isModel_clausesAll {U : List α} {gs : List (List α → List α)}
    (hg : ∀ g ∈ gs, ∀ s t, Sub s t → Sub (g s) (g t)) {B M : List α} (hBU : Sub B U) (hBM : Sub B M)
    (hcl : ∀ g ∈ gs, ∀ x ∈ g M, x ∈ U → x ∈ M)
    (hle : ∀ N, Sub B N → Sub N U → (∀ g ∈ gs, ∀ x ∈ g N, x ∈ U → x ∈ N) → Sub M N) :
    Incremental.IsModel U (clausesAll U gs) B M where
  base := hBM
  closed := by
    intro c hc _ hb
    obtain ⟨g, hgs, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨_, hx, hU⟩ := mem_clausesOf.mp hc
    exact hcl g hgs c.head (hg g hgs _ _ hb _ hx) hU
  least := by
    intro Q hBQ hQ
    have hNQ : Sub (U.filter fun x => decide (x ∈ Q)) Q := fun x hx => by
      simpa using (List.mem_filter.mp hx).2
    refine Sub.trans (hle (U.filter fun x => decide (x ∈ Q))
      (fun x hx => List.mem_filter.mpr ⟨hBU x hx, decide_eq_true (hBQ x hx)⟩) (Incremental.sub_filter U _) ?_) hNQ
    intro g hgs x hx hU
    have hc : (⟨x, U.filter fun x => decide (x ∈ Q)⟩ : Incremental.Clause α) ∈ clausesAll U gs :=
      List.mem_flatMap.mpr ⟨g, hgs, mem_clausesOf.mpr ⟨filter_mem_subs _ U, hx, hU⟩⟩
    exact List.mem_filter.mpr ⟨hU, decide_eq_true (hQ _ hc hU hNQ)⟩

omit [DecidableEq α] in
/-- The sublists of a list are exactly the lists it holds in order. -/
theorem mem_subs : ∀ {U T : List α}, T ∈ subs U ↔ T.Sublist U
  | [], T => by simp [subs]
  | x :: xs, T => by
    simp only [subs, List.mem_append, List.mem_map, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨T', hT', rfl⟩)
      · exact Or.inl (mem_subs.mp h)
      · exact Or.inr ⟨T', rfl, mem_subs.mp hT'⟩
    · rintro (h | ⟨T', rfl, hT'⟩)
      · exact Or.inl (mem_subs.mpr h)
      · exact Or.inr ⟨T', mem_subs.mpr hT', rfl⟩

omit [DecidableEq α] in
theorem subs_trans {T S U : List α} (h1 : T ∈ subs S) (h2 : S ∈ subs U) : T ∈ subs U :=
  mem_subs.mpr ((mem_subs.mp h1).trans (mem_subs.mp h2))

/-- A round's ground clauses over U with no premise to spare: those of clausesOf whose head no shorter sublist of the
body derives. -/
def clausesMin (U : List α) (g : List α → List α) : List (Incremental.Clause α) :=
  (clausesOf U g).filter fun c => (subs c.body).all fun T => decide (c.body.length ≤ T.length) || decide (c.head ∉ g T)

theorem mem_clausesMin {U : List α} {g : List α → List α} {c : Incremental.Clause α} :
    c ∈ clausesMin U g ↔ c ∈ clausesOf U g ∧ ∀ T ∈ subs c.body, T.length < c.body.length → c.head ∉ g T := by
  simp only [clausesMin, List.mem_filter, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun h T hT hl hx => ?_, fun h T hT => ?_⟩
  · rcases h T hT with h | h
    · omega
    · exact h hx
  · by_cases hl : c.body.length ≤ T.length
    · exact Or.inl hl
    · exact Or.inr (h T hT (by omega))

/-- Under every clause of a round lies one with no premise to spare: the same head, from premises among its own. -/
theorem exists_clausesMin {U : List α} {g : List α → List α} (c : Incremental.Clause α) (hc : c ∈ clausesOf U g) :
    ∃ c' ∈ clausesMin U g, c'.head = c.head ∧ Sub c'.body c.body := by
  by_cases hm : ∀ T ∈ subs c.body, T.length < c.body.length → c.head ∉ g T
  · exact ⟨c, mem_clausesMin.mpr ⟨hc, hm⟩, rfl, Sub.refl _⟩
  · obtain ⟨T, hT, hl, hx⟩ : ∃ T ∈ subs c.body, T.length < c.body.length ∧ c.head ∈ g T :=
      Classical.byContradiction fun hne => hm fun T hT hl hx => hne ⟨T, hT, hl, hx⟩
    have hc' : (⟨c.head, T⟩ : Incremental.Clause α) ∈ clausesOf U g := by
      have h := mem_clausesOf.mp hc
      exact mem_clausesOf.mpr ⟨subs_trans hT h.1, hx, h.2.2⟩
    obtain ⟨c', hm', hh, hs⟩ := exists_clausesMin ⟨c.head, T⟩ hc'
    exact ⟨c', hm', hh, Sub.trans hs (sub_of_mem_subs hT)⟩
termination_by c.body.length

/-- A family of rounds over U as ground clauses with no premise to spare, each round's in turn. -/
def clausesMinAll (U : List α) (gs : List (List α → List α)) : List (Incremental.Clause α) := gs.flatMap (clausesMin U)

/-- A set is closed under a family of rounds' clauses with no premise to spare exactly where it is closed under all of
their clauses. -/
theorem closedUnder_minAll_iff {U : List α} {gs : List (List α → List α)} {s : List α} :
    Incremental.ClosedUnder U (clausesMinAll U gs) s ↔ Incremental.ClosedUnder U (clausesAll U gs) s := by
  constructor
  · intro h c hc hU hb
    obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨c', hm, hh, hs⟩ := exists_clausesMin c hc
    rw [← hh] at hU ⊢
    exact h c' (List.mem_flatMap.mpr ⟨g, hg, hm⟩) hU (Sub.trans hs hb)
  · intro h c hc hU hb
    obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
    exact h c (List.mem_flatMap.mpr ⟨g, hg, (mem_clausesMin.mp hc).1⟩) hU hb

/-- So the two have the same least model. -/
theorem isModel_minAll_iff {U : List α} {gs : List (List α → List α)} {B M : List α} :
    Incremental.IsModel U (clausesMinAll U gs) B M ↔ Incremental.IsModel U (clausesAll U gs) B M :=
  ⟨fun h => ⟨h.base, closedUnder_minAll_iff.mp h.closed, fun Q hB hQ => h.least Q hB (closedUnder_minAll_iff.mpr hQ)⟩,
    fun h => ⟨h.base, closedUnder_minAll_iff.mpr h.closed, fun Q hB hQ => h.least Q hB (closedUnder_minAll_iff.mp hQ)⟩⟩

/-- The semi-naive insertion's store is the store before it, the inserted facts, then exactly the facts its rounds
add. -/
theorem insertInc_added (U : List α) (R : List (Incremental.Clause α)) (M D : List α) :
    Incremental.insertInc U R M D = M ++ D ++ Incremental.snAdded U R (U.length + 1) (M ++ D) D :=
  Incremental.snIter_added (U := U) (R := R) (U.length + 1) (M ++ D) D

end Core.Ground

namespace Core
open Finiteness Ground

/-! ## A stratum's closure as the least model of its ground clauses -/

/-- The closure holds the population. -/
theorem closeSpec_base (R : List Join.JRule) (P : List Fact) : Sub P (closeSpec R P) := (close_least R P).1

/-- Where no rule derives a fact type a rule denies, the closure holds the facts of Lemma 1's least model of the
round. -/
theorem closeSpec_lfp {R : List Join.JRule} (hf : Join.DeniedFixed R) (P : List Fact) :
    Same (closeSpec R P) (lfp (stepAtOp R P) P) := fun x =>
  have h1 := close_iter R P (rounds R P) (Nat.le_refl _)
  have h2 := iter_stepAt R hf P (rounds R P)
  ⟨fun hx => h2.2 x ((h1 x).mp hx), fun hx => (h1 x).mpr (h2.1 x hx)⟩

/-- The closure is closed under the round, each denied fact type read from P. -/
theorem closeSpec_closed {R : List Join.JRule} (hf : Join.DeniedFixed R) (P : List Fact) :
    ∀ x ∈ roundIn R P (closeSpec R P), x ∈ closeSpec R P := by
  intro x hx
  have hL := lfp_spec (ruleOp R P) P (sub_cand R P)
  rw [lfp_ruleOp] at hL
  have hs := closeSpec_lfp hf P
  have hx' : x ∈ roundIn R P (lfp (stepAtOp R P) P) :=
    roundIn_monotone R P _ _ (fun y hy => (hs y).mp hy) x hx
  have hF : x ∈ (ruleOp R P).F (lfp (stepAtOp R P) P) := by
    show x ∈ _ ++ roundIn R P _
    exact List.mem_append_right _ hx'
  exact (hs x).mpr (hL.1 x hF)

/-- The closure lies below every set above P that the round, each denied fact type read from P, adds nothing to. -/
theorem closeSpec_least {R : List Join.JRule} (hf : Join.DeniedFixed R) (P N : List Fact) (hPN : Sub P N)
    (hN : ∀ x ∈ roundIn R P N, x ∈ N) : Sub (closeSpec R P) N := by
  have hL := lfp_spec (ruleOp R P) P (sub_cand R P)
  rw [lfp_ruleOp] at hL
  intro x hx
  refine hL.2.2.2 N hPN (fun y hy => ?_) x ((closeSpec_lfp hf P x).mp hx)
  change y ∈ N ++ roundIn R P N at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hy
  · exact hN y hy

/-- A rule's derivation, each fact type the rules deny read from P, is monotone in what it reads of the others. -/
theorem derive_freeze_mono {R : List Join.JRule} {r : Join.JRule} (hr : r ∈ R) (P : List Fact) :
    ∀ s t, Sub s t → Sub (Join.derive (freeze R P s) r) (Join.derive (freeze R P t) r) := by
  intro s t h x hd
  refine Join.derive_mono_denied ?_ ?_ x hd
  · intro f hf
    rcases mem_freeze.mp hf with ⟨h1, h2⟩ | h1
    · exact mem_freeze.mpr (Or.inl ⟨h _ h1, h2⟩)
    · exact mem_freeze.mpr (Or.inr h1)
  · intro l hl hn v hv
    exact mem_freeze.mpr (Or.inr ⟨freeze_denied r hr l hl hn v hv, deniedFT_of hr hl hn⟩)

/-- A stratum's rules over P as ground clauses over P's candidates, each rule's in turn, each fact type the rules deny
read from P. -/
def groundAt (R : List Join.JRule) (P : List Fact) : List (Incremental.Clause Fact) :=
  clausesAll (cand R P) (R.map fun r s => Join.derive (freeze R P s) r)

/-- Theorem 1's closure of a stratum is the least model of its ground clauses over P. -/
theorem groundAt_isModel {R : List Join.JRule} (hf : Join.DeniedFixed R) (P : List Fact) :
    Incremental.IsModel (cand R P) (groundAt R P) P (closeSpec R P) := by
  unfold groundAt
  refine isModel_clausesAll ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact derive_freeze_mono hr P
  · exact sub_cand R P
  · exact closeSpec_base R P
  · intro g hg x hx hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact closeSpec_closed hf P x
      (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r, hr, hx⟩, decide_eq_true hc⟩)
  · intro N hPN _ hN
    refine closeSpec_least hf P N hPN fun x hx => ?_
    simp only [roundIn, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr, hd⟩, hc⟩ := hx
    exact hN _ (List.mem_map.mpr ⟨r, hr, rfl⟩) x hd hc

/-- So the full install of the stratum's clauses holds exactly the closure's facts. -/
theorem model_groundAt {R : List Join.JRule} (hf : Join.DeniedFixed R) (P : List Fact) :
    Incremental.Same (Incremental.model (cand R P) (groundAt R P) P) (closeSpec R P) :=
  (Incremental.model_isModel _ (sub_cand R P)).same (groundAt_isModel hf P)

/-! ## Rules that deny nothing: one program for every population -/

/-- Rules that deny nothing derive no fact type a rule denies. -/
theorem deniedFixed_of_positive {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) : Join.DeniedFixed R :=
  fun r hr l hl hn => by rw [hp r hr l hl] at hn; cases hn

/-- Rules that deny nothing read what they are given. -/
theorem freeze_positive {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) (P s : List Fact) :
    freeze R P s = s := by
  have hd : ∀ ft, deniedFT R ft = false := fun ft => by
    rw [Bool.eq_false_iff]
    intro h
    simp only [deniedFT, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨r, hr, l, hl, hn, _⟩ := h
    rw [hp r hr l hl] at hn
    cases hn
  unfold freeze
  rw [List.filter_eq_self.mpr fun f _ => by simp [hd], List.filter_eq_nil_iff.mpr fun f _ => by simp [hd],
    List.append_nil]

/-- More facts hold no fewer candidates. -/
theorem cand_mono (R : List Join.JRule) {B B' : List Fact} (h : Sub B B') : Sub (cand R B) (cand R B') := by
  intro x hx
  simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hx ⊢
  rcases hx with hx | ⟨r, hr, vs, hvs, rfl⟩
  · exact Or.inl (h x hx)
  · refine Or.inr ⟨r, hr, vs, ?_, rfl⟩
    rw [mem_tuples] at hvs ⊢
    refine ⟨hvs.1, fun v hv => ?_⟩
    have hc := hvs.2 v hv
    simp only [cvals, List.mem_eraseDups, List.mem_append] at hc ⊢
    rcases hc with hc | hc
    · obtain ⟨f, hf, hvf⟩ := mem_vals.mp hc
      exact Or.inl (mem_vals.mpr ⟨f, h f hf, hvf⟩)
    · exact Or.inr hc

/-- A stratum's candidates over facts among a schema's candidates are among the schema's, its rules being the
schema's. -/
theorem cand_closed {R Rk : List Join.JRule} (hR : ∀ r ∈ Rk, r ∈ R) {P Q : List Fact} (hQ : Sub Q (cand R P)) :
    Sub (cand Rk Q) (cand R P) := by
  intro x hx
  simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with hx | ⟨r, hr, vs, hvs, rfl⟩
  · exact hQ x hx
  · simp only [cand, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]
    refine Or.inr ⟨r, hR r hr, vs, ?_, rfl⟩
    rw [mem_tuples] at hvs ⊢
    refine ⟨hvs.1, fun v hv => ?_⟩
    have hc := hvs.2 v hv
    simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hc
    rcases hc with hc | ⟨r', hr', hv'⟩
    · obtain ⟨f, hf, hvf⟩ := mem_vals.mp hc
      exact vals_cand R P (mem_vals.mpr ⟨f, hQ f hf, hvf⟩)
    · simp only [cvals, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨r', hR r' hr', hv'⟩

/-- The rules over the candidates U as ground clauses, each rule's in turn: for rules that deny nothing, one program
whatever the facts. -/
def groundOn (U : List Fact) (R : List Join.JRule) : List (Incremental.Clause Fact) :=
  clausesAll U (R.map fun r s => Join.derive s r)

/-- Fewer rules, fewer clauses. -/
theorem groundOn_mono {U : List Fact} {R R' : List Join.JRule} (h : ∀ r ∈ R', r ∈ R) :
    ∀ c ∈ groundOn U R', c ∈ groundOn U R := by
  intro c hc
  unfold groundOn clausesAll at hc ⊢
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
  exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨r, h r hr, rfl⟩, hc⟩

/-- The program of rules and further rules is the two programs together. -/
theorem groundOn_append (U : List Fact) (R C : List Join.JRule) :
    groundOn U (R ++ C) = groundOn U R ++ groundOn U C := by
  simp [groundOn, clausesAll, List.map_append, List.flatMap_append]

/-- For rules that deny nothing, the closure over any facts whose candidates lie in U is the least model of the rules'
ground clauses over U. -/
theorem groundOn_isModel {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) {U B : List Fact}
    (hU : Sub (cand R B) U) : Incremental.IsModel U (groundOn U R) B (closeSpec R B) := by
  have hf := deniedFixed_of_positive hp
  unfold groundOn
  refine isModel_clausesAll ?_ ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    intro s t h x hx
    exact Join.derive_mono_denied h (fun l hl hn => by rw [hp r hr l hl] at hn; cases hn) x hx
  · exact Sub.trans (sub_cand R B) hU
  · exact closeSpec_base R B
  · intro g hg x hx _
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    have hxr : x ∈ R.flatMap (Join.derive (freeze R B (closeSpec R B))) := by
      rw [freeze_positive hp]
      exact List.mem_flatMap.mpr ⟨r, hr, hx⟩
    have hxc : x ∈ cand R B :=
      stepAt_bounded R B _ (closeSpec_cand R B) x (List.mem_append_right _ hxr)
    exact closeSpec_closed hf B x (List.mem_filter.mpr ⟨hxr, decide_eq_true hxc⟩)
  · intro N hBN _ hN
    refine Sub.trans (closeSpec_least hf B (N.filter fun x => decide (x ∈ cand R B))
      (fun x hx => List.mem_filter.mpr ⟨hBN x hx, decide_eq_true (sub_cand R B x hx)⟩) ?_)
      (Incremental.sub_filter N _)
    intro x hx
    simp only [roundIn, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr, hd⟩, hc⟩ := hx
    rw [freeze_positive hp] at hd
    have hd' : x ∈ Join.derive N r :=
      Join.derive_mono_denied (Incremental.sub_filter N _) (fun l hl hn => by rw [hp r hr l hl] at hn; cases hn) x hd
    exact List.mem_filter.mpr ⟨hN _ (List.mem_map.mpr ⟨r, hr, rfl⟩) x hd' (hU x hc), decide_eq_true hc⟩

/-- So the full install of the rules' clauses over U holds exactly the closure's facts. -/
theorem model_groundOn {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) {U B : List Fact}
    (hU : Sub (cand R B) U) : Incremental.Same (Incremental.model U (groundOn U R) B) (closeSpec R B) :=
  (Incremental.model_isModel _ (Sub.trans (sub_cand R B) hU)).same (groundOn_isModel hp hU)

/-! ## The incremental install of the app -/

/-- DRed over the closure before a write or a readings change, rules that deny nothing before and after, gives exactly
the closure after it. -/
theorem dred_ground {R R' : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) (hp' : ∀ r ∈ R', Join.Positive r)
    {U B B' : List Fact} (hB : Sub (cand R B) U) (hB' : Sub (cand R' B') U) :
    Incremental.Same (Incremental.dred U (groundOn U R) B (closeSpec R B) (groundOn U R') B') (closeSpec R' B') :=
  Incremental.Same.trans
    (Incremental.dred_correct (R' := groundOn U R') (Sub.trans (sub_cand R B) hB) (Sub.trans (sub_cand R' B') hB')
      (groundOn_isModel hp hB))
    (model_groundOn hp' hB')

/-- The semi-naive insertion from the closure before a write that only adds facts gives exactly the closure after it. -/
theorem insert_ground {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) {U B D : List Fact}
    (hBD : Sub (cand R (B ++ D)) U) :
    Incremental.Same (Incremental.insertInc U (groundOn U R) (closeSpec R B) D) (closeSpec R (B ++ D)) := by
  have hBDU : Sub (B ++ D) U := Sub.trans (sub_cand R (B ++ D)) hBD
  exact Incremental.Same.trans
    (Incremental.insert_correct (Sub.trans (Incremental.sub_append_left B D) hBDU)
      (Sub.trans (Incremental.sub_append_right B D) hBDU)
      (groundOn_isModel hp (Sub.trans (cand_mono R (Incremental.sub_append_left B D)) hBD)))
    (model_groundOn hp hBD)

/-- A write that only adds facts, rules that deny nothing: the closure after it holds the closure before it, and is
what closing again from the closure before it, the inserted facts added, reaches (Incremental.lfp_insert). -/
theorem closeSpec_insert {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) {U B D : List Fact}
    (hBD : Sub (cand R (B ++ D)) U) :
    Sub (closeSpec R B) (closeSpec R (B ++ D)) ∧
      Incremental.Same (closeSpec R (closeSpec R B ++ D)) (closeSpec R (B ++ D)) := by
  have hB : Sub (cand R B) U := Sub.trans (cand_mono R (Incremental.sub_append_left B D)) hBD
  have hDU : Sub D U := Sub.trans (Sub.trans (Incremental.sub_append_right B D) (sub_cand R (B ++ D))) hBD
  have hX : Sub (cand R (closeSpec R B ++ D)) U :=
    Sub.trans (cand_closed (R := R) (Rk := R) (fun _ h => h) (Incremental.sub_append
      (Sub.trans (closeSpec_cand R B) (cand_mono R (Incremental.sub_append_left B D)))
      (Sub.trans (Incremental.sub_append_right B D) (sub_cand R (B ++ D))))) hBD
  have hm := model_groundOn hp hB
  have hi := Incremental.lfp_insert (Incremental.progOp U (groundOn U R)) (Sub.trans (sub_cand R B) hB) hDU
  have hs : Incremental.Same (closeSpec R B ++ D) (Incremental.model U (groundOn U R) B ++ D) :=
    ⟨Incremental.sub_append (Sub.trans hm.2 (Incremental.sub_append_left _ D)) (Incremental.sub_append_right _ D),
      Incremental.sub_append (Sub.trans hm.1 (Incremental.sub_append_left _ D)) (Incremental.sub_append_right _ D)⟩
  exact ⟨Sub.trans hm.2 (Sub.trans hi.1 (model_groundOn hp hBD).1),
    (model_groundOn hp hX).symm.trans ((Incremental.model_same_base (Sub.trans (sub_cand R _) hX) hs).trans
      (hi.2.trans (model_groundOn hp hBD)))⟩

/-! ## The app's rules as clauses with no premise to spare, and what an insertion costs -/

/-- The rules over the candidates U as ground clauses with no premise to spare, each rule's in turn. -/
def groundMin (U : List Fact) (R : List Join.JRule) : List (Incremental.Clause Fact) :=
  clausesMinAll U (R.map fun r s => Join.derive s r)

/-- For rules that deny nothing, the closure over any facts whose candidates lie in U is the least model of the rules'
clauses with no premise to spare. -/
theorem groundMin_isModel {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) {U B : List Fact}
    (hU : Sub (cand R B) U) : Incremental.IsModel U (groundMin U R) B (closeSpec R B) :=
  isModel_minAll_iff.mpr (groundOn_isModel hp hU)

/-- The semi-naive insertion over them from the closure before a write that only adds facts gives exactly the closure
after it. -/
theorem insert_groundMin {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) {U B D : List Fact}
    (hBD : Sub (cand R (B ++ D)) U) :
    Incremental.Same (Incremental.insertInc U (groundMin U R) (closeSpec R B) D) (closeSpec R (B ++ D)) := by
  have hBDU : Sub (B ++ D) U := Sub.trans (sub_cand R (B ++ D)) hBD
  exact Incremental.Same.trans
    (Incremental.insert_correct (Sub.trans (Incremental.sub_append_left B D) hBDU)
      (Sub.trans (Incremental.sub_append_right B D) hBDU)
      (groundMin_isModel hp (Sub.trans (cand_mono R (Incremental.sub_append_left B D)) hBD)))
    ((Incremental.model_isModel _ hBDU).same (groundMin_isModel hp hBD))

/-- A fact of a fact type no leg of any rule says is a premise of none of the rules' clauses with no premise to spare:
dropped from the premises, the rule derives what it did (Join.derive_on). -/
theorem notMem_body_groundMin {U : List Fact} {R : List Join.JRule} {y : Fact}
    (hy : ∀ r ∈ R, ∀ l ∈ r.legs, l.ft ≠ y.1) : ∀ c ∈ groundMin U R, y ∉ c.body := by
  intro c hc hyc
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hco, hmin⟩ := mem_clausesMin.mp hc
  have hx : c.head ∈ Join.derive c.body r := (mem_clausesOf.mp hco).2.1
  refine hmin (c.body.erase y) (mem_subs.mpr List.erase_sublist) ?_ ?_
  · rw [List.length_erase_of_mem hyc]
    exact Nat.sub_lt (List.length_pos_of_mem hyc) Nat.one_pos
  · exact (Join.derive_on fun l hl v =>
      ⟨fun h => (List.mem_erase_of_ne fun he => hy r hr l hl (congrArg Prod.fst he)).mpr h,
        List.mem_of_mem_erase⟩).1 _ hx

/-- So no clause of theirs reads it. -/
theorem deg_groundMin_unread {U : List Fact} {R : List Join.JRule} {y : Fact}
    (hy : ∀ r ∈ R, ∀ l ∈ r.legs, l.ft ≠ y.1) : Incremental.deg (groundMin U R) y = 0 := by
  simp only [Incremental.deg, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact notMem_body_groundMin hy

/-! ## Inference and explanation of the app -/

/-- "Follows from", as AREST says it of a schema with no aggregate whose rules deny nothing, is Explain's over the
rules' ground clauses. -/
theorem followsFrom_ground {S : CSchema} (ha : S.aggs = []) (hp : ∀ r ∈ S.rules, Join.Positive r) {U : List Fact}
    (B O : List Fact) (hU : Sub (cand S.rules (entered S.rules B)) U) :
    followsFrom S B O = Explain.followsFrom U (groundOn U S.rules) (entered S.rules B) O := by
  have hm := model_groundOn hp hU
  simp only [followsFrom, Explain.followsFrom, CSchema.lv_nil ha, modelSpec_nil ha,
    stratSpec_fixed (deniedFixed_of_positive hp)]
  exact congrArg (List.all O) (funext fun f => decide_eq_decide.mpr ⟨fun h => hm.2 f h, fun h => hm.1 f h⟩)

/-- "Is consistent with", as AREST says it of such a schema, is Explain's over the rules' ground clauses, the check
being the schema's validation. -/
theorem consistentWith_ground {S : CSchema} (ha : S.aggs = []) (hp : ∀ r ∈ S.rules, Join.Positive r)
    {U : List Fact} (B : List Fact) (hU : Sub (cand S.rules (entered S.rules B)) U) :
    consistentWith S B = Explain.consistentWith U (validSpec S) (groundOn U S.rules) (entered S.rules B) := by
  have hm := model_groundOn hp hU
  simp only [consistentWith, Explain.consistentWith, CSchema.lv_nil ha, modelSpec_nil ha,
    stratSpec_fixed (deniedFixed_of_positive hp)]
  exact validSpec_same S fun x => ⟨fun h => hm.2 x h, fun h => hm.1 x h⟩

/-- Abduction over the app: facts H that explain the observations O over the background B make every observation
follow from B and H, in a closure the schema's validation passes. -/
theorem explainsF_ground {S : CSchema} (hp : ∀ r ∈ S.rules, Join.Positive r) {U B H O : List Fact}
    (hU : Sub (cand S.rules (B ++ H)) U)
    (h : Explain.explainsF U (validSpec S) (groundOn U S.rules) B H O = true) :
    Sub O (closeSpec S.rules (B ++ H)) ∧ validSpec S (closeSpec S.rules (B ++ H)) = true := by
  have hm := model_groundOn hp hU
  obtain ⟨h1, h2⟩ := Explain.explainsF_sound h
  exact ⟨Sub.trans h1 hm.1, (validSpec_same S fun x => ⟨fun h => hm.2 x h, fun h => hm.1 x h⟩) ▸ h2⟩

/-- Induction over the app: rules C, denying nothing, that explain the observations O over the background B make every
observation follow from B under the schema's rules and C, in a closure the schema's validation passes. -/
theorem explainsR_ground {S : CSchema} {C : List Join.JRule} (hp : ∀ r ∈ S.rules ++ C, Join.Positive r)
    {U B O : List Fact} (hU : Sub (cand (S.rules ++ C) B) U)
    (h : Explain.explainsR U (validSpec S) (groundOn U S.rules) B (groundOn U C) O = true) :
    Sub O (closeSpec (S.rules ++ C) B) ∧ validSpec S (closeSpec (S.rules ++ C) B) = true := by
  have hm := model_groundOn hp hU
  rw [groundOn_append] at hm
  obtain ⟨h1, h2⟩ := Explain.explainsR_sound h
  exact ⟨Sub.trans h1 hm.1, (validSpec_same S fun x => ⟨fun h => hm.2 x h, fun h => hm.1 x h⟩) ▸ h2⟩

/-! ## A stratum with denied legs as ground rules its input enables -/

/-- The candidates of a fact type the rules deny. -/
def deniedCands (U : List Fact) (R : List Join.JRule) : List Fact := U.filter fun f => deniedFT R f.1

/-- A stratum's rules over the candidates U as ground rules with denied premises: for each sublist T of U and each
candidate a rule derives from T, the rule that derives it from T wherever the stratum's input holds no candidate of a
denied fact type that T lacks. -/
def groundRules (U : List Fact) (R : List Join.JRule) : List (Incremental.Rule Fact) :=
  (subs U).flatMap fun T => ((R.flatMap (Join.derive T)).filter fun x => decide (x ∈ U)).map fun x =>
    { head := x, pos := T, neg := (deniedCands U R).filter fun y => decide (y ∉ T) }

/-- A ground rule derives, from a sublist of the candidates, a candidate a rule derives from it, and denies the
candidates of denied fact types the sublist lacks. -/
theorem of_mem_groundRules {U : List Fact} {R : List Join.JRule} {g : Incremental.Rule Fact}
    (h : g ∈ groundRules U R) :
    g.pos ∈ subs U ∧ g.head ∈ U ∧ (∃ r ∈ R, g.head ∈ Join.derive g.pos r) ∧
      g.neg = (deniedCands U R).filter fun y => decide (y ∉ g.pos) := by
  unfold groundRules at h
  obtain ⟨T, hT, h⟩ := List.mem_flatMap.mp h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨hx, hU⟩ := List.mem_filter.mp hx
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp hx
  exact ⟨hT, of_decide_eq_true hU, ⟨r, hr, hd⟩, rfl⟩

/-- Each candidate a rule derives from a sublist of the candidates has its ground rule. -/
theorem mem_groundRules {U : List Fact} {R : List Join.JRule} {T : List Fact} {x : Fact} (hT : T ∈ subs U)
    (hx : x ∈ U) {r : Join.JRule} (hr : r ∈ R) (hd : x ∈ Join.derive T r) :
    ({ head := x, pos := T, neg := (deniedCands U R).filter fun y => decide (y ∉ T) } : Incremental.Rule Fact) ∈
      groundRules U R := by
  unfold groundRules
  exact List.mem_flatMap.mpr ⟨T, hT, List.mem_map.mpr
    ⟨x, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r, hr, hd⟩, decide_eq_true hx⟩, rfl⟩⟩

/-- Where Q holds, of each fact type a rule denies, no fact P lacks, each of its facts of a denied fact type is P's. -/
theorem mem_of_deniedIn {R : List Join.JRule} {P Q : List Fact} (h : Join.DeniedIn R P Q) :
    ∀ {f : Fact}, deniedFT R f.1 = true → f ∈ Q → f ∈ P
  | (ft, v), hd, hf => by
    simp only [deniedFT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨r, hr, l, hl, hn, rfl⟩ := hd
    exact h r hr l hl hn v hf

/-- A stratum's closure over its input L is the least model above L of the clauses of the ground rules L enables, over
any candidates holding the stratum's candidates over L, wherever no rule of the stratum derives a fact type one of them
denies. -/
theorem groundRules_isModel {R : List Join.JRule} (hf : Join.DeniedFixed R) {U L : List Fact}
    (hU : Sub (cand R L) U) :
    Incremental.IsModel U (Incremental.reduct L (groundRules U R)) L (closeSpec R L) where
  base := closeSpec_base R L
  closed := by
    intro c hc _ hb
    obtain ⟨g, hg, hen, rfl⟩ := Incremental.mem_reduct.mp hc
    obtain ⟨_, _, ⟨r, hr, hd⟩, hneg⟩ := of_mem_groundRules hg
    have hL : Sub L U := Sub.trans (sub_cand R L) hU
    have hD := (close_least R L).2.2.2 hf
    have hx : g.head ∈ Join.derive (freeze R L (closeSpec R L)) r := by
      refine Join.derive_mono_denied (fun f hf' => ?_) (fun l hl hn v hv => ?_) g.head hd
      · cases hdf : deniedFT R f.1
        · exact mem_freeze.mpr (Or.inl ⟨hb f hf', hdf⟩)
        · exact mem_freeze.mpr (Or.inr ⟨mem_of_deniedIn hD hdf (hb f hf'), hdf⟩)
      · have hvL := freeze_denied r hr l hl hn v hv
        exact Decidable.byContradiction fun hvT => hen (l.ft, v) (by
          rw [hneg]
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hL _ hvL, deniedFT_of hr hl hn⟩, decide_eq_true hvT⟩) hvL
    have hxr : g.head ∈ R.flatMap (Join.derive (freeze R L (closeSpec R L))) := List.mem_flatMap.mpr ⟨r, hr, hx⟩
    exact closeSpec_closed hf L g.head (List.mem_filter.mpr ⟨hxr,
      decide_eq_true (stepAt_bounded R L _ (closeSpec_cand R L) g.head (List.mem_append_right _ hxr))⟩)
  least := by
    intro Q hLQ hQ
    have hL : Sub L U := Sub.trans (sub_cand R L) hU
    obtain ⟨N, hN⟩ : ∃ N : List Fact, ∀ f, f ∈ N ↔ f ∈ U ∧ f ∈ Q :=
      ⟨U.filter fun f => decide (f ∈ Q), fun f => by simp⟩
    refine Sub.trans (closeSpec_least hf L N (fun x hx => (hN x).mpr ⟨hL x hx, hLQ x hx⟩) fun x hx => ?_)
      fun x hx => ((hN x).mp hx).2
    simp only [roundIn, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hx
    obtain ⟨⟨r, hr, hd⟩, hc⟩ := hx
    have hF : ∀ f ∈ freeze R L N, f ∈ U ∧ f ∈ Q := fun f hf' => by
      rcases mem_freeze.mp hf' with ⟨h, _⟩ | ⟨h, _⟩
      · exact (hN f).mp h
      · exact ⟨hL f h, hLQ f h⟩
    obtain ⟨T, hT, hTs⟩ : ∃ T : List Fact, (∀ f, f ∈ T ↔ f ∈ U ∧ f ∈ freeze R L N) ∧ T ∈ subs U :=
      ⟨U.filter fun f => decide (f ∈ freeze R L N), fun f => by simp, filter_mem_subs _ U⟩
    have hdT : x ∈ Join.derive T r :=
      Join.derive_mono_denied (fun f hf' => (hT f).mpr ⟨(hF f hf').1, hf'⟩) (fun _ _ _ _ hv => ((hT _).mp hv).2) x hd
    have hxU : x ∈ U := hU x hc
    have hcl : Incremental.Rule.clause
        ({ head := x, pos := T, neg := (deniedCands U R).filter fun y => decide (y ∉ T) } : Incremental.Rule Fact) ∈
        Incremental.reduct L (groundRules U R) :=
      Incremental.mem_reduct.mpr ⟨_, mem_groundRules hTs hxU hr hdT, fun y hy hyL => by
        obtain ⟨hyD, hyT⟩ := List.mem_filter.mp hy
        exact of_decide_eq_true hyT ((hT y).mpr ⟨(List.mem_filter.mp hyD).1,
          mem_freeze.mpr (Or.inr ⟨hyL, (List.mem_filter.mp hyD).2⟩)⟩), rfl⟩
    exact (hN x).mpr ⟨hxU, hQ _ hcl hxU fun f hf' => (hF f ((hT f).mp hf').2).2⟩

/-- The install of strata is the first stratum's least model with the rest installed over it. -/
theorem install_cons (U : List Fact) (rs : List (Incremental.Rule Fact)) (prog : List (List (Incremental.Rule Fact)))
    (L : List Fact) :
    Incremental.install U (rs :: prog) L =
      Incremental.install U prog (Incremental.model U (Incremental.reduct L rs) L) := rfl

/-- Facts the same as a set give the same install. -/
theorem install_same {U : List Fact} (prog : List (List (Incremental.Rule Fact))) {L L' : List Fact} (hL : Sub L U)
    (h : Incremental.Same L L') : Incremental.Same (Incremental.install U prog L) (Incremental.install U prog L') := by
  unfold Incremental.install
  rw [Incremental.stratified_eq_lastOr, Incremental.stratified_eq_lastOr]
  exact Incremental.lastOr_same (Incremental.installStages_same prog hL h) h

/-- Rules that deny nothing deny no candidate. -/
theorem deniedCands_positive {R : List Join.JRule} (hp : ∀ r ∈ R, Join.Positive r) (U : List Fact) :
    deniedCands U R = [] := by
  unfold deniedCands
  rw [List.filter_eq_nil_iff]
  intro f _ h
  simp only [deniedFT, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨r, hr, l, hl, hn, _⟩ := h
  rw [hp r hr l hl] at hn
  cases hn

/-- A rule with a denied leg: a person is unmatched where it is not true that the person is matched. -/
def unmatchedRules : List Join.JRule :=
  [{ head := "Person is unmatched", out := [.var 0],
     legs := [{ ft := "Person", args := [.var 0] }, { ft := "Person is matched", args := [.var 0], neg := true }] }]

/-- With a denied leg an insertion can retract a fact the strata derived: the person a is unmatched until a fact that a
is matched is inserted, the rules' strata being in order. -/
theorem insert_retracts_above : StrataOK (strata unmatchedRules) ∧
    ¬ ∀ P D : List Fact, Sub (stratSpec unmatchedRules P) (stratSpec unmatchedRules (P ++ D)) := by
  refine ⟨strata_ok ((stratB_iff _).mp (by decide)), fun h => ?_⟩
  have h1 := h [("Person", ["a"])] [("Person is matched", ["a"])] ("Person is unmatched", ["a"]) (by decide)
  exact absurd h1 (by decide)

/-! ## Strata with aggregates: an aggregate's facts as ground rules its stratum's input enables -/

/-- Whether an aggregate of a stratum reads facts of a fact type. -/
def readFT (A : List Agg.ARule) (t : String) : Bool := A.any fun a => a.jr.legs.any fun l => l.ft == t

/-- The candidates of a fact type a stratum's aggregates read. -/
def readCands (U : List Fact) (A : List Agg.ARule) : List Fact := U.filter fun f => readFT A f.1

/-- A stratum's aggregates over the candidates U as ground rules with denied premises: for each sublist T of the
candidates of the fact types they read, and each candidate an aggregate derives from T, the rule that derives it from T
wherever the stratum's input holds no such candidate that T lacks. -/
def groundAggs (U : List Fact) (A : List Agg.ARule) : List (Incremental.Rule Fact) :=
  (subs (readCands U A)).flatMap fun T => ((A.flatMap (·.derive T)).filter fun x => decide (x ∈ U)).map fun x =>
    { head := x, pos := T, neg := (readCands U A).filter fun y => decide (y ∉ T) }

/-- A stratum's rules and aggregates as ground rules over U. -/
def groundStratum (U : List Fact) (p : List Join.JRule × List Agg.ARule) : List (Incremental.Rule Fact) :=
  groundRules U p.1 ++ groundAggs U p.2

theorem readFT_of {A : List Agg.ARule} {a : Agg.ARule} (ha : a ∈ A) {l : Join.Leg} (hl : l ∈ a.jr.legs) :
    readFT A l.ft = true := by
  simp only [readFT, List.any_eq_true, beq_iff_eq]
  exact ⟨a, ha, l, hl, rfl⟩

theorem mem_aggStep {A : List Agg.ARule} {P : List Fact} {x : Fact} :
    x ∈ aggStep A P ↔ x ∈ P ∨ ∃ a ∈ A, x ∈ a.derive P := by
  simp only [aggStep, List.mem_append, List.mem_flatMap]

/-- An aggregate's ground rule derives, from a sublist of the candidates of the fact types the aggregates read, a
candidate an aggregate derives from it, and denies those candidates the sublist lacks. -/
theorem mem_groundAggs {U : List Fact} {A : List Agg.ARule} {g : Incremental.Rule Fact} :
    g ∈ groundAggs U A ↔ g.pos ∈ subs (readCands U A) ∧ g.head ∈ U ∧ (∃ a ∈ A, g.head ∈ a.derive g.pos) ∧
      g.neg = (readCands U A).filter fun y => decide (y ∉ g.pos) := by
  simp only [groundAggs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨T, hT, x, ⟨⟨a, ha, hd⟩, hU⟩, rfl⟩
    exact ⟨hT, hU, ⟨a, ha, hd⟩, rfl⟩
  · rintro ⟨hT, hU, ⟨a, ha, hd⟩, hn⟩
    refine ⟨g.pos, hT, g.head, ⟨⟨a, ha, hd⟩, hU⟩, ?_⟩
    rw [← hn]

/-- The clauses a stratum's input enables are those of its rules' ground rules and of its aggregates'. -/
theorem mem_reduct_groundStratum {U L : List Fact} {p : List Join.JRule × List Agg.ARule}
    {c : Incremental.Clause Fact} :
    c ∈ Incremental.reduct L (groundStratum U p) ↔
      c ∈ Incremental.reduct L (groundRules U p.1) ∨ c ∈ Incremental.reduct L (groundAggs U p.2) := by
  simp only [groundStratum, Incremental.reduct, List.filter_append, List.map_append, List.mem_append]

/-- Over facts the same as L's of each fact type the aggregates read, each aggregate whose fold answers the same over
any order derives what it derives over L. -/
theorem aggDerive_same {A : List Agg.ARule} {a : Agg.ARule} (ha : a ∈ A) (hs : a.Sym) {T L : List Fact}
    (h : ∀ f : Fact, readFT A f.1 = true → (f ∈ T ↔ f ∈ L)) (f : Fact) : f ∈ a.derive T ↔ f ∈ a.derive L := by
  have h2 := Join.derive_on (r := a.jr) fun l hl v => h (l.ft, v) (readFT_of ha hl)
  exact Agg.derive_sym hs (fun f => ⟨fun hf => h2.1 f hf, fun hf => h2.2 f hf⟩) f

/-- Where no rule or aggregate of a stratum derives a fact type one of its aggregates reads, the facts of such a fact
type in the stratum's closure over L with its aggregates' facts are L's. -/
theorem read_of_closed {Rk : List Join.JRule} {Ak : List Agg.ARule}
    (hra : ∀ a ∈ Ak, ∀ l ∈ a.jr.legs, (∀ r ∈ Rk, r.head ≠ l.ft) ∧ ∀ a' ∈ Ak, a'.head ≠ l.ft) {L : List Fact}
    {f : Fact} (hf : f ∈ closeSpec Rk (aggStep Ak L)) (ht : readFT Ak f.1 = true) : f ∈ L := by
  simp only [readFT, List.any_eq_true, beq_iff_eq] at ht
  obtain ⟨a, ha, l, hl, he⟩ := ht
  obtain ⟨B, hc, hB⟩ := closeSpec_appends Rk (aggStep Ak L)
  rw [hc] at hf
  rcases List.mem_append.mp hf with hf | hf
  · rcases mem_aggStep.mp hf with hf | ⟨a', ha', hd⟩
    · exact hf
    · exact absurd ((Agg.derive_head hd).symm.trans he.symm) ((hra a ha l hl).2 a' ha')
  · obtain ⟨_, r, hr, he'⟩ := hB f hf
    exact absurd (he'.symm.trans he.symm) ((hra a ha l hl).1 r hr)

/-- Over its input L, the clauses of a stratum's ground rules and its aggregates' that L enables have as their least
model above L the stratum's closure over L with its aggregates' facts, over candidates holding the stratum's candidates
over those, wherever the stratum is in order (StrataAOK) and each aggregate's fold answers the same over any order. -/
theorem groundStratum_isModel {Rk : List Join.JRule} {Ak : List Agg.ARule}
    (hra : ∀ a ∈ Ak, ∀ l ∈ a.jr.legs, (∀ r ∈ Rk, r.head ≠ l.ft) ∧ ∀ a' ∈ Ak, a'.head ≠ l.ft)
    (hn : ∀ r ∈ Rk, ∀ l ∈ r.legs, l.neg = true → (∀ r' ∈ Rk, r'.head ≠ l.ft) ∧ ∀ a ∈ Ak, a.head ≠ l.ft)
    (hs : ∀ a ∈ Ak, a.Sym) {U L : List Fact} (hU : Sub (cand Rk (aggStep Ak L)) U) :
    Incremental.IsModel U (Incremental.reduct L (groundStratum U (Rk, Ak))) L (closeSpec Rk (aggStep Ak L)) := by
  have hA : Sub (aggStep Ak L) U := Sub.trans (sub_cand Rk _) hU
  have hL : Sub L U := fun x hx => hA x (mem_aggStep.mpr (Or.inl hx))
  -- no rule of the stratum denies an aggregate's fact, so L enables the rules L with those facts enables
  have hred : Incremental.reduct L (groundRules U Rk) = Incremental.reduct (aggStep Ak L) (groundRules U Rk) := by
    refine Incremental.reduct_congr fun g hg y hy => ⟨fun h => mem_aggStep.mpr (Or.inl h), fun h => ?_⟩
    rcases mem_aggStep.mp h with h | ⟨a, ha, hd⟩
    · exact h
    · rw [(of_mem_groundRules hg).2.2.2] at hy
      have hyd := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
      simp only [deniedFT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hyd
      obtain ⟨r, hr, l, hl, hl', he⟩ := hyd
      exact absurd ((Agg.derive_head hd).symm.trans he.symm) ((hn r hr l hl hl').2 a ha)
  have hM := groundRules_isModel (fun r hr l hl hl' => (hn r hr l hl hl').1) hU
  rw [← hred] at hM
  refine ⟨fun x hx => hM.base x (mem_aggStep.mpr (Or.inl hx)), fun c hc hcU hb => ?_, fun Q hLQ hQ => ?_⟩
  · rcases mem_reduct_groundStratum.mp hc with hc | hc
    · exact hM.closed c hc hcU hb
    · obtain ⟨g, hg, hen, rfl⟩ := Incremental.mem_reduct.mp hc
      obtain ⟨_, _, ⟨a, ha, hd⟩, hneg⟩ := mem_groundAggs.mp hg
      have hsame : ∀ f : Fact, readFT Ak f.1 = true → (f ∈ g.pos ↔ f ∈ L) := fun f ht =>
        ⟨fun hf => read_of_closed hra (hb f hf) ht, fun hfL => Decidable.byContradiction fun hf => hen f (by
          rw [hneg]
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hL f hfL, ht⟩, decide_eq_true hf⟩) hfL⟩
      exact hM.base _ (mem_aggStep.mpr (Or.inr ⟨a, ha, (aggDerive_same ha (hs a ha) hsame _).mp hd⟩))
  · refine hM.least Q (fun x hx => ?_) fun c hc => hQ c (mem_reduct_groundStratum.mpr (Or.inl hc))
    rcases mem_aggStep.mp hx with hx' | ⟨a, ha, hd⟩
    · exact hLQ x hx'
    · -- the aggregates' rule over L's facts of the fact types they read is one L enables, its premises L's
      obtain ⟨T, hT, hTs⟩ : ∃ T : List Fact, (∀ f, f ∈ T ↔ f ∈ readCands U Ak ∧ f ∈ L) ∧ T ∈ subs (readCands U Ak) :=
        ⟨(readCands U Ak).filter fun f => decide (f ∈ L), fun f => by simp, filter_mem_subs _ _⟩
      have hsame : ∀ f : Fact, readFT Ak f.1 = true → (f ∈ T ↔ f ∈ L) := fun f ht =>
        ⟨fun hf => ((hT f).mp hf).2, fun hf => (hT f).mpr ⟨List.mem_filter.mpr ⟨hL f hf, ht⟩, hf⟩⟩
      have hg : ({ head := x, pos := T, neg := (readCands U Ak).filter fun y => decide (y ∉ T) } :
          Incremental.Rule Fact) ∈ groundAggs U Ak :=
        mem_groundAggs.mpr ⟨hTs, hA x hx, ⟨a, ha, (aggDerive_same ha (hs a ha) hsame x).mpr hd⟩, rfl⟩
      refine hQ _ (mem_reduct_groundStratum.mpr (Or.inr (Incremental.mem_reduct.mpr ⟨_, hg, fun y hy hyL => ?_, rfl⟩)))
        (hA x hx) fun f hf => hLQ f ((hT f).mp hf).2
      obtain ⟨hyR, hyT⟩ := List.mem_filter.mp hy
      exact of_decide_eq_true hyT ((hT y).mpr ⟨hyR, hyL⟩)

/-- What a stratum's ground rule derives is of the fact type of one of the stratum's rules or aggregates. -/
theorem groundStratum_head {U : List Fact} {p : List Join.JRule × List Agg.ARule} {g : Incremental.Rule Fact}
    (hg : g ∈ groundStratum U p) : (∃ r ∈ p.1, g.head.1 = r.head) ∨ ∃ a ∈ p.2, g.head.1 = a.head := by
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨_, _, ⟨r, hr, hd⟩, _⟩ := of_mem_groundRules h
    exact .inl ⟨r, hr, (derive_shape hd).1⟩
  · obtain ⟨_, _, ⟨a, ha, hd⟩, _⟩ := mem_groundAggs.mp h
    exact .inr ⟨a, ha, Agg.derive_head hd⟩

/-- No ground rule of a stratum denies a fact the stratum or a later one derives: what a rule denies and what an
aggregate reads, neither its stratum nor a later one derives. -/
theorem negBelow_ground : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (U : List Fact), StrataAOK ps →
    Incremental.NegBelow (ps.map (groundStratum U))
  | [], _, _ => trivial
  | (Rk, Ak) :: rest, U, ⟨hup, hra, hn, hrest⟩ => by
    refine ⟨fun g hg y hy rs' hrs' hyh => ?_, negBelow_ground rest U hrest⟩
    have hleg : ((∀ r ∈ Rk, r.head ≠ y.1) ∧ ∀ a ∈ Ak, a.head ≠ y.1) ∧
        ∀ p ∈ rest, (∀ r ∈ p.1, r.head ≠ y.1) ∧ ∀ a ∈ p.2, a.head ≠ y.1 := by
      rcases List.mem_append.mp hg with h | h
      · rw [(of_mem_groundRules h).2.2.2] at hy
        have hyd := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
        simp only [deniedFT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hyd
        obtain ⟨r, hr, l, hl, hl', he⟩ := hyd
        rw [← he]
        exact ⟨hn r hr l hl hl', hup l (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hl⟩))⟩
      · rw [(mem_groundAggs.mp h).2.2.2] at hy
        have hyd := (List.mem_filter.mp (List.mem_filter.mp hy).1).2
        simp only [readFT, List.any_eq_true, beq_iff_eq] at hyd
        obtain ⟨a, ha, l, hl, he⟩ := hyd
        rw [← he]
        exact ⟨hra a ha l hl, hup l (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hl⟩))⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hyh
    rcases List.mem_cons.mp hrs' with rfl | hrs'
    · rcases groundStratum_head hg' with ⟨r, hr, he⟩ | ⟨a, ha, he⟩
      · exact hleg.1.1 r hr he.symm
      · exact hleg.1.2 a ha he.symm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hrs'
      rcases groundStratum_head hg' with ⟨r, hr, he⟩ | ⟨a, ha, he⟩
      · exact (hleg.2 p hp).1 r hr he.symm
      · exact (hleg.2 p hp).2 a ha he.symm

/-- Of strata in order, a stratum derives none of the facts its aggregates read and none its rules deny. -/
theorem strataAOK_stratum : ∀ {ps : List (List Join.JRule × List Agg.ARule)}, StrataAOK ps → ∀ p ∈ ps,
    (∀ a ∈ p.2, ∀ l ∈ a.jr.legs, (∀ r ∈ p.1, r.head ≠ l.ft) ∧ ∀ a' ∈ p.2, a'.head ≠ l.ft) ∧
    ∀ r ∈ p.1, ∀ l ∈ r.legs, l.neg = true → (∀ r' ∈ p.1, r'.head ≠ l.ft) ∧ ∀ a ∈ p.2, a.head ≠ l.ft
  | _ :: _, ⟨_, hra, hn, hok⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hra, hn⟩
    · exact strataAOK_stratum hok p hp

/-- The strata as ground rules over U, stratum by stratum: the program Incremental installs. -/
def groundStrata (U : List Fact) (S : CSchema) : List (List (Incremental.Rule Fact)) :=
  (strataA S).map (groundStratum U)

/-- So each stratum reads its denied facts, and the facts its aggregates fold, from its input as the final store holds
them. -/
theorem readsFinal_ground {S : CSchema} (hok : StrataAOK (strataA S)) {U P : List Fact} (hP : Sub P U) :
    Incremental.ReadsFinal U (groundStrata U S) P :=
  Incremental.negBelow_reads_final _ (negBelow_ground (strataA S) U hok) hP

/-! ## Installing strata with aggregates -/

/-- Candidates that hold, along the closing of the strata from P: each stratum's candidates over what it closes. -/
def CandOK (U : List Fact) : List (List Join.JRule × List Agg.ARule) → List Fact → Prop
  | [], _ => True
  | (Rk, Ak) :: rest, P => Sub (cand Rk (aggStep Ak P)) U ∧ CandOK U rest (closeSpec Rk (aggStep Ak P))

/-- The candidates of the strata's closing from P. -/
def candsA : List (List Join.JRule × List Agg.ARule) → List Fact → List Fact
  | [], P => P
  | (Rk, Ak) :: rest, P => P ++ cand Rk (aggStep Ak P) ++ candsA rest (closeSpec Rk (aggStep Ak P))

theorem candOK_mono : ∀ (ps : List (List Join.JRule × List Agg.ARule)) {U U' P : List Fact}, Sub U U' →
    CandOK U ps P → CandOK U' ps P
  | [], _, _, _, _, _ => trivial
  | _ :: rest, _, _, _, h, ⟨hc, hr⟩ => ⟨Sub.trans hc h, candOK_mono rest h hr⟩

theorem sub_candsA : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (P : List Fact), Sub P (candsA ps P)
  | [], _ => fun _ h => h
  | (_, _) :: _, _ => fun _ h => List.mem_append_left _ (List.mem_append_left _ h)

/-- A set of candidates exists for any strata and any facts: what each stratum closes, and its rules' heads over it. -/
theorem candOK_candsA : ∀ (ps : List (List Join.JRule × List Agg.ARule)) (P : List Fact), CandOK (candsA ps P) ps P
  | [], _ => trivial
  | (_, _) :: rest, _ => ⟨fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
      candOK_mono rest (fun _ h => List.mem_append_right _ h) (candOK_candsA rest _)⟩

/-- Installing the ground clauses of strata with aggregates, each stratum's reduct over what stands when it is reached,
gives what closing the strata one after another gives. -/
theorem install_groundA : ∀ (ps : List (List Join.JRule × List Agg.ARule)) {U P : List Fact}, StrataAOK ps →
    (∀ p ∈ ps, ∀ a ∈ p.2, a.Sym) → CandOK U ps P → Sub P U →
    Incremental.Same (Incremental.install U (ps.map (groundStratum U)) P) (closeStrataA ps P)
  | [], _, _, _, _, _, _ => Incremental.Same.refl _
  | (Rk, Ak) :: rest, U, P, ⟨_, hra, hn, hok⟩, hs, ⟨hc, hrest⟩, hP => by
    have hm := groundStratum_isModel hra hn (hs (Rk, Ak) List.mem_cons_self) hc
    have hsame := (Incremental.model_isModel (Incremental.reduct P (groundStratum U (Rk, Ak))) hP).same hm
    rw [List.map_cons, install_cons]
    exact (install_same (rest.map (groundStratum U)) (Incremental.model_sub_U _ hP) hsame).trans
      (install_groundA rest hok (fun p h => hs p (List.mem_cons_of_mem _ h)) hrest (Sub.trans (closeSpec_cand Rk _) hc))

/-- The schema's model over P is Incremental's install of its strata's ground rules over P. -/
theorem install_model {S : CSchema} (hok : StrataAOK (strataA S)) (hs : ∀ a ∈ S.aggs, a.Sym) {U P : List Fact}
    (hU : CandOK U (strataA S) P) (hP : Sub P U) :
    Incremental.Same (Incremental.install U (groundStrata U S) P) (modelSpec S P) :=
  install_groundA (strataA S) hok (fun _ hp a ha => hs a ((mem_strataA hp).2 a ha)) hU hP

/-- A change of facts and of rules, to a schema whose strata are in order, installed stratum by stratum by DRed from the
install before it, gives exactly the changed schema's model of the changed facts. -/
theorem incInstall_model {S S' : CSchema} (hok' : StrataAOK (strataA S')) (hs' : ∀ a ∈ S'.aggs, a.Sym)
    {U P P' : List Fact} (hP : Sub P U) (hP' : Sub P' U) (hU' : CandOK U (strataA S') P') :
    Incremental.Same (Incremental.incInstall U (groundStrata U S) (groundStrata U S') P P') (modelSpec S' P') :=
  (Incremental.incInstall_correct _ _ hP hP').trans (install_model hok' hs' hU' hP')

/-- Over rules that deny nothing and no aggregate, more facts derive no fewer: an insertion only adds. -/
theorem modelSpec_mono {S : CSchema} (hok : StrataAOK (strataA S)) (ha : S.aggs = [])
    (hp : ∀ r ∈ S.rules, Join.Positive r) {P P' : List Fact} (h : Sub P P') :
    Sub (modelSpec S P) (modelSpec S P') := by
  have hs : ∀ a ∈ S.aggs, a.Sym := by simp [ha]
  let U := candsA (strataA S) P ++ candsA (strataA S) P'
  have hU : CandOK U (strataA S) P := candOK_mono _ (fun _ hx => List.mem_append_left _ hx) (candOK_candsA _ _)
  have hU' : CandOK U (strataA S) P' := candOK_mono _ (fun _ hx => List.mem_append_right _ hx) (candOK_candsA _ _)
  have hP' : Sub P' U := fun x hx => List.mem_append_right _ (sub_candsA _ _ x hx)
  refine Sub.trans (install_model hok hs hU (Sub.trans h hP')).2 (Sub.trans ?_ (install_model hok hs hU' hP').1)
  refine Incremental.install_insert_adds _ (fun rs hrs g hg => ?_) hP' h
  obtain ⟨p, hk, rfl⟩ := List.mem_map.mp hrs
  rcases List.mem_append.mp hg with hg | hg
  · rw [(of_mem_groundRules hg).2.2.2, deniedCands_positive (fun r hr => hp r ((mem_strataA hk).1 r hr)) _,
      List.filter_nil]
  · obtain ⟨_, _, ⟨a, haA, _⟩, _⟩ := mem_groundAggs.mp hg
    exact absurd ((mem_strataA hk).2 a haA) (by simp [ha])

end Core
