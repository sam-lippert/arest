import LambdaHost.Core.Csdp
import LambdaHost.Core.Hypotheses
import LambdaHost.Explain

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
for a write that only adds facts (insert_ground).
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

end Core
