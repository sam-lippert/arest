import LambdaHost.Core.JoinCore
import LambdaHost.Core.Indexed
/-
STRATA. Lemma 1 asks that a schema's negation be stratified: its fact types fall in strata, the rules of each stratum
read facts of it and of the strata below it and deny facts only of the strata below it, so each stratum closes from what
the strata below it leave, which stays as it is while it runs (Finiteness.stratified). The core reads the strata off the
rules. A fact type no rule derives is entered: its facts are the population's, as they are. Each fact type a rule
derives gets a level, at least the level of each derived fact type its rules read and one more than the level of each
they deny: rounds from level 0 raise each to what its rules ask until a round changes nothing (levels). The rules are
stratified exactly where the levels so reached meet what every rule asks (stratB), and that is exactly where the
paper's reachability query over the rules' dependency graph finds no denied edge on a cycle (stratB_iff_stratified):
where none is, a fact type's level is at most the number of derived fact types it reaches through a denied edge, so the
rounds settle within one more than there are pairs of derived fact types (levels_fixed). The strata are the rules of
each level in turn, from 0 (strata); they hold every rule and no other (mem_strata), no rule of a stratum reads a fact
type a later stratum's rule derives, and none denies one its own stratum's rules derive (strata_ok). Where no rule
derives a fact type a rule denies, every level is 0 and the rules are one stratum (strata_fixed).
-/
namespace Core
open Finiteness

/-! ## The dependency graph -/

/-- The fact types the rules derive, each as often as a rule derives it. -/
def ruleHeads (R : List Join.JRule) : List String := R.map (·.head)

/-- The fact types of the rules' dependency graph: each rule's head and the fact type of each of its legs. -/
def depNodes (R : List Join.JRule) : List String := R.flatMap fun r => r.head :: r.legs.map (·.ft)

/-- The dependency graph's edges, Definition 7's: from each rule's head to the fact type of each of its legs. -/
def depEdges (R : List Join.JRule) : List (String × String) := R.flatMap fun r => r.legs.map fun l => (r.head, l.ft)

/-- Its negative edges: from each rule's head to the fact type of each of its denied legs. -/
def negEdges (R : List Join.JRule) : List (String × String) :=
  R.flatMap fun r => (r.legs.filter (·.neg)).map fun l => (r.head, l.ft)

theorem depEdges_closed (R : List Join.JRule) : Closed (depNodes R) (depEdges R) := by
  intro e he
  simp only [depEdges, List.mem_flatMap, List.mem_map] at he
  obtain ⟨r, hr, l, hl, rfl⟩ := he
  simp only [depNodes, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨⟨r, hr, Or.inl rfl⟩, ⟨r, hr, Or.inr ⟨l, hl, rfl⟩⟩⟩

theorem mem_depEdges {R : List Join.JRule} {a c : String} :
    (a, c) ∈ depEdges R ↔ ∃ r ∈ R, ∃ l ∈ r.legs, r.head = a ∧ l.ft = c := by
  simp only [depEdges, List.mem_flatMap, List.mem_map, Prod.mk.injEq]

theorem mem_negEdges {R : List Join.JRule} {a c : String} :
    (a, c) ∈ negEdges R ↔ ∃ r ∈ R, ∃ l ∈ r.legs, l.neg = true ∧ r.head = a ∧ l.ft = c := by
  simp only [negEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, l, ⟨hl, hn⟩, h1, h2⟩; exact ⟨r, hr, l, hl, hn, h1, h2⟩
  · rintro ⟨r, hr, l, hl, hn, h1, h2⟩; exact ⟨r, hr, l, ⟨hl, hn⟩, h1, h2⟩

/-- An edge leaves a fact type a rule derives. -/
theorem edge_src {R : List Join.JRule} {a c : String} (h : (a, c) ∈ depEdges R) : a ∈ ruleHeads R := by
  obtain ⟨r, hr, _, _, rfl, _⟩ := mem_depEdges.mp h
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- A path starts with an edge from its first node. -/
theorem path_start {edges : List (String × String)} {a b : String} (h : Path edges a b) : ∃ c, (a, c) ∈ edges := by
  induction h with
  | edge he => exact ⟨_, he⟩
  | step _ _ ih => exact ih

theorem path_prepend {E : List (String × String)} {c : String} :
    ∀ {a b : String}, Path E a b → (c, a) ∈ E → Path E c b := by
  intro a b hp
  induction hp with
  | edge he => exact fun hc => Path.step (Path.edge hc) he
  | step _ hbc ih => exact fun hc => Path.step (ih hc) hbc

theorem path_trans {E : List (String × String)} {a : String} :
    ∀ {b c : String}, Path E b c → Path E a b → Path E a c := by
  intro b c hp
  induction hp with
  | edge he => exact fun hab => Path.step hab he
  | step _ hbc ih => exact fun hab => Path.step (ih hab) hbc

theorem path_mono {E E' : List (String × String)} (h : ∀ e ∈ E, e ∈ E') :
    ∀ {a b : String}, Path E a b → Path E' a b := by
  intro a b hp
  induction hp with
  | edge he => exact Path.edge (h _ he)
  | step _ hbc ih => exact Path.step ih (h _ hbc)

/-- Where no rule derives a fact type a rule denies, the rules' negation is stratified as the paper's reachability
query over their dependency graph decides it (Finiteness.stratifiedB_iff): a denied fact type is no rule's head and so
no path leads back from it. -/
theorem deniedFixed_stratified (R : List Join.JRule) (h : Join.DeniedFixed R) :
    stratifiedB (depNodes R) (depEdges R) (negEdges R) = true := by
  rw [stratifiedB_iff _ _ _ (depEdges_closed R)]
  intro e he
  obtain ⟨r, hr, l, hl, hn, h1, h2⟩ := mem_negEdges.mp (show (e.1, e.2) ∈ negEdges R from he)
  refine ⟨fun heq => h r hr l hl hn r hr (by rw [h1, h2]; exact heq), fun hp => ?_⟩
  obtain ⟨c, hc⟩ := path_start hp
  obtain ⟨r', hr', _, _, he1, _⟩ := mem_depEdges.mp hc
  exact h r hr l hl hn r' hr' (by rw [he1, h2])

/-! ## Levels -/

/-- A fact type's level in a map of levels: the one the map pairs with it first, 0 where it pairs none. -/
def lvOf (m : List (String × Nat)) (g : String) : Nat := (m.lookup g).getD 0

/-- The largest of the numbers, 0 of none. -/
def maxL (xs : List Nat) : Nat := xs.foldr max 0

theorem le_maxL {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ maxL xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    show x ≤ max y (List.foldr max 0 ys)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxL_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) : maxL xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    show max y (List.foldr max 0 ys) ≤ b
    exact Nat.max_le.mpr ⟨h y List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- What a leg asks of its rule's level: the level of the fact type it reads where a rule derives that one, and one
more where it denies it; nothing where no rule derives it, since its facts are entered and stay as they are. -/
def legLv (R : List Join.JRule) (m : List (String × Nat)) (l : Join.Leg) : Nat :=
  if l.ft ∈ ruleHeads R then lvOf m l.ft + (if l.neg then 1 else 0) else 0

/-- What a fact type's rules ask of its level: the most any leg of any of them asks. -/
def needLv (R : List Join.JRule) (m : List (String × Nat)) (h : String) : Nat :=
  maxL ((R.filter fun r => r.head == h).flatMap fun r => r.legs.map (legLv R m))

/-- One round: each fact type a rule derives, at the level its rules ask. -/
def lvStep (R : List Join.JRule) (m : List (String × Nat)) : List (String × Nat) :=
  (ruleHeads R).map fun h => (h, needLv R m h)

/-- Rounds until one changes nothing, at most k of them. -/
def lvRounds (R : List Join.JRule) : Nat → List (String × Nat) → List (String × Nat)
  | 0, m => m
  | k + 1, m => if lvStep R m = m then m else lvRounds R k (lvStep R m)

/-- Every fact type a rule derives, at level 0. -/
def lvZero (R : List Join.JRule) : List (String × Nat) := (ruleHeads R).map fun h => (h, 0)

/-- The levels: rounds from every derived fact type at 0, at most one more than there are pairs of derived fact types,
within which they settle wherever the rules are stratified (levels_fixed). -/
def levels (R : List Join.JRule) : List (String × Nat) :=
  lvRounds R ((ruleHeads R).length * (ruleHeads R).length + 1) (lvZero R)

/-- Stratified, as the levels decide it: each rule's level is at least what each of its legs asks. -/
def Stratified (R : List Join.JRule) : Prop :=
  ∀ r ∈ R, ∀ l ∈ r.legs, legLv R (levels R) l ≤ lvOf (levels R) r.head

/-- Stratified, decided. -/
def stratB (R : List Join.JRule) : Bool :=
  R.all fun r => r.legs.all fun l => decide (legLv R (levels R) l ≤ lvOf (levels R) r.head)

theorem stratB_iff (R : List Join.JRule) : stratB R = true ↔ Stratified R := by
  simp only [stratB, Stratified, List.all_eq_true, decide_eq_true_eq]

theorem lvOf_map (H : List String) (f : String → Nat) (g : String) :
    lvOf (H.map fun h => (h, f h)) g = if g ∈ H then f g else 0 := by
  induction H with
  | nil => rfl
  | cons h t ih =>
    by_cases hg : g = h
    · subst hg; simp [lvOf]
    · have hb : (g == h) = false := by simpa using hg
      simp only [lvOf, List.map_cons, List.lookup, hb] at ih ⊢
      rw [ih]
      simp [hg]

theorem lvOf_lvStep (R : List Join.JRule) (m : List (String × Nat)) (g : String) :
    lvOf (lvStep R m) g = if g ∈ ruleHeads R then needLv R m g else 0 :=
  lvOf_map _ _ _

theorem lvOf_lvZero (R : List Join.JRule) (g : String) : lvOf (lvZero R) g = 0 := by
  rw [lvZero, lvOf_map]; split <;> rfl

/-! ### The levels over places

The compiler runs the levels over places (`@[csimp]` levels_eq_levelsFast): each derived fact type stands at its place
in the order of the rules, the first where several rules derive it (List.idxOf); each leg is read once, as the place of
the fact type it reads (their number where no rule derives it) with one where it is denied (legIx); and a round reads
each leg's level from an array at that place (stepIx). So a round costs a read for each leg of the rules deriving each
fact type, where lvStep looks each leg's fact type up among the rules' heads and in the map of levels. A map that pairs
the derived fact types in order with levels gives each the level at its place (lvOf_zip). -/

/-- A leg as a round over places reads it: the place of its fact type among the derived fact types hs, and one where
it is denied. -/
def legIx (hs : List String) (l : Join.Leg) : Nat × Nat := (hs.idxOf l.ft, if l.neg then 1 else 0)

/-- For each derived fact type in the order of the rules, the legs of the rules deriving it as legIx reads them, each
rule's legs read once. -/
def needIx (R : List Join.JRule) : List (List (Nat × Nat)) :=
  let hs := ruleHeads R
  let rl := R.map fun r => (r.head, r.legs.map (legIx hs))
  hs.map fun h => (rl.filter fun p => p.1 == h).flatMap (·.2)

/-- needIx, each fact type's place and its rules' legs asked of an index. -/
def needIxFast (R : List Join.JRule) : List (List (Nat × Nat)) :=
  let hs := ruleHeads R
  let at_ := placesFrom hs 0
  let n := hs.length
  let rl := byKey (·.1) (R.map fun r => (r.head, r.legs.map fun l => (at_.getD l.ft n, if l.neg then 1 else 0)))
  hs.map fun h => (rl.getD h []).flatMap (·.2)

@[csimp] theorem needIx_eq_needIxFast : @needIx = @needIxFast := by
  funext R
  simp only [needIx, needIxFast, byKey_get, placesFrom_idxOf]
  rfl

/-- A round over places: for each derived fact type, the most any of its legs asks, a leg's level read from a at the
place the leg names where that is one of the n derived fact types' places. -/
def stepIx (n : Nat) (G : List (List (Nat × Nat))) (a : Array Nat) : List Nat :=
  G.map fun g => maxL (g.map fun p => if p.1 < n then a.getD p.1 0 + p.2 else 0)

/-- lvRounds over places. -/
def roundsIx (n : Nat) (G : List (List (Nat × Nat))) : Nat → List Nat → List Nat
  | 0, vs => vs
  | k + 1, vs => let ws := stepIx n G vs.toArray; if ws = vs then vs else roundsIx n G k ws

/-- The levels over places. -/
def levelsFast (R : List Join.JRule) : List (String × Nat) :=
  let hs := ruleHeads R
  hs.zip (roundsIx hs.length (needIx R) (hs.length * hs.length + 1) (List.replicate hs.length 0))

theorem lvOf_zip : ∀ (hs : List String) (vs : List Nat), vs.length = hs.length → ∀ g : String,
    lvOf (hs.zip vs) g = vs.getD (hs.idxOf g) 0
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | h :: hs, v :: vs, hl, g => by
    by_cases hg : g = h
    · subst hg; simp [lvOf]
    · have hb : (g == h) = false := by simpa using hg
      have hb' : (h == g) = false := by simpa using Ne.symm hg
      have ih := lvOf_zip hs vs (by simpa using hl) g
      simp only [lvOf, List.zip_cons_cons, List.lookup, hb, List.idxOf_cons, hb', Bool.false_eq_true, ↓reduceIte,
        List.getD_cons_succ] at ih ⊢
      exact ih

theorem zip_map_self (hs : List String) (f : String → Nat) : hs.zip (hs.map f) = hs.map fun h => (h, f h) := by
  induction hs with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons, List.zip_cons_cons, ih]

theorem lvZero_zip (R : List Join.JRule) : lvZero R = (ruleHeads R).zip (List.replicate (ruleHeads R).length 0) := by
  rw [lvZero]
  induction ruleHeads R with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zip_cons_cons, ih]

theorem zip_inj : ∀ (hs : List String) (vs ws : List Nat), vs.length = hs.length → ws.length = hs.length →
    (hs.zip vs = hs.zip ws ↔ vs = ws)
  | [], [], [], _, _ => by simp
  | [], _ :: _, _, hv, _ => by simp at hv
  | [], [], _ :: _, _, hw => by simp at hw
  | _ :: _, [], _, hv, _ => by simp at hv
  | _ :: _, _ :: _, [], _, hw => by simp at hw
  | _ :: hs, _ :: vs, _ :: ws, hv, hw => by
    simp [zip_inj hs vs ws (by simpa using hv) (by simpa using hw)]

theorem length_stepIx (R : List Join.JRule) (a : Array Nat) :
    (stepIx (ruleHeads R).length (needIx R) a).length = (ruleHeads R).length := by
  simp [stepIx, needIx]

theorem legLv_zip {R : List Join.JRule} {vs : List Nat} (hv : vs.length = (ruleHeads R).length) (l : Join.Leg) :
    legLv R ((ruleHeads R).zip vs) l = (fun p : Nat × Nat =>
      if p.1 < (ruleHeads R).length then vs.toArray.getD p.1 0 + p.2 else 0) (legIx (ruleHeads R) l) := by
  by_cases hm : l.ft ∈ ruleHeads R
  · have hi := List.idxOf_lt_length_iff.mpr hm
    simp [legLv, legIx, hm, hi, lvOf_zip _ _ hv, List.getD_eq_getElem?_getD]
  · have hi : ¬ (ruleHeads R).idxOf l.ft < (ruleHeads R).length := fun h => hm (List.idxOf_lt_length_iff.mp h)
    simp [legLv, legIx, hm, hi]

theorem lvStep_zip {R : List Join.JRule} {vs : List Nat} (hv : vs.length = (ruleHeads R).length) :
    lvStep R ((ruleHeads R).zip vs) = (ruleHeads R).zip (stepIx (ruleHeads R).length (needIx R) vs.toArray) := by
  have hE := funext (legLv_zip hv)
  simp only [lvStep, needLv, stepIx, needIx, List.map_map, zip_map_self, hE]
  refine List.map_congr_left fun h _ => ?_
  simp only [Function.comp_def, List.filter_map, List.flatMap_map, List.map_flatMap, List.map_map]

theorem lvRounds_zip {R : List Join.JRule} : ∀ (k : Nat) (vs : List Nat), vs.length = (ruleHeads R).length →
    lvRounds R k ((ruleHeads R).zip vs) = (ruleHeads R).zip (roundsIx (ruleHeads R).length (needIx R) k vs)
  | 0, _, _ => rfl
  | k + 1, vs, hv => by
    have hw := length_stepIx R vs.toArray
    simp only [lvRounds, roundsIx]
    rw [lvStep_zip hv]
    by_cases h : stepIx (ruleHeads R).length (needIx R) vs.toArray = vs
    · simp only [h, ↓reduceIte]
    · simp only [zip_inj _ _ _ hw hv, h, ↓reduceIte]
      exact lvRounds_zip k _ hw

@[csimp] theorem levels_eq_levelsFast : @levels = @levelsFast := by
  funext R
  simp only [levels, levelsFast]
  rw [lvZero_zip, lvRounds_zip _ _ (by simp)]

theorem legLv_of_mem {R : List Join.JRule} {m : List (String × Nat)} {l : Join.Leg} (h : l.ft ∈ ruleHeads R) :
    legLv R m l = lvOf m l.ft + (if l.neg then 1 else 0) := by
  simp only [legLv, h, ↓reduceIte]

theorem legLv_le_needLv {R : List Join.JRule} {m : List (String × Nat)} {r : Join.JRule} (hr : r ∈ R)
    {l : Join.Leg} (hl : l ∈ r.legs) : legLv R m l ≤ needLv R m r.head :=
  le_maxL (List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)

theorem needLv_le {R : List Join.JRule} {m : List (String × Nat)} {h : String} {b : Nat}
    (hb : ∀ r ∈ R, r.head = h → ∀ l ∈ r.legs, legLv R m l ≤ b) : needLv R m h ≤ b := by
  apply maxL_le
  intro x hx
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨hr, he⟩ := List.mem_filter.mp hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  exact hb r hr (by simpa using he) l hl

theorem legLv_mono (R : List Join.JRule) {m m' : List (String × Nat)} (h : ∀ g, lvOf m g ≤ lvOf m' g)
    (l : Join.Leg) : legLv R m l ≤ legLv R m' l := by
  unfold legLv; split
  · exact Nat.add_le_add_right (h _) _
  · exact Nat.le_refl _

theorem needLv_mono (R : List Join.JRule) {m m' : List (String × Nat)} (h : ∀ g, lvOf m g ≤ lvOf m' g)
    (x : String) : needLv R m x ≤ needLv R m' x :=
  needLv_le fun r hr he l hl => by
    rw [← he]; exact Nat.le_trans (legLv_mono R h l) (legLv_le_needLv hr hl)

theorem lvStep_mono (R : List Join.JRule) {m m' : List (String × Nat)} (h : ∀ g, lvOf m g ≤ lvOf m' g)
    (g : String) : lvOf (lvStep R m) g ≤ lvOf (lvStep R m') g := by
  rw [lvOf_lvStep, lvOf_lvStep]; split
  · exact needLv_mono R h g
  · exact Nat.le_refl _

/-! ### Stratified levels admit no denied edge on a cycle -/

/-- Along an edge the level does not rise. -/
theorem edge_le {R : List Join.JRule} (hs : Stratified R) {a c : String} (he : (a, c) ∈ depEdges R)
    (hc : c ∈ ruleHeads R) : lvOf (levels R) c ≤ lvOf (levels R) a := by
  obtain ⟨r, hr, l, hl, rfl, rfl⟩ := mem_depEdges.mp he
  have hk := hs r hr l hl
  rw [legLv_of_mem hc] at hk
  omega

/-- Along a path the level does not rise. -/
theorem path_le {R : List Join.JRule} (hs : Stratified R) :
    ∀ {a c : String}, Path (depEdges R) a c → c ∈ ruleHeads R → lvOf (levels R) c ≤ lvOf (levels R) a := by
  intro a c hp
  induction hp with
  | edge he => exact fun hc => edge_le hs he hc
  | step _ hbc ih => exact fun hc => Nat.le_trans (edge_le hs hbc hc) (ih (edge_src hbc))

/-- Stratified levels are stratification: no denied edge lies on a cycle, the paper's reachability query. -/
theorem stratB_sound (R : List Join.JRule) (h : stratB R = true) :
    stratifiedB (depNodes R) (depEdges R) (negEdges R) = true := by
  have hs := (stratB_iff R).mp h
  rw [stratifiedB_iff _ _ _ (depEdges_closed R)]
  intro e he
  obtain ⟨r, hr, l, hl, hn, h1, h2⟩ := mem_negEdges.mp (show (e.1, e.2) ∈ negEdges R from he)
  have hrh : r.head ∈ ruleHeads R := List.mem_map.mpr ⟨r, hr, rfl⟩
  have hk := hs r hr l hl
  refine ⟨fun heq => ?_, fun hp => ?_⟩
  · have hg : l.ft ∈ ruleHeads R := by rw [h2, ← heq, ← h1]; exact hrh
    rw [legLv_of_mem hg, hn, h2, ← heq, ← h1] at hk
    simp only [↓reduceIte] at hk
    omega
  · obtain ⟨c, hc⟩ := path_start hp
    have hg : l.ft ∈ ruleHeads R := h2 ▸ edge_src hc
    have hle := path_le hs hp (h1 ▸ hrh)
    rw [legLv_of_mem hg, hn] at hk
    rw [← h1, ← h2] at hle
    simp at hk
    omega

/-! ### A stratified rule set's levels settle -/

/-- a reaches b along the dependency graph's edges, one of them denied. -/
def ReachesDenied (R : List Join.JRule) (a b : String) : Prop :=
  ∃ e ∈ negEdges R, (a = e.1 ∨ Path (depEdges R) a e.1) ∧ (e.2 = b ∨ Path (depEdges R) e.2 b)

open Classical in
/-- How many derived fact types a fact type reaches through a denied edge, each as often as a rule derives it: a bound
on its level where no denied edge lies on a cycle. -/
noncomputable def reachLv (R : List Join.JRule) (a : String) : Nat :=
  ((ruleHeads R).filter fun b => decide (ReachesDenied R a b)).length

/-- No denied edge on a cycle: the paper's query, as Finiteness.stratifiedB_iff reads it. -/
def NoDeniedCycle (R : List Join.JRule) : Prop := ∀ e ∈ negEdges R, e.1 ≠ e.2 ∧ ¬ Path (depEdges R) e.2 e.1

theorem not_reachesDenied_self {R : List Join.JRule} (hst : NoDeniedCycle R) (g : String) :
    ¬ ReachesDenied R g g := by
  rintro ⟨e, he, h1, h2⟩
  obtain ⟨hne, hnp⟩ := hst e he
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne (h1.symm.trans h2.symm)
  · exact hnp (h1 ▸ h2)
  · exact hnp (h2 ▸ h1)
  · exact hnp (path_trans h1 h2)

/-- Where no denied edge lies on a cycle, a rule's head reaches through a denied edge every fact type each of its legs
does, and one more where the leg is denied: the leg's fact type itself, which reaches itself through none. -/
theorem reachLv_post {R : List Join.JRule} (hst : NoDeniedCycle R) {r : Join.JRule} (hr : r ∈ R) {l : Join.Leg}
    (hl : l ∈ r.legs) (hg : l.ft ∈ ruleHeads R) :
    reachLv R l.ft + (if l.neg then 1 else 0) ≤ reachLv R r.head := by
  classical
  have he : (r.head, l.ft) ∈ depEdges R := mem_depEdges.mpr ⟨r, hr, l, hl, rfl, rfl⟩
  have himp : ∀ b, ReachesDenied R l.ft b → ReachesDenied R r.head b := by
    rintro b ⟨e, hne, h1, h2⟩
    refine ⟨e, hne, Or.inr ?_, h2⟩
    rcases h1 with h1 | h1
    · exact h1 ▸ Path.edge he
    · exact path_prepend h1 he
  unfold reachLv
  cases hn : l.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact filter_len_le _ _ _ fun b _ hb => by simp only [decide_eq_true_eq] at hb ⊢; exact himp b hb
  · simp only [↓reduceIte]
    have hne : (r.head, l.ft) ∈ negEdges R := mem_negEdges.mpr ⟨r, hr, l, hl, hn, rfl, rfl⟩
    exact filter_len_lt _ _ _ (fun b _ hb => by simp only [decide_eq_true_eq] at hb ⊢; exact himp b hb) l.ft hg
      (by simp only [decide_eq_true_eq]; exact ⟨_, hne, Or.inl rfl, Or.inl rfl⟩)
      (by simp only [decide_eq_false_iff_not]; exact not_reachesDenied_self hst _)

theorem reachLv_le (R : List Join.JRule) (a : String) : reachLv R a ≤ (ruleHeads R).length :=
  List.length_filter_le _ _

/-- A map of levels that pairs each derived fact type with a level, in the order of the rules. -/
def Shaped (R : List Join.JRule) (m : List (String × Nat)) : Prop := m = (ruleHeads R).map fun h => (h, lvOf m h)

theorem shaped_lvStep (R : List Join.JRule) (m : List (String × Nat)) : Shaped R (lvStep R m) := by
  unfold Shaped
  conv => lhs; rw [lvStep]
  exact List.map_congr_left fun h hh => by rw [lvOf_lvStep]; simp only [hh, ↓reduceIte]

theorem shaped_lvZero (R : List Join.JRule) : Shaped R (lvZero R) := by
  unfold Shaped
  conv => lhs; rw [lvZero]
  exact List.map_congr_left fun h _ => by rw [lvOf_lvZero]

theorem shaped_eq {R : List Join.JRule} {m m' : List (String × Nat)} (hm : Shaped R m) (hm' : Shaped R m')
    (h : ∀ g ∈ ruleHeads R, lvOf m g = lvOf m' g) : m = m' := by
  rw [hm, hm']; exact List.map_congr_left fun g hg => by rw [h g hg]

/-- The sum of the levels a map gives the derived fact types. -/
def lvSum (R : List Join.JRule) (m : List (String × Nat)) : Nat := ((ruleHeads R).map (lvOf m)).sum

theorem sum_map_le {L : List String} {f g : String → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_map_lt {L : List String} {f g : String → Nat} (h : ∀ x ∈ L, f x ≤ g x) {x : String} (hx : x ∈ L)
    (hlt : f x < g x) : (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => cases hx
  | cons y t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.add_lt_add_of_lt_of_le hlt (sum_map_le fun z hz => h z (List.mem_cons_of_mem _ hz))
    · exact Nat.add_lt_add_of_le_of_lt (h y List.mem_cons_self)
        (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hx)

theorem sum_map_const (L : List String) (c : Nat) : (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons x t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega

/-- Rounds from a map below the next round's and below the bound settle within as many rounds as the bound's sum leaves
above the map's. -/
theorem lvRounds_fixed {R : List Join.JRule} (hst : NoDeniedCycle R) :
    ∀ (k : Nat) (m : List (String × Nat)), Shaped R m → (∀ g, lvOf m g ≤ lvOf (lvStep R m) g) →
      (∀ g ∈ ruleHeads R, lvOf m g ≤ reachLv R g) →
      (ruleHeads R).length * (ruleHeads R).length < k + lvSum R m →
      lvStep R (lvRounds R k m) = lvRounds R k m
  | 0, m, _, _, hb, hk => by
    have : lvSum R m ≤ (ruleHeads R).length * (ruleHeads R).length := by
      unfold lvSum
      refine Nat.le_trans (sum_map_le (g := fun _ => (ruleHeads R).length)
        fun g hg => Nat.le_trans (hb g hg) (reachLv_le R g)) ?_
      rw [sum_map_const]; exact Nat.le_refl _
    omega
  | k + 1, m, hm, hup, hb, hk => by
    unfold lvRounds
    split
    · assumption
    · rename_i hne
      refine lvRounds_fixed hst k _ (shaped_lvStep R m) (lvStep_mono R hup) ?_ ?_
      · intro g hg
        rw [lvOf_lvStep]
        simp only [hg, ↓reduceIte]
        refine needLv_le fun r hr he l hl => ?_
        rw [← he]
        unfold legLv
        split
        · rename_i hft
          exact Nat.le_trans (Nat.add_le_add_right (hb _ hft) _) (reachLv_post hst hr hl hft)
        · exact Nat.zero_le _
      · have hlt : lvSum R m < lvSum R (lvStep R m) := by
          have : ∃ g ∈ ruleHeads R, lvOf m g ≠ lvOf (lvStep R m) g := by
            apply Classical.byContradiction
            intro hno
            exact hne (shaped_eq (shaped_lvStep R m) hm fun g hg =>
              (Classical.not_not.mp fun h => hno ⟨g, hg, fun h' => h h'.symm⟩))
          obtain ⟨g, hg, hd⟩ := this
          exact sum_map_lt (fun x _ => hup x) hg (Nat.lt_of_le_of_ne (hup g) hd)
        omega

/-- Where no denied edge lies on a cycle, the levels settle: a round changes nothing. -/
theorem levels_fixed {R : List Join.JRule} (hst : NoDeniedCycle R) : lvStep R (levels R) = levels R :=
  lvRounds_fixed hst _ _ (shaped_lvZero R) (fun g => by rw [lvOf_lvZero]; exact Nat.zero_le _)
    (fun g _ => by rw [lvOf_lvZero]; exact Nat.zero_le _) (by omega)

/-- Where no denied edge lies on a cycle, the levels meet what every rule asks. -/
theorem stratified_of (R : List Join.JRule) (hst : NoDeniedCycle R) : Stratified R := by
  intro r hr l hl
  have h := legLv_le_needLv (m := levels R) hr hl
  have hrh : r.head ∈ ruleHeads R := List.mem_map.mpr ⟨r, hr, rfl⟩
  have hf := congrArg (fun m => lvOf m r.head) (levels_fixed hst)
  simp only [lvOf_lvStep, hrh, ↓reduceIte] at hf
  omega

/-- The levels decide stratification exactly as the paper's reachability query does. -/
theorem stratB_iff_stratified (R : List Join.JRule) :
    stratB R = true ↔ stratifiedB (depNodes R) (depEdges R) (negEdges R) = true :=
  ⟨stratB_sound R, fun h => (stratB_iff R).mpr
    (stratified_of R ((stratifiedB_iff _ _ _ (depEdges_closed R)).mp h))⟩

/-- Fewer rules are stratified where more are: their graph's paths and denied edges are the more rules'. -/
theorem stratB_sub {C C' : List Join.JRule} (hs : ∀ r ∈ C', r ∈ C) (h : stratB C = true) : stratB C' = true := by
  rw [stratB_iff_stratified, stratifiedB_iff _ _ _ (depEdges_closed _)] at h ⊢
  have hE : ∀ e ∈ depEdges C', e ∈ depEdges C := fun e he => by
    obtain ⟨r, hr, l, hl, h1, h2⟩ := mem_depEdges.mp (show (e.1, e.2) ∈ depEdges C' from he)
    exact mem_depEdges.mpr ⟨r, hs r hr, l, hl, h1, h2⟩
  intro e he
  obtain ⟨r, hr, l, hl, hn, h1, h2⟩ := mem_negEdges.mp (show (e.1, e.2) ∈ negEdges C' from he)
  have := h e (mem_negEdges.mpr ⟨r, hs r hr, l, hl, hn, h1, h2⟩)
  exact ⟨this.1, fun hp => this.2 (path_mono hE hp)⟩

/-- Where no rule derives a fact type a rule denies, every level is 0, a settled round. -/
theorem levels_fixedDenied {R : List Join.JRule} (h : Join.DeniedFixed R) : levels R = lvZero R := by
  have hz : lvStep R (lvZero R) = lvZero R := by
    refine shaped_eq (shaped_lvStep R _) (shaped_lvZero R) fun g hg => ?_
    rw [lvOf_lvStep, lvOf_lvZero]
    simp only [hg, ↓reduceIte]
    refine Nat.le_zero.mp (needLv_le fun r hr _ l hl => ?_)
    unfold legLv
    split
    · rename_i hft
      cases hn : l.neg
      · simp [lvOf_lvZero]
      · obtain ⟨r', hr', he⟩ := List.mem_map.mp hft
        exact absurd he (h r hr l hl hn r' hr')
    · exact Nat.le_refl _
  unfold levels lvRounds
  simp only [hz, ↓reduceIte]

theorem deniedFixed_strat {R : List Join.JRule} (h : Join.DeniedFixed R) : stratB R = true :=
  (stratB_iff_stratified R).mpr (deniedFixed_stratified R h)

/-! ## The strata -/

/-- The highest level of a derived fact type. -/
def topLv (R : List Join.JRule) : Nat := maxL ((ruleHeads R).map (lvOf (levels R)))

/-- The rules deriving a fact type of level k, in their order. -/
def stratum (R : List Join.JRule) (k : Nat) : List Join.JRule := R.filter fun r => lvOf (levels R) r.head == k

/-- The strata: the rules of each level, from 0 to the highest. -/
def strata (R : List Join.JRule) : List (List Join.JRule) := (List.range (topLv R + 1)).map (stratum R)

/-- The strata hold every rule and no other. -/
theorem mem_strata {R : List Join.JRule} {r : Join.JRule} : r ∈ R ↔ ∃ Rk ∈ strata R, r ∈ Rk := by
  constructor
  · intro hr
    refine ⟨stratum R (lvOf (levels R) r.head), List.mem_map.mpr ⟨_, List.mem_range.mpr ?_, rfl⟩,
      List.mem_filter.mpr ⟨hr, by simp⟩⟩
    exact Nat.lt_succ_of_le (le_maxL (List.mem_map.mpr ⟨r.head, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩))
  · rintro ⟨Rk, hk, hr⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hk
    exact (List.mem_filter.mp hr).1

/-- Strata in order: no rule of a stratum reads a fact type a later stratum's rule derives, and none denies a fact type
its own stratum's rules derive. -/
def StrataOK : List (List Join.JRule) → Prop
  | [] => True
  | Rk :: rest => (∀ r ∈ Rk, ∀ l ∈ r.legs, ∀ Rj ∈ rest, ∀ r' ∈ Rj, r'.head ≠ l.ft) ∧ Join.DeniedFixed Rk ∧
      StrataOK rest

theorem strataOK_map {R : List Join.JRule} (hs : Stratified R) :
    ∀ ks : List Nat, ks.Pairwise (· < ·) → StrataOK (ks.map (stratum R))
  | [], _ => trivial
  | k :: ks, hp => by
    obtain ⟨hlt, hp⟩ := List.pairwise_cons.mp hp
    refine ⟨?_, ?_, strataOK_map hs ks hp⟩
    · intro r hr l hl Rj hRj r' hr' he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hRj
      obtain ⟨hr, hrk⟩ := List.mem_filter.mp hr
      obtain ⟨hr', hrj⟩ := List.mem_filter.mp hr'
      have hk := hs r hr l hl
      have hft : l.ft ∈ ruleHeads R := he ▸ List.mem_map.mpr ⟨r', hr', rfl⟩
      rw [legLv_of_mem hft, ← he] at hk
      simp only [beq_iff_eq] at hrk hrj
      have := hlt j hj
      omega
    · intro r hr l hl hn r' hr' he
      obtain ⟨hr, hrk⟩ := List.mem_filter.mp hr
      obtain ⟨hr', hrk'⟩ := List.mem_filter.mp hr'
      have hk := hs r hr l hl
      have hft : l.ft ∈ ruleHeads R := he ▸ List.mem_map.mpr ⟨r', hr', rfl⟩
      rw [legLv_of_mem hft, hn, ← he] at hk
      simp only [beq_iff_eq] at hrk hrk'
      simp only [↓reduceIte] at hk
      omega

/-- The strata of stratified rules are in order. -/
theorem strata_ok {R : List Join.JRule} (hs : Stratified R) : StrataOK (strata R) :=
  strataOK_map hs _ List.pairwise_lt_range

/-- Each of strata in order derives no fact type one of its rules denies. -/
theorem strataOK_fixed : ∀ {Rs : List (List Join.JRule)}, StrataOK Rs → ∀ Rk ∈ Rs, Join.DeniedFixed Rk
  | [], _, _, hk => by cases hk
  | _ :: _, ⟨_, hf, hok⟩, _, hj => by
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hf
    · exact strataOK_fixed hok _ hj

/-- Where no rule derives a fact type a rule denies, the rules are one stratum. -/
theorem strata_fixed {R : List Join.JRule} (h : Join.DeniedFixed R) : strata R = [R] := by
  have ht : topLv R = 0 := by
    unfold topLv
    rw [levels_fixedDenied h]
    exact Nat.le_zero.mp (maxL_le fun x hx => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx; simp [lvOf_lvZero])
  simp only [strata, ht, Nat.zero_add, List.range_one, List.map_cons, List.map_nil, stratum,
    levels_fixedDenied h, lvOf_lvZero, BEq.rfl]
  rw [List.filter_eq_self.mpr fun _ _ => rfl]

/-! ## Computing the levels once

The definitions above are the specification; the compiler runs these, each proved equal to its own (`@[csimp]`). A round
is computed once, the levels once for every rule's legs and every stratum, and stratification is decided in at most one
round more than there are derived fact types the rules deny: a round whose levels pass that many is no stratified rule
set's (lvStep_le_reachD), so the rules are not stratified. -/

/-- lvRounds, with each round computed once. -/
def lvRoundsL (R : List Join.JRule) : Nat → List (String × Nat) → List (String × Nat)
  | 0, m => m
  | k + 1, m => let m' := lvStep R m; if m' = m then m else lvRoundsL R k m'

@[csimp] theorem lvRounds_eq_lvRoundsL : @lvRounds = @lvRoundsL := by
  funext R k m
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp only [lvRounds, lvRoundsL, ih]

/-- The derived fact types a rule denies, each once. -/
def deniedHeads (R : List Join.JRule) : List String :=
  ((negEdges R).map (·.2)).eraseDups.filter fun b => (ruleHeads R).contains b

open Classical in
/-- How many derived fact types a rule denies a fact type reaches through a denied edge: a tighter bound on its level
than reachLv where no denied edge lies on a cycle. -/
noncomputable def reachD (R : List Join.JRule) (a : String) : Nat :=
  ((deniedHeads R).filter fun b => decide (ReachesDenied R a b)).length

theorem reachD_le (R : List Join.JRule) (a : String) : reachD R a ≤ (deniedHeads R).length :=
  List.length_filter_le _ _

/-- Where no denied edge lies on a cycle, a rule's head reaches through a denied edge every denied fact type each of
its legs does, and one more where the leg is denied: the leg's fact type itself, which reaches itself through none. -/
theorem reachD_post {R : List Join.JRule} (hst : NoDeniedCycle R) {r : Join.JRule} (hr : r ∈ R) {l : Join.Leg}
    (hl : l ∈ r.legs) (hg : l.ft ∈ ruleHeads R) :
    reachD R l.ft + (if l.neg then 1 else 0) ≤ reachD R r.head := by
  classical
  have he : (r.head, l.ft) ∈ depEdges R := mem_depEdges.mpr ⟨r, hr, l, hl, rfl, rfl⟩
  have himp : ∀ b, ReachesDenied R l.ft b → ReachesDenied R r.head b := by
    rintro b ⟨e, hne, h1, h2⟩
    refine ⟨e, hne, Or.inr ?_, h2⟩
    rcases h1 with h1 | h1
    · exact h1 ▸ Path.edge he
    · exact path_prepend h1 he
  unfold reachD
  cases hn : l.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact filter_len_le _ _ _ fun b _ hb => by simp only [decide_eq_true_eq] at hb ⊢; exact himp b hb
  · simp only [↓reduceIte]
    have hne : (r.head, l.ft) ∈ negEdges R := mem_negEdges.mpr ⟨r, hr, l, hl, hn, rfl, rfl⟩
    have hd : l.ft ∈ deniedHeads R := by
      simp only [deniedHeads, List.mem_filter, List.mem_eraseDups, List.mem_map, List.contains_iff_mem]
      exact ⟨⟨_, hne, rfl⟩, hg⟩
    exact filter_len_lt _ _ _ (fun b _ hb => by simp only [decide_eq_true_eq] at hb ⊢; exact himp b hb) l.ft hd
      (by simp only [decide_eq_true_eq]; exact ⟨_, hne, Or.inl rfl, Or.inl rfl⟩)
      (by simp only [decide_eq_false_iff_not]; exact not_reachesDenied_self hst _)

/-- Where no denied edge lies on a cycle, a round keeps each level within the denied fact types its fact type reaches
through a denied edge. -/
theorem lvStep_le_reachD {R : List Join.JRule} (hst : NoDeniedCycle R) {m : List (String × Nat)}
    (hb : ∀ g ∈ ruleHeads R, lvOf m g ≤ reachD R g) : ∀ g ∈ ruleHeads R, lvOf (lvStep R m) g ≤ reachD R g := by
  intro g hg
  rw [lvOf_lvStep]
  simp only [hg, ↓reduceIte]
  refine needLv_le fun r hr he l hl => ?_
  rw [← he]
  unfold legLv
  split
  · rename_i hft
    exact Nat.le_trans (Nat.add_le_add_right (hb _ hft) _) (reachD_post hst hr hl hft)
  · exact Nat.zero_le _

/-- The rounds, each computed once, answering none at a round whose levels pass b. -/
def lvRoundsB (R : List Join.JRule) (b : Nat) : Nat → List (String × Nat) → Option (List (String × Nat))
  | 0, m => some m
  | k + 1, m =>
    let m' := lvStep R m
    if m' = m then some m else if m'.any (fun p => b < p.2) then none else lvRoundsB R b k m'

theorem lvRoundsB_some {R : List Join.JRule} {b : Nat} :
    ∀ {k : Nat} {m m' : List (String × Nat)}, lvRoundsB R b k m = some m' → lvRounds R k m = m'
  | 0, m, m', h => by simp only [lvRoundsB, Option.some.injEq] at h; exact h
  | k + 1, m, m', h => by
    simp only [lvRoundsB] at h
    unfold lvRounds
    split at h
    · rename_i he
      simp only [he, ↓reduceIte]
      exact Option.some.inj h
    · rename_i hne
      simp only [hne, ↓reduceIte]
      split at h
      · cases h
      · exact lvRoundsB_some h

/-- Where no denied edge lies on a cycle, no round from levels within reach passes the number of derived fact types
the rules deny. -/
theorem lvRoundsB_ne_none {R : List Join.JRule} (hst : NoDeniedCycle R) :
    ∀ {k : Nat} {m : List (String × Nat)}, (∀ g ∈ ruleHeads R, lvOf m g ≤ reachD R g) →
      lvRoundsB R (deniedHeads R).length k m ≠ none
  | 0, m, _ => by simp [lvRoundsB]
  | k + 1, m, hb => by
    simp only [lvRoundsB]
    split
    · simp
    · split
      · rename_i hany
        exfalso
        obtain ⟨p, hp, hlt⟩ := List.any_eq_true.mp hany
        simp only [lvStep] at hp
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
        have h1 := lvStep_le_reachD hst hb g hg
        rw [lvOf_lvStep] at h1
        simp only [hg, ↓reduceIte] at h1
        have h2 := reachD_le R g
        simp only [decide_eq_true_eq] at hlt
        omega
      · exact lvRoundsB_ne_none hst (lvStep_le_reachD hst hb)

/-- lvRoundsB over places. -/
def roundsIxB (n : Nat) (G : List (List (Nat × Nat))) (b : Nat) : Nat → List Nat → Option (List Nat)
  | 0, vs => some vs
  | k + 1, vs =>
    let ws := stepIx n G vs.toArray
    if ws = vs then some vs else if ws.any (fun v => b < v) then none else roundsIxB n G b k ws

/-- The rounds stratBFast reads: lvRoundsB from every derived fact type at level 0. -/
def lvRoundsB0 (R : List Join.JRule) (b k : Nat) : Option (List (String × Nat)) := lvRoundsB R b k (lvZero R)

/-- lvRoundsB0 over places. -/
def lvRoundsB0Fast (R : List Join.JRule) (b k : Nat) : Option (List (String × Nat)) :=
  let hs := ruleHeads R
  (roundsIxB hs.length (needIx R) b k (List.replicate hs.length 0)).map hs.zip

theorem any_zip (b : Nat) : ∀ (hs : List String) (ws : List Nat), ws.length = hs.length →
    (hs.zip ws).any (fun p => b < p.2) = ws.any (fun v => b < v)
  | [], [], _ => rfl
  | [], _ :: _, hw => by simp at hw
  | _ :: _, [], hw => by simp at hw
  | _ :: hs, _ :: ws, hw => by
    simp only [List.zip_cons_cons, List.any_cons, any_zip b hs ws (by simpa using hw)]

theorem lvRoundsB_zip {R : List Join.JRule} {b : Nat} : ∀ (k : Nat) (vs : List Nat),
    vs.length = (ruleHeads R).length → lvRoundsB R b k ((ruleHeads R).zip vs) =
      (roundsIxB (ruleHeads R).length (needIx R) b k vs).map (ruleHeads R).zip
  | 0, _, _ => rfl
  | k + 1, vs, hv => by
    have hw := length_stepIx R vs.toArray
    simp only [lvRoundsB, roundsIxB]
    rw [lvStep_zip hv, any_zip b _ _ hw]
    by_cases h : stepIx (ruleHeads R).length (needIx R) vs.toArray = vs
    · simp [h]
    · simp only [zip_inj _ _ _ hw hv, h, ↓reduceIte]
      split
      · simp
      · exact lvRoundsB_zip k _ hw

@[csimp] theorem lvRoundsB0_eq_lvRoundsB0Fast : @lvRoundsB0 = @lvRoundsB0Fast := by
  funext R b k
  simp only [lvRoundsB0, lvRoundsB0Fast]
  rw [lvZero_zip, lvRoundsB_zip _ _ (by simp)]

/-- stratB, with each round computed once and the rounds stopped at a level no stratified rule set's reaches, more than
there are derived fact types the rules deny. -/
def stratBFast (R : List Join.JRule) : Bool :=
  match lvRoundsB0 R (deniedHeads R).length ((ruleHeads R).length * (ruleHeads R).length + 1) with
  | none => false
  | some m =>
    -- what legLv and lvOf look through a list for, asked of an index
    let heads := Std.HashSet.ofList (ruleHeads R)
    let lv := byFirst m
    R.all fun r =>
      let own := (lv[r.head]?).getD 0
      r.legs.all fun l => decide ((if heads.contains l.ft then (lv[l.ft]?).getD 0 + (if l.neg then 1 else 0) else 0) ≤ own)

@[csimp] theorem stratB_eq_stratBFast : @stratB = @stratBFast := by
  funext R
  unfold stratBFast lvRoundsB0
  split
  · rename_i hn
    cases h : stratB R
    · rfl
    · exfalso
      have hst : NoDeniedCycle R :=
        (stratifiedB_iff _ _ _ (depEdges_closed R)).mp ((stratB_iff_stratified R).mp h)
      exact lvRoundsB_ne_none hst (fun g _ => by rw [lvOf_lvZero]; exact Nat.zero_le _) hn
  · rename_i m hm
    have hl : levels R = m := lvRoundsB_some hm
    unfold stratB
    simp only [hl, legLv, lvOf, byFirst_get, Std.HashSet.contains_ofList, List.contains_iff_mem]

/-- strata, with the levels computed once and each rule's level read once. -/
def strataFast (R : List Join.JRule) : List (List Join.JRule) :=
  let m := levels R
  let rl := R.map fun r => (r, lvOf m r.head)
  (List.range (maxL (rl.map (·.2)) + 1)).map fun k => (rl.filter fun p => p.2 == k).map (·.1)

@[csimp] theorem strata_eq_strataFast : @strata = @strataFast := by
  funext R
  unfold strata topLv stratum strataFast ruleHeads
  simp only [List.map_map, List.filter_map, Function.comp_def, List.map_id']

end Core
