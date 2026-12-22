import LambdaHost.Core.DefaultWrite

/-! # What was entered, asked by rules

Which stored facts are defaults is itself a question rules answer (asks): each rule of a fact type with a default gives
its value under another name (given), a row given stands beside itself (alike), and a stored fact is marked as entered
where it is not given, or where another row is given that agrees with it at a key. Their model over a store marks
exactly the facts that are not defaults (asks_marks), so the store's own evaluator reads them back. -/
namespace Core
open Finiteness

/-- A derived fact's premises and what derives it: over a schema with no defaults, a population that stands holds
exactly what was entered, what a rule derives over it and what an aggregate does. -/
theorem stands_iff {S : CSchema} {P M : List Fact} (h : Stands S [] P M) (f : Fact) :
    f ∈ M ↔ f ∈ P ∨ (∃ r ∈ S.rules, f ∈ Join.derive M r) ∨ ∃ a ∈ S.aggs, f ∈ a.derive M := by
  constructor
  · intro hf
    cases h.least f hf with
    | entered h => exact Or.inl h
    | rule Q hr _ hQM hn hd _ =>
      exact Or.inr (Or.inl ⟨_, hr, Join.derive_mono_on (fun _ _ _ v hv => hQM _ hv)
        (fun l hl hneg v hv => hn l hl hneg v hv)
        f hd⟩)
    | agg ha hd => exact Or.inr (Or.inr ⟨_, ha, hd⟩)
  · rintro (hf | ⟨r, hr, hf⟩ | ⟨a, ha, hf⟩)
    · exact h.base f hf
    · exact (h.rules r hr f hf).resolve_right fun ⟨_, hd, _⟩ => by cases hd
    · exact h.aggs a ha f hf

/-- Two joins alike but for the fact type they derive derive the same values. -/
theorem derive_rename {P : List Fact} {r : Join.JRule} {h : String} {v : List String} :
    (h, v) ∈ Join.derive P { r with head := h } ↔ (r.head, v) ∈ Join.derive P r := by
  simp only [Join.derive, List.mem_filterMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  split
  · simp [Option.map_eq_some_iff]
  · simp

/-- One variable for each of n roles. -/
def roleVars (n : Nat) : List Join.Arg := (List.range n).map .var

theorem roleVars_length (n : Nat) : (roleVars n).length = n := by simp [roleVars]

/-- An assignment's values for the role variables of a row that has one for each: the row's, where it is read off the
row. -/
theorem map_roleVars (v : List String) : (roleVars v.length).map (Join.ev fun i => v[i]?.getD "") = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < v.length
  · simp [roleVars, List.getElem?_map, List.getElem?_range hi, Join.ev, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by simp [roleVars]; omega), List.getElem?_eq_none (by omega)]

/-- The arguments of keyArgs from position p, under an assignment: the first list's at K's roles, and the variables'
own elsewhere. -/
theorem keyArgs_get {K : List Nat} {base : Nat} (σ : Nat → String) : ∀ (as : List Join.Arg) (p i : Nat),
    ((keyArgs K base p as).map (Join.ev σ))[i]? =
      if i < as.length then (if K.contains (p + i) then (as.map (Join.ev σ))[i]? else some (σ (base + p + i))) else none
  | [], p, i => by simp [keyArgs]
  | a :: as, p, 0 => by
    simp only [keyArgs, List.map_cons, List.getElem?_cons_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
      Nat.add_zero]
    by_cases h : K.contains p = true
    · simp only [h, ↓reduceIte]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Join.ev]
  | a :: as, p, i + 1 => by
    simp only [keyArgs, List.map_cons, List.getElem?_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
    rw [keyArgs_get σ as (p + 1) i, show p + 1 + i = p + (i + 1) by omega,
      show base + (p + 1) + i = base + p + (i + 1) by omega]

theorem keyArgs_length {K : List Nat} {base : Nat} : ∀ (as : List Join.Arg) (p : Nat),
    (keyArgs K base p as).length = as.length
  | [], _ => rfl
  | a :: as, p => by simp [keyArgs, keyArgs_length as (p + 1)]

theorem vars_roleVars (n : Nat) : Join.vars (roleVars n) = List.range n := by
  unfold Join.vars roleVars
  generalize List.range n = is
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg (i :: ·) ih

/-- A rule whose legs all rank below its head stands in no cycle, so rules that all do are stratified. -/
theorem stratified_of_rank {R : List Join.JRule} (ρ : String → Nat) (h : ∀ r ∈ R, ∀ l ∈ r.legs, ρ l.ft < ρ r.head) :
    Stratified R := by
  have he : ∀ {a b : String}, (a, b) ∈ depEdges R → ρ b < ρ a := fun h1 => by
    obtain ⟨r, hr, l, hl, rfl, rfl⟩ := mem_depEdges.mp h1
    exact h r hr l hl
  have hp : ∀ {a b : String}, Path (depEdges R) a b → ρ b < ρ a := fun h1 => by
    induction h1 with
    | edge h1 => exact he h1
    | step _ h1 ih => exact Nat.lt_trans (he h1) ih
  refine stratified_of R fun e hm => ?_
  obtain ⟨r, hr, l, hl, -, h1, h2⟩ := mem_negEdges.mp (show (e.1, e.2) ∈ negEdges R from hm)
  have hlt : ρ e.2 < ρ e.1 := by rw [← h1, ← h2]; exact h r hr l hl
  exact ⟨fun hh => by rw [hh] at hlt; exact Nat.lt_irrefl _ hlt, fun hh => Nat.lt_asymm hlt (hp hh)⟩

/-! ### What was entered, asked by rules -/

/-- The name of what the rules give of a fact type with a default. -/
def Dflt.given (d : Dflt) : String := d.mark ++ " given"

/-- The name of a row of a fact type with a default beside itself. -/
def Dflt.alike (d : Dflt) : String := d.mark ++ " alike"

/-- A rule of a fact type with a default, giving its value under the name of what the rules give. -/
def givenRule (D : List Dflt) (r : Join.JRule) : Option Join.JRule :=
  (D.find? (·.ft == r.head)).map fun d => { r with head := d.given }

/-- Each row the rules give beside itself: two rows given are the same where they stand beside one another here. -/
def alikeRule (d : Dflt) : Join.JRule :=
  { head := d.alike, out := roleVars d.n ++ roleVars d.n, legs := [{ ft := d.given, args := roleVars d.n }] }

/-- A fact the rules do not give was entered. -/
def ungivenRule (d : Dflt) : Join.JRule :=
  { head := d.mark, out := roleVars d.n,
    legs := [{ ft := d.ft, args := roleVars d.n }, { ft := d.given, args := roleVars d.n, neg := true }] }

/-- And so was one the rules give another value beside, at the key K. -/
def otherRule (d : Dflt) (K : List Nat) : Join.JRule :=
  { head := d.mark, out := roleVars d.n,
    legs := [{ ft := d.ft, args := roleVars d.n }, { ft := d.given, args := keyArgs K d.n 0 (roleVars d.n) },
      { ft := d.alike, args := roleVars d.n ++ keyArgs K d.n 0 (roleVars d.n), neg := true }] }

/-- What tells the entered facts of a fact type with a default from its defaults. -/
def tellRules (d : Dflt) : List Join.JRule :=
  ungivenRule d :: d.keys.flatMap fun K => [alikeRule d, otherRule d K]

/-- The rules that ask a store what was entered: over it, the mark of each fact of a fact type with a default that is
not its default. -/
def asks (S : CSchema) (D : List Dflt) : CSchema :=
  { ucs := [], mcs := [], rules := S.rules.filterMap (givenRule D) ++ D.flatMap tellRules }

/-- The names the asking rules use are apart from one another and from every fact type's. -/
structure Askable (S : CSchema) (D : List Dflt) : Prop where
  givens : ∀ d ∈ D, ∀ d' ∈ D, d.given = d'.given → d = d'
  alikes : ∀ d ∈ D, ∀ d' ∈ D, d.alike = d'.alike → d = d'
  apart : ∀ d ∈ D, ∀ d' ∈ D, d.given ≠ d'.alike ∧ d.given ≠ d'.mark ∧ d.alike ≠ d'.mark
  other : ∀ d ∈ D, ∀ d' ∈ D, d'.ft ≠ d.given ∧ d'.ft ≠ d.alike
  free : ∀ d ∈ D, ∀ r ∈ S.rules, ∀ l ∈ r.legs, l.ft ≠ d.given ∧ l.ft ≠ d.alike

theorem mem_asks {S : CSchema} {D : List Dflt} {r' : Join.JRule} (h : r' ∈ (asks S D).rules) :
    (∃ r ∈ S.rules, ∃ d ∈ D, d.ft = r.head ∧ { r with head := d.given } = r') ∨
      ∃ d ∈ D, ungivenRule d = r' ∨ alikeRule d = r' ∨ ∃ K ∈ d.keys, otherRule d K = r' := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp he
    exact Or.inl ⟨r, hr, d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd, rfl⟩
  · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
    refine Or.inr ⟨d, hd, ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · obtain ⟨K, hK, he⟩ := List.mem_flatMap.mp he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨K, hK, (List.mem_singleton.mp he).symm⟩)

/-- The asking rules are stratified: what the rules give, then a row beside itself, then the marks. -/
theorem stratified_asks {S : CSchema} {D : List Dflt} (hf : Fresh S D) (ha : Askable S D) :
    Stratified (asks S D).lv := by
  rw [CSchema.lv_nil rfl]
  let ρ (t : String) : Nat :=
    if ∃ d ∈ D, d.mark = t then 3 else if ∃ d ∈ D, d.alike = t then 2 else if ∃ d ∈ D, d.given = t then 1 else 0
  have hm : ∀ d ∈ D, ρ d.mark = 3 := fun d hd => ite_eq_left ⟨d, hd, rfl⟩
  have hg : ∀ d ∈ D, ρ d.given = 1 := fun d hd => by
    have h1 : ¬ ∃ d' ∈ D, d'.mark = d.given := fun ⟨d', hd', he⟩ => (ha.apart d hd d' hd').2.1 he.symm
    have h2 : ¬ ∃ d' ∈ D, d'.alike = d.given := fun ⟨d', hd', he⟩ => (ha.apart d hd d' hd').1 he.symm
    simp only [ρ, h1, h2, ↓reduceIte]
    exact ite_eq_left ⟨d, hd, rfl⟩
  have hl : ∀ d ∈ D, ρ d.alike = 2 := fun d hd => by
    have h1 : ¬ ∃ d' ∈ D, d'.mark = d.alike := fun ⟨d', hd', he⟩ => (ha.apart d hd d' hd').2.2 he.symm
    simp only [ρ, h1, ↓reduceIte]
    exact ite_eq_left ⟨d, hd, rfl⟩
  have h0 : ∀ t, (∀ d ∈ D, t ≠ d.mark ∧ t ≠ d.given ∧ t ≠ d.alike) → ρ t = 0 := fun t h => by
    have h1 : ¬ ∃ d ∈ D, d.mark = t := fun ⟨d, hd, he⟩ => (h d hd).1 he.symm
    have h2 : ¬ ∃ d ∈ D, d.alike = t := fun ⟨d, hd, he⟩ => (h d hd).2.2 he.symm
    have h3 : ¬ ∃ d ∈ D, d.given = t := fun ⟨d, hd, he⟩ => (h d hd).2.1 he.symm
    simp only [ρ, h1, h2, h3, ↓reduceIte]
  have hft : ∀ d ∈ D, ρ d.ft = 0 := fun d hd => h0 _ fun d' hd' =>
    ⟨(hf.other d' hd' d hd).symm, (ha.other d' hd' d hd).1, (ha.other d' hd' d hd).2⟩
  refine stratified_of_rank ρ fun r' hr' l hl' => ?_
  rcases mem_asks hr' with ⟨r, hr, d, hd, -, rfl⟩ | ⟨d, hd, rfl | rfl | ⟨K, -, rfl⟩⟩
  · rw [hg d hd, h0 l.ft fun d' hd' => ⟨(hf.free d' hd' r (rule_lv hr)).2 l hl', ha.free d' hd' r hr l hl'⟩]
    exact Nat.zero_lt_one
  · rw [show (ungivenRule d).head = d.mark from rfl, hm d hd]
    simp only [ungivenRule, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · rw [hft d hd]; omega
    · rw [hg d hd]; omega
  · simp only [alikeRule, List.mem_singleton] at hl' ⊢
    rw [hl', hl d hd, hg d hd]; omega
  · rw [show (otherRule d K).head = d.mark from rfl, hm d hd]
    simp only [otherRule, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl
    · rw [hft d hd]; omega
    · rw [hg d hd]; omega
    · rw [hl d hd]; omega

section
variable {S : CSchema} {D : List Dflt} {M : List Fact}

/-- What a store holds under the names the asking rules use: nothing. -/
def Unasked (D : List Dflt) (M : List Fact) : Prop := ∀ f ∈ M, ∀ d ∈ D, f.1 ≠ d.given ∧ f.1 ≠ d.alike

theorem asks_stands (hf : Fresh S D) (ha : Askable S D) (M : List Fact) :
    Stands (asks S D) [] M (modelSpec (asks S D) M) := modelSpec_stands (stratified_asks hf ha) M

/-- The asking rules say nothing of another fact type. -/
theorem asks_other (hf : Fresh S D) (ha : Askable S D) {t : String}
    (ht : ∀ d ∈ D, t ≠ d.mark ∧ t ≠ d.given ∧ t ≠ d.alike) (v : List String) :
    (t, v) ∈ modelSpec (asks S D) M ↔ (t, v) ∈ M := by
  rw [stands_iff (asks_stands hf ha M)]
  constructor
  · rintro (h | ⟨r', hr', h⟩ | ⟨a, ha', _⟩)
    · exact h
    · have hh : t = r'.head := (derive_shape h).1
      rcases mem_asks hr' with ⟨r, -, d, hd, -, rfl⟩ | ⟨d, hd, rfl | rfl | ⟨K, -, rfl⟩⟩
      · exact absurd hh (ht d hd).2.1
      · exact absurd hh (ht d hd).1
      · exact absurd hh (ht d hd).2.2
      · exact absurd hh (ht d hd).1
    · exact absurd ha' (List.not_mem_nil)
  · exact Or.inl

/-- What the rules give is what the asking rules find under the name given. -/
theorem asks_given (hf : Fresh S D) (ha : Askable S D) (hu : Unasked D M) {d : Dflt} (hd : d ∈ D) (v : List String) :
    (d.given, v) ∈ modelSpec (asks S D) M ↔ (d.ft, v) ∈ given S M := by
  have hleg : ∀ r ∈ S.rules, ∀ l ∈ r.legs, ∀ w, (l.ft, w) ∈ modelSpec (asks S D) M ↔ (l.ft, w) ∈ M :=
    fun r hr l hl w => asks_other hf ha
      (fun d' hd' => ⟨(hf.free d' hd' r (rule_lv hr)).2 l hl, ha.free d' hd' r hr l hl⟩) w
  rw [stands_iff (asks_stands hf ha M), mem_given]
  constructor
  · rintro (h | ⟨r', hr', h⟩ | ⟨a, ha', _⟩)
    · exact absurd rfl (hu _ h d hd).1
    · have hh : d.given = r'.head := (derive_shape h).1
      rcases mem_asks hr' with ⟨r, hr, d', hd', he, rfl⟩ | ⟨d', hd', rfl | rfl | ⟨K, -, rfl⟩⟩
      · obtain rfl := ha.givens d hd d' hd' hh
        rw [derive_rename, ← he] at h
        exact ⟨r, hr, (Join.derive_on (hleg r hr)).1 _ h⟩
      · exact absurd hh (ha.apart d hd d' hd').2.1
      · exact absurd hh (ha.apart d hd d' hd').1
      · exact absurd hh (ha.apart d hd d' hd').2.1
    · exact absurd ha' (List.not_mem_nil)
  · rintro ⟨r, hr, h⟩
    have hh : d.ft = r.head := (derive_shape h).1
    have hfind : D.find? (·.ft == r.head) = some d := by
      cases hq : D.find? (·.ft == r.head) with
      | none => exact absurd hh (by simpa using List.find?_eq_none.mp hq d hd)
      | some d' =>
        have h1 : d'.ft = r.head := by simpa using List.find?_some hq
        rw [hf.once d' (List.mem_of_find?_eq_some hq) d hd (h1.trans hh.symm)]
    refine Or.inr (Or.inl ⟨{ r with head := d.given }, List.mem_append_left _ (List.mem_filterMap.mpr ⟨r, hr, ?_⟩), ?_⟩)
    · simp only [givenRule, hfind, Option.map_some]
    · rw [derive_rename, ← hh]
      exact (Join.derive_on (hleg r hr)).2 _ h

/-- A row the rules give stands beside itself, and beside no other. -/
theorem asks_alike (hf : Fresh S D) (ha : Askable S D) (hu : Unasked D M) {d : Dflt} (hd : d ∈ D) {K : List Nat}
    (hK : K ∈ d.keys) {v u : List String} (hv : v.length = d.n) :
    (d.alike, v ++ u) ∈ modelSpec (asks S D) M ↔ v = u ∧ (d.given, v) ∈ modelSpec (asks S D) M := by
  have hsafe : Join.Safe (alikeRule d) := by
    refine ⟨fun i hi => ⟨_, List.mem_singleton.mpr rfl, ?_⟩, fun c hc => absurd hc List.not_mem_nil⟩
    simp only [alikeRule, Join.vars, List.filterMap_append, List.mem_append, or_self] at hi
    exact hi
  have hpos : Join.Positive (alikeRule d) := fun l hl => by rw [List.mem_singleton.mp hl]
  rw [stands_iff (asks_stands hf ha M)]
  constructor
  · rintro (h | ⟨r', hr', h⟩ | ⟨a, ha', _⟩)
    · exact absurd rfl (hu _ h d hd).2
    · have hh : d.alike = r'.head := (derive_shape h).1
      rcases mem_asks hr' with ⟨r, -, d', hd', -, rfl⟩ | ⟨d', hd', rfl | rfl | ⟨K, -, rfl⟩⟩
      · exact absurd hh.symm (ha.apart d' hd' d hd).1
      · exact absurd hh (ha.apart d hd d' hd').2.2
      · obtain rfl := ha.alikes d hd d' hd' hh
        obtain ⟨σ, hl, -, he⟩ := (Join.mem_derive hpos hsafe _).mp h
        have hg := hl _ (List.mem_singleton.mpr rfl)
        have he := (Prod.mk.inj he).2
        simp only [alikeRule, List.map_append] at he
        obtain ⟨h1, h2⟩ := List.append_inj he (by rw [hv, List.length_map, roleVars_length])
        subst h1
        exact ⟨h2.symm, hg⟩
      · exact absurd hh (ha.apart d hd d' hd').2.2
    · exact absurd ha' (List.not_mem_nil)
  · rintro ⟨rfl, hg⟩
    refine Or.inr (Or.inl ⟨alikeRule d, List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨K, hK, List.mem_cons_self⟩)⟩), ?_⟩)
    refine (Join.mem_derive hpos hsafe _).mpr ⟨fun i => v[i]?.getD "", fun l hl => ?_,
      fun c hc => absurd hc List.not_mem_nil, ?_⟩
    · rw [List.mem_singleton.mp hl]
      show (d.given, (roleVars d.n).map _) ∈ _
      rw [← hv, map_roleVars]
      exact hg
    · show (d.alike, v ++ v) = (d.alike, (roleVars d.n ++ roleVars d.n).map _)
      rw [List.map_append, ← hv, map_roleVars]

/-- What the asking rules mark: a stored fact the rules do not give, or give another value beside at a key. -/
theorem asks_mark (hf : Fresh S D) (ha : Askable S D) (hu : Unasked D M) (hE : Entries D M) {d : Dflt} (hd : d ∈ D)
    (v : List String) : (d.mark, v) ∈ modelSpec (asks S D) M ↔ (d.ft, v) ∈ M ∧
      ((d.ft, v) ∉ given S M ∨ ∃ K ∈ d.keys, ∃ u, (d.ft, u) ∈ given S M ∧ agreeB K u v = true ∧ u ≠ v) := by
  have hft : ∀ w, (d.ft, w) ∈ modelSpec (asks S D) M ↔ (d.ft, w) ∈ M :=
    asks_other hf ha fun d' hd' => ⟨(hf.other d' hd' d hd).symm, (ha.other d' hd' d hd).1, (ha.other d' hd' d hd).2⟩
  have hlen : ∀ {u}, (d.ft, u) ∈ given S M → u.length = d.n := fun h => by
    obtain ⟨r, hr, h⟩ := mem_given.mp h
    exact (derive_shape h).2.trans (hf.arity d hd r hr (derive_shape h).1.symm)
  have hfirst : SaidFirst (ungivenRule d) [{ ft := d.ft, args := roleVars d.n }]
      [{ ft := d.given, args := roleVars d.n, neg := true }] :=
    ⟨rfl, fun l hl => by rw [List.mem_singleton.mp hl], fun l hl => by rw [List.mem_singleton.mp hl],
      fun i hi => ⟨_, List.mem_singleton.mpr rfl, hi⟩, fun c hc => absurd hc List.not_mem_nil⟩
  have hsecond : ∀ K, SaidFirst (otherRule d K)
      [{ ft := d.ft, args := roleVars d.n }, { ft := d.given, args := keyArgs K d.n 0 (roleVars d.n) }]
      [{ ft := d.alike, args := roleVars d.n ++ keyArgs K d.n 0 (roleVars d.n), neg := true }] := fun K =>
    ⟨rfl, List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_singleton.mpr rfl⟩, List.forall_mem_singleton.mpr rfl,
      fun i hi => ⟨_, List.mem_cons_self, hi⟩, fun c hc => absurd hc List.not_mem_nil⟩
  -- a row of the given leg agrees with the fact at K, whatever its other variables are
  have hrow : ∀ (K : List Nat) (σ : Nat → String),
      agreeB K ((keyArgs K d.n 0 (roleVars d.n)).map (Join.ev σ)) ((roleVars d.n).map (Join.ev σ)) = true :=
      fun K σ => by
    refine (agreeB_iff_lt (n := d.n) (by rw [List.length_map, keyArgs_length, roleVars_length])
      (by rw [List.length_map, roleVars_length])).mpr fun i hi hk => ?_
    rw [keyArgs_get, roleVars_length, Nat.zero_add]
    simp only [hi, hk, ↓reduceIte]
  rw [stands_iff (asks_stands hf ha M)]
  constructor
  · rintro (h | ⟨r', hr', h⟩ | ⟨a, ha', _⟩)
    · exact absurd rfl (hE _ h d hd).1
    · have hh : d.mark = r'.head := (derive_shape h).1
      rcases mem_asks hr' with ⟨r, -, d', hd', -, rfl⟩ | ⟨d', hd', rfl | rfl | ⟨K, hK, rfl⟩⟩
      · exact absurd hh.symm (ha.apart d' hd' d hd).2.1
      · obtain rfl := hf.apart d hd d' hd' hh
        obtain ⟨σ, hl, hn, -, he⟩ := (mem_derive_saidFirst hfirst _).mp h
        have hv : v = (roleVars d.n).map (Join.ev σ) := (Prod.mk.inj he).2
        refine ⟨(hft v).mp (hv ▸ hl _ (List.mem_singleton.mpr rfl)), Or.inl fun hg => ?_⟩
        exact hn _ (List.mem_singleton.mpr rfl) σ (fun _ _ _ _ => rfl) (hv ▸ (asks_given hf ha hu hd v).mpr hg)
      · exact absurd hh.symm (ha.apart d' hd' d hd).2.2
      · obtain rfl := hf.apart d hd d' hd' hh
        obtain ⟨σ, hl, hn, -, he⟩ := (mem_derive_saidFirst (hsecond K) _).mp h
        have hv : v = (roleVars d.n).map (Join.ev σ) := (Prod.mk.inj he).2
        have hg := hl _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        have hna := hn _ (List.mem_singleton.mpr rfl) σ fun _ _ _ _ => rfl
        refine ⟨(hft v).mp (hv ▸ hl _ List.mem_cons_self), Or.inr ⟨K, hK, _, (asks_given hf ha hu hd _).mp hg,
          hv ▸ hrow K σ, fun hsame => hna ?_⟩⟩
        show (d.alike, (roleVars d.n ++ keyArgs K d.n 0 (roleVars d.n)).map (Join.ev σ)) ∈ _
        rw [List.map_append]
        exact (asks_alike hf ha hu hd hK (by rw [List.length_map, roleVars_length])).mpr
          ⟨(hsame.trans hv).symm, by rw [← hv, ← hsame]; exact hg⟩
    · exact absurd ha' (List.not_mem_nil)
  · rintro ⟨hm, hg⟩
    have hv : v.length = d.n := (hE _ hm d hd).2 rfl
    rcases hg with hg | ⟨K, hK, u, hg, hag, hne⟩
    · refine Or.inr (Or.inl ⟨ungivenRule d, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_self⟩), ?_⟩)
      refine (mem_derive_saidFirst hfirst _).mpr ⟨fun i => v[i]?.getD "", fun l hl => ?_, fun l hl τ hτ => ?_,
        fun c hc => absurd hc List.not_mem_nil, ?_⟩
      · rw [List.mem_singleton.mp hl]
        show (d.ft, (roleVars d.n).map _) ∈ _
        rw [← hv, map_roleVars]
        exact (hft v).mpr hm
      · rw [List.mem_singleton.mp hl]
        show (d.given, (roleVars d.n).map _) ∉ _
        rw [map_ev_eq (hτ _ (List.mem_singleton.mpr rfl)), ← hv, map_roleVars]
        exact fun h => hg ((asks_given hf ha hu hd v).mp h)
      · show (d.mark, v) = (d.mark, (roleVars d.n).map _)
        rw [← hv, map_roleVars]
    · have hul := hlen hg
      let σ : Nat → String := fun i => if i < d.n then v[i]?.getD "" else u[i - d.n]?.getD ""
      have h1 : (roleVars d.n).map (Join.ev σ) = v := by
        rw [map_ev_eq (σ := fun i => v[i]?.getD "") fun i hi => ?_, ← hv, map_roleVars]
        rw [vars_roleVars, List.mem_range] at hi
        exact ite_eq_left hi
      have h2 : (keyArgs K d.n 0 (roleVars d.n)).map (Join.ev σ) = u := by
        apply List.ext_getElem?
        intro i
        rw [keyArgs_get, roleVars_length, Nat.zero_add, h1]
        by_cases hi : i < d.n
        · by_cases hk : K.contains i = true
          · simp only [hi, hk, ↓reduceIte]
            exact ((agreeB_iff_lt hul hv).mp hag i hi hk).symm
          · simp only [hi, hk, ↓reduceIte]
            have : ¬ d.n + i < d.n := by omega
            simp only [σ, this, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem (show i < u.length by omega), Option.getD_some, Bool.false_eq_true]
        · simp only [hi, ↓reduceIte]
          rw [List.getElem?_eq_none (by omega)]
      refine Or.inr (Or.inl ⟨otherRule d K, List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨K, hK, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩)⟩), ?_⟩)
      refine (mem_derive_saidFirst (hsecond K) _).mpr ⟨σ, fun l hl => ?_, fun l hl τ hτ => ?_,
        fun c hc => absurd hc List.not_mem_nil, by rw [← h1]; rfl⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · show (d.ft, (roleVars d.n).map _) ∈ _
          rw [h1]
          exact (hft v).mpr hm
        · rw [List.mem_singleton.mp hl]
          show (d.given, (keyArgs K d.n 0 (roleVars d.n)).map _) ∈ _
          rw [h2]
          exact (asks_given hf ha hu hd u).mpr hg
      · rw [List.mem_singleton.mp hl]
        show (d.alike, (roleVars d.n ++ keyArgs K d.n 0 (roleVars d.n)).map _) ∉ _
        rw [List.map_append, map_ev_eq (hτ _ List.mem_cons_self),
          map_ev_eq (hτ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))), h1, h2]
        exact fun h => hne ((asks_alike hf ha hu hd hK hv).mp h).1.symm

/-- The marks the asking rules find are of the stored facts that are not defaults. -/
theorem asks_marks (hf : Fresh S D) (ha : Askable S D) (hu : Unasked D M) (hE : Entries D M) {d : Dflt} (hd : d ∈ D)
    (v : List String) :
    (d.mark, v) ∈ modelSpec (asks S D) M ↔ (d.ft, v) ∈ M ∧ isDefault S D M (d.ft, v) = false := by
  rw [asks_mark hf ha hu hE hd, ← Bool.not_eq_true, isDefault_iff]
  refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨K, hK, u, hg, hag, hne⟩) ⟨d', hd', he, hin, hall⟩
    · exact h hin
    · obtain rfl := hf.once d' hd' d hd he
      have := hall (d'.ft, u) hg rfl (fun h => hne (Prod.mk.inj h).2) K hK
      rw [hag] at this
      cases this
  · by_cases hin : (d.ft, v) ∈ given S M
    · refine Or.inr (Classical.byContradiction fun hno => h ⟨d, hd, rfl, hin, fun g hg h1 h2 K hK => ?_⟩)
      cases hag : agreeB K g.2 v with
      | false => rfl
      | true =>
        exact absurd ⟨K, hK, g.2, by rw [← show g.1 = d.ft from h1]; exact hg, hag, fun h3 => h2 (Prod.ext h1 h3)⟩ hno
    · exact Or.inl hin

end

end Core
