import LambdaHost.Core.Rmap

/- Corollary 3. The initial collections and the model diagram are projections of one ranking.
A row is a rank, a cell identifies an entity type and records whether ranking stalled there.
Column numbers are positions in a row, never the identities of the collections. -/
namespace Core.SchemaView
open Verbalization (Words)
open Admissibility (ranks ranks_spec parentless viewHierarchy)

def ranking (objs : List Verbalization.Obj) : List (Words × Nat × Bool) :=
  let types := entityTypesOf objs
  ranks (childOfR objs) types.length 0 types

/-- A schema row requested by rank. Repeated declarations of one type give one cell. -/
def diagram (objs : List Verbalization.Obj) : Nat → List (Words × Bool) :=
  let entries := ranking objs
  fun row => ((entries.filter fun e => e.2.1 == row).map fun e => (e.1, e.2.2)).eraseDups

def cell? (objs : List Verbalization.Obj) (row column : Nat) : Option (Words × Bool) :=
  (diagram objs row)[column]?

/-- The structural starting points. Authorization of a read is a separate operation. -/
def collections (objs : List Verbalization.Obj) : List Words :=
  (diagram objs 0).map Prod.fst

private theorem placed {objs : List Verbalization.Obj} {t : Words} {r : Nat} {s : Bool} :
    (∃ c, cell? objs r c = some (t, s)) ↔ (t, r, s) ∈ ranking objs := by
  unfold cell?
  rw [← List.mem_iff_getElem?]
  simp [diagram, List.mem_filter, List.mem_map]

/-- At each removal step, all declarations of the same type leave together. -/
private theorem rank_unique {τ : Type} [DecidableEq τ] (par : τ → τ → Bool) (f k : Nat) (ts : List τ)
    {t : τ} {r r' : Nat} {s s' : Bool}
    (h : (t, r, s) ∈ ranks par f k ts) (h' : (t, r', s') ∈ ranks par f k ts) :
    r = r' ∧ s = s' := by
  induction f generalizing k ts with
  | zero =>
    simp only [ranks, List.mem_map, Prod.mk.injEq] at h h'
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    obtain ⟨_, _, _, rfl, rfl⟩ := h'
    exact ⟨rfl, rfl⟩
  | succ f ih =>
    cases ts with
    | nil => simp [ranks] at h
    | cons x xs =>
      by_cases hp : parentless par (x :: xs) = []
      · simp only [ranks, hp, ite_true, List.mem_map, Prod.mk.injEq] at h h'
        obtain ⟨_, _, _, rfl, rfl⟩ := h
        obtain ⟨_, _, _, rfl, rfl⟩ := h'
        exact ⟨rfl, rfl⟩
      let roots := parentless par (x :: xs)
      let rest := (x :: xs).filter fun y => !roots.contains y
      have disjoint {n : Nat} {b : Bool} (hm : (t, n, b) ∈ ranks par f (k + 1) rest) :
          t ∉ roots := by
        have ht : t ∈ rest := ((ranks_spec par f (k + 1) rest).1 _ hm).1
        simpa using (List.mem_filter.mp ht).2
      simp only [ranks, hp, ite_false, List.mem_append, List.mem_map, Prod.mk.injEq] at h h'
      rcases h with ⟨_, hm, rfl, rfl, rfl⟩ | hm
      · rcases h' with ⟨_, _, _, rfl, rfl⟩ | hn
        · exact ⟨rfl, rfl⟩
        · exact (disjoint hn hm).elim
      · rcases h' with ⟨_, hn, rfl, _, _⟩ | hn
        · exact (disjoint hm hn).elim
        · exact ih _ _ hm hn

/-- A cycle can stall removal at the first row. In that case every type is a starting point. -/
private theorem zero {τ : Type} [DecidableEq τ] (par : τ → τ → Bool) (ts : List τ) (t : τ) :
    (∃ s, (t, 0, s) ∈ ranks par ts.length 0 ts) ↔
      t ∈ (if parentless par ts = [] then ts else parentless par ts) := by
  cases ts with
  | nil => simp [ranks, parentless]
  | cons x xs =>
    by_cases hp : parentless par (x :: xs) = []
    · simp [ranks, hp]
    have later (s : Bool) (rest : List τ) : (t, 0, s) ∉ ranks par xs.length 1 rest := fun h =>
      Nat.not_succ_le_zero _ ((ranks_spec par xs.length 1 rest).1 _ h).2
    simp only [List.length_cons, ranks, hp, ite_false, List.mem_append, later, or_false]
    simp

structure Valid (objs : List Verbalization.Obj) : Prop where
  declared : ∀ t, t ∈ entityTypesOf objs ↔ ∃ r c s, cell? objs r c = some (t, s)
  rows : ∀ t r s, (∃ c, cell? objs r c = some (t, s)) ↔ (t, r, s) ∈ ranking objs
  initial : ∀ t, t ∈ collections objs ↔ ∃ s, (t, 0, s) ∈ ranking objs
  roots : ∀ t, t ∈ collections objs ↔
    let ts := entityTypesOf objs
    let top := parentless (childOfR objs) ts
    t ∈ (if top = [] then ts else top)
  positions : ∀ {a b r c r' c' s s'}, cell? objs r c = some (a, s) → cell? objs r' c' = some (b, s') →
    (a = b ↔ r = r' ∧ c = c')
  parents : ∀ {a b r c r' c' s s'}, cell? objs r c = some (a, s) → cell? objs r' c' = some (b, s') →
    childOfR objs a b = true → r' < r ∨ (r' = r ∧ s = true ∧ s' = true)

def Correct : Prop := ∀ objs, Valid objs

theorem correct : Correct := by
  intro objs
  have h := ranks_spec (childOfR objs) (entityTypesOf objs).length 0 (entityTypesOf objs)
  have initial (t : Words) : t ∈ collections objs ↔ ∃ s, (t, 0, s) ∈ ranking objs := by
    simp only [collections, List.mem_map, Prod.exists, ← placed]
    simp [cell?, ← List.mem_iff_getElem?]
  refine ⟨?_, fun _ _ _ => placed, initial, fun t => (initial t).trans (zero _ _ _), ?_, ?_⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨r, s, hr⟩ := h.2.1 (Nat.le_refl _) t ht
      obtain ⟨c, hc⟩ := placed.mpr (show (t, r, s) ∈ ranking objs from hr)
      exact ⟨r, c, s, hc⟩
    · rintro ⟨r, c, s, hc⟩
      exact (h.1 _ (placed.mp ⟨c, hc⟩)).1
  · intro a b r c r' c' s s' ha hb
    constructor
    · rintro rfl
      obtain ⟨rfl, rfl⟩ := rank_unique _ _ _ _ (placed.mp ⟨c, ha⟩) (placed.mp ⟨c', hb⟩)
      have hd : (diagram objs r).Nodup := nodup_eraseDups _
      obtain ⟨hc, ea⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hc', eb⟩ := List.getElem?_eq_some_iff.mp hb
      exact ⟨rfl, by rw [← hd.idxOf_getElem c hc, ← hd.idxOf_getElem c' hc', ea, eb]⟩
    · rintro ⟨rfl, rfl⟩
      exact congrArg Prod.fst (Option.some.inj (ha.symm.trans hb))
  · intro a b r c r' c' s s' ha hb hp
    have hm := placed.mp ⟨c', hb⟩
    exact h.2.2 a r s (placed.mp ⟨c, ha⟩) b (h.1 _ hm).1 hp r' s' hm

/-! ### The diagram of a compiled schema

Each function between two of the types ts, by the uniqueness over one role that the schema holds, and the ranks of the
types by those (laid). A function of a type to itself leads to no other, so it holds up no rank. -/

def functions (fts : List (String × List Words)) (ucs : List (String × List Nat)) (ts : List Words) :
    List (Words × Words × String) :=
  let from_ := Std.HashSet.ofList (ucs.filterMap fun | (k, [i]) => some (k, i) | _ => none)
  let own := Std.HashSet.ofList ts
  (fts.flatMap fun (k, ns) => match ns with
    | [a, b] => (if from_.contains (k, 0) then [(a, b, k)] else []) ++ if from_.contains (k, 1) then [(b, a, k)] else []
    | _ => []).filter fun f => own.contains f.1 && own.contains f.2.1

def below (fs : List (Words × Words × String)) : Words → Words → Bool :=
  let pairs := Std.HashSet.ofList ((fs.map fun f => (f.1, f.2.1)).filter fun p => p.1 != p.2)
  fun f g => pairs.contains (f, g)

/-- Each type with its rank. -/
def laid (fts : List (String × List Words)) (ucs : List (String × List Nat)) (ts : List Words) : List (Words × Nat × Bool) :=
  ranks (below (functions fts ucs ts)) ts.length 0 ts

theorem below_iff {fs : List (Words × Words × String)} {f g : Words} :
    below fs f g = true ↔ f ≠ g ∧ ∃ k, (f, g, k) ∈ fs := by
  simp only [below, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_filter, List.mem_map, Prod.mk.injEq,
    bne_iff_ne, ne_eq, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, k, h, rfl, rfl⟩, hn⟩
    exact ⟨hn, k, h⟩
  · rintro ⟨hn, k, h⟩
    exact ⟨⟨f, g, k, h, rfl, rfl⟩, hn⟩

theorem mem_functions {fts : List (String × List Words)} {ucs : List (String × List Nat)} {ts : List Words} {a b : Words}
    {k : String} : (a, b, k) ∈ functions fts ucs ts ↔ a ∈ ts ∧ b ∈ ts ∧
      (((k, [a, b]) ∈ fts ∧ (k, [0]) ∈ ucs) ∨ ((k, [b, a]) ∈ fts ∧ (k, [1]) ∈ ucs)) := by
  have held : ∀ (k : String) (i : Nat), (k, i) ∈ ucs.filterMap (fun | (k, [i]) => some (k, i) | _ => none) ↔
      (k, [i]) ∈ ucs := by
    intro k i
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨k', js⟩, h, he⟩
      split at he <;> simp_all
    · exact fun h => ⟨_, h, rfl⟩
  simp only [functions, List.mem_filter, List.mem_flatMap, Std.HashSet.contains_ofList, List.contains_iff_mem,
    Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨k', ns⟩, h, hm⟩, ha, hb⟩
    refine ⟨ha, hb, ?_⟩
    obtain _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ := ns
    · simp at hm
    · simp at hm
    · rcases List.mem_append.mp hm with hm | hm
      · split at hm
        · rename_i hc
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          exact .inl ⟨h, (held _ _).mp hc⟩
        · simp at hm
      · split at hm
        · rename_i hc
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl, rfl⟩ := hm
          exact .inr ⟨h, (held _ _).mp hc⟩
        · simp at hm
    · simp at hm
  · rintro ⟨ha, hb, ⟨h, hu⟩ | ⟨h, hu⟩⟩
    · exact ⟨⟨_, h, List.mem_append_left _ (by simp only [(held _ _).mpr hu, ite_true, List.mem_singleton])⟩, ha, hb⟩
    · exact ⟨⟨_, h, List.mem_append_right _ (by simp only [(held _ _).mpr hu, ite_true, List.mem_singleton])⟩, ha, hb⟩

/-- **Each type has a rank, and stands below each other type that it is a function to**, or beside it where removal
stalls at a cycle. -/
theorem laid_ranks (fts : List (String × List Words)) (ucs : List (String × List Nat)) (ts : List Words) :
    (∀ t ∈ ts, ∃ r s, (t, r, s) ∈ laid fts ucs ts) ∧
    ∀ a b k, (a, b, k) ∈ functions fts ucs ts → a ≠ b → ∀ r s r' s', (a, r, s) ∈ laid fts ucs ts →
      (b, r', s') ∈ laid fts ucs ts → r' < r ∨ (r' = r ∧ s = true ∧ s' = true) :=
  have h := viewHierarchy (below (functions fts ucs ts)) ts
  ⟨h.1, fun a b k hf hn r s r' s' ha hb =>
    h.2 a r s ha b (mem_functions.mp hf).2.1 (below_iff.mpr ⟨hn, k, hf⟩) r' s' hb⟩

/-- A function of the schema that the readings compile to is the child relation of the paper's Corollary 3. -/
theorem child_of_function {objs : List Verbalization.Obj} {fts : List (String × List Words)} {ts : List Words} {a b : Words}
    {k : String} (named : ∀ k ns, (k, ns) ∈ fts → ∀ prim, ftKey objs prim = some k → Join.nounsOf prim = ns)
    (h : (a, b, k) ∈ functions fts (schemaOf objs).ucs ts) : childOfR objs a b = true := by
  have child : ∀ j, (k, [j]) ∈ (schemaOf objs).ucs → (k, if j = 0 then [a, b] else [b, a]) ∈ fts → childOfR objs a b = true := by
    intro j hu hf
    obtain ⟨x, y, hx⟩ := uc_functional objs hu
    obtain ⟨prim, hk, hn⟩ := functional_nouns objs hx
    have := (named _ _ hf _ hk).symm.trans hn
    have same : x = a ∧ y = b := by
      unfold atRole at this
      split at this <;> simp_all
    exact List.any_eq_true.mpr ⟨_, hx, by simp [same]⟩
  rcases (mem_functions.mp h).2.2 with ⟨hf, hu⟩ | ⟨hf, hu⟩
  · exact child 0 hu hf
  · exact child 1 hu hf

end Core.SchemaView
