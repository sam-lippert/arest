import LambdaHost.Core.Rmap

/- Corollary 3. The initial collections and the model diagram are projections of one ranking.
A row is a rank, a cell identifies an entity type and records whether ranking stalled there.
Column numbers are positions in a row, never the identities of the collections. -/
namespace Core.SchemaView
open Verbalization (Words)
open Admissibility (ranks ranks_spec parentless)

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

end Core.SchemaView
