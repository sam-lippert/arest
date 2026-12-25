import Ast.Says.Sequences
/-! What the functions of a store give (Backus, 13.3.4): the cell that was stored under a name last, and each other cell as it
was. The index of a relation finds the rows that a reading of all of them finds, in the same order. -/
namespace Ast

namespace Tree
variable {β : Type}

/-- Each part says how many cells it has. -/
def Sized : Tree β → Prop
  | leaf => True
  | node n l _ _ r => l.Sized ∧ r.Sized ∧ n = l.size + 1 + r.size

@[simp] theorem toList_leaf : (leaf : Tree β).toList = [] := rfl
@[simp] theorem toList_node (n : Nat) (l : Tree β) (k : Atom) (x : β) (r : Tree β) :
    (node n l k x r).toList = l.toList ++ (k, x) :: r.toList := by
  rw [toList, into, into_eq]; rfl
theorem length_toList {t : Tree β} (h : t.Sized) : t.toList.length = t.size := by
  induction t with
  | leaf => rfl
  | node n l k x r ihl ihr => obtain ⟨h1, h2, h3⟩ := h; simp [size, h3, ihl h1, ihr h2]; omega
theorem get?_eq {t : Tree β} (h : t.Sized) (i : Nat) : t.get? i = t.toList[i]? := by
  induction t generalizing i with
  | leaf => simp [get?]
  | node n l k x r ihl ihr =>
    obtain ⟨h1, h2, h3⟩ := h
    have hl := length_toList h1
    simp only [get?, toList_node, beq_iff_eq]
    split
    · rw [ihl h1, List.getElem?_append_left (by omega)]
    · split
      · rw [List.getElem?_append_right (by omega)]; simp [*]
      · rw [ihr h2, List.getElem?_append_right (by omega), hl]
        have : i - l.size = (i - l.size - 1) + 1 := by omega
        rw [this, List.getElem?_cons_succ]; rfl
theorem set_eq {t : Tree β} (h : t.Sized) (i : Nat) (y : β) :
    (t.set i y).Sized ∧ (t.set i y).size = t.size ∧ ∀ j, (t.set i y).toList[j]? = if j = i then t.toList[i]?.map fun c => (c.1, y) else t.toList[j]? := by
  induction t generalizing i with
  | leaf => simp [set, Sized]
  | node n l k x r ihl ihr =>
    obtain ⟨h1, h2, h3⟩ := h
    have hl := length_toList h1
    simp only [set, toList_node, beq_iff_eq]
    split
    · obtain ⟨a, b, c⟩ := ihl h1 i
      refine ⟨⟨a, h2, by rw [b, h3]⟩, rfl, fun j => ?_⟩
      have hl' := (length_toList a).trans b
      rw [toList_node, List.getElem?_append, List.getElem?_append, List.getElem?_append, c, hl, hl']
      by_cases e : j = i
      · subst e; simp [*]
      · simp [e]
    · split
      · refine ⟨⟨h1, h2, h3⟩, rfl, fun j => ?_⟩
        rw [toList_node, List.getElem?_append, List.getElem?_append, List.getElem?_append, hl]
        subst i
        by_cases e : j = l.size
        · subst e; simp
        · by_cases e' : j < l.size
          · simp [e, e']
          · have : j - l.size = (j - l.size - 1) + 1 := by omega
            simp only [e, e', ite_false]; rw [this]; rfl
      · obtain ⟨a, b, c⟩ := ihr h2 (i - l.size - 1)
        refine ⟨⟨h1, a, by rw [b, h3]⟩, rfl, fun j => ?_⟩
        rw [toList_node, List.getElem?_append, List.getElem?_append, List.getElem?_append, hl]
        have hi : i - l.size = (i - l.size - 1) + 1 := by omega
        by_cases e' : j < l.size
        · have : j ≠ i := by omega
          simp [e', this]
        · have hi' : ¬ i < l.size := by omega
          simp only [e', hi', ite_false]
          by_cases e0 : j = l.size
          · subst e0
            have : ¬ l.size = i := by omega
            simp [this]
          · have hj : j - l.size = (j - l.size - 1) + 1 := by omega
            generalize hz : (r.set (i - l.size - 1) y).toList = z at c
            rw [hj, hi, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ, c]
            by_cases e : j = i
            · subst e; simp
            · have : ¬ j - l.size - 1 = i - l.size - 1 := by omega
              simp [this, e]
theorem push_eq {t : Tree β} (h : t.Sized) (k : Atom) (x : β) :
    (t.push k x).Sized ∧ (t.push k x).size = t.size + 1 ∧ (t.push k x).toList = t.toList ++ [(k, x)] := by
  induction t with
  | leaf => simp [push, Sized, size]
  | node n l j y r ihl ihr =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [push]
    split
    · obtain ⟨a, b, c⟩ := ihr h2
      refine ⟨⟨h1, a, by rw [b, h3]; omega⟩, rfl, ?_⟩
      simp [c]
    · refine ⟨⟨⟨h1, h2, h3⟩, trivial, by simp [size]⟩, rfl, ?_⟩
      simp
end Tree

/-- Whether the index has a place under a column and what its value hashes to. -/
def Index.Has (m : Index) (c : Nat) (h : UInt64) (i : Nat) : Prop := i ∈ m[(c, h)]?.getD {}

theorem lex_eq {a b : Nat × UInt64} : compareLex (compareOn (·.1)) (compareOn (·.2)) a b = .eq ↔ a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp [compareLex, compareOn, Ordering.then_eq_eq]

namespace Cells

/-- A store as its functions make it. -/
structure Good (s : Store) : Prop where
  sized : s.tree.Sized
  /-- where every cell is a row, a row stands under the number of its place, and the index has it under each of its columns -/
  row : s.plain = true → ∀ (i : Nat) (c : Atom × Ob), s.tree.toList[i]? = some c → c.1 = Atom.num (i + 1) ∧ isRow c.2 = true
  index : s.plain = true → ∀ (i : Nat) (c : Atom × Ob), s.tree.toList[i]? = some c → ∀ j, j < c.2.items.length → s.index.Has (j + 1) (c.2.part (j + 1)).hash i
  /-- otherwise a map has the place of each name -/
  names : s.plain = false → ∀ (k : Atom) (i : Nat), s.places[k]? = some i ↔ ∃ x, s.tree.toList[i]? = some (k, x)

theorem good_empty : Good (empty : Store) := ⟨trivial, by simp [empty], by simp [empty], by simp [empty]⟩

/-! ### The index -/

theorem mem_put (s : Std.TreeSet Nat) (i j : Nat) : j ∈ s.insert i ↔ j = i ∨ j ∈ s := by
  rw [Std.TreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, @eq_comm _ i j]
theorem mem_drop (s : Std.TreeSet Nat) (i j : Nat) : j ∈ s.erase i ↔ j ≠ i ∧ j ∈ s := by
  rw [Std.TreeSet.mem_erase, ne_eq, ne_eq, Std.LawfulEqCmp.compare_eq_iff_eq, @eq_comm _ i j]

/-- One place put into the index or taken out of it. -/
theorem has_put (m : Index) (k : Nat × UInt64) (i : Nat) (c' : Nat) (h : UInt64) (i' : Nat) :
    Index.Has (m.insert k ((m[k]?.getD {}).insert i)) c' h i' ↔ m.Has c' h i' ∨ (i' = i ∧ c' = k.1 ∧ h = k.2) := by
  have e' : k = (c', h) ↔ c' = k.1 ∧ h = k.2 := by rw [Prod.ext_iff]; exact and_congr eq_comm eq_comm
  simp only [Index.Has, Std.TreeMap.getElem?_insert, lex_eq]
  by_cases e : k = (c', h)
  · subst e
    simp only [ite_true, Option.getD_some, mem_put, and_true]; exact or_comm
  · simp only [e, ite_false, ← e', and_false, or_false]
theorem has_drop (m : Index) (k : Nat × UInt64) (i : Nat) (c' : Nat) (h : UInt64) (i' : Nat) :
    Index.Has (if ((m[k]?.getD {}).erase i).isEmpty then m.erase k else m.insert k ((m[k]?.getD {}).erase i)) c' h i' ↔
      m.Has c' h i' ∧ ¬ (i' = i ∧ c' = k.1 ∧ h = k.2) := by
  have e' : k = (c', h) ↔ c' = k.1 ∧ h = k.2 := by rw [Prod.ext_iff]; exact and_congr eq_comm eq_comm
  by_cases e : k = (c', h)
  · subst e
    simp only [and_true]
    split
    · rename_i em
      rw [Std.TreeSet.isEmpty_iff_forall_not_mem] at em
      have := em i'
      rw [mem_drop] at this
      simp only [Index.Has, Std.TreeMap.getElem?_erase, lex_eq, ite_true, Option.getD_none]
      exact ⟨fun h => absurd h Std.TreeSet.not_mem_emptyc, fun ⟨a, b⟩ => absurd ⟨b, a⟩ this⟩
    · simp only [Index.Has, Std.TreeMap.getElem?_insert, lex_eq, ite_true, Option.getD_some, mem_drop]
      exact and_comm
  · split
    · simp only [Index.Has, Std.TreeMap.getElem?_erase, lex_eq, e, ← e', ite_false, and_false, not_false_eq_true, and_true]
    · simp only [Index.Has, Std.TreeMap.getElem?_insert, lex_eq, e, ← e', ite_false, and_false, not_false_eq_true, and_true]

/-- That a row has, `j` columns behind column `c`, a value that hashes so where another row has not the same. -/
def Differs (c : Nat) (xs ys : List Ob) (c' : Nat) (h : UInt64) : Prop :=
  ∃ j x, xs[j]? = some x ∧ c' = c + j ∧ h = x.hash ∧ ∀ y, ys[j]? = some y → x.den ≠ y.den

theorem differs_cons (c : Nat) (x : Ob) (xs ys : List Ob) (c' : Nat) (h : UInt64) :
    Differs c (x :: xs) ys c' h ↔ (c' = c ∧ h = x.hash ∧ ∀ y, ys.head? = some y → x.den ≠ y.den) ∨ Differs (c + 1) xs ys.tail c' h := by
  constructor
  · rintro ⟨j, z, h1, h2, h3, h4⟩
    cases j with
    | zero =>
      left
      obtain rfl : x = z := by simpa using h1
      exact ⟨by omega, h3, by simpa [List.head?_eq_getElem?] using h4⟩
    | succ j => exact .inr ⟨j, z, by simpa using h1, by omega, h3, by simpa [List.getElem?_tail] using h4⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨j, z, h1, h2, h3, h4⟩)
    · exact ⟨0, x, by simp, by omega, h2, by simpa [List.head?_eq_getElem?] using h3⟩
    · exact ⟨j + 1, z, by simpa using h1, by omega, h3, by simpa [List.getElem?_tail] using h4⟩

theorem noted_has (put : Bool) (i : Nat) (xs ys : List Ob) (c : Nat) (m : Index) (c' : Nat) (h : UInt64) (i' : Nat) :
    (noted put i c xs ys m).Has c' h i' ↔
      if put then m.Has c' h i' ∨ (i' = i ∧ Differs c xs ys c' h) else m.Has c' h i' ∧ ¬ (i' = i ∧ Differs c xs ys c' h) := by
  induction xs generalizing c ys m with
  | nil => cases put <;> simp [noted, Differs]
  | cons x xs ih =>
    rw [noted, ih, differs_cons]
    have head : (ys.head?.any (Ob.same x ·)) = true ↔ ¬ ∀ y, ys.head? = some y → x.den ≠ y.den := by
      cases ys.head? <;> simp [Ob.same_iff]
    by_cases s : (ys.head?.any (Ob.same x ·)) = true
    · simp only [s, ite_true, head.1 s, and_false, false_or]
    · have s' : ∀ y, ys.head? = some y → x.den ≠ y.den := by simpa [head] using s
      have t : ∀ P : Prop, (c' = c ∧ h = x.hash ∧ ∀ y, ys.head? = some y → x.den ≠ y.den) ∨ P ↔ (c' = c ∧ h = x.hash) ∨ P := by
        intro P; rw [and_congr_right fun _ => and_iff_left s']
      rw [t]
      cases put with
      | true =>
        simp only [s, ite_true, Bool.false_eq_true, ite_false]
        have := has_put m (c, x.hash) i c' h i'
        simp only at this
        rw [this, and_or_left, or_assoc]
      | false =>
        simp only [s, Bool.false_eq_true, ite_false]
        have := has_drop m (c, x.hash) i c' h i'
        simp only at this
        rw [this, and_or_left, not_or, and_assoc]

theorem differs_iff (xs ys : List Ob) (j : Nat) (h : UInt64) :
    Differs 1 xs ys (j + 1) h ↔ ∃ x, xs[j]? = some x ∧ h = x.hash ∧ ∀ y, ys[j]? = some y → x.den ≠ y.den := by
  constructor
  · rintro ⟨i, x, h1, h2, h3⟩
    obtain rfl : i = j := by omega
    exact ⟨x, h1, h3⟩
  · rintro ⟨x, h1, h2⟩; exact ⟨j, x, h1, by omega, h2⟩

/-! ### Storing -/

theorem place_plain {s : Store} (g : s.Good) (p : s.plain = true) (k : Atom) (i : Nat) :
    s.place k = some i ↔ ∃ x, s.tree.toList[i]? = some (k, x) := by
  have len := Tree.length_toList g.sized
  simp only [place, p, ite_true]
  constructor
  · intro h
    split at h
    · rename_i n
      split at h
      · rename_i hn
        simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hn
        obtain rfl : n - 1 = i := by simpa using h
        have lt : n - 1 < s.tree.toList.length := by omega
        have := (g.row p (n - 1) _ (List.getElem?_eq_getElem lt)).1
        refine ⟨s.tree.toList[n - 1].2, ?_⟩
        rw [List.getElem?_eq_getElem lt]
        have e : n - 1 + 1 = n := by omega
        rw [e] at this
        rw [← this]
      · simp at h
    · simp at h
  · rintro ⟨x, h⟩
    obtain rfl : k = Atom.num (i + 1) := (g.row p i _ h).1
    have lt : i < s.tree.toList.length := (List.getElem?_eq_some_iff.1 h).1
    simp only
    rw [ite_eq_left (by simp; omega)]; simp

/-- Where the cell of a name is, in a store of either kind. -/
theorem place_iff {s : Store} (g : s.Good) (k : Atom) (i : Nat) : s.place k = some i ↔ ∃ x, s.tree.toList[i]? = some (k, x) := by
  cases p : s.plain with
  | true => exact place_plain g p k i
  | false => simp only [place, p, Bool.false_eq_true, ite_false]; exact g.names p k i

/-- What is under a name: `(k, x)` is one of the cells. -/
def At (s : Store) (k : Atom) (x : Ob) : Prop := (k, x) ∈ s.tree.toList

theorem at_iff {s : Store} (g : s.Good) (k : Atom) (x : Ob) : s.At k x ↔ (s.place k).bind s.tree.get? = some (k, x) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    rw [(place_iff g k i).2 ⟨x, hi⟩, Option.bind_some, Tree.get?_eq g.sized, hi]
  · intro h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Tree.get?_eq g.sized] at h
    exact List.mem_iff_getElem?.2 ⟨i, h⟩

theorem fetch_at {s : Store} (g : s.Good) {none k : Ob} {x : Ob} (h : s.At k.key x) : s.fetch none k = x := by
  rw [fetch, (at_iff g _ _).1 h]
theorem fetch_none {s : Store} (g : s.Good) {none k : Ob} (h : ∀ x, ¬ s.At k.key x) : s.fetch none k = none := by
  rw [fetch]
  split
  · rename_i c e
    obtain ⟨i, hi, e'⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, hx⟩ := (place_iff g _ _).1 hi
    exact absurd (List.mem_iff_getElem?.2 ⟨i, hx⟩) (h x)
  · rfl

end Cells

theorem num_num (a b : Nat) : compare (Atom.num a) (Atom.num b) = compare a b := rfl
theorem num_text (a : Nat) (b : String) : compare (Atom.num a) (Atom.text b) = .lt := rfl
theorem text_num (a : String) (b : Nat) : compare (Atom.text a) (Atom.num b) = .gt := rfl
theorem text_text (a b : String) : compare (Atom.text a) (Atom.text b) = compare a b := rfl
instance : Std.TransOrd Atom where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp only [num_num, num_text, text_num, text_text, Ordering.swap]
    · exact Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
    · exact Std.OrientedCmp.eq_swap (cmp := (compare : String → String → Ordering))
  isLE_trans {a b c} := by
    cases a <;> cases b <;> cases c <;> simp only [num_num, num_text, text_num, text_text] <;> try simp
    · exact Std.TransCmp.isLE_trans (cmp := (compare : Nat → Nat → Ordering))
    · exact Std.TransCmp.isLE_trans (cmp := (compare : String → String → Ordering))
instance : Std.LawfulEqOrd Atom where
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> simp only [num_num, num_text, text_num, text_text] at h <;> try simp at h
    · rw [h]
    · rw [h]
  compare_self {a} := by
    cases a
    · exact Std.ReflCmp.compare_self (cmp := (compare : Nat → Nat → Ordering))
    · exact Std.ReflCmp.compare_self (cmp := (compare : String → String → Ordering))

namespace Cells

theorem places_of (L : List (Atom × Ob)) (n : Nat) (m : Std.TreeMap Atom Nat) (once : (L.map (·.1)).Nodup) (k : Atom) (i : Nat) :
    ((L.zipIdx n).foldl (fun m (c, i) => m.insert c.1 i) m)[k]? = some i ↔
      (∃ x, n ≤ i ∧ L[i - n]? = some (k, x)) ∨ ((∀ c ∈ L, c.1 ≠ k) ∧ m[k]? = some i) := by
  induction L generalizing n m with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.zipIdx_cons, List.foldl_cons, ih (n + 1) _ once.2]
    have cons : (∃ x, n ≤ i ∧ (c :: L)[i - n]? = some (k, x)) ↔ (c.1 = k ∧ i = n) ∨ ∃ x, n + 1 ≤ i ∧ L[i - (n + 1)]? = some (k, x) := by
      constructor
      · rintro ⟨x, h1, h2⟩
        by_cases e : i = n
        · subst e; left; simp at h2; exact ⟨by rw [h2], rfl⟩
        · have : i - n = (i - (n + 1)) + 1 := by omega
          rw [this, List.getElem?_cons_succ] at h2; exact .inr ⟨x, by omega, h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨x, h1, h2⟩)
        · exact ⟨c.2, by omega, by simp⟩
        · refine ⟨x, by omega, ?_⟩
          have : i - n = (i - (n + 1)) + 1 := by omega
          rw [this, List.getElem?_cons_succ]; exact h2
    rw [cons]
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, List.mem_cons, forall_eq_or_imp]
    by_cases e : c.1 = k
    · have none : ∀ (x : Ob) (j : Nat), L[j]? ≠ some (k, x) := by
        intro x j h
        exact once.1 (by rw [e]; exact List.mem_map.2 ⟨(k, x), List.mem_iff_getElem?.2 ⟨j, h⟩, rfl⟩)
      have none' : ∀ c' ∈ L, c'.1 ≠ k := by
        intro c' h e'; exact once.1 (by rw [e, ← e']; exact List.mem_map_of_mem h)
      simp only [e, none, and_false, exists_false, false_or, ite_true, or_false, true_and, ne_eq, not_true_eq_false, false_and]
      refine ⟨fun h => ?_, fun h => ⟨none', by rw [h]⟩⟩
      have := h.2; simp at this; exact this.symm
    · simp [e]

/-- Names stand once in a store. -/
theorem names_once {s : Store} (g : s.Good) : (s.tree.toList.map (·.1)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj lt e
  rw [List.length_map] at hi hj
  simp only [List.getElem_map] at e
  have h1 := (place_iff g s.tree.toList[i].1 i).2 ⟨s.tree.toList[i].2, List.getElem?_eq_getElem hi⟩
  have h2 := (place_iff g s.tree.toList[j].1 j).2 ⟨s.tree.toList[j].2, List.getElem?_eq_getElem hj⟩
  rw [e, h2] at h1
  simp at h1; omega

theorem good_byName {s : Store} (g : s.Good) : s.byName.Good ∧ s.byName.plain = false ∧ s.byName.tree = s.tree := by
  unfold byName
  cases p : s.plain with
  | true =>
    simp only [ite_true, and_self, and_true]
    refine ⟨g.sized, by simp, by simp, fun _ k i => ?_⟩
    simp only
    rw [places_of _ 0 {} (names_once g)]
    simp
  | false => exact ⟨by simpa [p] using g, by simpa using p, by simp⟩

theorem at_unique {s : Store} (g : s.Good) {k : Atom} {x y : Ob} (h : s.At k x) (h' : s.At k y) : x = y := by
  rw [at_iff g] at h h'; rw [h] at h'; simpa using h'

/-- The cells after one is stored: the contents under its name replaced, or a cell behind the others. -/
def Stored (L : List (Atom × Ob)) (k : Atom) (x : Ob) (L' : List (Atom × Ob)) : Prop :=
  (∃ (i : Nat) (y : Ob), L[i]? = some (k, y) ∧ ∀ j : Nat, L'[j]? = if j = i then some (k, x) else L[j]?) ∨ ((∀ y, (k, y) ∉ L) ∧ L' = L ++ [(k, x)])

theorem good_storeNamed {s : Store} (g : s.Good) (p : s.plain = false) (k : Atom) (x : Ob) :
    (s.storeNamed k x).Good ∧ (s.storeNamed k x).plain = false ∧ Stored s.tree.toList k x (s.storeNamed k x).tree.toList := by
  have len := Tree.length_toList g.sized
  unfold storeNamed
  cases h : s.places[k]? with
  | some i =>
    obtain ⟨y, hy⟩ := (g.names p k i).1 h
    obtain ⟨a, b, c⟩ := Tree.set_eq g.sized i x
    rw [hy] at c
    have c : ∀ j, (s.tree.set i x).toList[j]? = if j = i then some (k, x) else s.tree.toList[j]? := by simpa using c
    refine ⟨⟨a, by simp [p], by simp [p], fun _ k' i' => ?_⟩, p, .inl ⟨i, y, hy, c⟩⟩
    simp only [c, g.names p]
    by_cases e : i' = i
    · subst e; simp [hy]
    · simp [e]
  | none =>
    obtain ⟨a, b, c⟩ := Tree.push_eq g.sized k x
    have new : ∀ y, (k, y) ∉ s.tree.toList := by
      intro y hy
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
      have := (g.names p k i).2 ⟨y, hi⟩
      rw [h] at this; simp at this
    refine ⟨⟨a, by simp [p], by simp [p], fun _ k' i' => ?_⟩, p, .inr ⟨new, c⟩⟩
    simp only [c, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, List.getElem?_append]
    by_cases e : k = k'
    · subst e
      simp only [ite_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨x, by rw [ite_eq_right (by omega), len]; simp⟩
      · rintro ⟨y, hy⟩
        split at hy
        · exact absurd (List.mem_iff_getElem?.2 ⟨i', hy⟩) (new y)
        · have := (List.getElem?_eq_some_iff.1 hy).1
          simp at this; omega
    · simp only [e, ite_false, g.names p]
      refine exists_congr fun y => ?_
      split
      · rfl
      · rename_i lt
        rw [List.getElem?_eq_none (by omega)]
        constructor
        · simp
        · intro hy
          rw [List.getElem?_singleton] at hy
          split at hy
          · simp at hy; exact absurd hy.1 e
          · simp at hy

theorem good_store {s : Store} (g : s.Good) (k x : Ob) : (s.store k x).Good ∧ Stored s.tree.toList k.key x (s.store k x).tree.toList := by
  have named : ∀ k, (s.byName.storeNamed k x).Good ∧ Stored s.tree.toList k x (s.byName.storeNamed k x).tree.toList := by
    intro k
    obtain ⟨g1, g2, g3⟩ := good_byName g
    have := good_storeNamed g1 g2 k x
    rw [g3] at this
    exact ⟨this.1, this.2.2⟩
  unfold store
  split
  case h_2 => exact named _
  rename_i n hn
  rw [hn]
  split
  case isFalse => exact named _
  rename_i h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨p, rx⟩, n0⟩, le⟩ := h
  have len := Tree.length_toList g.sized
  have num : Atom.num (n - 1 + 1) = Atom.num n := by congr; omega
  -- what the index has, after the columns that differ are taken out and put in
  have indexed : ∀ (was : List Ob) (i : Nat) (c : Atom × Ob),
      (i = n - 1 → c.2 = x) →
      (i = n - 1 → ∀ j, j < was.length → s.index.Has (j + 1) (was[j]!).hash i) →
      (i ≠ n - 1 → ∀ j, j < c.2.items.length → s.index.Has (j + 1) (c.2.part (j + 1)).hash i) →
      ∀ j, j < c.2.items.length → (noted true (n - 1) 1 x.items was (noted false (n - 1) 1 was x.items s.index)).Has (j + 1) (c.2.part (j + 1)).hash i := by
    intro was i c h1 h2 h3 j hj
    simp only [noted_has, ite_true, Bool.false_eq_true, ite_false]
    by_cases e : i = n - 1
    · have cx := h1 e
      rw [cx] at hj ⊢
      have pj : x.part (j + 1) = x.items[j] := by simp [Ob.part, List.getD_eq_getElem?_getD, hj]
      by_cases d : Differs 1 x.items was (j + 1) (x.part (j + 1)).hash
      · exact .inr ⟨e, d⟩
      · left
        rw [differs_iff] at d
        have : ∃ y, was[j]? = some y ∧ x.items[j].den = y.den := by
          refine Classical.byContradiction fun nn => d ⟨x.items[j], List.getElem?_eq_getElem hj, by rw [pj], fun y hy e => nn ⟨y, hy, e⟩⟩
        obtain ⟨y, hy, ey⟩ := this
        obtain ⟨lt, ey'⟩ := List.getElem?_eq_some_iff.1 hy
        have he : (x.part (j + 1)).hash = y.hash := by rw [pj, Ob.hash_eq, Ob.hash_eq, ey]
        refine ⟨?_, fun ⟨_, d'⟩ => ?_⟩
        · have := h2 e j lt
          rw [getElem!_pos was j lt, ey'] at this
          rw [he]; exact this
        · rw [differs_iff] at d'
          obtain ⟨z, hz, -, d'⟩ := d'
          rw [hy] at hz
          obtain rfl : y = z := by simpa using hz
          exact d' _ (List.getElem?_eq_getElem hj) ey.symm
    · exact .inl ⟨h3 e j hj, fun ⟨a, _⟩ => e a⟩
  by_cases lt : n ≤ s.tree.size
  · -- the row at its place
    obtain ⟨a, b, c⟩ := Tree.set_eq g.sized (n - 1) x
    have ex : s.tree.toList[n - 1]? = some s.tree.toList[n - 1] := List.getElem?_eq_getElem (by omega)
    have r1 := (g.row p _ _ ex).1
    rw [num] at r1
    have c : ∀ j, (s.tree.set (n - 1) x).toList[j]? = if j = n - 1 then some (Atom.num n, x) else s.tree.toList[j]? := by
      intro j; rw [c, ex]; simp [r1]
    simp only [lt, ite_true, Tree.get?_eq g.sized, ex]
    refine ⟨⟨a, fun _ i c' h => ?_, fun _ i c' h => ?_, by simp⟩, .inl ⟨n - 1, _, by rw [ex, ← r1], c⟩⟩
    · simp only [c] at h
      split at h
      · rename_i e; simp at h; rw [← h, e, num]; exact ⟨rfl, rx⟩
      · exact g.row p i c' h
    · simp only [c] at h
      refine indexed _ i c' (fun e => ?_) (fun e j hj => ?_) (fun e => ?_)
      · rw [ite_eq_left e] at h; simp at h; rw [← h]
      · have := g.index p _ _ ex j hj
        rw [e, getElem!_pos _ j hj]
        simpa [Ob.part, List.getD_eq_getElem?_getD, hj] using this
      · rw [ite_eq_right e] at h; exact g.index p i c' h
  · -- a row behind the others
    obtain rfl : n = s.tree.size + 1 := by omega
    obtain ⟨a, b, c⟩ := Tree.push_eq g.sized (Atom.num (s.tree.size + 1)) x
    have ex : s.tree.toList[s.tree.size + 1 - 1]? = none := List.getElem?_eq_none (by omega)
    simp only [lt, ite_false, Tree.get?_eq g.sized, ex]
    have at' : ∀ (i : Nat) (c' : Atom × Ob), (s.tree.push (Atom.num (s.tree.size + 1)) x).toList[i]? = some c' →
        (i = s.tree.size ∧ c' = (Atom.num (s.tree.size + 1), x)) ∨ s.tree.toList[i]? = some c' := by
      intro i c' h
      rw [c, List.getElem?_append] at h
      split at h
      · exact .inr h
      · rw [List.getElem?_singleton] at h
        split at h
        · simp at h; exact .inl ⟨by omega, h.symm⟩
        · simp at h
    refine ⟨⟨a, fun _ i c' h => ?_, fun _ i c' h => ?_, by simp⟩, .inr ⟨fun y hy => ?_, c⟩⟩
    · rcases at' i c' h with ⟨rfl, rfl⟩ | h
      · exact ⟨rfl, rx⟩
      · exact g.row p i c' h
    · refine indexed [] i c' (fun e => ?_) (fun e j hj => by simp at hj) (fun e => ?_)
      · rcases at' i c' h with ⟨_, rfl⟩ | h
        · rfl
        · rw [e, ex] at h; simp at h
      · rcases at' i c' h with ⟨e', _⟩ | h
        · omega
        · exact g.index p i c' h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
      have := (g.row p i _ hi).1
      have lt := (List.getElem?_eq_some_iff.1 hi).1
      simp at this; omega

theorem stored_mem {L L' : List (Atom × Ob)} {k : Atom} {x : Ob} (h : Stored L k x L') (once : (L.map (·.1)).Nodup) (j : Atom) (y : Ob) :
    (j, y) ∈ L' ↔ if j = k then y = x else (j, y) ∈ L := by
  rcases h with ⟨i, z, h1, h2⟩ | ⟨h1, rfl⟩
  · have only : ∀ (i' : Nat) (z' : Ob), L[i']? = some (k, z') → i' = i := by
      intro i' z' h
      have := (List.getElem?_inj (l := L.map (·.1)) (i := i') (j := i) (by
        rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 h).1) once).1 (by simp [h, h1])
      exact this
    simp only [List.mem_iff_getElem?, h2]
    constructor
    · rintro ⟨i', h⟩
      split at h
      · simp at h; rw [ite_eq_left h.1.symm]; exact h.2.symm
      · rename_i ne
        split
        · rename_i e; subst e; exact absurd (only i' y h) ne
        · exact ⟨i', h⟩
    · split
      · rename_i e; rintro rfl; exact ⟨i, by simp [e]⟩
      · rename_i e
        rintro ⟨i', h⟩
        refine ⟨i', ?_⟩
        rw [ite_eq_right (fun e' => ?_)]
        · exact h
        · subst e'; rw [h1] at h; simp at h; exact e h.1.symm
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    split
    · rename_i e; subst e; simp [h1 y]
    · rename_i e; simp [e]

/-- **Fetch after store** (Backus, 13.3.4): what was stored under the name, and under any other name what was there. -/
theorem fetch_store {s : Store} (g : s.Good) (none k x j : Ob) : (s.store k x).fetch none j = if j.key = k.key then x else s.fetch none j := by
  obtain ⟨g', st⟩ := good_store g k x
  have mem := stored_mem st (names_once g)
  by_cases e : j.key = k.key
  · rw [ite_eq_left e]
    exact fetch_at g' ((mem j.key x).2 (by rw [ite_eq_left e]))
  · rw [ite_eq_right e]
    by_cases h : ∃ y, s.At j.key y
    · obtain ⟨y, h⟩ := h
      rw [fetch_at g h, fetch_at g' ((mem j.key y).2 (by rw [ite_eq_right e]; exact h))]
    · have h : ∀ y, ¬ s.At j.key y := fun y hy => h ⟨y, hy⟩
      rw [fetch_none g h, fetch_none g' fun y hy => h y (by have := (mem j.key y).1 hy; rwa [ite_eq_right e] at this)]

/-! ### Restriction -/

theorem agrees_iff (cs vs : List Ob) (x : Ob) : agrees cs vs x = true ↔ ∀ p ∈ cs.zip vs, (x.part p.1.number).den = p.2.den := by
  induction cs generalizing vs with
  | nil => simp [agrees]
  | cons c cs ih => cases vs with
    | nil => simp [agrees]
    | cons v vs => simp [agrees, ih, Ob.same_iff]

/-- Every row that agrees is under each of the columns that the index is asked for. -/
theorem noting_has {s : Store} (g : s.Good) (p : s.plain = true) {i : Nat} {c : Atom × Ob} (h : s.tree.toList[i]? = some c) (cs vs : List Ob)
    (a : agrees cs vs c.2 = true) : ∀ t ∈ s.noting cs vs, i ∈ t := by
  induction cs generalizing vs with
  | nil => simp [noting]
  | cons k cs ih => cases vs with
    | nil => simp [noting]
    | cons v vs =>
      simp only [agrees, Bool.and_eq_true, Ob.same_iff] at a
      simp only [noting]
      split
      · exact ih vs a.2
      · rename_i n
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or, Ob.isNil_iff] at n
          have lt : k.number - 1 < c.2.items.length := by
            refine Classical.byContradiction fun ge => n.2 ?_
            rw [← a.1, Ob.part]
            simp [n.1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ge)]
          have := g.index p i c h _ lt
          have e : k.number - 1 + 1 = k.number := by omega
          rw [e, Ob.hash_eq, a.1, ← Ob.hash_eq] at this
          exact this
        · exact ih vs a.2 t ht

theorem least_mem (t : Std.TreeSet Nat compare) (ts : List (Std.TreeSet Nat compare)) :
    ts.foldl (fun a b => if b.size < a.size then b else a) t ∈ t :: ts := by
  induction ts generalizing t with
  | nil => simp
  | cons b ts ih =>
    rw [List.foldl_cons]
    have := ih (if b.size < t.size then b else t)
    rcases List.mem_cons.1 this with h | h
    · rw [h]; split <;> simp
    · exact .tail _ (.tail _ h)

theorem range_of {α : Type} (L : List α) : L = (List.range L.length).filterMap fun i => L[i]? := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map, Function.comp_def, List.getElem?_cons_succ]
    exact congrArg _ ih

/-- **The restriction by the index is the restriction**: the cells whose rows agree, in their order. -/
theorem restrict_eq {s : Store} (g : s.Good) (cs vs : List Ob) :
    restrict cs vs s = (s.tree.toList.filter fun c => agrees cs vs c.2).map Ob.ofCell := by
  rw [restrict]
  refine congrArg (List.map Ob.ofCell) ?_
  split
  · rfl
  rename_i t ts h
  split at h
  case isFalse => simp at h
  rename_i p
  have mem := least_mem t ts
  rw [← h] at mem
  generalize ts.foldl (fun (a b : Std.TreeSet Nat) => if b.size < a.size then b else a) t = u at mem
  have get : s.tree.get? = fun i => s.tree.toList[i]? := funext (Tree.get?_eq g.sized)
  rw [get]
  have fm : ∀ is : List Nat, (is.filterMap fun i => s.tree.toList[i]?).filter (fun c => agrees cs vs c.2) =
      (is.filter fun i => (s.tree.toList[i]?).any fun c => agrees cs vs c.2).filterMap fun i => s.tree.toList[i]? := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih =>
      cases e : s.tree.toList[i]? with
      | none => simp [e, ih]
      | some c => by_cases a : agrees cs vs c.2 = true <;> simp [e, a, ih]
  conv => rhs; rw [range_of s.tree.toList]
  rw [fm, fm]
  congr 1
  -- both have the same places, each once and in order
  have o1 : u.toList.Pairwise (· < ·) := by
    exact Std.TreeSet.ordered_toList.imp fun h => Nat.compare_eq_lt.1 h
  have o2 : (List.range s.tree.toList.length).Pairwise (· < ·) := List.pairwise_lt_range
  have once : ∀ {l : List Nat}, l.Pairwise (· < ·) → l.Nodup := fun h => h.imp fun h => Nat.ne_of_lt h
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega) (o1.filter _) (o2.filter _) ?_
  rw [List.perm_ext_iff_of_nodup (once (o1.filter _)) (once (o2.filter _))]
  intro i
  rw [List.mem_filter, List.mem_filter, Std.TreeSet.mem_toList]
  refine and_congr_left fun a => ?_
  cases e : s.tree.toList[i]? with
  | none => rw [e] at a; simp at a
  | some c =>
    rw [e] at a
    simp only [Option.any_some] at a
    have := (List.getElem?_eq_some_iff.1 e).1
    simp only [List.mem_range, this, iff_true]
    exact noting_has g p e cs vs a u mem

end Cells
end Ast
