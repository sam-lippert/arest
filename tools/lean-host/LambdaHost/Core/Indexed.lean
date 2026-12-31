import Std.Data.HashMap
import Std.Data.HashSet
/-
A LIST ASKED BY A KEY. A definition that looks through a list for each member of another reads as what it means, and
takes the product of their lengths. The compiler asks an index formed once: the members under each key (byKey), the
first value of each name (byFirst), the place of each member (placesFrom), and the members seen (eraseDupsH). Each answers what the search answers, so the
fast form of such a definition is the definition (`@[csimp]`).
-/
namespace Core
variable {α κ β : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]

/-- The members of a list under their keys, each key's in the order of the list. -/
def byKey (key : α → κ) (xs : List α) : Std.HashMap κ (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) ∅

theorem byKey_get (key : α → κ) (xs : List α) (k : κ) : (byKey key xs).getD k [] = xs.filter (key · == k) := by
  induction xs with
  | nil => simp [byKey]
  | cons x xs ih =>
    have step : byKey key (x :: xs) = (byKey key xs).insert (key x) (x :: (byKey key xs).getD (key x) []) := rfl
    rw [step, Std.HashMap.getD_insert]
    by_cases h : key x == k
    · have he : key x = k := by simpa using h
      simp only [h, ↓reduceIte, List.filter_cons]
      rw [he, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      exact ih

/-- Whether some member under a key passes a test is asked of that key's alone. -/
theorem byKey_any (key : α → κ) (xs : List α) (k : κ) (p : α → Bool) :
    ((byKey key xs).getD k []).any p = xs.any fun x => key x == k && p x := by
  rw [byKey_get, List.any_filter]

theorem byKey_all (key : α → κ) (xs : List α) (k : κ) (p : α → Bool) :
    ((byKey key xs).getD k []).all p = xs.all fun x => key x != k || p x := by
  rw [byKey_get, List.all_filter]
  congr 1

/-- A member is looked for among those of its own key. -/
theorem byKey_contains [BEq α] [LawfulBEq α] (key : α → κ) (xs : List α) (x : α) :
    ((byKey key xs).getD (key x) []).contains x = xs.contains x := by
  rw [byKey_get, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
  simp

/-- The value that a list of pairs gives a name first. -/
def byFirst (xs : List (κ × β)) : Std.HashMap κ β := xs.foldr (fun p m => m.insert p.1 p.2) ∅

theorem byFirst_get (xs : List (κ × β)) (k : κ) : (byFirst xs)[k]? = xs.lookup k := by
  induction xs with
  | nil => simp [byFirst]
  | cons p xs ih =>
    have step : byFirst (p :: xs) = (byFirst xs).insert p.1 p.2 := rfl
    rw [step, Std.HashMap.getElem?_insert, ih, List.lookup_cons]
    by_cases h : p.1 == k
    · have he : p.1 = k := by simpa using h
      simp [he]
    · have h' : (k == p.1) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun e => h (by simp [e])
      simp [h, h']

omit [LawfulBEq κ] [BEq κ] [Hashable κ] in
/-- The first of the members that have each name, where some have one. -/
def byName (name : α → Option String) (xs : List α) : Std.HashMap String α :=
  xs.foldr (fun x m => match name x with | some n => m.insert n x | none => m) ∅

omit [LawfulBEq κ] [BEq κ] [Hashable κ] in
theorem byName_get (name : α → Option String) (xs : List α) (k : String) :
    (byName name xs)[k]? = xs.find? fun x => name x == some k := by
  unfold byName
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, List.find?_cons]
    cases h : name x with
    | none => simp only [ih]; rfl
    | some n =>
      simp only [Std.HashMap.getElem?_insert, ih]
      by_cases hn : n == k
      · have : (some n == some k) = true := by simpa using hn
        simp [hn, this]
      · have : (some n == some k) = false := by simpa using hn
        simp [hn, this]

omit [Hashable κ] in
/-- Whether a list has a member with a key is whether the keys have it. -/
theorem contains_map (key : α → κ) (xs : List α) (k : κ) : (xs.map key).contains k = xs.any (key · == k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.contains_cons, List.any_cons, ih, Bool.beq_comm]

/-- The first place of each member of a list, counted from k. -/
def placesFrom (xs : List κ) (k : Nat) : Std.HashMap κ Nat := (xs.zipIdx k).foldr (fun p m => m.insert p.1 p.2) ∅

theorem placesFrom_get (xs : List κ) (k : Nat) (x : κ) :
    (placesFrom xs k)[x]? = if x ∈ xs then some (xs.idxOf x + k) else none := by
  induction xs generalizing k with
  | nil => simp [placesFrom]
  | cons y xs ih =>
    have step : placesFrom (y :: xs) k = (placesFrom xs (k + 1)).insert y k := by
      simp only [placesFrom, List.zipIdx_cons, List.foldr_cons]
    rw [step, Std.HashMap.getElem?_insert, ih, List.idxOf_cons]
    by_cases h : y == x
    · have he : y = x := by simpa using h
      simp [he]
    · have hn : ¬x = y := fun e => h (by simp [e])
      by_cases hm : x ∈ xs
      · simp [h, hm]; omega
      · simp [h, hm, hn]

/-- The place of a member, and the length of the list for what is none. -/
theorem placesFrom_idxOf (xs : List κ) (x : κ) : (placesFrom xs 0).getD x xs.length = xs.idxOf x := by
  rw [Std.HashMap.getD_eq_getD_getElem?, placesFrom_get]
  split
  · simp
  · rename_i h; simp [List.idxOf_eq_length h]

/-! ## The repeats of a list -/

omit [BEq κ] [LawfulBEq κ] [Hashable κ]

/-- The members of xs, each at its first place, in one pass asking a hash set of those kept (eraseDupsH_eq). -/
def eraseDupsH {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (fun (acc : Std.HashSet α × Array α) x =>
    if acc.1.contains x then acc else (acc.1.insert x, acc.2.push x)) ({}, #[])).2.toList

theorem eraseDupsH_loop {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) (acc : Std.HashSet α × Array α)
    (hacc : ∀ y, acc.1.contains y = true ↔ y ∈ acc.2.toList) :
    (xs.foldl (fun (acc : Std.HashSet α × Array α) x =>
      if acc.1.contains x then acc else (acc.1.insert x, acc.2.push x)) acc).2.toList =
      List.eraseDupsBy.loop (· == ·) xs acc.2.toList.reverse := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    have hany : (acc.2.toList.reverse.any fun b => x == b) = acc.1.contains x := by
      apply Bool.eq_iff_iff.mpr
      rw [hacc x, List.any_eq_true]
      simp only [List.mem_reverse, beq_iff_eq]
      exact ⟨fun ⟨b, hb, e⟩ => by subst e; exact hb, fun h => ⟨x, h, rfl⟩⟩
    simp only [List.foldl_cons, List.eraseDupsBy.loop, hany]
    cases hx : acc.1.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      · simp [Array.toList_push, List.reverse_append]
      · intro y
        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hacc y, Array.toList_push,
          List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim (fun e => Or.inr e.symm) Or.inl, fun h => h.elim Or.inr (fun e => Or.inl e.symm)⟩
    · simp only [↓reduceIte]
      exact ih acc hacc

theorem eraseDupsH_eq {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (xs : List α) : eraseDupsH xs = xs.eraseDups := by
  simp only [eraseDupsH, List.eraseDups, List.eraseDupsBy]
  rw [eraseDupsH_loop xs ({}, #[]) (by simp)]
  rfl

/-- mergeSort, the halves sorted side by side down to a depth. -/
def sortBeside {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | d + 1, a :: b :: xs =>
    let halves := (a :: b :: xs).splitAt ((xs.length + 3) / 2)
    let first := Task.spawn fun _ => sortBeside le d halves.1
    List.merge first.get (sortBeside le d halves.2) le
  | _, xs => xs.mergeSort le

theorem sortBeside_eq {α : Type} (le : α → α → Bool) : ∀ (d : Nat) (xs : List α), sortBeside le d xs = xs.mergeSort le
  | 0, xs => by rw [sortBeside]; simp
  | d + 1, [] => by rw [sortBeside]; simp
  | d + 1, [a] => by rw [sortBeside]; simp
  | d + 1, a :: b :: xs => by
    rw [sortBeside, List.mergeSort]
    simp only [List.splitAt_eq, sortBeside_eq le d, List.MergeSort.Internal.splitInTwo_fst,
      List.MergeSort.Internal.splitInTwo_snd, List.length_cons]
    rfl

end Core
