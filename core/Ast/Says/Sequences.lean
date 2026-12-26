import Ast.Says.Objects
/-! What the functions over sequences give, each of the few that a host has of its own among them. -/
namespace Ast

namespace Sq
variable {α β γ : Type}
@[simp] theorem each_eq (f : α → β) (xs : List α) : each f xs = xs.map f := rfl
@[simp] theorem fold_eq (f : β → α → β) (b : β) (xs : List α) : fold f b xs = xs.foldl f b := by simp [fold, insert]
@[simp] theorem keep_eq (p : α → Bool) (xs : List α) : keep p xs = xs.filter p := by
  simp only [keep, insert]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih, List.filter_cons]
@[simp] theorem pick_eq (f : α → Option β) (xs : List α) : pick f xs = xs.filterMap f := by
  simp only [pick, insert]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih, List.filterMap_cons]; cases f x <;> rfl
@[simp] theorem gather_eq (f : α → List β) (xs : List α) : gather f xs = xs.flatMap f := by simp [gather, flat, List.flatMap]
@[simp] theorem any_eq (p : α → Bool) (xs : List α) : any p xs = xs.any p := by
  simp only [any, keep_eq]; induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih]
@[simp] theorem all_eq (p : α → Bool) (xs : List α) : all p xs = xs.all p := by
  simp only [all, keep_eq]; induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih]
@[simp] theorem zip_eq (xs : List α) (ys : List β) : zip xs ys = xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp [zip]
  | cons x xs ih => cases ys <;> simp [zip, ih]
theorem countFrom_eq (i : Nat) (xs : List α) : countFrom i xs = (xs.zipIdx i).map fun (x, j) => (j, x) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [countFrom, ih]
@[simp] theorem fill_eq (k : Nat) (x : α) : fill k x = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fill, ih, List.replicate_succ]
theorem mem_numbered {xs : List α} {i : Nat} {x : α} : (i, x) ∈ numbered xs ↔ i ≠ 0 ∧ xs[i - 1]? = some x := by
  simp only [numbered, countFrom_eq, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨y, j, h, rfl, rfl⟩
    have := List.mem_zipIdx_iff_le_and_getElem?_sub.1 h
    exact ⟨by have := this.1; omega, this.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨x, i, by rw [List.mk_mem_zipIdx_iff_le_and_getElem?_sub]; exact ⟨by omega, h'⟩, rfl, rfl⟩
end Sq

theorem member_iff (x : Ob) (xs : List Ob) : member x xs = true ↔ ∃ y ∈ xs, y.den = x.den := by
  simp only [member, Sq.any_eq, List.any_eq_true, Ob.beq_iff]
  exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩⟩

/-! ### What hashes and what is kept once -/

mutual
def Obj.hash : Obj → UInt64
  | .atom s => Hashable.hash s
  | .seq xs => Obj.hashes xs 7
def Obj.hashes : List Obj → UInt64 → UInt64
  | [], h => h
  | x :: xs, h => Obj.hashes xs (mixHash h x.hash)
end

mutual
theorem Ob.hash_eq : ∀ x : Ob, x.hash = x.den.hash
  | .num n => by simp [Ob.hash, Ob.den, Obj.hash]
  | .text s => by simp [Ob.hash, Ob.den, Obj.hash]
  | .list xs => by simp [Ob.hash, Ob.den, Obj.hash, Ob.hashes_eq xs]
  | .cells ⟨t, _, _, _⟩ => by
    have h := Ob.hashTree_eq t []
    simp only [Obj.hashes] at h
    simp [Ob.hash, Ob.den, Obj.hash, h]
theorem Ob.hashes_eq : ∀ (xs : List Ob) (h : UInt64), Ob.hashes xs h = Obj.hashes (dens xs) h
  | [], h => by simp [Ob.hashes, dens, Obj.hashes]
  | x :: xs, h => by simp [Ob.hashes, dens, Obj.hashes, Ob.hash_eq x, Ob.hashes_eq xs]
theorem Ob.hashTree_eq : ∀ (t : Tree Ob) (out : List Obj) (h : UInt64), Obj.hashes (denTree t out) h = Obj.hashes out (Ob.hashTree t h)
  | .leaf, out, h => by simp [Ob.hashTree, denTree]
  | .node n l k x r, out, h => by
    rw [denTree, Ob.hashTree_eq l, Obj.hashes, Ob.hashTree_eq r, Ob.hashTree]
    simp [Obj.hash, Obj.hashes, Ob.hash_eq x]
end

/-- What was seen is under what it hashes to. -/
structure Seen (seen : Std.TreeMap UInt64 (List Ob)) (before : List Ob) : Prop where
  all : ∀ (k : UInt64) y, y ∈ seen[k]?.getD [] → y ∈ before
  each : ∀ y ∈ before, y ∈ seen[y.hash]?.getD []
theorem Seen.add {seen : Std.TreeMap UInt64 (List Ob)} {before : List Ob} (s : Seen seen before) (x : Ob) :
    Seen (seen.insert x.hash (x :: seen[x.hash]?.getD [])) (x :: before) := by
  constructor
  · intro k y hy
    rw [Std.TreeMap.getElem?_insert] at hy
    split at hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .head _
      · exact .tail _ (s.all _ _ hy)
    · exact .tail _ (s.all _ _ hy)
  · intro y hy
    rw [Std.TreeMap.getElem?_insert]
    rcases List.mem_cons.1 hy with rfl | hy
    · simp
    · split
      · rename_i e
        have e := Std.LawfulEqCmp.eq_of_compare e
        refine .tail _ ?_
        rw [e]; exact s.each y hy
      · exact s.each y hy
/-- What was seen is just what hashes to where something of before is that is the same. -/
theorem Seen.any {seen : Std.TreeMap UInt64 (List Ob)} {before : List Ob} (s : Seen seen before) (x : Ob) :
    (seen[x.hash]?.getD []).any (Ob.same x) = true ↔ ∃ y ∈ before, y.den = x.den := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, e⟩; exact ⟨y, s.all _ _ hy, ((Ob.same_iff _ _).1 e).symm⟩
  · rintro ⟨y, hy, e⟩
    refine ⟨y, ?_, (Ob.same_iff _ _).2 e.symm⟩
    have := s.each y hy
    rwa [Ob.hash_eq, e, ← Ob.hash_eq] at this

theorem onceFrom_spec (xs : List Ob) (seen : Std.TreeMap UInt64 (List Ob)) (before : List Ob)
    (h : ∀ (k : UInt64) y, y ∈ seen[k]?.getD [] → y ∈ before) (h' : ∀ y ∈ before, y ∈ seen[y.hash]?.getD []) :
    (∀ x ∈ onceFrom seen xs, x ∈ xs ∧ ∀ y ∈ before, y.den ≠ x.den) ∧
    (∀ x ∈ xs, (∃ y ∈ before, y.den = x.den) ∨ ∃ y ∈ onceFrom seen xs, y.den = x.den) ∧
    ((onceFrom seen xs).map Ob.den).Nodup := by
  have s : Seen seen before := ⟨h, h'⟩
  clear h h'
  induction xs generalizing seen before with
  | nil => simp [onceFrom]
  | cons x xs ih =>
    rw [onceFrom]
    split
    · rename_i was
      obtain ⟨y, hy, e⟩ := (s.any x).1 was
      obtain ⟨h1, h2, h3⟩ := ih seen before s
      refine ⟨fun z hz => ⟨.tail _ (h1 z hz).1, (h1 z hz).2⟩, ?_, h3⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact .inl ⟨y, hy, e⟩
      · exact h2 z hz
    · rename_i new
      have fresh : ∀ y ∈ before, y.den ≠ x.den := fun y hy e => new ((s.any x).2 ⟨y, hy, e⟩)
      obtain ⟨h1, h2, h3⟩ := ih _ _ (s.add x)
      refine ⟨?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨.head _, fresh⟩
        · exact ⟨.tail _ (h1 z hz).1, fun y hy => (h1 z hz).2 y (.tail _ hy)⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact .inr ⟨z, .head _, rfl⟩
        · rcases h2 z hz with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
          · rcases List.mem_cons.1 hy with rfl | hy
            · exact .inr ⟨y, .head _, e⟩
            · exact .inl ⟨y, hy, e⟩
          · exact .inr ⟨y, .tail _ hy, e⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, h3⟩
        intro hx
        obtain ⟨z, hz, e⟩ := List.mem_map.1 hx
        exact (h1 z hz).2 x (.head _) e.symm

theorem mem_of_distinct {x : Ob} {xs : List Ob} (h : x ∈ distinct xs) : x ∈ xs :=
  ((onceFrom_spec xs {} [] (by simp) (by simp)).1 x h).1
theorem distinct_has {x : Ob} {xs : List Ob} (h : x ∈ xs) : ∃ y ∈ distinct xs, y.den = x.den :=
  ((onceFrom_spec xs {} [] (by simp) (by simp)).2.1 x h).resolve_left (by simp)
theorem distinct_once (xs : List Ob) : ((distinct xs).map Ob.den).Nodup :=
  (onceFrom_spec xs {} [] (by simp) (by simp)).2.2

theorem Sq.drop_eq {α : Type} (n : Nat) (xs : List α) : Sq.drop n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [Sq.drop]
  | succ n ih => cases xs <;> simp [Sq.drop, ih]
theorem onceFrom_cut (xs ys : List Ob) (seen : Std.TreeMap UInt64 (List Ob)) (before : List Ob) (s : Seen seen before) :
    ∃ rest, onceFrom seen (xs ++ ys) = onceFrom seen xs ++ rest ∧ (∀ z ∈ rest, z ∈ ys ∧ (∀ y ∈ before, y.den ≠ z.den) ∧ ∀ x ∈ xs, x.den ≠ z.den) ∧
      ∀ y ∈ ys, (∃ b ∈ before, b.den = y.den) ∨ (∃ x ∈ xs, x.den = y.den) ∨ ∃ z ∈ rest, z.den = y.den := by
  induction xs generalizing seen before with
  | nil =>
    obtain ⟨h1, h2, -⟩ := onceFrom_spec ys seen before s.all s.each
    exact ⟨_, by simp [onceFrom], fun z hz => ⟨(h1 z hz).1, (h1 z hz).2, by simp⟩, fun y hy => (h2 y hy).imp_right .inr⟩
  | cons x xs ih =>
    rw [List.cons_append, onceFrom, onceFrom]
    split
    · rename_i was
      obtain ⟨b, hb, e⟩ := (s.any x).1 was
      obtain ⟨rest, h1, h2, h3⟩ := ih seen before s
      refine ⟨rest, h1, fun z hz => ⟨(h2 z hz).1, (h2 z hz).2.1, ?_⟩, fun y hy => ?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨fun k => (h2 z hz).2.1 b hb (e.trans k), (h2 z hz).2.2⟩
      · rcases h3 y hy with h | ⟨x', hx, e⟩ | h
        · exact .inl h
        · exact .inr (.inl ⟨x', .tail _ hx, e⟩)
        · exact .inr (.inr h)
    · obtain ⟨rest, h1, h2, h3⟩ := ih _ _ (s.add x)
      refine ⟨rest, by simp only [h1, List.cons_append], fun z hz => ⟨(h2 z hz).1, fun y hy => (h2 z hz).2.1 y (.tail _ hy), ?_⟩, fun y hy => ?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨(h2 z hz).2.1 x (.head _), (h2 z hz).2.2⟩
      · rcases h3 y hy with ⟨b, hb, e⟩ | ⟨x', hx, e⟩ | h
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact .inr (.inl ⟨b, .head _, e⟩)
          · exact .inl ⟨b, hb, e⟩
        · exact .inr (.inl ⟨x', .tail _ hx, e⟩)
        · exact .inr (.inr h)

theorem fewer_spec (xs ys : List Ob) : (∀ z ∈ fewer xs ys, z ∈ ys ∧ ∀ x ∈ xs, x.den ≠ z.den) ∧
    ∀ y ∈ ys, (∃ x ∈ xs, x.den = y.den) ∨ ∃ z ∈ fewer xs ys, z.den = y.den := by
  obtain ⟨rest, h1, h2, h3⟩ := onceFrom_cut xs ys {} [] ⟨by simp, by simp⟩
  have e : fewer xs ys = rest := by
    unfold fewer
    rw [Sq.drop_eq, distinct, distinct, h1, List.drop_left]
  rw [e]
  exact ⟨fun z hz => ⟨(h2 z hz).1, (h2 z hz).2.2⟩, fun y hy => (h3 y hy).resolve_left (by simp)⟩
theorem mem_fewer {xs ys : List Ob} {z : Ob} (h : z ∈ fewer xs ys) : z ∈ ys ∧ ∀ x ∈ xs, x.den ≠ z.den := (fewer_spec xs ys).1 z h
theorem fewer_has {xs ys : List Ob} {y : Ob} (h : y ∈ ys) (n : ∀ x ∈ xs, x.den ≠ y.den) : ∃ z ∈ fewer xs ys, z.den = y.den :=
  ((fewer_spec xs ys).2 y h).resolve_left fun ⟨x, hx, e⟩ => n x hx e
theorem fewer_nil {xs ys : List Ob} (h : fewer xs ys = []) {y : Ob} (hy : y ∈ ys) : ∃ x ∈ xs, x.den = y.den :=
  ((fewer_spec xs ys).2 y hy).resolve_right (by simp [h])

end Ast
