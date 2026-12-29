import LambdaHost.Core.DedupSort
/-
WHAT KEYED LOOKUP FINDS. theta:keyed sorts each row with its first's text by text, stably (isort), and cuts what is
sorted into the runs of one text (groupsL), each text with its rows. A stable sort keeps the pairs of one text in their
order (isort_filter), so a text's run holds its rows in their order (groups_rows), and the runs have each text once, in
order (groups_strict). The function theta:keyed answers asks the first text of the later half of the runs: where that is
no later than the text looked up, no run of the earlier half has it, and where it is, no run of the later half does. So
the function answers the text's rows (look_tree). A text names one object (DS.vt_inj), so theta:at_key answers the rows
whose first is the key, in their order, and theta:has_key whether there is one (keyed_find).
-/
namespace Core
namespace Keyed

/-! ## Texts in order -/

theorem le_iff (s t : String) : (compare s t != .gt) = true ↔ s ≤ t := by
  rw [← Std.LawfulOrderOrd.isLE_compare]; cases compare s t <;> simp [Ordering.isLE]

/-- Sorted by text. -/
abbrev Sorted (s : List (String × Obj)) : Prop := s.Pairwise fun x y => leE x y = true

theorem leE_tot (a b : String × Obj) (h : leE a b = false) : leE b a = true := by
  have h' : ¬ a.1 ≤ b.1 := fun h'' => by rw [leE, (le_iff _ _).mpr h''] at h; cases h
  rw [leE, le_iff]
  rcases Std.le_total (a := a.1) (b := b.1) with h₁ | h₁
  · exact absurd h₁ h'
  · exact h₁

theorem leE_trans (a b c : String × Obj) (h₁ : leE a b = true) (h₂ : leE b c = true) : leE a c = true := by
  rw [leE, le_iff] at h₁ h₂ ⊢
  exact Std.le_trans h₁ h₂

theorem isort_sorted (l : List (String × Obj)) : Sorted (DS.isort leE l) :=
  DS.isort_sorted leE_tot leE_trans l

/-! ## A table keyed as the compiler runs it

The insertion sort asks each member of all before it, and a table of an app's pages has ten thousand rows. A stable
merge sort answers the same list (mergeSort_isort), so the compiler keys by that (`@[csimp]` keyedP_eq_keyedPFast). -/

theorem ins_between {β : Type} {le : β → β → Bool} {a : β} {r : List β} (h : ∀ y ∈ r, le a y = true) :
    ∀ l : List β, (∀ b ∈ l, (!le a b) = true) → DS.ins le a (l ++ r) = l ++ a :: r
  | [], _ => match r, h with
    | [], _ => rfl
    | y :: r, h => by simp [DS.ins, h y]
  | b :: l, hl => by
    have hb := hl b List.mem_cons_self
    simp only [Bool.not_eq_true'] at hb
    simp only [List.cons_append, DS.ins, hb, Bool.false_eq_true, ↓reduceIte]
    rw [ins_between h l fun x hx => hl x (List.mem_cons_of_mem _ hx)]

theorem mergeSort_isort {β : Type} {le : β → β → Bool} (tot : ∀ a b, le a b = false → le b a = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ l : List β, l.mergeSort le = DS.isort le l
  | [] => by simp [DS.isort]
  | a :: l => by
    have tot' : ∀ a b, (le a b || le b a) = true := fun a b => by
      cases h : le a b
      · simp [tot a b h]
      · simp
    obtain ⟨l₁, l₂, h, h', hb⟩ := List.mergeSort_cons trans tot' a l
    have sorted := List.pairwise_mergeSort trans tot' (a :: l)
    rw [h] at sorted
    rw [h, DS.isort, ← mergeSort_isort tot trans l, h', ins_between _ l₁ hb]
    exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1

/-- keyedP with its rows sorted by merging. -/
def keyedPFast : Obj → Option Obj
  | .q [.n 1, .q rows] =>
    if rows.length < 2 ^ 62 then (rows.mapM keyEnt).map fun es => treeO (groupsL (es.mergeSort leE)) else none
  | _ => none

@[csimp] theorem keyedP_eq_keyedPFast : @keyedP = @keyedPFast := by
  funext x
  unfold keyedP keyedPFast
  simp only [mergeSort_isort leE_tot leE_trans]
  split
  · rfl
  · rename_i other
    split
    · exact (other _ rfl).elim
    · rfl

/-! ## A stable sort keeps the members of one class in their order -/

theorem ins_filter {β : Type} (le : β → β → Bool) (P : β → Bool) (a : β)
    (hP : P a = true → ∀ b, P b = true → le a b = true) :
    ∀ l : List β, (DS.ins le a l).filter P = if P a then a :: l.filter P else l.filter P
  | [] => by cases hPa : P a <;> simp [DS.ins, hPa]
  | b :: l => by
    have ih := ins_filter le P a hP l
    unfold DS.ins
    split
    · cases hPa : P a <;> simp [List.filter_cons, hPa]
    · rename_i hab
      cases hPa : P a
      · simp only [hPa, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        rw [List.filter_cons, ih, List.filter_cons]
      · simp only [hPa, ↓reduceIte] at ih ⊢
        have hPb : P b = false := by
          cases hb : P b
          · rfl
          · exact absurd (hP hPa b hb) hab
        rw [List.filter_cons, hPb, ih, List.filter_cons, hPb]
        simp

theorem isort_filter {β : Type} (le : β → β → Bool) (P : β → Bool)
    (hP : ∀ a b, P a = true → P b = true → le a b = true) :
    ∀ l : List β, (DS.isort le l).filter P = l.filter P
  | [] => rfl
  | a :: l => by
    rw [DS.isort, ins_filter le P a (fun ha b hb => hP a b ha hb), isort_filter le P hP l, List.filter_cons]

/-! ## The runs of sorted pairs: each text with its rows, the texts in order -/

/-- The rows of a text among texts with their rows. -/
def rowsAt (t : String) (gs : List (String × List Obj)) : List Obj := (gs.filter (·.1 == t)).flatMap (·.2)

theorem rowsAt_append (t : String) (A B : List (String × List Obj)) : rowsAt t (A ++ B) = rowsAt t A ++ rowsAt t B := by
  simp [rowsAt]

theorem rowsAt_none (t : String) (A : List (String × List Obj)) (h : ∀ g ∈ A, g.1 ≠ t) : rowsAt t A = [] := by
  have : A.filter (·.1 == t) = [] := by
    rw [List.filter_eq_nil_iff]; intro g hg; simpa using h g hg
  rw [rowsAt, this]; rfl

/-- A list that is not empty has a first run, which starts with its first member. -/
theorem runsL_cons {β : Type} (same : β → β → Bool) : ∀ (x : β) (l : List β),
    ∃ r rs, DS.runsL same (x :: l) = (x :: r) :: rs
  | x, [] => ⟨[], [], rfl⟩
  | x, y :: l => by
    obtain ⟨r, rs, h⟩ := runsL_cons same y l
    rw [DS.runsL, h]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- The rows of a text in the runs are its pairs' rows. -/
theorem groups_rows (t : String) : ∀ es : List (String × Obj),
    rowsAt t (groupsL es) = (es.filter fun e => e.1 == t).map (·.2)
  | [] => rfl
  | [x] => by by_cases h : x.1 = t <;> simp [groupsL, DS.runsL, rowsAt, leafOf, h]
  | x :: y :: l => by
    have ih := groups_rows t (y :: l)
    obtain ⟨r, rs, h⟩ := runsL_cons sameE y l
    simp only [groupsL, h, List.map_cons, leafOf] at ih
    by_cases hs : sameE x y = true
    · have hxy : x.1 = y.1 := by simpa [sameE] using hs
      simp only [groupsL, DS.runsL, h, hs, ite_true, DS.consR, List.map_cons, leafOf]
      rw [List.filter_cons]
      by_cases ht : y.1 = t
      · simp only [rowsAt, List.filter_cons, ht, hxy, beq_self_eq_true, ite_true, List.flatMap_cons,
          List.cons_append, List.map_cons, List.cons.injEq, true_and] at ih ⊢
        exact ih
      · have ht' : (y.1 == t) = false := by simpa using ht
        simp only [rowsAt, List.filter_cons, ht', hxy, Bool.false_eq_true, ite_false] at ih ⊢
        exact ih
    · simp only [groupsL, DS.runsL, h, hs, Bool.false_eq_true, ite_false, List.map_cons, leafOf]
      rw [show ∀ (g : String × List Obj) gs, g :: gs = [g] ++ gs from fun _ _ => rfl, rowsAt_append, ih]
      by_cases ht : x.1 = t <;> simp [rowsAt, ht, List.filter_cons]

/-- Each text once, in order. -/
abbrev Strict (gs : List (String × List Obj)) : Prop := gs.Pairwise fun a b => ¬ b.1 ≤ a.1

theorem groups_mem : ∀ es : List (String × Obj), ∀ g ∈ groupsL es, ∃ e ∈ es, g.1 = e.1
  | [], g, hg => by simp [groupsL, DS.runsL] at hg
  | [x], g, hg => by
    simp only [groupsL, DS.runsL, List.map_cons, List.map_nil, List.mem_singleton] at hg
    exact ⟨x, by simp, by rw [hg]; rfl⟩
  | x :: y :: l, g, hg => by
    have ih := groups_mem (y :: l)
    obtain ⟨r, rs, h⟩ := runsL_cons sameE y l
    simp only [groupsL, h, List.map_cons, List.mem_cons] at ih
    by_cases hs : sameE x y = true
    · simp only [groupsL, DS.runsL, h, hs, ite_true, DS.consR, List.map_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨x, by simp, rfl⟩
      · obtain ⟨e, he, h'⟩ := ih g (Or.inr hg)
        exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons.mpr he), h'⟩
    · simp only [groupsL, DS.runsL, h, hs, Bool.false_eq_true, ite_false, List.map_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨x, by simp, rfl⟩
      · obtain ⟨e, he, h'⟩ := ih g hg
        exact ⟨e, List.mem_cons_of_mem _ (List.mem_cons.mpr he), h'⟩

/-- Sorted pairs' runs have each text once, in order. -/
theorem groups_strict : ∀ es : List (String × Obj), Sorted es → Strict (groupsL es)
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ _
  | x :: y :: l, hs => by
    have ih := groups_strict (y :: l) hs.of_cons
    have hm := groups_mem (y :: l)
    have hxy : x.1 ≤ y.1 := (le_iff _ _).mp (List.rel_of_pairwise_cons hs (List.mem_cons_self ..))
    have hle : ∀ e ∈ y :: l, y.1 ≤ e.1 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Std.le_refl _
      · exact (le_iff _ _).mp (List.rel_of_pairwise_cons hs.of_cons he)
    obtain ⟨r, rs, h⟩ := runsL_cons sameE y l
    simp only [groupsL, h, List.map_cons] at ih hm
    by_cases hsm : sameE x y = true
    · have hxy' : x.1 = y.1 := by simpa [sameE] using hsm
      simp only [groupsL, DS.runsL, h, hsm, ite_true, DS.consR, List.map_cons]
      rw [Strict, List.pairwise_cons] at ih ⊢
      exact ⟨fun g hg => by simpa [leafOf, hxy'] using ih.1 g hg, ih.2⟩
    · have hne : x.1 ≠ y.1 := by simpa [sameE] using hsm
      simp only [groupsL, DS.runsL, h, hsm, Bool.false_eq_true, ite_false, List.map_cons]
      rw [Strict, List.pairwise_cons]
      refine ⟨fun g hg hgx => ?_, ih⟩
      obtain ⟨e, he, heq⟩ := hm g hg
      have h1 : y.1 ≤ x.1 := Std.le_trans (hle e he) (heq ▸ hgx)
      exact hne (Std.le_antisymm hxy h1)

/-! ## The function of the leaves answers a text's rows -/

theorem lookO_leaf (t : String) (g : String × List Obj) :
    lookO t (leafO g) = some (.q (if g.1 = t then g.2 else [])) := by
  simp [leafO, lookO]

theorem lookO_node (t k : String) (r l : Obj) :
    lookO t (nodeO k r l) = if compare k t != .gt then lookO t r else lookO t l := by
  simp [nodeO, lookO]

/-- The function of texts in order, applied to a text, answers its rows. -/
theorem look_tree (t : String) (gs : List (String × List Obj)) (hs : Strict gs) :
    lookO t (treeO gs) = some (.q (rowsAt t gs)) := by
  induction hn : gs.length using Nat.strongRecOn generalizing gs with
  | ind n ih =>
  match gs, hs, hn with
  | [], _, _ => simp [treeO, lookO, rowsAt]
  | [g], _, _ =>
    rw [treeO, lookO_leaf]
    by_cases h : g.1 = t <;> simp [rowsAt, h]
  | g :: g' :: r, hs, hn =>
    rw [treeO, lookO_node]
    generalize hl : g :: g' :: r = l at hs hn ⊢
    have hlen : l.length = r.length + 2 := by rw [← hl]; simp
    generalize hh : (r.length + 2) / 2 = h
    have hh1 : 1 ≤ h := by omega
    have hh2 : h < l.length := by omega
    have hsplit : l.take h ++ l.drop h = l := List.take_append_drop h l
    rw [Strict, ← hsplit, List.pairwise_append] at hs
    obtain ⟨hsA, hsB, hAB⟩ := hs
    have hd : l.drop h = l[h] :: l.drop (h + 1) := List.drop_eq_getElem_cons hh2
    have hget : l.getD h ("", []) = l[h] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh2, Option.getD_some]
    have ihA := ih _ (by simp; omega) (l.take h) hsA rfl
    have ihB := ih _ (by simp; omega) (l.drop h) hsB rfl
    rw [hget, ihA, ihB]
    have hr : rowsAt t l = rowsAt t (l.take h) ++ rowsAt t (l.drop h) := by rw [← rowsAt_append, hsplit]
    by_cases hc : (compare l[h].1 t != .gt) = true
    · have hk : l[h].1 ≤ t := (le_iff _ _).mp hc
      rw [ite_eq_left hc, hr, rowsAt_none t (l.take h) fun g hg he =>
        hAB g hg l[h] (by rw [hd]; exact List.mem_cons_self ..) (he ▸ hk), List.nil_append]
    · have hk : ¬ l[h].1 ≤ t := fun h' => hc ((le_iff _ _).mpr h')
      rw [ite_eq_right hc, hr, rowsAt_none t (l.drop h) fun g hg he => ?_, List.append_nil]
      rw [hd] at hg hsB
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hk (he ▸ Std.le_refl _)
      · have h1 := List.rel_of_pairwise_cons hsB hg
        rw [he] at h1
        rcases Std.le_total (a := l[h].1) (b := t) with h2 | h2
        · exact hk h2
        · exact h1 h2

/-! ## Keyed lookup finds the rows whose first is the key -/

/-- A row's first. -/
def headO : Obj → Obj
  | .q (k :: _) => k
  | o => o

/-- theta:keyed on rows that each have a first, fewer than 2^62: at_key answers the rows whose first is the key, in
their order, and has_key whether there is one. -/
theorem keyed_find (rows : List Obj) (hk : ∀ r ∈ rows, ∃ k rest, r = .q (k :: rest)) (hn : rows.length < 2 ^ 62) :
    ∃ ix, keyedP (.q [.n 1, .q rows]) = some ix ∧
      ∀ k, atKeyP (.q [k, ix]) = some (.q (rows.filter fun r => Obj.beq (headO r) k)) ∧
        hasKeyP (.q [k, ix]) = some (tv (rows.any fun r => Obj.beq (headO r) k)) := by
  let ents := rows.map fun r => (DS.vt (headO r), r)
  have hm : rows.mapM keyEnt = some ents := by
    have : ∀ rs : List Obj, (∀ r ∈ rs, ∃ k rest, r = .q (k :: rest)) →
        rs.mapM keyEnt = some (rs.map fun r => (DS.vt (headO r), r)) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro h
        obtain ⟨k, rest, rfl⟩ := h r (List.mem_cons_self ..)
        rw [List.mapM_cons, ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
        rfl
    exact this rows hk
  refine ⟨treeO (groupsL (DS.isort leE ents)), by simp only [keyedP, hn, ↓reduceIte, hm, Option.map_some], fun k => ?_⟩
  have hP : ∀ a b : String × Obj, (a.1 == DS.vt k) = true → (b.1 == DS.vt k) = true → leE a b = true := by
    intro a b ha hb
    rw [leE, le_iff, eq_of_beq ha, eq_of_beq hb]
    exact Std.le_refl _
  have hrows : (ents.filter fun e => e.1 == DS.vt k).map (·.2) = rows.filter fun r => Obj.beq (headO r) k := by
    have hbeq : ∀ r : Obj, (DS.vt (headO r) == DS.vt k) = Obj.beq (headO r) k := fun r => (DS.beq_vt _ _).symm
    simp only [ents, List.filter_map, List.map_map]
    have : ((·.2) ∘ fun r : Obj => (DS.vt (headO r), r)) = id := rfl
    rw [this, List.map_id]
    apply List.filter_congr
    intro r _
    simp [hbeq]
  have hat : atKeyP (.q [k, treeO (groupsL (DS.isort leE ents))]) =
      some (.q (rows.filter fun r => Obj.beq (headO r) k)) := by
    rw [atKeyP, look_tree _ _ (groups_strict _ (isort_sorted ents)), groups_rows,
      isort_filter leE (fun e => e.1 == DS.vt k) hP ents, hrows]
  refine ⟨hat, ?_⟩
  rw [hasKeyP, hat, Option.bind_some, someO]
  congr 2
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

end Keyed
end Core
