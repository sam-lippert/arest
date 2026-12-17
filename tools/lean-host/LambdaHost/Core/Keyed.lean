import LambdaHost.Core.DedupSort
/-
WHAT KEYED LOOKUP FINDS. theta:keyed sorts each row with its first's text by text, stably (isort), and theta:at_key
asks the sorted pairs for a key's text by halving (Core.FP: keyedP, atKeyP, hasKeyP). The pairs whose text is before
the key's are a prefix of the sorted pairs (prefix_lt), so stepping down the powers of two up to their count from 0
counts that prefix (below_pows): each step keeps the count reached at most the prefix's length and that length below
the count plus the step (below_range). From there the pairs whose text is the key's run on to the first that is not,
and no pair after it has the key's text (run_drop, has_drop). A stable sort keeps the pairs of one text in their order
(isort_filter), and a text names one object (DS.vt_inj), so the run is the rows whose first is the key, in their order,
and the key has a row exactly where one of them does (keyed_find).
-/
namespace Core
namespace Keyed

/-! ## Texts in order -/

theorem le_iff (s t : String) : (compare s t != .gt) = true ↔ s ≤ t := by
  rw [← Std.LawfulOrderOrd.isLE_compare]; cases compare s t <;> simp [Ordering.isLE]

theorem lt_iff (s t : String) : (compare s t == .lt) = true ↔ ¬ t ≤ s := by
  rw [← Std.LawfulOrderOrd.isGE_compare]; cases compare s t <;> simp [Ordering.isGE]

/-- The order of keyed pairs by text, as le answers on their texts. -/
def leE (a b : String × Obj) : Bool := compare a.1 b.1 != .gt

/-- A keyed pair as the object theta:keyed answers. -/
def enc (e : String × Obj) : Obj := .q [.a e.1, e.2]

theorem leK_enc (a b : String × Obj) : leK (enc a) (enc b) = leE a b := rfl

/-- Whether a pair's text is before t: theta:below's test. -/
def ltT (t : String) (e : String × Obj) : Bool := compare e.1 t == .lt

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

/-! ## The pairs before a text are a prefix, and halving counts it -/

/-- The count of pairs whose text is before t. -/
abbrev cnt (t : String) (s : List (String × Obj)) : Nat := (s.takeWhile (ltT t)).length

theorem cnt_le (t : String) (s : List (String × Obj)) : cnt t s ≤ s.length :=
  (List.takeWhile_prefix _).length_le

/-- A pair stands before the count exactly where its text is before t. -/
theorem prefix_lt (t : String) (d : String × Obj) :
    ∀ s : List (String × Obj), Sorted s → ∀ i, i < s.length → (ltT t (s.getD i d) = true ↔ i < cnt t s)
  | [], _, i, hi => by simp at hi
  | x :: s, hs, i, hi => by
    have ih := prefix_lt t d s hs.of_cons
    cases hx : ltT t x
    · have hc : cnt t (x :: s) = 0 := by simp [cnt, hx]
      rw [hc]
      cases i with
      | zero => simp [hx]
      | succ j =>
        simp only [List.getD_cons_succ, Nat.not_lt_zero, iff_false, Bool.not_eq_true]
        have hj : j < s.length := by simp at hi; omega
        have hm : s.getD j d ∈ s := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        have hle := List.rel_of_pairwise_cons hs hm
        rw [ltT, Bool.eq_false_iff]
        intro h
        rw [lt_iff] at h
        have hx' : ¬ ltT t x = true := by rw [hx]; simp
        rw [ltT, lt_iff, Classical.not_not] at hx'
        rw [leE, le_iff] at hle
        exact h (Std.le_trans hx' hle)
    · have hc : cnt t (x :: s) = cnt t s + 1 := by simp [cnt, hx]
      rw [hc]
      cases i with
      | zero => simp [hx]
      | succ j =>
        simp only [List.getD_cons_succ]
        have hj : j < s.length := by simp at hi; omega
        rw [ih j hj]
        omega

/-- theta:below's loop on the powers 2^j, ..., 1 from pos counts the prefix, where pos is at most its length and that
length is below pos + 2^(j+1). -/
theorem below_range (t : String) (s : List (String × Obj)) (hs : Sorted s) :
    ∀ j pos, pos ≤ cnt t s → cnt t s < pos + 2 ^ (j + 1) →
      belowL t s ((List.range (j + 1)).reverse.map (2 ^ ·)) pos = cnt t s := by
  have hcl := cnt_le t s
  have step : ∀ (p pos : Nat), 0 < p →
      ((pos + p ≤ s.length ∧ (compare (s.getD (pos + p - 1) ("", .n 0)).1 t == .lt) = true) ↔ pos + p ≤ cnt t s) := by
    intro p pos hp
    constructor
    · rintro ⟨hn, hl⟩
      have := (prefix_lt t ("", .n 0) s hs (pos + p - 1) (by omega)).mp hl
      omega
    · intro hc
      exact ⟨by omega, (prefix_lt t ("", .n 0) s hs (pos + p - 1) (by omega)).mpr (by omega)⟩
  intro j
  induction j with
  | zero =>
    intro pos h1 h2
    simp only [Nat.zero_add, List.range_one, List.reverse_singleton, List.map_cons, List.map_nil, Nat.pow_zero,
      belowL]
    by_cases hc : pos + 1 ≤ cnt t s
    · rw [ite_eq_left ((step 1 pos (by omega)).mpr hc)]; omega
    · rw [ite_eq_right (fun h => hc ((step 1 pos (by omega)).mp h))]; omega
  | succ j ih =>
    intro pos h1 h2
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, belowL]
    have hp : 0 < 2 ^ (j + 1) := Nat.two_pow_pos _
    have h2' : cnt t s < pos + 2 ^ (j + 1) + 2 ^ (j + 1) := by rw [Nat.pow_succ] at h2; omega
    by_cases hc : pos + 2 ^ (j + 1) ≤ cnt t s
    · rw [ite_eq_left ((step _ pos hp).mpr hc)]
      exact ih _ hc (by omega)
    · rw [ite_eq_right (fun h => hc ((step _ pos hp).mp h))]
      exact ih _ h1 (by omega)

/-- theta:below over the powers up to the count of pairs: the count of pairs before t. -/
theorem below_pows (t : String) (s : List (String × Obj)) (hs : Sorted s) :
    belowL t s (powsL s.length) 0 = cnt t s := by
  have hcl := cnt_le t s
  unfold powsL
  split
  · rename_i h0; simp only [belowL]; omega
  · rename_i h0
    exact below_range t s hs _ 0 (Nat.zero_le _) (by have := @Nat.lt_log2_self s.length; omega)

/-! ## From the count on, the run of pairs whose text is t -/

theorem run_ge (t : String) : ∀ l : List (String × Obj), Sorted l → (∀ e ∈ l, t ≤ e.1) →
    runL t l = (l.filter fun e => e.1 == t).map (·.2)
  | [], _, _ => rfl
  | y :: l, hs, hge => by
    by_cases hy : y.1 = t
    · rw [runL, ite_eq_left hy, List.filter_cons, ite_eq_left (by simp [hy]), List.map_cons,
        run_ge t l hs.of_cons (fun e he => hge e (List.mem_cons_of_mem _ he))]
    · rw [runL, ite_eq_right hy, List.filter_cons, ite_eq_right (by simp [hy])]
      have : l.filter (fun e => e.1 == t) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he h
        have hle := List.rel_of_pairwise_cons hs he
        rw [leE, le_iff] at hle
        have het : e.1 = t := by simpa using h
        exact hy (Std.le_antisymm (het ▸ hle) (hge y (List.mem_cons_self ..)))
      rw [this]; rfl

theorem run_drop (t : String) : ∀ s : List (String × Obj), Sorted s →
    runL t (s.drop (cnt t s)) = (s.filter fun e => e.1 == t).map (·.2)
  | [], _ => rfl
  | x :: s, hs => by
    cases hx : ltT t x
    · have hc : cnt t (x :: s) = 0 := by simp [cnt, hx]
      rw [hc, List.drop_zero]
      have hx' : t ≤ x.1 := by
        have h : ¬ ltT t x = true := by rw [hx]; simp
        rw [ltT, lt_iff, Classical.not_not] at h; exact h
      refine run_ge t _ hs ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hx'
      · have hle := List.rel_of_pairwise_cons hs he
        rw [leE, le_iff] at hle
        exact Std.le_trans hx' hle
    · have hc : cnt t (x :: s) = cnt t s + 1 := by simp [cnt, hx]
      rw [hc, List.drop_succ_cons, run_drop t s hs.of_cons, List.filter_cons]
      have : (x.1 == t) = false := by
        rw [ltT, lt_iff] at hx
        simp only [beq_eq_false_iff_ne]
        intro h; exact hx (by rw [h]; exact Std.le_refl _)
      rw [ite_eq_right (by simp [this])]

theorem has_drop (t : String) : ∀ s : List (String × Obj), Sorted s →
    (((s.drop (cnt t s)).head?.map fun e => e.1 == t).getD false) = s.any fun e => e.1 == t
  | [], _ => rfl
  | x :: s, hs => by
    cases hx : ltT t x
    · have hc : cnt t (x :: s) = 0 := by simp [cnt, hx]
      rw [hc, List.drop_zero]
      have hx' : t ≤ x.1 := by
        have h : ¬ ltT t x = true := by rw [hx]; simp
        rw [ltT, lt_iff, Classical.not_not] at h; exact h
      simp only [List.head?_cons, Option.map_some, Option.getD_some, List.any_cons]
      by_cases hxt : x.1 = t
      · simp [hxt]
      · have hn : (s.any fun e => e.1 == t) = false := by
          rw [List.any_eq_false]
          intro e he h
          have hle := List.rel_of_pairwise_cons hs he
          rw [leE, le_iff] at hle
          have het : e.1 = t := by simpa using h
          exact hxt (Std.le_antisymm (het ▸ hle) hx')
        simp [hn]
    · have hc : cnt t (x :: s) = cnt t s + 1 := by simp [cnt, hx]
      rw [hc, List.drop_succ_cons, has_drop t s hs.of_cons, List.any_cons]
      have : (x.1 == t) = false := by
        rw [ltT, lt_iff] at hx
        simp only [beq_eq_false_iff_ne]
        intro h; exact hx (by rw [h]; exact Std.le_refl _)
      rw [this, Bool.false_or]

/-! ## Keyed lookup finds the rows whose first is the key -/

/-- A row's first. -/
def headO : Obj → Obj
  | .q (k :: _) => k
  | o => o

theorem pows_bound (n : Nat) (hn : n < 2 ^ 62) : ∀ p ∈ powsL n, 0 < p ∧ p < 2 ^ 62 := by
  intro p hp
  unfold powsL at hp
  split at hp
  · simp at hp
  · rename_i h0
    simp only [List.mem_map, List.mem_reverse, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    refine ⟨Nat.two_pow_pos _, ?_⟩
    have h1 : 2 ^ i ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := Nat.log2_self_le h0
    omega

theorem mapM_natOf (ps : List Nat) : (ps.map Obj.n).mapM natOf = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

theorem mapM_pairOf (es : List (String × Obj)) : (es.map enc).mapM pairOf = some es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

/-- theta:keyed on rows that each have a first, fewer than 2^62: at_key answers the rows whose first is the key, in
their order, and has_key whether there is one. -/
theorem keyed_find (rows : List Obj) (hk : ∀ r ∈ rows, ∃ k rest, r = .q (k :: rest)) (hn : rows.length < 2 ^ 62) :
    ∃ ix, keyedP (.q [.n 1, .q rows]) = some ix ∧
      ∀ k, atKeyP (.q [k, ix]) = some (.q (rows.filter fun r => Obj.beq (headO r) k)) ∧
        hasKeyP (.q [k, ix]) = some (tv (rows.any fun r => Obj.beq (headO r) k)) := by
  let ents := rows.map fun r => (DS.vt (headO r), r)
  have hm : rows.mapM keyEntry = some (ents.map enc) := by
    have : ∀ rs : List Obj, (∀ r ∈ rs, ∃ k rest, r = .q (k :: rest)) →
        rs.mapM keyEntry = some ((rs.map fun r => (DS.vt (headO r), r)).map enc) := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro h
        obtain ⟨k, rest, rfl⟩ := h r (List.mem_cons_self ..)
        rw [List.mapM_cons, ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
        rfl
    exact this rows hk
  let srt := DS.isort leE ents
  have hsrt : DS.isort leK (ents.map enc) = srt.map enc := DS.isort_map enc leK_enc ents
  have hlen : srt.length = rows.length := by
    rw [(DS.isort_perm ents).length_eq]; simp [ents]
  refine ⟨.q [.q ((powsL rows.length).map .n), .q (srt.map enc)], ?_, ?_⟩
  · simp only [keyedP, hn, ↓reduceIte, hm, Option.map_some, hsrt]
  · intro k
    have hin : keyedIn (.q [k, .q [.q ((powsL rows.length).map .n), .q (srt.map enc)]]) =
        some (DS.vt k, srt, powsL rows.length) := by
      have h3 : ((powsL rows.length).all fun p => 0 < p && p < 2 ^ 62) = true := by
        rw [List.all_eq_true]
        intro p hp
        have := pows_bound _ hn p hp
        simp [this.1, this.2]
      simp only [keyedIn, mapM_natOf, mapM_pairOf, hlen, hn, h3, and_self, ↓reduceIte]
    have hs := isort_sorted ents
    have hP : ∀ a b : String × Obj, (a.1 == DS.vt k) = true → (b.1 == DS.vt k) = true → leE a b = true := by
      intro a b ha hb
      rw [leE, le_iff, eq_of_beq ha, eq_of_beq hb]
      exact Std.le_refl _
    have hf : srt.filter (fun e => e.1 == DS.vt k) = ents.filter (fun e => e.1 == DS.vt k) :=
      isort_filter leE (fun e => e.1 == DS.vt k) hP ents
    have hbeq : ∀ r : Obj, (DS.vt (headO r) == DS.vt k) = Obj.beq (headO r) k := fun r => (DS.beq_vt _ _).symm
    have hrows : (ents.filter fun e => e.1 == DS.vt k).map (·.2) = rows.filter fun r => Obj.beq (headO r) k := by
      simp only [ents, List.filter_map, List.map_map]
      have : ((·.2) ∘ fun r : Obj => (DS.vt (headO r), r)) = id := rfl
      rw [this, List.map_id]
      apply List.filter_congr
      intro r _
      simp [hbeq]
    refine ⟨?_, ?_⟩
    · simp only [atKeyP, hin, Option.map_some]
      rw [← hlen, below_pows _ _ hs, run_drop _ _ hs, hf, hrows]
    · simp only [hasKeyP, hin, Option.map_some]
      rw [← hlen, below_pows _ _ hs, has_drop _ _ hs]
      have hperm : (srt.any fun e => e.1 == DS.vt k) = (ents.any fun e => e.1 == DS.vt k) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact ⟨fun ⟨e, he, h⟩ => ⟨e, (DS.isort_perm ents).mem_iff.mp he, h⟩,
          fun ⟨e, he, h⟩ => ⟨e, (DS.isort_perm ents).mem_iff.mpr he, h⟩⟩
      rw [hperm]
      simp [ents, List.any_map, Function.comp_def, hbeq]

end Keyed
end Core
