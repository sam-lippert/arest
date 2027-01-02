import LambdaHost.Core.AppNames

/-! # That a compile orders the rules of an app as its changes ask

The levels of a schema's rules are decided before it is taken (stratB), and its joins are read with what they say first
(JoinsWF). So the rules of every app stand as the proof of a change has them. -/
namespace Core.Change
open Reach

theorem levels_shape (R : List Join.JRule) : ∃ f : String → Nat, levels R = (ruleHeads R).map fun h => (h, f h) := by
  have go : ∀ (n : Nat) (m : List (String × Nat)), (∃ f : String → Nat, m = (ruleHeads R).map fun h => (h, f h)) →
      ∃ f : String → Nat, lvRounds R n m = (ruleHeads R).map fun h => (h, f h) := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro m h
      unfold lvRounds
      split
      · exact h
      · exact ih _ ⟨_, rfl⟩
  exact go _ _ ⟨_, rfl⟩

theorem ofList_same (f : String → Nat) (k : String) : ∀ H : List String,
    (Std.HashMap.ofList (H.map fun h => (h, f h))).getD k 0 = if k ∈ H then f k else 0 := by
  have go : ∀ (H : List String) (m : Std.HashMap String Nat), (m.insertMany (H.map fun h => (h, f h))).getD k 0 = if k ∈ H then f k else m.getD k 0 := by
    intro H
    induction H with
    | nil => intro m; simp
    | cons h H ih =>
      intro m
      rw [List.map_cons, Std.HashMap.insertMany_cons, ih, Std.HashMap.getD_insert]
      by_cases e : k = h
      · subst e; simp
      · have e' : ¬ h = k := fun c => e c.symm
        simp [e, e']
  intro H
  rw [Std.HashMap.ofList_eq_insertMany_empty, go H]
  simp

/-- A compile looks a level up where its proof reads it. -/
theorem level_of (D : Source) (k : String) : D.level k = lvOf (levels D.S.lv) k + 2 := by
  obtain ⟨f, e⟩ := levels_shape D.S.lv
  show (Std.HashMap.ofList (levels D.S.lv)).getD k 0 + 2 = _
  rw [e, ofList_same, lvOf_map]

theorem folds_mem {D : Source} : ∀ p ∈ D.folds, p.1 ∈ D.S.aggs := by
  have go : ∀ (l : List Agg.ARule) (s : Std.HashMap String Nat × Array (Agg.ARule × Nat)), (∀ q ∈ s.2, q.1 ∈ D.S.aggs) → (∀ x ∈ l, x ∈ D.S.aggs) →
      ∀ q ∈ (l.foldl (fun (counts, (out : Array (Agg.ARule × Nat))) a =>
        let i := counts.getD a.head 0
        (counts.insert a.head (i + 1), out.push (a, i))) s).2, q.1 ∈ D.S.aggs := by
    intro l
    induction l with
    | nil => exact fun _ h _ => h
    | cons a l ih =>
      intro s hs hl
      refine ih _ (fun q hq => ?_) fun x hx => hl x (List.mem_cons_of_mem _ hx)
      rcases Array.mem_push.mp hq with hq | rfl
      · exact hs q hq
      · exact hl a List.mem_cons_self
  exact fun p hp => go D.S.aggs _ (fun q hq => absurd hq (Array.not_mem_empty q)) (fun _ h => h) p (Array.mem_toList_iff.mp hp)

/-- Aggregates of one head have places of their own. -/
theorem folds_apart {D : Source} : (D.folds.map fun p => (p.1.head, p.2)).Nodup := by
  have go : ∀ (l : List Agg.ARule) (s : Std.HashMap String Nat × Array (Agg.ARule × Nat)),
      (s.2.toList.map fun p => (p.1.head, p.2)).Nodup ∧ (∀ q ∈ s.2, q.2 < s.1.getD q.1.head 0) →
      ((l.foldl (fun (counts, (out : Array (Agg.ARule × Nat))) a =>
        let i := counts.getD a.head 0
        (counts.insert a.head (i + 1), out.push (a, i))) s).2.toList.map fun p => (p.1.head, p.2)).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ h => h.1
    | cons a l ih =>
      intro s ⟨nd, lt⟩
      refine ih _ ⟨?_, fun q hq => ?_⟩
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨nd, by simp, fun x hx y hy e => ?_⟩
        rw [List.mem_singleton.mp hy] at e
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have := lt q (Array.mem_toList_iff.mp hq)
        simp only [Prod.mk.injEq] at e
        rw [e.1, e.2] at this
        exact Nat.lt_irrefl _ this
      · simp only [Std.HashMap.getD_insert]
        rcases Array.mem_push.mp hq with hq | rfl
        · have := lt q hq
          split
          · rename_i e; rw [beq_iff_eq] at e; rw [e]; omega
          · exact this
        · simp
  exact go D.S.aggs _ ⟨List.nodup_nil, fun q hq => absurd hq (Array.not_mem_empty q)⟩

/-- A text with a space and a number after it is read back. -/
theorem spaced_number {a b : String} {m n : Nat} (h : a ++ " " ++ toString m = b ++ " " ++ toString n) : a = b ∧ m = n := by
  have e := congrArg (fun s : String => s.toList.reverse) h
  simp only [String.toList_append, List.reverse_append] at e
  have digits : ∀ k : Nat, ∀ c ∈ (toString k).toList.reverse, c ≠ ' ' := by
    intro k c hc e
    subst e
    have : (toString k).toList = Nat.toDigits 10 k := Nat.toList_repr ..
    rw [List.mem_reverse, this] at hc
    have := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
    exact absurd this (by decide)
  have cut : ∀ (x y u v : List Char), (∀ c ∈ x, c ≠ ' ') → (∀ c ∈ y, c ≠ ' ') → x ++ (' ' :: u) = y ++ (' ' :: v) → x = y ∧ u = v := by
    intro x
    induction x with
    | nil =>
      intro y u v _ hy e
      cases y with
      | nil => simpa using e
      | cons c y => exact absurd (List.cons.inj e).1.symm (hy c List.mem_cons_self)
    | cons c x ih =>
      intro y u v hx hy e
      cases y with
      | nil => exact absurd (List.cons.inj e).1 (hx c List.mem_cons_self)
      | cons d y =>
        obtain ⟨e1, e2⟩ := List.cons.inj e
        obtain ⟨a, b⟩ := ih y u v (fun c hc => hx c (List.mem_cons_of_mem _ hc)) (fun c hc => hy c (List.mem_cons_of_mem _ hc)) e2
        exact ⟨by rw [e1, a], b⟩
  have sp : (" " : String).toList.reverse = [' '] := by decide
  rw [sp] at e
  obtain ⟨h1, h2⟩ := cut _ _ _ _ (digits m) (digits n) e
  refine ⟨String.toList_inj.mp (List.reverse_inj.mp h2), ?_⟩
  have t : toString m = toString n := String.toList_inj.mp (List.reverse_inj.mp h1)
  have back : ∀ k : Nat, Nat.ofDigitChars 10 (toString k).toList 0 = k := fun k => by
    rw [show (toString k).toList = Nat.toDigits 10 k from Nat.toList_repr ..]
    exact Nat.ofDigitChars_toDigits (by decide : 1 < 10) (Nat.le_refl 10)
  rw [← back m, ← back n, t]

/-- **The rules of a schema that a compile takes stand as a change asks**: stratified, each join with what it says first, and
each aggregate one that binds what it folds and that answers the same over any order of its values. -/
theorem Source.ordered_of {D : Source} (hs : Stratified D.S.lv) (hr : ∀ r ∈ D.S.rules, Join.saidFirst r.legs = r.legs)
    (ha : ∀ a ∈ D.S.aggs, Join.saidFirst a.jr.legs = a.jr.legs ∧ Join.Safe { a.jr with legs := saidOf a.jr } ∧ a.Sym) : D.Ordered where
  rules r hr l hl h := by
    have hm : l.ft ∈ ruleHeads D.S.lv := by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨r, hr, e⟩ := List.mem_map.mp h; exact e ▸ head_lv.mpr (.inl ⟨r, hr, rfl⟩)
      · obtain ⟨p, hp, e⟩ := List.mem_map.mp h; exact e ▸ head_lv.mpr (.inr ⟨p.1, folds_mem p hp, rfl⟩)
    have := hs r (rule_lv hr) l hl
    rw [legLv_of_mem hm] at this
    rw [level_of, level_of]; omega
  folds p hp l hl h := by
    have hm : l.ft ∈ ruleHeads D.S.lv := by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨r, hr, e⟩ := List.mem_map.mp h; exact e ▸ head_lv.mpr (.inl ⟨r, hr, rfl⟩)
      · obtain ⟨p, hp, e⟩ := List.mem_map.mp h; exact e ▸ head_lv.mpr (.inr ⟨p.1, folds_mem p hp, rfl⟩)
    have := hs p.1.stand (stand_lv (folds_mem p hp)) { l with neg := true } (List.mem_map.mpr ⟨l, hl, rfl⟩)
    rw [legLv_of_mem (l := { l with neg := true }) hm] at this
    have : lvOf (Core.levels D.S.lv) l.ft + 1 ≤ lvOf (Core.levels D.S.lv) p.1.head := by simpa [Agg.ARule.stand] using this
    rw [level_of, level_of]; omega
  named := by
    have := folds_apart (D := D)
    unfold List.Nodup at this ⊢
    rw [List.pairwise_map] at this ⊢
    refine this.imp fun {p q} ne e => ne ?_
    have e : "fold " ++ p.1.head ++ " " ++ toString p.2 = "fold " ++ q.1.head ++ " " ++ toString q.2 := e
    obtain ⟨a, b⟩ := spaced_number e
    rw [String.append_right_inj] at a
    rw [a, b]
  first := ⟨hr, fun p hp => (ha _ (folds_mem p hp)).1⟩
  safe p hp := (ha _ (folds_mem p hp)).2.1
  sym p hp := (ha _ (folds_mem p hp)).2.2

end Core.Change
