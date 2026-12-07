import LambdaHost.Core.Cost
/-
A UNIQUENESS CONSTRAINT AS A VERDICT, IN LINEAR APPLICATIONS. compileUC answers every violating pair, and so compares
every pair: (3 + 12k)N² applications (uc_cost). The verdict asks only whether there is one. Over the facts of the type
without repeats, the constraint holds exactly when their keys (the values at the spanned positions) number as many as
the facts do: a key two facts share is one key fewer. So

  compileUCv = eq ∘ [length ∘ dedup ∘ α key, length] ∘ dedup ∘ rows

where dedup is lambda's theta:dedup. compileUCv_correct says it answers T exactly when compileUC answers no pair;
ucv_cost says it takes 15 + 5|P| + N + (1 + 4k)M applications, M the distinct facts of the type, besides its two dedups
and its lengths. What a dedup takes is the host's: a host that registers theta:dedup hashes, in time linear in what it
is given; a host that does not evaluates lambda's own definition (lambda/base), a fold over theta:member up to 64
elements and a merge sort above that, whose applications count on top of these.
-/
namespace Core

theorem prim_dedup (xs : List Obj) : prim "dedup" (.q xs) = some (.q (dedupL xs)) := by simp [prim]
theorem prim_length (xs : List Obj) : prim "length" (.q xs) = some (.n xs.length) := by simp [prim]

/-! ## Rows without repeats -/

/-- A list without repeats, each element kept at its last occurrence: what dedupL does to rows and to atoms. -/
def ddS {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then ddS xs else x :: ddS xs

theorem mem_ddS {α : Type} [DecidableEq α] {a : α} : ∀ {L : List α}, a ∈ ddS L ↔ a ∈ L
  | [] => by simp [ddS]
  | x :: xs => by
    unfold ddS
    split
    · rename_i hx
      rw [mem_ddS]
      constructor
      · intro h; exact List.mem_cons_of_mem _ h
      · intro h
        rcases List.mem_cons.mp h with h | h
        · subst h; exact hx
        · exact h
    · simp [mem_ddS]

theorem nodup_ddS {α : Type} [DecidableEq α] : ∀ L : List α, (ddS L).Nodup
  | [] => by simp [ddS]
  | x :: xs => by
    unfold ddS
    split
    · exact nodup_ddS xs
    · rename_i hx
      exact List.nodup_cons.mpr ⟨fun h => hx (mem_ddS.mp h), nodup_ddS xs⟩

theorem length_ddS_le {α : Type} [DecidableEq α] : ∀ L : List α, (ddS L).length ≤ L.length
  | [] => by simp [ddS]
  | x :: xs => by
    have := length_ddS_le xs
    unfold ddS
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem any_beq_rows (x : List String) : ∀ L : List (List String),
    (L.map row).any (Obj.beq (row x)) = decide (x ∈ L)
  | [] => rfl
  | y :: L => by
    simp only [List.map_cons, List.any_cons, beq_rows, any_beq_rows x L, List.mem_cons]
    by_cases h : x = y <;> simp [h]

theorem dedupL_rows : ∀ L : List (List String), dedupL (L.map row) = (ddS L).map row
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, dedupL, any_beq_rows, ddS]
    by_cases h : x ∈ xs
    · simp [h, dedupL_rows xs]
    · simp [h, dedupL_rows xs]

/-! ## Keys number as many as facts exactly when no two facts share one -/

/-- f tells apart any two members of S. -/
def InjOn {α β : Type} (f : α → β) (S : List α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y

theorem injOn_ddS {α β : Type} [DecidableEq α] (f : α → β) (L : List α) : InjOn f (ddS L) ↔ InjOn f L := by
  simp only [InjOn, mem_ddS]

theorem ddS_map_length {α β : Type} [DecidableEq β] (f : α → β) : ∀ S : List α, S.Nodup →
    ((ddS (S.map f)).length = S.length ↔ InjOn f S)
  | [], _ => by simp [ddS, InjOn]
  | x :: xs, hn => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have ih := ddS_map_length f xs hxs
    simp only [List.map_cons, ddS]
    by_cases hm : f x ∈ xs.map f
    · simp only [hm, ↓reduceIte]
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      have hle := length_ddS_le (xs.map f)
      rw [List.length_map] at hle
      constructor
      · intro h; simp only [List.length_cons] at h; omega
      · intro hi
        have hyx : y = x := hi y (List.mem_cons_of_mem _ hy) x (by simp) hfy
        subst hyx
        exact absurd hy hx
    · simp only [hm, ↓reduceIte]
      simp only [List.length_cons, Nat.add_right_cancel_iff, ih]
      constructor
      · intro hi a ha b hb hab
        rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
        · rw [ha, hb]
        · rw [ha] at hab; exact absurd (List.mem_map.mpr ⟨b, hb, hab.symm⟩) hm
        · rw [hb] at hab; exact absurd (List.mem_map.mpr ⟨a, ha, hab⟩) hm
        · exact hi a ha b hb hab
      · intro hi a ha b hb hab
        exact hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab

/-! ## The key of a fact -/

/-- The values at the spanned positions (counted from 0). -/
def key (ks : List Nat) (x : List String) : List String := ks.map fun k => x[k]?.getD ""

/-- The form taking a fact's key. -/
def keyF : List Nat → Form
  | [] => .const (.q [])
  | k :: ks => .comp (.prim "apndl") (.pair (.sel (k + 1)) (keyF ks))

theorem keyF_correct (x : List String) : ∀ ks : List Nat, (∀ k ∈ ks, k < x.length) →
    evF (keyF ks) (row x) = some (row (key ks x))
  | [], _ => rfl
  | k :: ks, h => by
    have hk : k < x.length := h k (by simp)
    have ih := keyF_correct x ks (fun j hj => h j (by simp [hj]))
    simp only [row] at ih ⊢
    simp only [keyF, evF_comp, evF_pair, evF_sel, ih, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.bind_some, evF_prim, prim_apndl, key, List.map_cons,
      Option.getD_some]

theorem agree_key (ks : List Nat) (x y : List String) (hx : ∀ k ∈ ks, k < x.length) (hy : ∀ k ∈ ks, k < y.length) :
    (ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?) = true ↔ key ks x = key ks y := by
  simp only [key, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.map_inj_left]
  constructor
  · intro h k hk; rw [(h k hk).2]
  · intro h k hk
    have e := h k hk
    rw [List.getElem?_eq_getElem (hx k hk), List.getElem?_eq_getElem (hy k hk)] at e ⊢
    simp only [Option.getD_some] at e
    simp [e]

theorem ucSpec_isEmpty (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) :
    (ucSpec P ft ks).isEmpty = true ↔ InjOn (key ks) (ofType P ft) := by
  rw [List.isEmpty_iff, ucSpec, List.filter_eq_nil_iff]
  constructor
  · intro hn x hx y hy hk
    have hp := hn (x, y) (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)
    apply Classical.byContradiction
    intro hne
    apply hp
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨hne, (agree_key ks x y (h x hx) (h y hy)).mpr hk⟩
  · intro hi ⟨x, y⟩ hm hc
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    cases hab
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    exact hc.1 (hi _ ha _ hb ((agree_key ks _ _ (h _ ha) (h _ hb)).mp hc.2))

/-! ## The verdict -/

/-- The compiled uniqueness constraint as a verdict: T exactly when no two facts of the type share a key. -/
def compileUCv (ft : String) (ks : List Nat) : Form :=
  .comp (.comp (.prim "eq") (.pair (.comp (.prim "length") (.comp (.prim "dedup") (.alpha (keyF ks)))) (.prim "length")))
    (.comp (.prim "dedup") (rowsF ft))

theorem compileUCv_correct (P : List Fact) (ft : String) (ks : List Nat)
    (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) :
    evF (compileUCv ft ks) (popObj P) = some (tv (ucSpec P ft ks).isEmpty) := by
  have hm : ((ddS (ofType P ft)).map row).mapM (evF (keyF ks)) =
      some (((ddS (ofType P ft)).map row).map fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?))) := by
    apply mapM_some
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    rw [keyF_correct x ks (h x (mem_ddS.mp hx))]
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  have hrow : (((ddS (ofType P ft)).map row).map fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?))) =
      ((ddS (ofType P ft)).map (key ks)).map row := by
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  rw [compileUCv, evF_comp, evF_comp, rows_correct, Option.bind_some, evF_prim, prim_dedup, dedupL_rows,
    Option.bind_some, evF_comp, evF_pair, evF_comp, evF_comp, evF_alpha, hm, hrow, Option.map_some, Option.bind_some,
    evF_prim, prim_dedup, dedupL_rows, Option.bind_some, evF_prim, prim_length, Option.bind_some, evF_prim, prim_length,
    Option.bind_some, Option.bind_some, evF_prim, prim_eq]
  congr 2
  simp only [List.length_map, Obj.beq]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, ddS_map_length _ _ (nodup_ddS _), injOn_ddS, ucSpec_isEmpty P ft ks h]

/-! ## Its count -/

theorem keyF_cost (x : List String) : ∀ ks : List Nat, (∀ k ∈ ks, k < x.length) →
    evC (keyF ks) (row x) = some (row (key ks x), 1 + 4 * ks.length)
  | [], _ => rfl
  | k :: ks, h => by
    have hk : k < x.length := h k (by simp)
    have ih := keyF_cost x ks (fun j hj => h j (by simp [hj]))
    simp only [row] at ih ⊢
    simp only [keyF, evC_comp, evC_pair, evC_sel, ih, Nat.add_sub_cancel, List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.bind_some, evC_prim, prim_apndl, key, List.map_cons,
      Option.getD_some, List.length_cons]
    congr 2
    omega

/-- The verdict takes 15 + 5|P| + N + (1 + 4k)M applications, N the facts of its type and M those without repeats,
besides what its two registered dedups and its lengths take on a host. -/
theorem ucv_cost (P : List Fact) (ft : String) (ks : List Nat) (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) :
    (evC (compileUCv ft ks) (popObj P)).map Prod.snd = some (15 + 5 * P.length + (ofType P ft).length +
      (1 + 4 * ks.length) * (ddS (ofType P ft)).length) := by
  have ha : sumC (evC (keyF ks)) ((ddS (ofType P ft)).map row) =
      some (((ddS (ofType P ft)).map row).map (fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?))),
        (1 + 4 * ks.length) * ((ddS (ofType P ft)).map row).length) := by
    apply sumC_const
    intro o ho
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    rw [keyF_cost x ks (h x (mem_ddS.mp hx))]
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  rw [compileUCv, evC_comp, evC_comp, rows_cost, Option.bind_some]
  simp only [evC_prim, prim_dedup, dedupL_rows, Option.map_some, Option.bind_some, evC_comp, evC_pair, evC_alpha, ha,
    prim_length]
  simp only [prim_eq, Option.map_some, List.length_map]
  congr 1
  omega

end Core
