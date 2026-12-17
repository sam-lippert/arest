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

At any arity. A fact that misses a spanned position cannot offend the constraint, so the verdict at any arity (ucVF)
first keeps the facts of the type that hold every position it spans (holdF: those longer than the greatest), and is
compileUCv over them: ucVF_correct says it answers T exactly when no two facts agree on every spanned position, of any
population, whatever the arities of its facts; ucVF_cost says the keeping adds 5N applications where a position is
spanned. ucViolF is compileUC over the same facts: ucViolF_correct says it answers exactly the violations, of any
population, and ucViolF_cost what it takes.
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

/-- The verdict over the rows a form answers, the form counting c: 12 + c + (1 + 4k)M applications, M the rows without
repeats, besides its dedups and its lengths. -/
theorem rowsVerdict_cost (X : Form) (x : Obj) (rs : List (List String)) (c : Nat) (ks : List Nat)
    (hX : evC X x = some (.q (rs.map row), c)) (h : ∀ r ∈ rs, ∀ k ∈ ks, k < r.length) :
    (evC (.comp (.comp (.prim "eq") (.pair (.comp (.prim "length") (.comp (.prim "dedup") (.alpha (keyF ks))))
      (.prim "length"))) (.comp (.prim "dedup") X)) x).map Prod.snd =
        some (12 + c + (1 + 4 * ks.length) * (ddS rs).length) := by
  have ha : sumC (evC (keyF ks)) ((ddS rs).map row) =
      some (((ddS rs).map row).map (fun o => row (key ks (o.seq?.getD [] |>.filterMap Obj.atom?))),
        (1 + 4 * ks.length) * ((ddS rs).map row).length) := by
    apply sumC_const
    intro o ho
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
    rw [keyF_cost y ks (h y (mem_ddS.mp hy))]
    simp [row, Obj.seq?, Function.comp_def, Obj.atom?]
  rw [evC_comp, evC_comp, hX, Option.bind_some]
  simp only [evC_prim, prim_dedup, dedupL_rows, Option.map_some, Option.bind_some, evC_comp, evC_pair, evC_alpha, ha,
    prim_length]
  simp only [prim_eq, Option.map_some, List.length_map]
  congr 1
  omega

/-- The verdict takes 15 + 5|P| + N + (1 + 4k)M applications, N the facts of its type and M those without repeats,
besides what its two registered dedups and its lengths take on a host. -/
theorem ucv_cost (P : List Fact) (ft : String) (ks : List Nat) (h : ∀ r ∈ ofType P ft, ∀ k ∈ ks, k < r.length) :
    (evC (compileUCv ft ks) (popObj P)).map Prod.snd = some (15 + 5 * P.length + (ofType P ft).length +
      (1 + 4 * ks.length) * (ddS (ofType P ft)).length) := by
  rw [compileUCv, rowsVerdict_cost _ _ _ _ ks (rows_cost P ft) h]
  congr 1
  omega

/-! ## At any arity: the facts that hold every spanned position -/

/-- The greatest of the positions, 0 where there are none. -/
def topPos (ks : List Nat) : Nat := ks.foldr max 0

theorem topPos_lt {ks : List Nat} (hk : ks ≠ []) (n : Nat) : topPos ks < n ↔ ∀ k ∈ ks, k < n := by
  induction ks with
  | nil => exact absurd rfl hk
  | cons k ks ih =>
    by_cases hks : ks = []
    · subst hks
      simp [topPos]
    · have e : topPos (k :: ks) = max k (topPos ks) := rfl
      rw [e, Nat.max_lt, ih hks]
      simp

/-- Whether a row holds every position of ks. -/
def holdsAll (ks : List Nat) (r : List String) : Bool := ks.all (· < r.length)

theorem holdsAll_iff {ks : List Nat} {r : List String} : holdsAll ks r = true ↔ ∀ k ∈ ks, k < r.length := by
  simp [holdsAll]

/-- The rows that hold every position ks names: every row where ks names none, and otherwise those longer than the
greatest. -/
def holdF : List Nat → Form
  | [] => .prim "id"
  | k :: ks => .filter (.comp (.prim "gt") (.pair (.prim "length") (.const (.n (topPos (k :: ks))))))

/-- The rows holding every spanned position, counted: one application where none is spanned, and otherwise five a row
besides the filter's one. -/
theorem holdF_cost (ks : List Nat) (rs : List (List String)) :
    evC (holdF ks) (.q (rs.map row)) =
      some (.q ((rs.filter (holdsAll ks)).map row), if ks = [] then 1 else 1 + 5 * rs.length) := by
  cases ks with
  | nil =>
    have e : rs.filter (holdsAll []) = rs := List.filter_eq_self.mpr fun _ _ => rfl
    simp [holdF, evC_prim, prim_id, e]
  | cons k ks =>
    let g : Obj → Obj := fun o => match o with
      | .q ys => tv (decide (topPos (k :: ks) < ys.length))
      | o => o
    have hp : ∀ o ∈ rs.map row,
        evC (.comp (.prim "gt") (.pair (.prim "length") (.const (.n (topPos (k :: ks)))))) o = some (g o, 5) := by
      intro o ho
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ho
      simp only [evC_comp, evC_pair, evC_prim, evC_const, row, prim_length, Option.map_some, Option.bind_some,
        prim_gt_n, g, List.length_map]
    rw [holdF, evC_filter, sumC_const _ g 5 _ hp]
    simp only [Option.map_some, List.length_map, reduceCtorEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
      and_true]
    rw [zip_filter g (fun v => holds (some v)), List.filter_map]
    congr 2
    apply List.filter_congr
    intro r _
    simp only [Function.comp_apply, row, g, List.length_map, holds_tv]
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, topPos_lt (List.cons_ne_nil k ks), holdsAll_iff])

/-- The population without the facts of a fact type that miss a position ks names. -/
def keep (ft : String) (ks : List Nat) (P : List Fact) : List Fact := P.filter fun f => f.1 != ft || holdsAll ks f.2

theorem ofType_keep (ft : String) (ks : List Nat) (P : List Fact) :
    ofType (keep ft ks P) ft = (ofType P ft).filter (holdsAll ks) := by
  simp only [ofType, keep, List.filter_filter, List.filter_map]
  congr 1
  apply List.filter_congr
  intro f _
  by_cases hf : f.1 = ft
  · simp [hf]
  · have e : (f.1 == ft) = false := by rw [beq_eq_false_iff_ne]; exact hf
    simp [e]

/-- Filtering a list on a property every member of a kept pair has, before pairing, keeps the same pairs. -/
theorem pairs_filter {α : Type} (rs : List α) (h : α → Bool) (p : α × α → Bool)
    (hp : ∀ x y, p (x, y) = true → h x = true ∧ h y = true) :
    ((rs.filter h).flatMap fun x => (rs.filter h).map fun y => (x, y)).filter p =
      (rs.flatMap fun x => rs.map fun y => (x, y)).filter p := by
  have inner : ∀ (x : α) (L : List α),
      ((L.filter h).map fun y => (x, y)).filter p = (L.map fun y => (x, y)).filter p := by
    intro x L
    induction L with
    | nil => rfl
    | cons y L ih =>
      by_cases hy : h y = true
      · simp [List.filter_cons, hy, ih]
      · have : p (x, y) = false := by
          cases hq : p (x, y)
          · rfl
          · exact absurd (hp x y hq).2 hy
        simp [hy, this, ih]
  have outer : ∀ O : List α, ((O.filter h).flatMap fun x => (rs.filter h).map fun y => (x, y)).filter p =
      (O.flatMap fun x => rs.map fun y => (x, y)).filter p := by
    intro O
    induction O with
    | nil => rfl
    | cons x O ih =>
      by_cases hx : h x = true
      · simp only [List.filter_cons, hx, ↓reduceIte, List.flatMap_cons, List.filter_append, inner x rs]
        rw [ih]
      · have hnil : (rs.map fun y => (x, y)).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq hpq
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
          exact hx (hp x y hpq).1
        simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.filter_append, hnil,
          List.nil_append]
        exact ih
  exact outer rs

/-- A pair of facts that offends a uniqueness constraint holds every position it spans, so leaving out the facts that
miss one leaves its violations as they are. -/
theorem ucSpec_keep (P : List Fact) (ft : String) (ks : List Nat) : ucSpec (keep ft ks P) ft ks = ucSpec P ft ks := by
  simp only [ucSpec]
  rw [ofType_keep]
  apply pairs_filter
  intro x y hxy
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq] at hxy
  refine ⟨holdsAll_iff.mpr fun k hk => ?_, holdsAll_iff.mpr fun k hk => ?_⟩
  · obtain ⟨hs, -⟩ := hxy.2 k hk
    exact Classical.byContradiction fun hk' => by simp [List.getElem?_eq_none (Nat.le_of_not_lt hk')] at hs
  · obtain ⟨hs, he⟩ := hxy.2 k hk
    have hy : (y[k]?).isSome = true := by rw [← he]; exact hs
    exact Classical.byContradiction fun hk' => by simp [List.getElem?_eq_none (Nat.le_of_not_lt hk')] at hy

/-- The facts of a fact type that hold every position ks names, each as the sequence of its values, the fact type's
facts read by rd. -/
def holdRowsF (ft : String) (ks : List Nat) (rd : String → Form := rowsF) : Form := .comp (holdF ks) (rd ft)

theorem holdRows_cost (P : List Fact) (ft : String) (ks : List Nat) :
    evC (holdRowsF ft ks) (popObj P) = some (.q ((ofType (keep ft ks P) ft).map row),
      5 + 5 * P.length + (if ks = [] then 1 else 6) * (ofType P ft).length) := by
  simp only [holdRowsF, evC_comp, rows_cost, Option.bind_some, holdF_cost, ofType_keep, Option.map_some]
  by_cases hk : ks = [] <;> simp [hk] <;> omega

theorem holdRows_correct (P : List Fact) (ft : String) (ks : List Nat) :
    evF (holdRowsF ft ks) (popObj P) = some (.q ((ofType (keep ft ks P) ft).map row)) := by
  rw [← evC_val, holdRows_cost]
  rfl

/-- A uniqueness constraint's verdict at any arity: compileUCv's, over the facts of its type that hold every position it
spans, the only facts that can offend it (ucSpec_keep). -/
def ucVF (ft : String) (ks : List Nat) (rd : String → Form := rowsF) : Form :=
  .comp (.comp (.prim "eq")
      (.pair (.comp (.prim "length") (.comp (.prim "dedup") (.alpha (keyF ks)))) (.prim "length")))
    (.comp (.prim "dedup") (holdRowsF ft ks rd))

theorem ucVF_eq (P : List Fact) (ft : String) (ks : List Nat) :
    evF (ucVF ft ks) (popObj P) = evF (compileUCv ft ks) (popObj (keep ft ks P)) := by
  simp only [ucVF, compileUCv, evF_comp]
  rw [holdRows_correct, rows_correct]

/-- The verdict answers T exactly when no two facts of the type agree on every position it spans, over any population:
no fact of the type need have a given number of values. -/
theorem ucVF_correct (P : List Fact) (ft : String) (ks : List Nat) :
    evF (ucVF ft ks) (popObj P) = some (tv (ucSpec P ft ks).isEmpty) := by
  have ha : ∀ r ∈ ofType (keep ft ks P) ft, ∀ k ∈ ks, k < r.length := by
    intro r hr
    rw [ofType_keep, List.mem_filter] at hr
    exact holdsAll_iff.mp hr.2
  rw [ucVF_eq, compileUCv_correct _ _ _ ha, ucSpec_keep]

/-- The verdict at any arity takes 17 + 5|P| + N + (1 + 4k)M applications, N the facts of its type and M those that
hold every spanned position, without repeats, and 5N more where it spans a position, to keep those, besides what its
two registered dedups and its lengths take on a host. -/
theorem ucVF_cost (P : List Fact) (ft : String) (ks : List Nat) :
    (evC (ucVF ft ks) (popObj P)).map Prod.snd = some (17 + 5 * P.length +
      (if ks = [] then 1 else 6) * (ofType P ft).length +
        (1 + 4 * ks.length) * (ddS (ofType (keep ft ks P) ft)).length) := by
  have ha : ∀ r ∈ ofType (keep ft ks P) ft, ∀ k ∈ ks, k < r.length := by
    intro r hr
    rw [ofType_keep, List.mem_filter] at hr
    exact holdsAll_iff.mp hr.2
  rw [ucVF, rowsVerdict_cost _ _ _ _ ks (holdRows_cost P ft ks) ha]
  congr 1
  omega

/-- A uniqueness constraint's violations at any arity: compileUC's, over the facts of its type that hold every position
it spans. -/
def ucViolF (ft : String) (ks : List Nat) (rd : String → Form := rowsF) : Form :=
  .comp (.filter (testF ks)) (pairsF (holdRowsF ft ks rd))

theorem ucViolF_eq (P : List Fact) (ft : String) (ks : List Nat) :
    evF (ucViolF ft ks) (popObj P) = evF (compileUC ft ks) (popObj (keep ft ks P)) := by
  simp only [ucViolF, compileUC, evF_comp]
  rw [pairs_correct _ _ _ (holdRows_correct P ft ks), pairs_correct _ _ _ (rows_correct _ ft)]

/-- The violations at any arity take 19 + 10|P| + 2cN + N' + (3 + 12k)N'² applications, N the facts of its type, N'
those that hold every spanned position, k the positions, and c one where it spans none and six where it spans some:
quadratic in N', as compileUC is in N. -/
theorem ucViolF_cost (P : List Fact) (ft : String) (ks : List Nat) :
    (evC (ucViolF ft ks) (popObj P)).map Prod.snd = some (19 + 10 * P.length +
      2 * (if ks = [] then 1 else 6) * (ofType P ft).length + (ofType (keep ft ks P) ft).length +
        (3 + 12 * ks.length) * (ofType (keep ft ks P) ft).length ^ 2) := by
  have ha : ∀ r ∈ ofType (keep ft ks P) ft, ∀ k ∈ ks, k < r.length := by
    intro r hr
    rw [ofType_keep, List.mem_filter] at hr
    exact holdsAll_iff.mp hr.2
  rw [ucViolF, pairsTest_cost _ _ _ _ ks (holdRows_cost P ft ks) ha]
  congr 1
  rw [Nat.mul_assoc]
  omega

/-- The violations at any arity are exactly the uniqueness constraint's, over any population. -/
theorem ucViolF_correct (P : List Fact) (ft : String) (ks : List Nat) :
    evF (ucViolF ft ks) (popObj P) = some (.q ((ucSpec P ft ks).map pairObj)) := by
  have ha : ∀ k ∈ ks, Arity (keep ft ks P) ft k := by
    intro k hk r hr
    rw [ofType_keep, List.mem_filter] at hr
    exact holdsAll_iff.mp hr.2 k hk
  rw [ucViolF_eq, compileUC_correct _ _ _ ha, ucSpec_keep]

end Core
