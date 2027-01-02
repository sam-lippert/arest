import LambdaHost.Core.RunCost

/-! # What the library's operations take and hold, by the size of their operand

library G is a tariff: lambda/base's operations by formulas in the size of an operand, and beside them G, which says it
of what the core leaves to other definitions: the functions of values, and what a program names itself. It is fair
where G is fair to the functions of values. -/
namespace Core.Reach
open Mu Algebra

/-! ## Texts -/

theorem digits_le (n : Nat) : (toString n).length ≤ n + 1 := by
  rw [← String.length_toList, show (toString n).toList = Nat.toDigits 10 n from Nat.toList_repr,
    Nat.length_toDigits_le_iff (by decide) (by omega)]
  have : n + 1 < 10 ^ (n + 1) := Nat.lt_pow_self (by decide)
  omega

theorem join_length : ∀ ss : List String, ("".intercalate ss).length = (ss.map String.length).sum
  | [] => rfl
  | [s] => by simp [String.intercalate_singleton]
  | s :: t :: ss => by
    rw [String.intercalate_cons_cons, String.length_append, String.length_append, join_length (t :: ss), List.map_cons, List.sum_cons]
    rfl

mutual
/-- The text that an object is keyed by is shorter than four times what it holds. -/
theorem vt_le : ∀ x : Obj, (DS.vt x).length + 1 ≤ 4 * mass x
  | .a s => by
    have d := digits_le s.toList.length
    rw [DS.vt, join_length, mass]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show toString (Int.ofNat s.toList.length) = toString s.toList.length from rfl,
      show ("s" : String).length = 1 from rfl, show (":" : String).length = 1 from rfl]
    rw [String.length_toList] at d ⊢; omega
  | .n k => by
    have d := digits_le k
    rw [DS.vt, join_length, mass]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, show toString (Int.ofNat k) = toString k from rfl,
      show ("n" : String).length = 1 from rfl, show (";" : String).length = 1 from rfl]
    omega
  | .q xs => by
    have d := digits_le xs.length
    have v := vts_le xs
    have l := length_massL xs
    rw [DS.vt, join_length, mass]
    simp only [List.map_cons, List.sum_cons, show toString (Int.ofNat xs.length) = toString xs.length from rfl,
      show ("q" : String).length = 1 from rfl, show (":" : String).length = 1 from rfl]
    omega
theorem vts_le : ∀ xs : List Obj, ((DS.vts xs).map String.length).sum + xs.length ≤ 4 * massL xs
  | [] => by simp [DS.vts, massL]
  | x :: xs => by
    have a := vt_le x
    have b := vts_le xs
    have c := mass_pos x
    rw [DS.vts, massL, List.map_cons, List.sum_cons, List.length_cons]
    omega
end

/-! ## Keyed lookups -/

/-- What one of an index's groups adds to it at most. -/
def groupMass (g : String × List Obj) : Nat := 33 + 2 * g.1.length + massL g.2

theorem treeO_mass : ∀ (n : Nat) (g : String × List Obj) (gs : List (String × List Obj)), gs.length < n →
    mass (treeO (g :: gs)) + 19 + g.1.length ≤ ((g :: gs).map groupMass).sum
  | 0, _, _, h => by omega
  | n + 1, g, [], _ => by
    rw [treeO, leafO]
    simp only [mass, massL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, groupMass, show ("theta:leaf" : String).length = 10 from rfl]
    omega
  | n + 1, g, g' :: r, h => by
    rw [List.length_cons] at h
    have half : 0 < (r.length + 2) / 2 := by omega
    have inside : (r.length + 2) / 2 < (g :: g' :: r).length := by simp only [List.length_cons]; omega
    obtain ⟨d, ds, hd⟩ : ∃ d ds, (g :: g' :: r).drop ((r.length + 2) / 2) = d :: ds := by
      cases e : (g :: g' :: r).drop ((r.length + 2) / 2) with
      | nil => exact absurd (List.drop_eq_nil_iff.mp e) (by omega)
      | cons d ds => exact ⟨d, ds, rfl⟩
    obtain ⟨ts, ht⟩ : ∃ ts, (g :: g' :: r).take ((r.length + 2) / 2) = g :: ts := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt half)
      rw [hm]; exact ⟨_, List.take_succ_cons⟩
    have first : ((g :: g' :: r).getD ((r.length + 2) / 2) ("", [])) = d := by
      have := List.getElem?_drop (xs := g :: g' :: r) (i := (r.length + 2) / 2) (j := 0)
      rw [hd] at this
      rw [List.getD_eq_getElem?_getD, show (r.length + 2) / 2 = (r.length + 2) / 2 + 0 from rfl, ← this]
      rfl
    have len1 : ds.length < n := by
      have := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at this; omega
    have len2 : ts.length < n := by
      have := congrArg List.length ht
      simp only [List.length_take, List.length_cons] at this; omega
    have a := treeO_mass n d ds len1
    have b := treeO_mass n g ts len2
    have whole : ((g :: g' :: r).map groupMass).sum = ((g :: ts).map groupMass).sum + ((d :: ds).map groupMass).sum := by
      rw [← List.sum_append_nat, ← List.map_append, ← ht, ← hd, List.take_append_drop]
    rw [treeO, whole, first, ht, hd, nodeO]
    simp only [mass, massL, show ("COND" : String).length = 4 from rfl, show ("theta:past" : String).length = 10 from rfl]
    omega

theorem group_mass : ∀ r : List (String × Obj), groupMass (leafOf r) ≤ 33 + (r.map fun e => 2 * e.1.length + mass e.2).sum
  | [] => by simp [leafOf, groupMass, massL]
  | e :: es => by
    have : ∀ l : List (String × Obj), massL (l.map (·.2)) ≤ (l.map fun e => 2 * e.1.length + mass e.2).sum := by
      intro l
      induction l with
      | nil => simp [massL]
      | cons x l ih => rw [List.map_cons, massL, List.map_cons, List.sum_cons]; omega
    have := this es
    rw [leafOf, groupMass, massL, List.map_cons, List.sum_cons]; simp only; omega

theorem groups_mass (es : List (String × Obj)) : ((groupsL es).map groupMass).sum ≤ (es.map fun e => 33 + 2 * e.1.length + mass e.2).sum := by
  have runs : ∀ rs : List (List (String × Obj)), (∀ r ∈ rs, r ≠ []) → ((rs.map leafOf).map groupMass).sum ≤ (rs.flatten.map fun e => 33 + 2 * e.1.length + mass e.2).sum := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro h
      have a := group_mass r
      have b := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
      have c : 33 + (r.map fun e => 2 * e.1.length + mass e.2).sum ≤ (r.map fun e => 33 + 2 * e.1.length + mass e.2).sum := by
        have more : ∀ l : List (String × Obj), (l.map fun e => 2 * e.1.length + mass e.2).sum ≤ (l.map fun e => 33 + 2 * e.1.length + mass e.2).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x l ih => simp only [List.map_cons, List.sum_cons]; omega
        cases r with
        | nil => exact absurd rfl (h [] List.mem_cons_self)
        | cons x l => have := more l; simp only [List.map_cons, List.sum_cons]; omega
      rw [List.map_cons, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append_nat]
      omega
  have h := runs (DS.runsL sameE es) fun r hr => (runsL_ne sameE es r hr).1
  rwa [runsL_flatten] at h

theorem ents_mass : ∀ {rows : List Obj} {es : List (String × Obj)}, rows.mapM keyEnt = some es →
    (es.map fun e => 33 + 2 * e.1.length + mass e.2).sum ≤ 42 * massL rows
  | [], es, h => by simp at h; subst h; simp
  | r :: rows, es, h => by
    rw [List.mapM_cons] at h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨es', hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨k, rest, rfl, rfl⟩ := keyEnt_some r e he
    have a := ents_mass hs
    have b := vt_le k
    have c : mass k + 1 ≤ mass (.q (k :: rest)) := by rw [mass_q, massL]; omega
    rw [List.map_cons, List.sum_cons, massL]
    simp only
    omega

theorem keyed_mass {rows : List Obj} {ix : Obj} (h : keyedP (.q [.n 1, .q rows]) = some ix) : mass ix ≤ 8 + 42 * massL rows := by
  rw [keyedP] at h
  split at h
  · obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.mp h
    have a := ents_mass he
    have b := groups_mass (DS.isort leE es)
    have c : ((DS.isort leE es).map fun e => 33 + 2 * e.1.length + mass e.2).sum = (es.map fun e => 33 + 2 * e.1.length + mass e.2).sum :=
      ((DS.isort_perm (le := leE) es).map _).sum_nat
    cases e : groupsL (DS.isort leE es) with
    | nil => rw [treeO]; simp only [mass, massL, show ("CONST" : String).length = 5 from rfl]; omega
    | cons g gs =>
      have t := treeO_mass _ g gs (Nat.lt_succ_self _)
      rw [e] at b; omega
  · cases h

theorem look_mass (t : String) : ∀ (ix : Obj) {v : Obj}, lookO t ix = some v → mass v ≤ mass ix ∧ lookK t ix ≤ 13 + 7 * mass ix := by
  intro ix
  induction ix using lookO.induct t with
  | case1 h h' k r l hc ht ih =>
    intro v hv
    rw [lookO, ite_eq_left hc, ite_eq_left ht] at hv
    have := ih hv
    rw [lookK, ite_eq_left ht]; simp only [mass, massL]; omega
  | case2 h h' k r l hc ht ih =>
    intro v hv
    rw [lookO, ite_eq_left hc, ite_eq_right ht] at hv
    have := ih hv
    rw [lookK, ite_eq_right ht]; simp only [mass, massL]; omega
  | case3 h h' k r l hc => intro v hv; rw [lookO, ite_eq_right hc] at hv; cases hv
  | case4 k rows =>
    intro v hv
    rw [lookO, ite_eq_left rfl] at hv
    cases hv
    refine ⟨?_, ?_⟩
    · split <;> simp only [mass, massL] <;> omega
    · rw [lookK]; split <;> omega
  | case5 h k rows hc => intro v hv; rw [lookO, ite_eq_right hc] at hv; cases hv
  | case6 =>
    intro v hv
    rw [lookO, ite_eq_left rfl] at hv
    cases hv
    refine ⟨by simp only [mass, massL]; omega, ?_⟩
    simp only [lookK]; omega
  | case7 h hc => intro v hv; rw [lookO, ite_eq_right hc] at hv; cases hv
  | case8 x a b c =>
    intro v hv
    rw [lookO] at hv
    · cases hv
    all_goals assumption

theorem vtK_le : ∀ x : Obj, vtK x ≤ 80 * mass x := by
  have both : ∀ n, (∀ x : Obj, mass x ≤ n → vtK x ≤ 80 * mass x) ∧ ∀ xs : List Obj, massL xs ≤ n → vtKs xs ≤ 80 * massL xs := by
    intro n
    induction n with
    | zero => exact ⟨fun x h => by have := mass_pos x; omega, fun xs h => by cases xs with
      | nil => simp [vtKs]
      | cons x xs => rw [massL] at h; have := mass_pos x; omega⟩
    | succ n ih =>
      have a : ∀ x : Obj, mass x ≤ n + 1 → vtK x ≤ 80 * mass x := by
        intro x h
        cases x with
        | a s => rw [vtK, mass]; omega
        | n k => rw [vtK, mass]; omega
        | q xs => rw [mass] at h ⊢; have := ih.2 xs (by omega); rw [vtK]; omega
      refine ⟨a, fun xs h => ?_⟩
      cases xs with
      | nil => simp [vtKs]
      | cons x xs =>
        rw [massL] at h ⊢
        have := a x (by omega); have := mass_pos x; have := ih.2 xs (by omega)
        rw [vtKs]; omega
  exact fun x => (both _).1 x (Nat.le_refl _)
theorem vtKs_le (xs : List Obj) : (xs.map vtK).sum ≤ 80 * massL xs := by
  have := vtK_le (.q xs)
  rw [vtK, mass, vtKs_eq] at this
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := vtK_le x
    have b := ih (by have := vtK_le (.q xs); rwa [vtK, mass, vtKs_eq] at this)
    rw [List.map_cons, List.sum_cons, massL]; omega


/-! ## Keeping a list once -/

theorem dedupL_sublist : ∀ xs : List Obj, (dedupL xs).Sublist xs
  | [] => by rw [dedupL]; exact .slnil
  | x :: xs => by
    rw [dedupL]
    split
    · exact (dedupL_sublist xs).cons x
    · exact (dedupL_sublist xs).cons_cons x

theorem log2_up {m n : Nat} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.log2_zero]; omega
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) h)

theorem sortK_up {m n : Nat} (h : m ≤ n) : sortK m ≤ sortK n := by
  have a := Nat.mul_le_mul (Nat.add_le_add_right (log2_up h) 1) (Nat.add_le_add_left (Nat.mul_le_mul_left 195 h) 636)
  unfold sortK; omega

theorem iotaK_le (n : Nat) : iotaK n ≤ 23 + 107 * n := by have := bits_le n; unfold iotaK; omega

/-- The steps of keeping a list once, by what the list holds: n log n beside one term that is square up to 1,024 members. -/
def onceN (n : Nat) : Nat := 246 + 603 * n + 3 * (min n 1024 * n) + 2 * sortK n

theorem onceN_up {m n : Nat} (h : m ≤ n) : onceN m ≤ onceN n := by
  have a := sortK_up h
  have b := Nat.mul_le_mul (show min m 1024 ≤ min n 1024 by omega) h
  unfold onceN; omega

theorem dedupK_le (xs : List Obj) : dedupAtK (.q xs) ≤ onceN (mass (.q xs)) := by
  have len : xs.length ≤ mass (.q xs) := by have := length_massL xs; rw [mass_q]; omega
  rw [dedupAtK, dedupK]
  split
  · rename_i small
    have := Nat.mul_le_mul (show xs.length ≤ min (mass (.q xs)) 1024 by omega) len
    unfold onceN; omega
  · have a := sortK_up len
    have b := iotaK_le xs.length
    have c := vtKs_le xs
    have d : massL xs ≤ mass (.q xs) := by rw [mass_q]; omega
    unfold dedupSortedK runsK onceN; omega

/-! ## The tariff -/

/-- The operations of lambda/base that the core says the answers of. -/
def ours : List String := ["tl", "eq", "not", "and", "distl", "distr", "concat", "member", "apndl", "id", "null", "dedup",
  "length", "gt", "+", "*", "chars", "theta:keyed", "theta:at_key", "theta:has_key"]

/-- The steps of theta:keyed by what its rows hold. -/
def keyedN (n : Nat) : Nat := 214 + 654 * n + sortK n

/-- The steps of one of them, by what its operand holds. -/
def oursK (p : String) (n : Nat) : Nat :=
  if p = "member" then 25 + 6 * n else if p = "concat" then 20 + n else if p = "dedup" then onceN n
  else if p = "theta:keyed" then keyedN n else if p = "theta:at_key" then 27 + 87 * n
  else if p = "theta:has_key" then 31 + 87 * n else 1

/-- What the answer of one of them holds, by what its operand holds. -/
def oursM (p : String) (n : Nat) : Nat :=
  if p = "distl" ∨ p = "distr" ∨ p = "*" then 1 + n + n * n else if p = "chars" then 2 * n
  else if p = "theta:keyed" then 8 + 42 * n else n + 1

/-- **The library's tariff**, over one that says it of every other operation. -/
def library (G : Tariff) : Tariff where
  steps p n := if p ∈ ours then oursK p n else G.steps p n
  size p n := if p ∈ ours then oursM p n else G.size p n
  stepsUp p m n h := by
    split
    · unfold oursK keyedN
      have a := onceN_up h
      have b := sortK_up h
      repeat' split
      all_goals omega
    · exact G.stepsUp p h
  sizeUp p m n h := by
    split
    · unfold oursM
      have := Nat.mul_le_mul h h
      repeat' split
      all_goals omega
    · exact G.sizeUp p h

theorem library_up {G G' : Tariff} (h : G.Le G') : (library G).Le (library G') where
  steps p n := by simp only [library]; split <;> first | exact Nat.le_refl _ | exact h.steps p n
  size p n := by simp only [library]; split <;> first | exact Nat.le_refl _ | exact h.size p n

/-- A tariff is fair to the functions of values where none takes more, or answers more, than it says. -/
def FairGiven (G : Tariff) : Prop :=
  ∀ p ∈ givenNames, ∀ x v, givenPrim p x = some v → givenK p x ≤ G.steps p (mass x) ∧ mass v ≤ G.size p (mass x)

theorem concat_mass : ∀ {xs : List Obj} {ys : List (List Obj)}, xs.mapM Obj.seq? = some ys → massL ys.flatten ≤ massL xs
  | [], ys, h => by simp at h; subst h; simp [massL]
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have ih := concat_mass hs
    cases x with
    | q l =>
      simp only [Obj.seq?, Option.some.injEq] at ha
      subst ha
      rw [List.flatten_cons, massL_append, massL, mass_q]; omega
    | a _ => simp [Obj.seq?] at ha
    | n _ => simp [Obj.seq?] at ha

theorem dist_mass (f : Obj → Obj) (k : Nat) : ∀ zs : List Obj, (∀ z ∈ zs, mass (f z) ≤ 1 + k + mass z) →
    massL (zs.map f) ≤ zs.length * (1 + k) + massL zs
  | [], _ => by simp [massL]
  | z :: zs, h => by
    have a := h z List.mem_cons_self
    have b := dist_mass f k zs fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, massL, massL, List.length_cons, Nat.succ_mul]; omega

theorem chars_mass : ∀ cs : List Char, massL (cs.map fun c => Obj.a (String.singleton c)) = 2 * cs.length
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, massL, chars_mass cs, List.length_cons, mass, String.length_singleton]; omega

theorem tv_mass (b : Bool) : mass (tv b) = 2 := by cases b <;> rfl

theorem rowText_le : ∀ rows : List Obj, (rows.map rowTextK).sum ≤ 80 * massL rows
  | [] => by simp
  | r :: rows => by
    have ih := rowText_le rows
    have a : rowTextK r ≤ 80 * mass r := by
      unfold rowTextK
      split
      · rename_i k l
        have := vtK_le k
        rw [mass_q, massL]; omega
      · omega
    rw [List.map_cons, List.sum_cons, massL]; omega

theorem keyedK_le (rows : List Obj) : keyedK rows ≤ keyedN (massL rows) := by
  have len := length_massL rows
  have a := rowText_le rows
  have b := sortK_up len
  have c := iotaK_le rows.length
  unfold keyedK runsK keyedN; omega

theorem lookupAt_le (n : Nat) (k ix : Obj) {v : Obj} (h : lookO (DS.vt k) ix = some v) :
    lookupAtK n (.q [k, ix]) ≤ n + 13 + 87 * mass (.q [k, ix]) := by
  have a := vtK_le k
  have b := (look_mass _ ix h).2
  rw [lookupAtK, mass_q, massL, massL, massL]; omega

/-- One of the operations that the mu runs itself takes one step. -/
theorem fair_one {p : String} {x v : Obj} (one : psCore pkBase p x = 1) (k : oursK p (mass x) = 1) (m : oursM p (mass x) = mass x + 1)
    (hv : mass v ≤ mass x + 1) : psCore pkBase p x ≤ oursK p (mass x) ∧ mass v ≤ oursM p (mass x) :=
  ⟨by rw [one, k]; exact Nat.le_refl _, by rw [m]; exact hv⟩

theorem given_fair {G : Tariff} (hG : FairGiven G) {p : String} {x v : Obj} (h : (if givenNames.contains p then givenPrim p x else none) = some v) :
    psCore pkBase p x ≤ (if p ∈ ours then oursK p (mass x) else G.steps p (mass x)) ∧
      mass v ≤ if p ∈ ours then oursM p (mass x) else G.size p (mass x) := by
  split at h
  · rename_i hp
    have mem : p ∈ givenNames := by simpa using hp
    have apart : ∀ q ∈ givenNames, q ∉ ours := by decide
    have no := apart p mem
    have ne : ∀ q ∈ ours, p ≠ q := fun q hq e => no (e ▸ hq)
    rw [ite_eq_right no, ite_eq_right no]
    have e : psCore pkBase p x = givenK p x := by
      unfold psCore pkBase
      rw [ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
        ite_eq_left (by rw [hp, Bool.or_true]), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
        ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide))]
    rw [e]
    exact hG p mem x v h
  · cases h

/-- The library's tariff is fair to the core's operations, where G is fair to the functions of values. -/
theorem library_fair {G : Tariff} (hG : FairGiven G) : Fair (psCore pkBase) (library G) := by
  intro p x v hne h
  have pos := mass_pos x
  simp only [library]
  unfold Core.prim at h
  split at h
  all_goals try (rw [ite_eq_left (show _ ∈ ours by decide), ite_eq_left (show _ ∈ ours by decide)])
  case h_1 => cases h; exact fair_one rfl rfl rfl (by simp only [mass, massL]; omega)
  case h_2 => cases h; exact fair_one rfl rfl rfl (by rw [tv_mass]; simp only [mass, massL]; omega)
  case h_3 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_4 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_5 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_6 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_7 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_8 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_9 y zs =>
    cases h
    refine ⟨Nat.le_refl 1, ?_⟩
    have a := dist_mass (fun z => .q [y, z]) (mass y) zs fun z _ => by simp only [mass, massL]; omega
    have len := length_massL zs
    have e : mass (.q [y, .q zs]) = 2 + mass y + massL zs := by simp only [mass, massL]; omega
    have b := Nat.mul_le_mul (show zs.length ≤ mass (.q [y, .q zs]) by omega) (show 1 + mass y ≤ mass (.q [y, .q zs]) by omega)
    rw [show oursM "distl" (mass (.q [y, .q zs])) = 1 + mass (.q [y, .q zs]) + mass (.q [y, .q zs]) * mass (.q [y, .q zs]) from rfl, mass_q]
    omega
  case h_10 ys z =>
    cases h
    refine ⟨Nat.le_refl 1, ?_⟩
    have a := dist_mass (fun y => .q [y, z]) (mass z) ys fun y _ => by simp only [mass, massL]; omega
    have len := length_massL ys
    have e : mass (.q [.q ys, z]) = 2 + mass z + massL ys := by simp only [mass, massL]; omega
    have b := Nat.mul_le_mul (show ys.length ≤ mass (.q [.q ys, z]) by omega) (show 1 + mass z ≤ mass (.q [.q ys, z]) by omega)
    rw [show oursM "distr" (mass (.q [.q ys, z])) = 1 + mass (.q [.q ys, z]) + mass (.q [.q ys, z]) * mass (.q [.q ys, z]) from rfl, mass_q]
    omega
  case h_11 xs =>
    obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    have a := concat_mass hy
    have len := length_massL xs
    refine ⟨?_, ?_⟩
    · show 20 + xs.length ≤ 20 + mass (.q xs)
      rw [mass_q]; omega
    · show mass (.q ys.flatten) ≤ mass (.q xs) + 1
      rw [mass_q, mass_q]; omega
  case h_12 y ys =>
    cases h
    have len := length_massL ys
    refine ⟨?_, ?_⟩
    · show 25 + 6 * ys.length ≤ 25 + 6 * mass (.q [y, .q ys])
      simp only [mass, massL]; omega
    · rw [tv_mass]; show 2 ≤ mass (.q [y, .q ys]) + 1; omega
  case h_13 => cases h; exact fair_one rfl rfl rfl (by simp only [mass, massL]; omega)
  case h_14 => cases h; exact fair_one rfl rfl rfl (by omega)
  case h_15 => cases h; exact fair_one rfl rfl rfl (by decide)
  case h_16 => cases h; exact fair_one rfl rfl rfl (by show 2 ≤ _; omega)
  case h_17 xs =>
    cases h
    have a := massL_sublist (dedupL_sublist xs)
    refine ⟨dedupK_le xs, ?_⟩
    show mass (.q (dedupL xs)) ≤ mass (.q xs) + 1
    rw [mass_q, mass_q]; omega
  case h_18 xs =>
    cases h
    have len := length_massL xs
    exact fair_one rfl rfl rfl (by simp only [mass]; omega)
  case h_19 => cases h; exact fair_one rfl rfl rfl (by rw [tv_mass]; omega)
  case h_20 => cases h; exact fair_one rfl rfl rfl (by rw [tv_mass]; omega)
  case h_21 j k =>
    split at h
    · cases h; exact fair_one rfl rfl rfl (by simp only [mass, massL]; omega)
    · cases h
  case h_22 j k =>
    split at h
    · cases h
      refine ⟨Nat.le_refl 1, ?_⟩
      have e : mass (.q [.n j, .n k]) = 3 + j + k := by simp only [mass, massL]; omega
      have b := Nat.mul_le_mul (show j ≤ mass (.q [.n j, .n k]) by omega) (show k ≤ mass (.q [.n j, .n k]) by omega)
      rw [show oursM "*" (mass (.q [.n j, .n k])) = 1 + mass (.q [.n j, .n k]) + mass (.q [.n j, .n k]) * mass (.q [.n j, .n k]) from rfl, mass]
      omega
    · cases h
  case h_23 t =>
    cases h
    refine ⟨Nat.le_refl 1, ?_⟩
    have a := chars_mass t.toList
    rw [String.length_toList] at a
    show mass (.q _) ≤ 2 * mass (.a t)
    rw [mass_q, a, mass]; omega
  case h_24 x =>
    have hx := h
    unfold keyedP at hx
    split at hx
    · rename_i rows
      have a := keyed_mass h
      have b := keyedK_le rows
      have up : massL rows ≤ mass (.q [.n 1, .q rows]) := by simp only [mass, massL]; omega
      have c := sortK_up up
      refine ⟨?_, ?_⟩
      · show keyedK rows ≤ keyedN (mass (.q [.n 1, .q rows]))
        unfold keyedN at b ⊢; omega
      · show mass v ≤ 8 + 42 * mass (.q [.n 1, .q rows])
        omega
    · cases hx
  case h_25 x =>
    have hx := h
    unfold atKeyP at hx
    split at hx
    · rename_i k ix
      have a := (look_mass _ ix hx).1
      have b := lookupAt_le 14 k ix hx
      refine ⟨b, ?_⟩
      show mass v ≤ mass (.q [k, ix]) + 1
      simp only [mass, massL]; omega
    · cases hx
  case h_26 x =>
    have hx := h
    unfold hasKeyP at hx
    obtain ⟨rs, hr, hs⟩ := Option.bind_eq_some_iff.mp hx
    have two : mass v = 2 := by
      cases rs with
      | q l => cases l <;> (cases hs; rfl)
      | a _ => cases hs
      | n _ => cases hs
    unfold atKeyP at hr
    split at hr
    · rename_i k ix
      refine ⟨lookupAt_le 18 k ix hr, ?_⟩
      show mass v ≤ mass (.q [k, ix]) + 1
      omega
    · cases hr
  case h_27 => exact given_fair hG h

/-! ## The functions of values have such a tariff

There are finitely many objects that hold no more than n, so whatever is counted of an object has a greatest value
among them. -/

theorem most_char (g : Char → Nat) : ∃ B, ∀ c, g c ≤ B := by
  have upto : ∀ m, ∃ B, ∀ c : Char, c.toNat < m → g c ≤ B := by
    intro m
    induction m with
    | zero => exact ⟨0, fun c h => by omega⟩
    | succ m ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (g (Char.ofNat m)), fun c h => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact Nat.le_trans (hB c h) (Nat.le_max_left _ _)
      · rw [Char.ofNat_toNat]; exact Nat.le_max_right _ _
  obtain ⟨B, hB⟩ := upto 0x110000
  refine ⟨B, fun c => hB c ?_⟩
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  show c.val.toNat < _
  omega

theorem most_text : ∀ (n : Nat) (g : List Char → Nat), ∃ B, ∀ s, s.length ≤ n → g s ≤ B
  | 0, g => ⟨g [], fun s h => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]; exact Nat.le_refl _⟩
  | n + 1, g => by
    have each := fun c => most_text n fun s => g (c :: s)
    obtain ⟨B, hB⟩ := most_char fun c => (each c).choose
    refine ⟨max B (g []), fun s h => ?_⟩
    cases s with
    | nil => exact Nat.le_max_right _ _
    | cons c s =>
      exact Nat.le_trans ((each c).choose_spec s (by rw [List.length_cons] at h; omega)) (Nat.le_trans (hB c) (Nat.le_max_left _ _))

theorem most_num (g : Nat → Nat) : ∀ n, ∃ B, ∀ k, k ≤ n → g k ≤ B
  | 0 => ⟨g 0, fun k h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _⟩
  | n + 1 => by
    obtain ⟨B, hB⟩ := most_num g n
    refine ⟨max B (g (n + 1)), fun k h => ?_⟩
    rcases Nat.le_or_eq_of_le_succ h with h | rfl
    · exact Nat.le_trans (hB k h) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

theorem most_obj : ∀ n : Nat, (∀ g : Obj → Nat, ∃ B, ∀ x, mass x ≤ n → g x ≤ B) ∧
    ∀ g : List Obj → Nat, ∃ B, ∀ xs, massL xs ≤ n → g xs ≤ B
  | 0 => ⟨fun g => ⟨0, fun x h => by have := mass_pos x; omega⟩, fun g => ⟨g [], fun xs h => by
      cases xs with
      | nil => exact Nat.le_refl _
      | cons x xs => rw [massL] at h; have := mass_pos x; omega⟩⟩
  | n + 1 => by
    have ih := most_obj n
    have one : ∀ g : Obj → Nat, ∃ B, ∀ x, mass x ≤ n + 1 → g x ≤ B := by
      intro g
      obtain ⟨A, hA⟩ := most_text n fun s => g (.a (String.ofList s))
      obtain ⟨N, hN⟩ := most_num (fun k => g (.n k)) n
      obtain ⟨Q, hQ⟩ := ih.2 fun xs => g (.q xs)
      refine ⟨max A (max N Q), fun x h => ?_⟩
      cases x with
      | a s =>
        have := hA s.toList (by rw [mass] at h; rw [String.length_toList]; omega)
        rw [String.ofList_toList] at this; omega
      | n k => have := hN k (by rw [mass] at h; omega); omega
      | q xs => have := hQ xs (by rw [mass] at h; omega); omega
    refine ⟨one, fun g => ?_⟩
    have each := fun x => ih.2 fun xs => g (x :: xs)
    obtain ⟨B, hB⟩ := one fun x => (each x).choose
    refine ⟨max B (g []), fun xs h => ?_⟩
    cases xs with
    | nil => exact Nat.le_max_right _ _
    | cons x xs =>
      rw [massL] at h
      have px := mass_pos x
      exact Nat.le_trans ((each x).choose_spec xs (by omega)) (Nat.le_trans (hB x (by omega)) (Nat.le_max_left _ _))

/-- The greatest that g counts of an object that holds no more than n. -/
noncomputable def greatest (g : Obj → Nat) : Nat → Nat
  | 0 => ((most_obj 0).1 g).choose
  | n + 1 => max (greatest g n) ((most_obj (n + 1)).1 g).choose

theorem greatest_up (g : Obj → Nat) {m n : Nat} (h : m ≤ n) : greatest g m ≤ greatest g n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

theorem greatest_ge (g : Obj → Nat) (x : Obj) : g x ≤ greatest g (mass x) := by
  cases e : mass x with
  | zero => have := mass_pos x; omega
  | succ n => exact Nat.le_trans (((most_obj (n + 1)).1 g).choose_spec x (by omega)) (Nat.le_max_right _ _)

/-- **The functions of values have a tariff**: by the size of their operand, and by nothing else. -/
noncomputable def givenTariff : Tariff where
  steps p := greatest (givenK p)
  size p := greatest fun x => ((givenPrim p x).map mass).getD 0
  stepsUp _ _ _ h := greatest_up _ h
  sizeUp _ _ _ h := greatest_up _ h

theorem givenTariff_fair : FairGiven givenTariff := fun p _ x v h =>
  ⟨greatest_ge _ x, by have := greatest_ge (fun x => ((givenPrim p x).map mass).getD 0) x; rw [h] at this; exact this⟩

end Core.Reach
