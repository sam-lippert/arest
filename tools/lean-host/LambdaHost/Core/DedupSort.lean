import LambdaHost.Core.FP
/-
THE SORT THETA:DEDUP_SORTED RUNS, AS LISTS. rmap:msort is a bottom-up merge sort: each member a run of one, adjacent
runs merged pass by pass, a member of the left run first where two firsts are equal. Over an order that is total and
transitive, merging two insertion sorts is the insertion sort of the two lists joined (merge_isort), so every pass
keeps each run the insertion sort of the members it holds, and the one run left is the insertion sort of them all
(mpass_isort): the sort is stable. theta:dedup_sorted sorts its members by their texts, keeps the last of each run of
equal texts (lastsL), and sorts those by where they stood; dedup_sort says that is each member at its last occurrence,
in order (dedupT), wherever the positions rise.
-/
namespace Core
namespace DS

section sort
variable {β : Type} (le : β → β → Bool)

/-- a inserted before the first member it is le to. -/
def ins (a : β) : List β → List β
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: ins a l

/-- The insertion sort: stable, each member before the members after it that it is le to. -/
def isort : List β → List β
  | [] => []
  | a :: l => ins le a (isort l)

/-- rmap:merge as lists: the left member first where it is le to the right. -/
def merge : List β → List β → List β
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => if le a b then a :: merge as (b :: bs) else b :: merge (a :: as) bs
termination_by as bs => as.length + bs.length

/-- rmap:mpass as lists: adjacent runs merged, a last run of its own kept. -/
def mpassL : List (List β) → List (List β)
  | a :: b :: r => merge le a b :: mpassL r
  | l => l

/-- Adjacent segments joined, as mpassL joins their runs. -/
def pairUp : List (List β) → List (List β)
  | a :: b :: r => (a ++ b) :: pairUp r
  | l => l

theorem merge_nil_right : ∀ l : List β, merge le l [] = l
  | [] => by simp [merge]
  | _ :: _ => by simp [merge]

variable {le}

theorem ins_perm (a : β) : ∀ l : List β, (ins le a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    unfold ins
    split
    · exact .refl _
    · exact ((ins_perm a l).cons b).trans (.swap a b l)

theorem isort_perm : ∀ l : List β, (isort le l).Perm l
  | [] => .refl _
  | a :: l => (ins_perm a _).trans ((isort_perm l).cons a)

theorem ins_split (a : β) : ∀ l : List β, ∃ pre post, l = pre ++ post ∧ ins le a l = pre ++ a :: post ∧
    (∀ p ∈ pre, le a p = false) ∧ (∀ y, post.head? = some y → le a y = true)
  | [] => ⟨[], [], rfl, rfl, by simp, by simp⟩
  | b :: l => by
    by_cases h : le a b
    · exact ⟨[], b :: l, rfl, by simp [ins, h], by simp, by simp [h]⟩
    · obtain ⟨pre, post, h1, h2, h3, h4⟩ := ins_split a l
      refine ⟨b :: pre, post, by simp [h1], by simp [ins, h, h2], ?_, h4⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simpa using h
      · exact h3 p hp

variable (htot : ∀ a b, le a b = false → le b a = true) (htr : ∀ a b c, le a b = true → le b c = true → le a c = true)
include htot htr

theorem merge_ins (a : β) (A B : List β) : merge le (ins le a A) B = ins le a (merge le A B) := by
  match A, B with
  | [], [] => simp [ins, merge]
  | [], y :: B' =>
    have ih := merge_ins a [] B'
    simp only [ins, merge] at ih ⊢
    by_cases h : le a y <;> simp [h, ih]
  | x :: A', [] => simp [merge_nil_right]
  | x :: A', y :: B' =>
    have ihB := merge_ins a (x :: A') B'
    have ihA := merge_ins a A' (y :: B')
    by_cases hax : le a x
    · by_cases hxy : le x y
      · have hay := htr a x y hax hxy
        simp [ins, merge, hax, hxy, hay]
      · by_cases hay : le a y
        · simp [ins, merge, hax, hxy, hay]
        · simp only [ins, hax, ite_true] at ihB
          simp [ins, merge, hax, hxy, hay, ihB]
    · by_cases hxy : le x y
      · simp [ins, merge, hax, hxy, ihA]
      · have hay : le a y = false := by
          cases e : le a y
          · rfl
          · exact absurd (htr a y x e (htot x y (by simpa using hxy))) (by simp [hax])
        simp [ins, hax] at ihB
        simp [ins, merge, hax, hxy, hay, ihB]
termination_by A.length + B.length

theorem merge_isort : ∀ s₁ s₂ : List β, merge le (isort le s₁) (isort le s₂) = isort le (s₁ ++ s₂)
  | [], s₂ => by simp [isort, merge]
  | a :: s₁, s₂ => by
    simp only [isort, List.cons_append]
    rw [merge_ins htot htr, merge_isort s₁ s₂]

theorem mpass_isort : ∀ segs : List (List β), mpassL le (segs.map (isort le)) = (pairUp segs).map (isort le)
  | a :: b :: r => by
    simp only [List.map_cons, mpassL, pairUp]
    rw [merge_isort htot htr, mpass_isort r]
  | [] => rfl
  | [_] => rfl

end sort

theorem pairUp_flatten {β : Type} : ∀ segs : List (List β), (pairUp segs).flatten = segs.flatten
  | a :: b :: r => by simp [pairUp, pairUp_flatten r]
  | [] => rfl
  | [_] => rfl

theorem pairUp_length {β : Type} : ∀ segs : List (List β), (pairUp segs).length = (segs.length + 1) / 2
  | a :: b :: r => by simp [pairUp, pairUp_length r]; omega
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]

/-! ## The last of each run of equal keys -/

section lasts
variable {β : Type} (same : β → β → Bool)

/-- The members a run of equal keys ends at: each whose next member's key differs, and the last. -/
def lastsL : List β → List β
  | [] => []
  | [x] => [x]
  | x :: y :: r => if same x y then lastsL (y :: r) else x :: lastsL (y :: r)

/-- Each member once, at its last occurrence, by key. -/
def dedupT : List β → List β
  | [] => []
  | a :: l => if l.any (same a) then dedupT l else a :: dedupT l

variable {same}

theorem lastsL_sublist : ∀ l : List β, (lastsL same l).Sublist l
  | [] => .slnil
  | [_] => .refl _
  | x :: y :: r => by
    unfold lastsL
    split
    · exact (lastsL_sublist (y :: r)).cons x
    · exact (lastsL_sublist (y :: r)).cons_cons x

theorem lastsL_append : ∀ (pre q : List β), (∀ p y, pre.getLast? = some p → q.head? = some y → same p y = false) →
    lastsL same (pre ++ q) = lastsL same pre ++ lastsL same q
  | [], q, _ => rfl
  | [p], [], _ => rfl
  | [p], y :: r, h => by
    have := h p y rfl rfl
    simp [lastsL, this]
  | p :: p' :: pre, q, h => by
    have ih := lastsL_append (p' :: pre) q (fun a b ha hb => h a b (by simpa [List.getLast?_cons_cons] using ha) hb)
    simp only [List.cons_append] at ih ⊢
    simp only [lastsL]
    split <;> simp [ih]

variable (hsym : ∀ a b, same a b = same b a) (hst : ∀ a b c, same a b = true → same b c = true → same a c = true)
include hsym hst

theorem lastsL_dup (a b : β) (hab : same a b = true) : ∀ (pre r : List β),
    lastsL same (pre ++ a :: b :: r) = lastsL same (pre ++ b :: r)
  | [], r => by simp [lastsL, hab]
  | [p], r => by
    have : same p a = same p b := by
      cases h1 : same p a <;> cases h2 : same p b
      · rfl
      · exact absurd (hst p b a h2 (by rw [hsym]; exact hab)) (by simp [h1])
      · exact absurd (hst p a b h1 hab) (by simp [h2])
      · rfl
    simp only [List.cons_append, List.nil_append, lastsL, this]
    split <;> simp
  | p :: p' :: pre, r => by
    have ih := lastsL_dup a b hab (p' :: pre) r
    simp only [List.cons_append] at ih ⊢
    simp only [lastsL]
    split <;> simp [ih]

end lasts

/-! ## Sorting by distinct positions -/

section pos
variable {β : Type} (idx : β → Nat)

/-- The order by position. -/
def leP (a b : β) : Bool := decide (idx a ≤ idx b)

variable {idx}

theorem ins_comm (x y : β) (hxy : idx x ≠ idx y) : ∀ l : List β,
    ins (leP idx) x (ins (leP idx) y l) = ins (leP idx) y (ins (leP idx) x l)
  | [] => by
    simp only [ins, leP]
    by_cases h : idx x ≤ idx y
    · have : ¬ idx y ≤ idx x := by omega
      simp [h, this]
    · have : idx y ≤ idx x := by omega
      simp [h, this]
  | b :: l => by
    have ih := ins_comm x y hxy l
    by_cases hxb : idx x ≤ idx b <;> by_cases hyb : idx y ≤ idx b <;> by_cases h : idx x ≤ idx y
    all_goals first
      | (exfalso; omega)
      | (have : ¬ idx y ≤ idx x := by omega
         simp [ins, leP, hxb, hyb, h, this, ih])
      | (have : idx y ≤ idx x := by omega
         simp [ins, leP, hxb, hyb, h, this, ih])

theorem isort_perm_eq {l₁ l₂ : List β} (hp : l₁.Perm l₂) (hn : (l₁.map idx).Nodup) :
    isort (leP idx) l₁ = isort (leP idx) l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [isort]; rw [ih (List.nodup_cons.mp hn).2]
  | swap x y l =>
    simp only [isort]
    have : idx y ≠ idx x := by
      intro e
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hn
      exact hn.1 (Or.inl e)
    exact ins_comm y x this _
  | trans h₁ _ ih₁ ih₂ => rw [ih₁ hn, ih₂ ((h₁.map idx).nodup_iff.mp hn)]

theorem isort_cons_min (a : β) (l : List β) (h : ∀ b ∈ l, idx a < idx b) :
    isort (leP idx) (a :: l) = a :: isort (leP idx) l := by
  simp only [isort]
  cases hs : isort (leP idx) l with
  | nil => rfl
  | cons b r =>
    have hb : b ∈ l := (isort_perm l).subset (by rw [hs]; simp)
    have := h b hb
    simp [ins, leP]
    omega

end pos

/-! ## Sorted by key, the last of each run, sorted by position: each member at its last occurrence -/

section main
variable {β : Type} {le : β → β → Bool} {same : β → β → Bool} {idx : β → Nat}
  (htot : ∀ a b, le a b = false → le b a = true) (htr : ∀ a b c, le a b = true → le b c = true → le a c = true)
include htot htr

theorem ins_sorted (a : β) : ∀ l : List β, l.Pairwise (fun x y => le x y = true) →
    (ins le a l).Pairwise (fun x y => le x y = true)
  | [], _ => by simp [ins]
  | b :: l, h => by
    unfold ins
    split
    · rename_i hab
      refine List.Pairwise.cons ?_ h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hab
      · exact htr a b c hab (List.rel_of_pairwise_cons h hc)
    · rename_i hab
      refine List.Pairwise.cons ?_ (ins_sorted a l h.of_cons)
      intro c hc
      rcases List.mem_cons.mp ((ins_perm a l).subset hc) with rfl | hc
      · exact htot _ _ (by simpa using hab)
      · exact List.rel_of_pairwise_cons h hc

theorem isort_sorted : ∀ l : List β, (isort le l).Pairwise (fun x y => le x y = true)
  | [] => .nil
  | a :: l => ins_sorted htot htr a _ (isort_sorted l)

variable (hsame : ∀ a b, same a b = (le a b && le b a))
include hsame

theorem lasts_sort : ∀ T : List β, T.Pairwise (fun a b => idx a < idx b) →
    isort (leP idx) (lastsL same (isort le T)) = dedupT same T
  | [], _ => by simp [isort, lastsL, dedupT]
  | a :: T, hT => by
    have hmin : ∀ b ∈ T, idx a < idx b := fun b hb => List.rel_of_pairwise_cons hT hb
    have ih := lasts_sort T hT.of_cons
    have hrefl : ∀ x, le x x = true := fun x => by
      cases h : le x x
      · have := htot x x h; rw [h] at this; exact this
      · rfl
    have hsym : ∀ x y, same x y = same y x := fun x y => by rw [hsame, hsame, Bool.and_comm]
    have hst : ∀ x y z, same x y = true → same y z = true → same x z = true := by
      intro x y z h1 h2
      rw [hsame] at h1 h2 ⊢
      simp only [Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨htr _ _ _ h1.1 h2.1, htr _ _ _ h2.2 h1.2⟩
    have hle : ∀ x y, same x y = true → le x y = true := fun x y h => by
      rw [hsame] at h; simp only [Bool.and_eq_true] at h; exact h.1
    have hsorted := isort_sorted htot htr T
    obtain ⟨pre, post, hS, hins, hpre, hpost⟩ := ins_split (le := le) a (isort le T)
    have hTS : ∀ c ∈ T, c ∈ pre ++ post := fun c hc => by rw [← hS]; exact (isort_perm T).symm.subset hc
    have hST : ∀ c ∈ pre ++ post, c ∈ T := fun c hc => by rw [← hS] at hc; exact (isort_perm T).subset hc
    simp only [isort]
    rw [hins]
    by_cases hany : T.any (same a) = true
    · obtain ⟨c, hcT, hc⟩ := List.any_eq_true.mp hany
      rcases List.mem_append.mp (hTS c hcT) with hcp | hcq
      · exact absurd (hle a c hc) (by simp [hpre c hcp])
      · cases post with
        | nil => cases hcq
        | cons b post' =>
          have hab := hpost b rfl
          rw [hS] at hsorted
          have hbs : (b :: post').Pairwise (fun x y => le x y = true) := (List.pairwise_append.mp hsorted).2.1
          have hbc : le b c = true := by
            rcases List.mem_cons.mp hcq with rfl | hc'
            · exact hrefl _
            · exact List.rel_of_pairwise_cons hbs hc'
          have hba : le b a = true := htr b c a hbc (hle c a (by rw [hsym]; exact hc))
          have hsab : same a b = true := by rw [hsame, hab, hba]; rfl
          rw [lastsL_dup hsym hst a b hsab, ← hS, ih]
          simp [dedupT, hany]
    · have hany' : ∀ c ∈ T, same a c = false := fun c hc => by
        cases h : same a c
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨c, hc, h⟩) hany
      have h1 : ∀ p y, pre.getLast? = some p → (a :: post).head? = some y → same p y = false := by
        intro p y hp hy
        simp only [List.head?_cons, Option.some.injEq] at hy
        subst hy
        have := hpre p (List.mem_of_getLast? hp)
        rw [hsame, this, Bool.and_false]
      have h2 : ∀ p y, pre.getLast? = some p → post.head? = some y → same p y = false := by
        intro p y hp hy
        cases h : same p y
        · rfl
        · have hay := hpost y hy
          have hyp : le y p = true := hle y p (by rw [hsym]; exact h)
          have := hpre p (List.mem_of_getLast? hp)
          rw [htr a y p hay hyp] at this
          cases this
      have h3 : lastsL same (a :: post) = a :: lastsL same post := by
        cases post with
        | nil => rfl
        | cons y r =>
          have : same a y = false := hany' y (hST y (by simp))
          simp [lastsL, this]
      have hperm : (lastsL same (pre ++ a :: post)).Perm (a :: lastsL same (pre ++ post)) := by
        rw [lastsL_append (pre := pre) (q := a :: post) h1, lastsL_append (pre := pre) (q := post) h2, h3]
        exact List.perm_middle
      have hsub : ∀ b ∈ lastsL same (pre ++ post), b ∈ T := fun b hb => hST b ((lastsL_sublist _).subset hb)
      have hnodT : (T.map idx).Nodup := by
        rw [List.Nodup, List.pairwise_map]
        exact hT.of_cons.imp (fun h => Nat.ne_of_lt h)
      have hnod : ((a :: lastsL same (pre ++ post)).map idx).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hm
          obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
          have := hmin b (hsub b hb)
          omega
        · have hs : ((lastsL same (pre ++ post)).map idx).Sublist ((isort le T).map idx) := by
            rw [hS]; exact (lastsL_sublist _).map idx
          exact hs.nodup (((isort_perm T).map idx).nodup_iff.mpr hnodT)
      rw [← isort_perm_eq hperm.symm hnod, isort_cons_min a _ (fun b hb => hmin b (hsub b hb)), ← hS, ih]
      have : T.any (same a) = false := by simpa using hany
      simp [dedupT, this]

end main


/-! ## rmap:vtext as a function of objects: a text no other object has -/

mutual
/-- The text rmap:vtext gives an object (its doc): a number as n, its digits and ;, a text as s, its length, : and
itself, a sequence as q, its length, : and its members' texts. -/
def vt : Obj → String
  | .a s => "".intercalate ["s", toString (Int.ofNat s.toList.length), ":", s]
  | .n k => "".intercalate ["n", toString (Int.ofNat k), ";"]
  | .q xs => "".intercalate ("q" :: toString (Int.ofNat xs.length) :: ":" :: vts xs)
/-- The members' texts. -/
def vts : List Obj → List String
  | [] => []
  | x :: xs => vt x :: vts xs
end

theorem vts_eq : ∀ xs : List Obj, vts xs = xs.map vt
  | [] => rfl
  | x :: xs => by rw [vts, vts_eq xs]; rfl

/-- The digits of a number. -/
abbrev dg (k : Nat) : List Char := Nat.toDigits 10 k

theorem toList_toString (k : Nat) : ((k : Int).repr).toList = dg k := by
  rw [Int.repr_eq_ite]
  simp [Nat.toList_repr]

theorem intercalate_nil_sep : ∀ l : List (List Char), ([] : List Char).intercalate l = l.flatten
  | [] => rfl
  | [a] => by simp
  | a :: b :: l => by
    rw [List.intercalate_cons_cons, intercalate_nil_sep (b :: l)]; simp

theorem vt_n (k : Nat) : (vt (.n k)).toList = 'n' :: (dg k ++ ';' :: []) := by
  simp [vt, toList_toString]

theorem vt_a (s : String) : (vt (.a s)).toList = 's' :: (dg s.toList.length ++ ':' :: s.toList) := by
  simp [vt, toList_toString]

theorem vt_q (xs : List Obj) :
    (vt (.q xs)).toList = 'q' :: (dg xs.length ++ ':' :: (xs.map fun x => (vt x).toList).flatten) := by
  simp [vt, toList_toString, vts_eq, intercalate_nil_sep, Function.comp_def]

theorem dg_digit (k : Nat) : ∀ c ∈ dg k, c.isDigit = true :=
  fun _ hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem dg_inj {j k : Nat} (h : dg j = dg k) : j = k := by
  have hj := Nat.ofDigitChars_ten_toDigits (n := j)
  have hk := Nat.ofDigitChars_ten_toDigits (n := k)
  simp only [dg] at h
  rw [h] at hj
  exact hj.symm.trans hk

theorem digits_split : ∀ (d₁ d₂ : List Char) (c₁ c₂ : Char) (r₁ r₂ : List Char),
    (∀ c ∈ d₁, c.isDigit = true) → (∀ c ∈ d₂, c.isDigit = true) → c₁.isDigit = false → c₂.isDigit = false →
    d₁ ++ c₁ :: r₁ = d₂ ++ c₂ :: r₂ → d₁ = d₂ ∧ c₁ = c₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, _, _, _, _, h => by simp at h; exact ⟨rfl, h.1, h.2⟩
  | [], d :: _, _, _, _, _, _, h₂, h₃, _, h => by
    simp at h; rw [h.1] at h₃; rw [h₂ d (by simp)] at h₃; cases h₃
  | d :: _, [], _, _, _, _, h₁, _, _, h₄, h => by
    simp at h; rw [← h.1] at h₄; rw [h₁ d (by simp)] at h₄; cases h₄
  | d :: d₁, e :: d₂, c₁, c₂, r₁, r₂, h₁, h₂, h₃, h₄, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2, e3⟩ := digits_split d₁ d₂ c₁ c₂ r₁ r₂ (fun c hc => h₁ c (by simp [hc]))
      (fun c hc => h₂ c (by simp [hc])) h₃ h₄ h
    exact ⟨by rw [e1], e2, e3⟩

theorem dg_split {j k : Nat} {c : Char} (hc : c.isDigit = false) {r₁ r₂ : List Char}
    (h : dg j ++ c :: r₁ = dg k ++ c :: r₂) : j = k ∧ r₁ = r₂ := by
  obtain ⟨e1, -, e3⟩ := digits_split _ _ c c r₁ r₂ (dg_digit j) (dg_digit k) hc hc h
  exact ⟨dg_inj e1, e3⟩

mutual
/-- No object's text is a proper prefix of another's, so a text followed by anything is read back to one object. -/
theorem vt_prefix : ∀ (a b : Obj) (r r' : List Char), (vt a).toList ++ r = (vt b).toList ++ r' → a = b ∧ r = r'
  | .n j, .n k, r, r', h => by
    simp only [vt_n, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨e, e'⟩ := dg_split (by decide) h
    subst e; exact ⟨rfl, e'⟩
  | .a s, .a t, r, r', h => by
    simp only [vt_a, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨e, e'⟩ := dg_split (by decide) h
    obtain ⟨e1, e2⟩ := List.append_inj e' e
    exact ⟨by rw [String.toList_inj.mp e1], e2⟩
  | .q xs, .q ys, r, r', h => by
    simp only [vt_q, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
    obtain ⟨e, e'⟩ := dg_split (by decide) h
    obtain ⟨e1, e2⟩ := vts_prefix xs ys r r' e e'
    exact ⟨by rw [e1], e2⟩
  | .n _, .a _, _, _, h | .n _, .q _, _, _, h | .a _, .n _, _, _, h | .a _, .q _, _, _, h
  | .q _, .n _, _, _, h | .q _, .a _, _, _, h => by
    simp [vt_n, vt_a, vt_q] at h
theorem vts_prefix : ∀ (xs ys : List Obj) (r r' : List Char), xs.length = ys.length →
    (xs.map fun x => (vt x).toList).flatten ++ r = (ys.map fun x => (vt x).toList).flatten ++ r' → xs = ys ∧ r = r'
  | [], [], _, _, _, h => by simpa using h
  | x :: xs, y :: ys, r, r', hl, h => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
    obtain ⟨e1, e2⟩ := vt_prefix x y _ _ h
    subst e1
    obtain ⟨e3, e4⟩ := vts_prefix xs ys r r' (by simpa using hl) e2
    exact ⟨by rw [e3], e4⟩
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
end

theorem vt_inj {a b : Obj} (h : vt a = vt b) : a = b :=
  (vt_prefix a b [] [] (by rw [h])).1

mutual
theorem beq_iff : ∀ a b : Obj, Obj.beq a b = true ↔ a = b
  | .a s, .a t => by simp [Obj.beq]
  | .n j, .n k => by simp [Obj.beq]
  | .q xs, .q ys => by rw [Obj.beq, beqList_iff xs ys]; simp
  | .a _, .n _ | .a _, .q _ | .n _, .a _ | .n _, .q _ | .q _, .a _ | .q _, .n _ => by simp [Obj.beq]
theorem beqList_iff : ∀ xs ys : List Obj, Obj.beq.beqList xs ys = true ↔ xs = ys
  | [], [] => by simp [Obj.beq.beqList]
  | x :: xs, y :: ys => by
    rw [Obj.beq.beqList, Bool.and_eq_true, beq_iff x y, beqList_iff xs ys]; simp
  | [], _ :: _ | _ :: _, [] => by simp [Obj.beq.beqList]
end

/-- Two objects are beq exactly when their texts are equal. -/
theorem beq_vt (a b : Obj) : Obj.beq a b = (vt a == vt b) := by
  cases h : Obj.beq a b
  · symm; simp only [beq_eq_false_iff_ne]; intro e; rw [vt_inj e] at h
    have := (beq_iff b b).mpr rfl; rw [this] at h; cases h
  · rw [(beq_iff a b).mp h]; simp

/-! ## theta:dedup_sorted's pipeline, as lists -/

theorem ins_map {β γ : Type} {le : β → β → Bool} {le' : γ → γ → Bool} (f : β → γ)
    (h : ∀ a b, le' (f a) (f b) = le a b) (a : β) : ∀ l : List β, ins le' (f a) (l.map f) = (ins le a l).map f
  | [] => rfl
  | b :: l => by
    simp only [List.map_cons, ins, h]
    split <;> simp [ins_map f h a l]

theorem isort_map {β γ : Type} {le : β → β → Bool} {le' : γ → γ → Bool} (f : β → γ)
    (h : ∀ a b, le' (f a) (f b) = le a b) : ∀ l : List β, isort le' (l.map f) = (isort le l).map f
  | [] => rfl
  | a :: l => by simp only [List.map_cons, isort, isort_map f h l, ins_map f h]

/-- Text order, as le answers it on two texts. -/
def leS (a b : String × Nat × Obj) : Bool := compare a.1 b.1 != .gt
/-- Equal texts, as eq answers on two texts. -/
def sameS (a b : String × Nat × Obj) : Bool := a.1 == b.1

theorem cmp_le (s t : String) : (compare s t != .gt) = decide (s ≤ t) := by
  have := Std.LawfulOrderOrd.isLE_compare s t
  cases h : compare s t <;> simp_all [Ordering.isLE]

theorem leS_tot (a b : String × Nat × Obj) (h : leS a b = false) : leS b a = true := by
  simp only [leS, cmp_le, decide_eq_false_iff_not, decide_eq_true_eq] at h ⊢
  rcases Std.le_total (a := a.1) (b := b.1) with h' | h'
  · exact absurd h' h
  · exact h'

theorem leS_trans (a b c : String × Nat × Obj) (h₁ : leS a b = true) (h₂ : leS b c = true) : leS a c = true := by
  simp only [leS, cmp_le, decide_eq_true_eq] at h₁ h₂ ⊢
  exact Std.le_trans h₁ h₂

theorem sameS_le (a b : String × Nat × Obj) : sameS a b = (leS a b && leS b a) := by
  simp only [sameS, leS, cmp_le]
  by_cases h : a.1 = b.1
  · simp [h, Std.le_refl]
  · have : ¬ (a.1 ≤ b.1 ∧ b.1 ≤ a.1) := fun ⟨h₁, h₂⟩ => h (Std.le_antisymm h₁ h₂)
    have hb : (a.1 == b.1) = false := by simpa using h
    rw [hb]
    cases h₁ : decide (a.1 ≤ b.1) <;> cases h₂ : decide (b.1 ≤ a.1) <;> simp_all

/-- The members with their texts and positions, counted from s. -/
def trip : Nat → List Obj → List (String × Nat × Obj)
  | _, [] => []
  | s, x :: xs => (vt x, s, x) :: trip (s + 1) xs

theorem trip_ge : ∀ (s : Nat) (xs : List Obj), ∀ t ∈ trip s xs, s ≤ t.2.1
  | _, [] => by simp [trip]
  | s, x :: xs => by
    intro t ht
    simp only [trip, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact Nat.le_refl _
    · have := trip_ge (s + 1) xs t ht; omega

theorem trip_pairwise : ∀ (s : Nat) (xs : List Obj), (trip s xs).Pairwise (fun a b => a.2.1 < b.2.1)
  | _, [] => .nil
  | s, x :: xs => List.Pairwise.cons (fun t ht => by have := trip_ge (s + 1) xs t ht; simp; omega)
      (trip_pairwise (s + 1) xs)

theorem trip_any (x : Obj) (s : Nat) : ∀ (t : Nat) (xs : List Obj),
    (trip t xs).any (sameS (vt x, s, x)) = xs.any (Obj.beq x)
  | _, [] => rfl
  | t, y :: xs => by
    simp only [trip, List.any_cons, trip_any x s (t + 1) xs, sameS, beq_vt]

theorem dedupT_trip : ∀ (s : Nat) (xs : List Obj), (dedupT sameS (trip s xs)).map (·.2.2) = dedupL xs
  | _, [] => rfl
  | s, x :: xs => by
    simp only [trip, dedupT, dedupL, trip_any]
    split <;> simp [dedupT_trip (s + 1) xs]

/-- What theta:dedup_sorted computes, as lists: sorted by text, the last of each run of equal texts, sorted by
position, is dedupL. -/
theorem dedup_sort (xs : List Obj) :
    (isort (leP (·.2.1)) (lastsL sameS (isort leS (trip 1 xs)))).map (·.2.2) = dedupL xs := by
  rw [lasts_sort leS_tot leS_trans sameS_le _ (trip_pairwise 1 xs), dedupT_trip]

end DS
end Core
