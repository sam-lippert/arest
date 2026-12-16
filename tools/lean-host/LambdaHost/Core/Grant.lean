import LambdaHost.Core.Root
/-
WHO MAY READ AND WHO MAY FIRE IS READ OFF THE POPULATION. An app designates the fact type that answers authorization by
an instance fact of the app, `App answers authorization with Fact Type` (designFT), held in its population as any
fact is; the schema does not name it. The engine reads that designation off the population a request is answered over
(auth:authorized), and so does this module, off the population an app commits.

A grant is a fact ⟨caller, operation⟩ of a designated fact type (grantRows). Reading and firing are different
operations, as in the engine: reading is the operation readOp ("GET", the operation auth:op_of_link gives a navigation
link), and firing a transition is the operation of its label, its event (Core.Controls). Where the population holds no
designation the app is open, as an app that designates no authorization fact type is (auth:default_policy): every
caller may read and fire. Where it holds one, the empty caller holds no permission, as the engine's gate refuses it,
and any other caller may read exactly where it holds ⟨caller, readOp⟩ (mayRead). The engine reads the first
designation fact; here every designation fact held is read, and the two agree wherever every designation fact the
population holds designates the fact type the first does (OneDesign: mayRead_first, and grantRows_first for each
grant), and the grants are the same list where it holds at most one (grantRows_eq_first). Only binary
designations, ⟨caller, operation⟩, are modeled: a unary one (permission inherent to the user) and a ternary one (an
operation on a resource) are out of scope.

A rule may derive grants, as an app grants authorization by rules over its designated fact type (a role's grants, an
owner's, a tenant's). Where no rule derives the designation fact type (NoDesign), every round leaves the designation as
it was, and since rounds only add facts, a caller who may read still may after more rounds or more rules (mayRead_mono):
that is all closure under extension needs. The engine's admission does not ask it, and admits an extension with such a
rule; noDesignB is the test that decides it, for a caller that wants closure. Where no rule derives a designated fact
type either (GrantsAsserted), the grants too are left as they were (grantRows_close), so the grants of what an app
commits are those of the population and the input.
-/
namespace Core
open Mu Algebra

/-- The fact type whose facts ⟨app, fact type⟩ designate the fact type that answers authorization. -/
def designFT : String := "AppAnswersAuthorizationWithFactType"

/-- The operation of reading, as the engine names a navigation link's (auth:op_of_link). -/
def readOp : String := "GET"

/-- The designation facts a population holds. -/
def designRows (M : List Fact) : List (List String) := ofType M designFT

/-- The grants a population holds: the facts of every fact type it designates. -/
def grantRows (M : List Fact) : List (List String) := (designRows M).flatMap fun r => ofType M (r.getD 1 "")

/-- Whether the caller may read: every caller where no designation is held; otherwise a caller other than the empty one
holding ⟨caller, readOp⟩. -/
def mayRead (c : String) (M : List Fact) : Bool :=
  (designRows M).isEmpty || (c != "" && (grantRows M).contains [c, readOp])

/-! ## Grants that no rule derives -/

/-- A round adds no fact of a fact type no rule derives. -/
theorem ofType_step_notDerived (R : List Join.JRule) (Q : List Fact) (ft : String) (h : ∀ r ∈ R, r.head ≠ ft) :
    ofType (stepSpec R Q) ft = ofType Q ft := by
  have : (R.flatMap (Join.derive Q)).filter (·.1 == ft) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    rw [(derive_shape hx).1]
    simpa using h r hr
  simp only [stepSpec, ofType, List.filter_append, this, List.append_nil]

theorem ofType_iter_notDerived (R : List Join.JRule) (ft : String) (h : ∀ r ∈ R, r.head ≠ ft) :
    ∀ (n : Nat) (P : List Fact), ofType (iterSpec R n P) ft = ofType P ft
  | 0, _ => rfl
  | n + 1, P => (ofType_step_notDerived R _ ft h).trans (ofType_iter_notDerived R ft h n P)

/-- No rule derives the designation fact type. -/
def NoDesign (R : List Join.JRule) : Prop := ∀ r ∈ R, r.head ≠ designFT

/-- Whether no rule derives the designation fact type, as a test. -/
def noDesignB (R : List Join.JRule) : Bool := R.all fun r => r.head != designFT

theorem noDesignB_iff (R : List Join.JRule) : noDesignB R = true ↔ NoDesign R := by
  simp [noDesignB, NoDesign]

/-- No rule derives the designation fact type or a fact type the population designates. -/
def GrantsAsserted (R : List Join.JRule) (P : List Fact) : Prop :=
  ∀ ru ∈ R, ru.head ≠ designFT ∧ ∀ r ∈ designRows P, ru.head ≠ r.getD 1 ""

theorem flatMap_congr_mem {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      flatMap_congr_mem f g xs (fun y hy => h y (by simp [hy]))]

/-- Where no rule derives them, the designation and the grants after any rounds are the population's. -/
theorem grantRows_iter (R : List Join.JRule) (P : List Fact) (h : GrantsAsserted R P) (n : Nat) :
    designRows (iterSpec R n P) = designRows P ∧ grantRows (iterSpec R n P) = grantRows P := by
  have hd : designRows (iterSpec R n P) = designRows P :=
    ofType_iter_notDerived R designFT (fun ru hr => (h ru hr).1) n P
  refine ⟨hd, ?_⟩
  unfold grantRows
  rw [hd]
  exact flatMap_congr_mem _ _ _ fun r hr => ofType_iter_notDerived R _ (fun ru hru => (h ru hru).2 r hr) n P

theorem designRows_iter (R : List Join.JRule) (h : NoDesign R) (n : Nat) (P : List Fact) :
    designRows (iterSpec R n P) = designRows P :=
  ofType_iter_notDerived R designFT h n P

theorem ofType_sub {M M' : List Fact} (hs : Finiteness.Sub M M') {g : String} {x : List String}
    (h : x ∈ ofType M g) : x ∈ ofType M' g := by
  simp only [ofType, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨f, ⟨hf, hg⟩, rfl⟩ := h
  exact ⟨f, ⟨hs _ hf, hg⟩, rfl⟩

/-- Over the same designation, a population holding more holds every grant the smaller one does. -/
theorem grantRows_mono {M M' : List Fact} (hd : designRows M = designRows M') (hs : Finiteness.Sub M M')
    {x : List String} (h : x ∈ grantRows M) : x ∈ grantRows M' := by
  unfold grantRows at h ⊢
  rw [← hd]
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨r, hr, ofType_sub hs hx⟩

/-- Over the same designation, a caller who may read a population may read any population holding it. -/
theorem mayRead_mono {M M' : List Fact} (hd : designRows M = designRows M') (hs : Finiteness.Sub M M') (c : String)
    (h : mayRead c M = true) : mayRead c M' = true := by
  unfold mayRead at h ⊢
  rw [← hd]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, grantRows_mono hd hs h2⟩

/-- Every designation fact the population holds designates the fact type its first does: it designates one fact type,
however often and for whichever app it says so. -/
def OneDesign (M : List Fact) : Prop :=
  ∀ r ∈ designRows M, ∃ r0, (designRows M).head? = some r0 ∧ r.getD 1 "" = r0.getD 1 ""

/-- The grants, as the engine reads the designation: those of its first fact only. -/
def grantRowsFirst (M : List Fact) : List (List String) :=
  match (designRows M).head? with
  | none => []
  | some r => ofType M (r.getD 1 "")

/-- Where every designation fact is the first, a grant of any of them is a grant of the first. -/
theorem grantRows_first (M : List Fact) (h : OneDesign M) (x : List String) :
    x ∈ grantRows M ↔ x ∈ grantRowsFirst M := by
  unfold grantRows grantRowsFirst
  unfold OneDesign at h
  cases hm : designRows M with
  | nil => simp
  | cons r0 rs =>
    rw [hm] at h
    simp only [List.head?_cons, List.mem_flatMap]
    constructor
    · rintro ⟨r, hr, hx⟩
      obtain ⟨r1, h1, h2⟩ := h r hr
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [← h2]
      exact hx
    · intro hx
      exact ⟨r0, List.mem_cons_self, hx⟩

/-- Where the population holds at most one designation fact, the grants are the first's, as a list. -/
theorem grantRows_eq_first (M : List Fact) (h : (designRows M).length ≤ 1) : grantRows M = grantRowsFirst M := by
  unfold grantRows grantRowsFirst
  cases hm : designRows M with
  | nil => simp
  | cons r rs =>
    cases rs with
    | nil => simp
    | cons _ _ => rw [hm] at h; simp at h

/-- Whether the caller may read, as the engine reads the designation: its first fact only. -/
def mayReadFirst (c : String) (M : List Fact) : Bool :=
  match (designRows M).head? with
  | none => true
  | some r => c != "" && (ofType M (r.getD 1 "")).contains [c, readOp]

/-- Where every designation fact is the first, reading every one is reading the first. -/
theorem mayRead_first (c : String) (M : List Fact) (h : OneDesign M) : mayRead c M = mayReadFirst c M := by
  have hg := grantRows_first M h [c, readOp]
  unfold grantRowsFirst at hg
  unfold mayRead mayReadFirst
  cases hm : designRows M with
  | nil => simp
  | cons r0 rs =>
    rw [hm] at hg
    simp only [List.head?_cons] at hg
    simp only [List.isEmpty_cons, Bool.false_or]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact hg

theorem mayRead_iter (R : List Join.JRule) (P : List Fact) (h : GrantsAsserted R P) (n : Nat) (c : String) :
    mayRead c (iterSpec R n P) = mayRead c P := by
  obtain ⟨hd, hg⟩ := grantRows_iter R P h n
  simp only [mayRead, hd, hg]

/-! ## Grants that no rule derives, after closing -/

/-- A closing round adds no fact of a fact type no rule derives. -/
theorem ofType_grow_notDerived (R : List Join.JRule) (s : List Fact) (ft : String) (h : ∀ r ∈ R, r.head ≠ ft) :
    ofType (growSpec R s) ft = ofType s ft := by
  have : (newSpec R s).filter (·.1 == ft) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp (mem_newSpec.mp hx).1
    rw [(derive_shape hx).1]
    simpa using h r hr
  simp only [growSpec, ofType, List.filter_append, this, List.append_nil]

/-- Closing leaves the facts of a fact type no rule derives as they were: a round adds only derived facts. -/
theorem ofType_closeN_notDerived (R : List Join.JRule) (ft : String) (h : ∀ r ∈ R, r.head ≠ ft) :
    ∀ (k : Nat) (s : List Fact), ofType (closeN R k s) ft = ofType s ft
  | 0, _ => rfl
  | k + 1, s => by
    unfold closeN
    split
    · rfl
    · exact (ofType_closeN_notDerived R ft h k _).trans (ofType_grow_notDerived R s ft h)

/-- Where no rule derives them, the designation and the grants of the stratified model are the population's. -/
theorem grantRows_close (R : List Join.JRule) (P : List Fact) (h : GrantsAsserted R P) :
    designRows (stratSpec R P) = designRows P ∧ grantRows (stratSpec R P) = grantRows P := by
  have hd : designRows (stratSpec R P) = designRows P :=
    ofType_stratSpec R P (fun ru hr => (h ru hr).1)
  refine ⟨hd, ?_⟩
  unfold grantRows
  rw [hd]
  exact flatMap_congr_mem _ _ _ fun r hr => ofType_stratSpec R P (fun ru hru => (h ru hru).2 r hr)

/-- Where no rule derives the designation fact type or one a population designates, the stratified model of its
entered facts holds its designations and grants. -/
theorem grantRows_entered (R : List Join.JRule) (P : List Fact) (h : GrantsAsserted R P) :
    designRows (stratSpec R (entered R P)) = designRows P ∧ grantRows (stratSpec R (entered R P)) = grantRows P := by
  have hd : designRows (entered R P) = designRows P := ofType_entered R P designFT fun ru hr => (h ru hr).1
  have hg : GrantsAsserted R (entered R P) := fun ru hr => ⟨(h ru hr).1, fun r hrd => (h ru hr).2 r (hd ▸ hrd)⟩
  obtain ⟨h1, h2⟩ := grantRows_close R (entered R P) hg
  refine ⟨h1.trans hd, h2.trans ?_⟩
  unfold grantRows
  rw [hd]
  exact flatMap_congr_mem _ _ _ fun r hr => ofType_entered R P _ fun ru hru => (h ru hru).2 r hr

/-- Where no rule derives the designation fact type, the stratified model leaves the designation as it was. -/
theorem designRows_close (R : List Join.JRule) (h : NoDesign R) (P : List Fact) :
    designRows (stratSpec R P) = designRows P :=
  ofType_stratSpec R P h

/-- Where no rule derives the designation fact type or a designated one, who may read the stratified model is who may
read the population. -/
theorem mayRead_close (R : List Join.JRule) (P : List Fact) (h : GrantsAsserted R P) (c : String) :
    mayRead c (stratSpec R P) = mayRead c P := by
  obtain ⟨hd, hg⟩ := grantRows_close R P h
  simp only [mayRead, hd, hg]

/-- Where no rule derives the designation fact type, the stratified model of a population's entered facts holds its
designations. -/
theorem designRows_entered (R : List Join.JRule) (h : NoDesign R) (P : List Fact) :
    designRows (stratSpec R (entered R P)) = designRows P :=
  (designRows_close R h _).trans (ofType_entered R P designFT h)

/-- Where no rule derives the designation fact type or a designated one, who may read the stratified model of a
population's entered facts is who may read the population. -/
theorem mayRead_entered (R : List Join.JRule) (P : List Fact) (h : GrantsAsserted R P) (c : String) :
    mayRead c (stratSpec R (entered R P)) = mayRead c P := by
  obtain ⟨hd, hg⟩ := grantRows_entered R P h
  simp only [mayRead, hd, hg]

/-- Where no rule or aggregate derives the designation fact type or a designated one, the designation and the grants of
the model are the population's. -/
theorem grantRows_modelSpec (S : CSchema) (P : List Fact) (h : GrantsAsserted S.lv P) :
    designRows (modelSpec S P) = designRows P ∧ grantRows (modelSpec S P) = grantRows P := by
  have hd : designRows (modelSpec S P) = designRows P := ofType_modelSpec S P fun ru hr => (h ru hr).1
  refine ⟨hd, ?_⟩
  unfold grantRows
  rw [hd]
  exact flatMap_congr_mem _ _ _ fun r hr => ofType_modelSpec S P fun ru hru => (h ru hru).2 r hr

/-- Where no rule or aggregate derives the designation fact type or a designated one, who may read the model is who may
read the population. -/
theorem mayRead_modelSpec (S : CSchema) (P : List Fact) (h : GrantsAsserted S.lv P) (c : String) :
    mayRead c (modelSpec S P) = mayRead c P := by
  obtain ⟨hd, hg⟩ := grantRows_modelSpec S P h
  simp only [mayRead, hd, hg]

/-- Where no rule or aggregate derives the designation fact type or one a population designates, the model of its
entered facts holds its designations and grants. -/
theorem grantRows_model (S : CSchema) (P : List Fact) (h : GrantsAsserted S.lv P) :
    designRows (modelSpec S (entered S.lv P)) = designRows P ∧
      grantRows (modelSpec S (entered S.lv P)) = grantRows P := by
  have hd : designRows (entered S.lv P) = designRows P := ofType_entered S.lv P designFT fun ru hr => (h ru hr).1
  have hm : designRows (modelSpec S (entered S.lv P)) = designRows (entered S.lv P) :=
    ofType_modelSpec S _ fun ru hr => (h ru hr).1
  refine ⟨hm.trans hd, ?_⟩
  unfold grantRows
  rw [hm, hd]
  exact flatMap_congr_mem _ _ _ fun r hr =>
    (ofType_modelSpec S _ fun ru hru => (h ru hru).2 r hr).trans
      (ofType_entered S.lv P _ fun ru hru => (h ru hru).2 r hr)

/-- Where no rule or aggregate derives the designation fact type or a designated one, who may read the model of a
population's entered facts is who may read the population. -/
theorem mayRead_model (S : CSchema) (P : List Fact) (h : GrantsAsserted S.lv P) (c : String) :
    mayRead c (modelSpec S (entered S.lv P)) = mayRead c P := by
  obtain ⟨hd, hg⟩ := grantRows_model S P h
  simp only [mayRead, hd, hg]

/-! ## The read test as a form -/

theorem member_rows (x : List String) (ys : List (List String)) :
    prim "member" (.q [row x, .q (ys.map row)]) = some (tv (ys.contains x)) := by
  simp only [prim]
  congr 2
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.map_cons, List.any_cons, List.contains_cons, ← ih, beq_rows]

/-- A population's facts, each as the row of its fact type and values. -/
theorem popObj_rows (M : List Fact) : popObj M = .q ((M.map fun f => f.1 :: f.2).map row) := by
  simp [popObj, List.map_map, Function.comp_def, Fact.obj, row]

theorem contains_ofType (M : List Fact) (g : String) (x : List String) :
    (ofType M g).contains x = (M.map fun f => f.1 :: f.2).contains (g :: x) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  simp only [ofType, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨f, ⟨hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, he⟩
    injection he with h1 h2
    exact ⟨f, ⟨hf, h1⟩, h2⟩

theorem contains_grantRows (M : List Fact) (x : List String) :
    (grantRows M).contains x = (designRows M).any fun r => (ofType M (r.getD 1 "")).contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
  simp only [grantRows, List.mem_flatMap, List.contains_iff_mem]

theorem not_isEmpty_filter {α : Type} (l : List α) (p : α → Bool) : (!(l.filter p).isEmpty) = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p a <;> simp [hp, ih]

/-- On ⟨a designation row, the population⟩: whether the population holds ⟨caller, readOp⟩ of the designated fact type. -/
def okT (c : String) : Form :=
  .comp (.prim "member")
    (.pair (.comp (.prim "apndl") (.pair (.comp (.sel 2) (.sel 1)) (.const (row [c, readOp])))) (.sel 2))

/-- On the population: the designation rows under which the caller holds ⟨caller, readOp⟩, each with the population. -/
def witnessF (c : String) : Form :=
  .comp (.filter (okT c)) (.comp (.prim "distr") (.pair (rowsF designFT) (.prim "id")))

/-- On the population: whether the caller may read, the designation and the caller's grant tested once. -/
def allowF (c : String) : Form :=
  .cond (.comp (.prim "null") (rowsF designFT)) (.const T)
    (if c = "" then .const F else .comp (.prim "not") (.comp (.prim "null") (witnessF c)))

theorem okT_val (c : String) (r : List String) (hr : r.length = 2) (M : List Fact) :
    evF (okT c) (.q [row r, popObj M]) =
      some (tv ((M.map fun f => f.1 :: f.2).contains (r.getD 1 "" :: [c, readOp]))) := by
  match r, hr with
  | [a, g], _ =>
    have e1 : evF (.comp (.sel 2) (.sel 1)) (.q [row [a, g], popObj M]) = some (.a g) := rfl
    have e2 : evF (.sel 2) (.q [row [a, g], popObj M]) = some (popObj M) := rfl
    simp only [okT, evF_comp, evF_pair, e1, e2, evF_const, Option.bind_some, evF_prim]
    rw [popObj_rows]
    exact member_rows (g :: [c, readOp]) _

theorem witness_correct (c : String) (M : List Fact) (h : Binary M designFT) :
    evF (witnessF c) (popObj M) = some (.q (((designRows M).filter fun r =>
      (M.map fun f => f.1 :: f.2).contains (r.getD 1 "" :: [c, readOp])).map fun r => .q [row r, popObj M])) := by
  rw [witnessF, evF_comp, evF_comp, evF_pair, rows_correct, Option.bind_some, evF_prim, prim_id, Option.bind_some,
    Option.bind_some, evF_prim, prim_distr, Option.bind_some, List.map_map, evF_filter _ _ (by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      show (evF (okT c) (.q [row r, popObj M])).isSome = true
      rw [okT_val c r (h r hr)]; rfl), List.filter_map]
  congr 3
  apply List.filter_congr
  intro r hr
  show holds (evF (okT c) (.q [row r, popObj M])) = _
  rw [okT_val c r (h r hr), holds_tv]

/-- The read test answers whether the caller may read, on every population whose designation facts are binary. -/
theorem allow_correct (c : String) (M : List Fact) (h : Binary M designFT) :
    evF (allowF c) (popObj M) = some (tv (mayRead c M)) := by
  have hn : evF (.comp (.prim "null") (rowsF designFT)) (popObj M) = some (tv (designRows M).isEmpty) := by
    rw [evF_comp, rows_correct, Option.bind_some, evF_prim, prim_null, List.isEmpty_map]; rfl
  unfold allowF mayRead
  cases he : (designRows M).isEmpty
  · rw [he] at hn
    rw [evF_cond_F _ _ _ _ hn]
    by_cases hc : c = ""
    · simp only [hc, ↓reduceIte, evF_const]; rfl
    · have hc' : (c != "") = true := bne_iff_ne.mpr hc
      simp only [hc, ↓reduceIte, evF_comp, witness_correct c M h, Option.bind_some, evF_prim, prim_null,
        List.isEmpty_map, prim_not, not_isEmpty_filter, Bool.false_or, contains_grantRows, contains_ofType, hc',
        Bool.true_and]
  · rw [he] at hn
    rw [evF_cond_T _ _ _ _ hn, evF_const]
    rfl

end Core
