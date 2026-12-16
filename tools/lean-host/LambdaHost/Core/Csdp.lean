import LambdaHost.Core.Rmap
import LambdaHost.Core.AST
/-!
CSDP, HALPIN'S CONCEPTUAL SCHEMA DESIGN PROCEDURE: ITS CHECKS, DECIDED OVER THE READINGS AND THE FACTS THEY SAY.

Halpin (2001, Sections 3.3 to 7.1) designs a schema in seven steps, each closing with a check: (1) transform familiar
examples into elementary facts, and apply quality checks; (2) draw the fact types, and apply a population check; (3)
check for entity types that should be combined, and note any arithmetic derivations; (4) add uniqueness constraints, and
check the arity of fact types; (5) add mandatory role constraints, and check for logical derivations; (6) add value, set
comparison and subtyping constraints; (7) add other constraints and perform final checks. The procedure writes readings,
and the examples it starts from are facts said in them (Obj.fact): the checks stated here are decided over both.

Step 1. Each example is read as a fact of the fact type its reading names, its values in the order of the reading the
  fact type is declared in where it is said in an alternate (instanceOf, factsOf). A fact said in a reading that names
  no fact type, or with a number of values its reading does not have, is not read (unreadOf). The facts read are typed
  on the readings' fact types (factsOf_typed): each is an atomic fact of a declared fact type, with a value for each of
  its roles.
Step 2. The population check: the facts the examples say, closed under the schema's rules and aggregates, satisfy its
  constraints (popCheck). The app answers it: booted with FILE empty and given the examples, its first step's output is
  create's verdict, T exactly where the check passes (csdp_step).
Step 4. The arity check, Halpin's n-1 rule (Section 4.5): each uniqueness constraint spans at least n-1 of the n roles
  of its fact type (arityB), and only roles it has (keysInB). Halpin sketches why: a key shorter than that leaves two
  roles outside it, and the fact table is the join of the key paired with one of them and the key paired with the rest,
  since two rows that agree on the key are one. split_of_key proves it of every population that satisfies the
  uniqueness, and n_minus_one gives the two smaller role sets, so a fact type that fails the check is not elementary: it
  splits over every population the schema admits (split_of_arity).
The fact types the mandatory constraints read are binary (coversB), the rules derive facts of each fact type's arity
  (rulesTypedB), and so do the aggregates (aggsArityB): each decided, each the hypothesis the app's step needs of the
  signature (Core.AST).

Not stated: steps 3, 5, 6 and 7 past the population check, which their constraints join: whether two entity types should
be combined, and whether a fact type is derivable, are the modeler's judgments; the n-1 rule is sufficient for a split,
not necessary, as a fact type with an embedded functional dependency splits as well (Halpin's Figure 4.50), so passing
the check does not make a fact type elementary. Of AREST's additions to the procedure, process modeling as a substep,
objectification as Halpin's 2020 note restricts it, and inference said as "is consistent with" or "follows from" are not
read by the parser (LambdaHost.Verbalization), so no check of them is stated here.
-/
namespace Core
open Verbalization (BReading)

/-! ## Step 1: the examples as elementary facts -/

/-- A fact the readings say, as the core reads it: in the fact type its reading names, its values in the order of the
reading the fact type is declared in where it is said in an alternate (Join.toPrim), where it has a value for each of
its reading's roles. -/
def instanceOf (objs : List Verbalization.Obj) : Verbalization.Obj → Option Fact
  | .fact r vs =>
    if vs.length = (Join.nounsOf r).length then
      (Join.resolve objs r).map fun kp => (kp.1, match kp.2 with
        | none => vs
        | some pq => Join.toPrim pq.2 vs)
    else none
  | _ => none

/-- The facts the readings say, read. -/
def factsOf (objs : List Verbalization.Obj) : List Fact := objs.filterMap (instanceOf objs)

/-- The facts the readings say that are not read: said in a reading that names no fact type, or with a number of values
the reading does not have. -/
def unreadOf (objs : List Verbalization.Obj) : List Verbalization.Obj :=
  objs.filter fun o => match o with
    | .fact _ _ => (instanceOf objs o).isNone
    | _ => false

/-- Each fact the readings say is read or listed unread. -/
theorem read_or_unread {objs : List Verbalization.Obj} {r : BReading} {vs : List String}
    (h : Verbalization.Obj.fact r vs ∈ objs) :
    (∃ f, instanceOf objs (.fact r vs) = some f ∧ f ∈ factsOf objs) ∨ Verbalization.Obj.fact r vs ∈ unreadOf objs := by
  cases hi : instanceOf objs (.fact r vs) with
  | some f => exact .inl ⟨f, rfl, List.mem_filterMap.mpr ⟨_, h, hi⟩⟩
  | none => exact .inr (List.mem_filter.mpr ⟨h, by simp [hi]⟩)

theorem instanceOf_some {objs : List Verbalization.Obj} {o : Verbalization.Obj} {f : Fact}
    (h : instanceOf objs o = some f) : ∃ r vs k pq, o = .fact r vs ∧ vs.length = (Join.nounsOf r).length ∧
      Join.resolve objs r = some (k, pq) ∧ f = (k, match pq with
        | none => vs
        | some pq => Join.toPrim pq.2 vs) := by
  unfold instanceOf at h
  split at h
  · rename_i r vs
    split at h
    · rename_i hl
      obtain ⟨⟨k, pq⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨r, vs, k, pq, rfl, hl, hr, rfl⟩
    · cases h
  · cases h

theorem mem_declared_of_ftKey {objs : List Verbalization.Obj} {r : BReading} {k : String}
    (h : ftKey objs r = some k) : r ∈ declared objs := by
  unfold ftKey at h
  obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h
  exact List.isSome_idxOf?.mp (by rw [hi]; rfl)

/-- The signature declares the fact type a declared reading names with that reading's nouns. -/
theorem sigOf_ftKey {objs : List Verbalization.Obj} {r : BReading} {k : String} (h : ftKey objs r = some k) :
    sigOf (signatureOf objs) k = some ⟨k, Join.nounsOf r⟩ := by
  rw [sigOf_signatureOf, readingOf_of (mem_declared_of_ftKey h) h]
  rfl

/-- **Step 1.** The facts the readings say are typed on the readings' fact types: each has a value for each role of the
fact type its reading names. -/
theorem factsOf_typed (objs : List Verbalization.Obj) : TypedOn (signatureOf objs) (factsOf objs) := by
  intro f hf ft hs
  obtain ⟨o, -, ho⟩ := List.mem_filterMap.mp hf
  obtain ⟨r, vs, k, pq, rfl, hl, hr, rfl⟩ := instanceOf_some ho
  cases pq with
  | none =>
    rw [sigOf_ftKey (resolve_decl hr)] at hs
    cases hs
    exact hl
  | some pq =>
    obtain ⟨p, q⟩ := pq
    obtain ⟨prim, hk, hpq⟩ := resolve_alt hr
    rw [sigOf_ftKey hk] at hs
    cases hs
    simp [FactType.arity, Join.toPrim, (permOf_length hpq).2.1, (permOf_length hpq).2.2]

/-! ## Step 4: the arity check -/

/-- Two rows agree on the roles ps. -/
def Agree (ps : List Nat) (x y : List String) : Prop := ∀ i ∈ ps, x[i]? = y[i]?

/-- The uniqueness on the roles K holds of the rows R: two that agree on K are one. -/
def UniqueOn (K : List Nat) (R : List (List String)) : Prop := ∀ x ∈ R, ∀ y ∈ R, Agree K x y → x = y

/-- The join of the projections of R on the roles A and on the roles B holds r: a row of R agrees with r on A, and a
row of R agrees with it on B. -/
def InJoin (R : List (List String)) (A B : List Nat) (r : List String) : Prop :=
  (∃ a ∈ R, Agree A a r) ∧ ∃ b ∈ R, Agree B b r

/-- R, rows of n values, splits on the roles A and B: the join of its projections on them is R. -/
def SplitsOn (n : Nat) (R : List (List String)) (A B : List Nat) : Prop :=
  ∀ r : List String, r.length = n → (InJoin R A B r ↔ r ∈ R)

/-- Halpin's splitting by a key (2001, Section 4.5): rows of n values on which the uniqueness on K holds split on any
two role sets that each hold K and together hold every role, since two rows that agree on K are one. -/
theorem split_of_key {n : Nat} {R : List (List String)} {K A B : List Nat} (hR : ∀ x ∈ R, x.length = n)
    (hu : UniqueOn K R) (hA : ∀ i ∈ K, i ∈ A) (hB : ∀ i ∈ K, i ∈ B) (hc : ∀ i < n, i ∈ A ∨ i ∈ B) :
    SplitsOn n R A B := by
  intro r hr
  constructor
  · rintro ⟨⟨a, ha, hAa⟩, ⟨b, hb, hBb⟩⟩
    have hab : a = b := hu a ha b hb fun i hi => (hAa i (hA i hi)).trans (hBb i (hB i hi)).symm
    subst hab
    have he : a = r := List.ext_getElem? fun i => by
      by_cases hi : i < n
      · rcases hc i hi with h | h
        · exact hAa i h
        · exact hBb i h
      · rw [List.getElem?_eq_none (by rw [hR a ha]; omega), List.getElem?_eq_none (by omega)]
    exact he ▸ ha
  · intro hm
    exact ⟨⟨r, hm, fun _ _ => rfl⟩, ⟨r, hm, fun _ _ => rfl⟩⟩

/-- A key on K is shorter than n-1 of n roles: two roles or more are outside it. -/
def shortKey (n : Nat) (K : List Nat) : Bool := 2 ≤ ((List.range n).filter fun i => !K.contains i).length

theorem two_outside {n : Nat} {K : List Nat} (h : shortKey n K = true) :
    ∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ i ∉ K ∧ j ∉ K := by
  unfold shortKey at h
  generalize hL : (List.range n).filter (fun i => !K.contains i) = L at h
  have hnd : L.Nodup := hL ▸ List.nodup_range.filter _
  have hm : ∀ x ∈ L, x < n ∧ x ∉ K := fun x hx => by
    rw [← hL] at hx
    simpa using hx
  match L, h, hnd, hm with
  | i :: j :: _, _, hnd, hm =>
    have hij : i ≠ j := by
      intro e
      subst e
      simp at hnd
    obtain ⟨hi, hiK⟩ := hm i (by simp)
    obtain ⟨hj, hjK⟩ := hm j (by simp)
    exact ⟨i, j, hi, hj, hij, hiK, hjK⟩

/-- **Halpin's n-1 rule** (2001, Section 4.5). A uniqueness on K, roles of a fact type of n roles fewer than n-1 of
them, splits the fact type: there are two role sets, neither every role, such that every population of the fact type on
which the uniqueness holds is the join of its projections on them. So such a fact type is not elementary. -/
theorem n_minus_one {n : Nat} {K : List Nat} (hK : ∀ i ∈ K, i < n) (h : shortKey n K = true) :
    ∃ A B : List Nat, (∃ j < n, j ∉ A) ∧ (∃ i < n, i ∉ B) ∧
      ∀ R : List (List String), (∀ x ∈ R, x.length = n) → UniqueOn K R → SplitsOn n R A B := by
  obtain ⟨i, j, hi, hj, hij, hiK, hjK⟩ := two_outside h
  refine ⟨K ++ [i], (List.range n).filter (· ≠ i), ⟨j, hj, ?_⟩, ⟨i, hi, by simp⟩,
    fun R hR hu => split_of_key hR hu (fun x hx => List.mem_append_left _ hx) (fun x hx => ?_) (fun x hx => ?_)⟩
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hjK, fun e => hij e.symm⟩
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hK x hx, fun e => hiK (e ▸ hx)⟩
  · by_cases e : x = i
    · left
      simp [e]
    · right
      simp [hx, e]

/-- Each uniqueness the schema holds on a fact type the signature declares spans roles the fact type has. -/
def keysInB (fts : List FactType) (S : CSchema) : Bool :=
  S.ucs.all fun u => match sigOf fts u.1 with
    | some ft => u.2.all (· < ft.arity)
    | none => true

/-- The arity check (CSDP step 4): each uniqueness the schema holds on a fact type the signature declares spans at least
n-1 of its n roles. -/
def arityB (fts : List FactType) (S : CSchema) : Bool :=
  S.ucs.all fun u => match sigOf fts u.1 with
    | some ft => !shortKey ft.arity u.2
    | none => true

/-- Over a population that validates, the facts of a fact type with n values each satisfy each uniqueness the schema
holds on it of roles below n. -/
theorem uniqueOn_of_valid {S : CSchema} {P : List Fact} {u : String × List Nat} (hv : validSpec S P = true)
    (hu : u ∈ S.ucs) {n : Nat} (hn : ∀ x ∈ ofType P u.1, x.length = n) (hK : ∀ i ∈ u.2, i < n) :
    UniqueOn u.2 (ofType P u.1) := by
  have h := (ucSpec_nil P u.1 u.2).mp (uc_of_valid_ks hv hu)
  intro x hx y hy ha
  apply Classical.byContradiction
  intro hne
  have e : (x != y && u.2.all fun k => (x[k]?).isSome && x[k]? == y[k]?) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq]
    exact ⟨hne, fun k hk => ⟨by rw [List.getElem?_eq_getElem (by rw [hn x hx]; exact hK k hk)]; rfl, ha k hk⟩⟩
  rw [h x (mem_ofType'.mp hx) y (mem_ofType'.mp hy)] at e
  cases e

/-- **The arity check decides Halpin's n-1 rule.** Where it fails, some uniqueness the schema holds spans fewer than n-1
roles of its fact type, and every typed population that validates, as every population the app commits does, splits
that fact type's facts on two smaller role sets: the fact type is not elementary. -/
theorem split_of_arity {fts : List FactType} {S : CSchema} (hk : keysInB fts S = true) (ha : arityB fts S = false) :
    ∃ u ∈ S.ucs, ∃ ft, sigOf fts u.1 = some ft ∧ ∃ A B : List Nat, (∃ j < ft.arity, j ∉ A) ∧
      (∃ i < ft.arity, i ∉ B) ∧ ∀ P, TypedOn fts P → validSpec S P = true → SplitsOn ft.arity (ofType P u.1) A B := by
  unfold arityB at ha
  obtain ⟨u, hu, hf⟩ := List.all_eq_false.mp ha
  split at hf
  · rename_i ft hs
    have hshort : shortKey ft.arity u.2 = true := by simpa using hf
    have hK : ∀ i ∈ u.2, i < ft.arity := by
      have := List.all_eq_true.mp hk u hu
      rw [hs] at this
      simpa using this
    obtain ⟨A, B, hA, hB, hsplit⟩ := n_minus_one hK hshort
    refine ⟨u, hu, ft, hs, A, B, hA, hB, fun P hP hv => ?_⟩
    have hn : ∀ x ∈ ofType P u.1, x.length = ft.arity := fun x hx => hP _ (mem_ofType'.mp hx) ft hs
    exact hsplit _ hn (uniqueOn_of_valid hv hu hn hK)
  · simp at hf

/-! ## The relational map's tables under the checks

Halpin's Rmap of a schema whose fact types are elementary is fully normalized (2001, Section 12.x: "Any valid ORM
schema, where each base fact type is elementary, will result in a 5NF relational schema if mapped according to our Rmap
procedure"). Of the store the map makes (Core.Rmap), each column of a row depends on its key (cell_row). What follows
reads the schema's uniqueness constraints, the dependencies it declares, on the tables: each is a key of the table its
fact type maps to (uc_key), so every dependency the schema declares has a key on its left; and under the arity check a
separate table has one column outside its key at most (ownKey_long), so no column outside it depends on another. -/

/-- **Each uniqueness is a key of its table.** Over a population that validates, as every population the app commits
does, two rows of the store the map makes that hold facts of one fact type agreeing on the roles of a uniqueness the
schema holds on it are one row, where the uniqueness spans roles the fact type has (keysInB). -/
theorem uc_key {objs : List Verbalization.Obj} {g : Grouping} {M : List Fact} (hv : validSpec (schemaOf objs) M = true)
    (hk : keysInB (signatureOf objs) (schemaOf objs) = true) {u : String × List Nat} (hu : u ∈ (schemaOf objs).ucs)
    {x y : (Table × List String) × List Fact} (hx : x ∈ cellsOf objs g M) (hy : y ∈ cellsOf objs g M)
    {f f' : Fact} (hf : f ∈ x.2) (hf' : f' ∈ y.2) (h1 : f.1 = u.1) (h2 : f'.1 = u.1) (ha : Agree u.2 f.2 f'.2) :
    x = y := by
  obtain ⟨hfM, hfc⟩ := of_cell hx hf
  obtain ⟨hfM', -⟩ := of_cell hy hf'
  obtain ⟨prim, -, hkp, hl⟩ := cellOf_some hfc
  have hs : sigOf (signatureOf objs) u.1 = some ⟨u.1, Join.nounsOf prim⟩ := by
    rw [← h1]
    exact sigOf_ftKey hkp
  have hK : ∀ i ∈ u.2, i < (Join.nounsOf prim).length := by
    have := List.all_eq_true.mp hk u hu
    rw [hs] at this
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp this i hi)
  have hm : (u.1, f.2) ∈ M := by
    rw [← h1]
    exact hfM
  have hm' : (u.1, f'.2) ∈ M := by
    rw [← h2]
    exact hfM'
  have hn := (ucSpec_nil M u.1 u.2).mp (uc_of_valid_ks hv hu) f.2 hm f'.2 hm'
  have he : f.2 = f'.2 := by
    apply Classical.byContradiction
    intro hne
    have e : (f.2 != f'.2 && u.2.all fun k => (f.2[k]?).isSome && f.2[k]? == f'.2[k]?) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, beq_iff_eq]
      exact ⟨hne, fun k hk => ⟨by rw [List.getElem?_eq_getElem (by rw [hl]; exact hK k hk)]; rfl, ha k hk⟩⟩
    rw [hn] at e
    cases e
  have hff : f = f' := Prod.ext (h1.trans h2.symm) he
  subst hff
  exact one_cell hx hy hf hf'

/-- **Under the arity check, a separate table has one column outside its key at most.** The key of a fact type's
separate table (ownKey) is the roles of a uniqueness the schema holds on it, which the check holds to n-1 of its n roles
at least. -/
theorem ownKey_long {fts : List FactType} {S : CSchema} (ha : arityB fts S = true) {k : String} {ft : FactType}
    (hs : sigOf fts k = some ft) {ks : List Nat} (ho : ownKey S.ucs k ft.arity = some ks) :
    ((List.range ft.arity).filter fun i => !ks.contains i).length ≤ 1 := by
  have hm := (ownKey_spec ho).1
  have := List.all_eq_true.mp ha _ hm
  simp only [hs, Bool.not_eq_true', shortKey, decide_eq_false_iff_not, Nat.not_le] at this
  omega

/-! ## The signature the app's step needs -/

/-- Whether the signature declares binary each fact type of B. -/
def coversB (fts : List FactType) (B : List String) : Bool :=
  B.all fun b => match sigOf fts b with
    | some ft => ft.arity == 2
    | none => false

theorem coversB_iff (fts : List FactType) (B : List String) : coversB fts B = true ↔ Covers fts B := by
  unfold coversB Covers
  rw [List.all_eq_true]
  refine forall_congr' fun b => imp_congr_right fun _ => ?_
  cases sigOf fts b with
  | none => simp
  | some ft => simp

/-- Whether each rule derives facts of its fact type's arity, where the signature declares it. -/
def rulesTypedB (fts : List FactType) (R : List Join.JRule) : Bool :=
  R.all fun r => match sigOf fts r.head with
    | some ft => r.out.length == ft.arity
    | none => true

theorem rulesTypedB_iff (fts : List FactType) (R : List Join.JRule) : rulesTypedB fts R = true ↔ RulesTyped fts R := by
  unfold rulesTypedB RulesTyped
  rw [List.all_eq_true]
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  cases sigOf fts r.head with
  | none => simp
  | some ft => simp

/-- Whether each aggregate derives facts of its fact type's arity, a value for each role of its key and one for its
fold, where the signature declares it. -/
def aggsArityB (fts : List FactType) (A : List Agg.ARule) : Bool :=
  A.all fun a => match sigOf fts a.head with
    | some ft => a.nkey + 1 == ft.arity
    | none => true

/-- Aggregates each well formed that pass the arity check are typed. -/
theorem aggsTyped_of {fts : List FactType} {A : List Agg.ARule} (hw : ∀ a ∈ A, a.WF) (h : aggsArityB fts A = true) :
    AggsTyped fts A := by
  intro a ha
  refine ⟨hw a ha, fun ft hs => ?_⟩
  have := List.all_eq_true.mp h a ha
  rw [hs] at this
  simpa using this

/-! ## Step 2: the population check -/

/-- The population check (CSDP step 2): the facts the readings say, closed under the schema's rules and aggregates,
satisfy its constraints. -/
def popCheck (objs : List Verbalization.Obj) : Bool :=
  validSpec (schemaOf objs) (modelSpec (schemaOf objs) (entered (schemaOf objs).lv (factsOf objs)))

/-- **The app runs the population check.** Booted from the readings with FILE empty (AST.app_boot), FACTTYPES holding
the readings' fact types, the app's first step on the facts the readings say answers create's verdict, T exactly where
the population check passes, where the readings' mandatory constraints read binary fact types and the examples meet
Theorem 1's hypotheses; the next state holds what create commits, typed where the rules and aggregates pass their arity
checks, and runs the app again. -/
theorem csdp_step (reg : Algebra.Reg) (objs : List Verbalization.Obj)
    (hc : coversB (signatureOf objs) (schemaOf objs).binFTs = true)
    (hR : VerdictsFit (schemaOf objs) (modelSpec (schemaOf objs) (entered (schemaOf objs).lv ([] ++ factsOf objs))))
    (hA : answersSpec (schemaOf objs) (entered (schemaOf objs).lv ([] ++ factsOf objs)) = true) :
    AST.step reg (.q (AST.appCells (schemaOf objs) (signatureOf objs) []).toArray) (popObj (factsOf objs)).toV =
      ((AST.verdictOf (schemaOf objs) [] (factsOf objs)).toV,
        .q (AST.store "FILE" (popObj (AST.committedOf (schemaOf objs) [] (factsOf objs))).toV
          (AST.appCells (schemaOf objs) (signatureOf objs) [])).toArray) ∧
      AST.verdictOf (schemaOf objs) [] (factsOf objs) = (if popCheck objs then T else F) ∧
      AST.Runs (schemaOf objs) (signatureOf objs)
        (AST.store "FILE" (popObj (AST.committedOf (schemaOf objs) [] (factsOf objs))).toV
          (AST.appCells (schemaOf objs) (signatureOf objs) [])) ∧
      (rulesTypedB (signatureOf objs) (schemaOf objs).rules = true →
        aggsArityB (signatureOf objs) (schemaOf objs).aggs = true →
          TypedOn (signatureOf objs) (AST.committedOf (schemaOf objs) [] (factsOf objs))) := by
  have hl := AST.appCells_runs (schemaOf objs) (signatureOf objs) []
  have hP0 : TypedOn (signatureOf objs) [] := fun _ h => by cases h
  refine ⟨AST.app_step reg (schemaOf_WF objs) hl (AST.appCells_file _ _ _) ((coversB_iff _ _).mp hc) hP0
    (factsOf_typed objs) hR hA, by simp only [AST.verdictOf, popCheck, List.nil_append]; congr, hl.store _,
    fun hr ha => ?_⟩
  exact AST.committedOf_typed ((rulesTypedB_iff _ _).mp hr)
    (aggsTyped_of (fun a h => ((schemaOf_WF objs).2.2 a h).1) ha) hP0 (factsOf_typed objs)

end Core
