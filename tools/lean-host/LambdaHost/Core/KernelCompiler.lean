import LambdaHost.Core.KernelBasis

/-!
A uniqueness constraint as a self-applying lambda object. The compiler
itself is an FP form. It receives a relation identifier and one-based
role selectors as data. Its result is the program the ordinary mu runs.
Neither compiling the constraint nor executing it registers a UC primitive.
-/
namespace Core.KernelCompiler
open Mu Algebra

/-- An application-independent instruction builder. -/
private def node (op : String) (args : List Form) : Form :=
  listF (.const (.a op) :: args)

private def compose (f g : Form) := node "COMP" [f,g]
private def construct (f g : Form) := node "CONS" [f,g]

/-- A filter is a flatten after applying its conditional to each element. -/
private def keep (p : Form) : Form :=
  compose (.const (.a "theta:flatten")) (node "ALPHA" [
    node "COND" [p,.const (.q [.a "CONS", .a "id"]),.const (.q [.a "CONST", .q []])]])

/-- Build the next test from a selector and the remaining test.
This is a right fold. Even an empty key tests distinctness. -/
def extend : Form :=
  let atSide := fun i => compose (.sel 1) (.const (.n i))
  let equal := compose (.const (.a "eq")) (construct (atSide 1) (atSide 2))
  compose (.const (.a "and")) (construct (.sel 2) equal)

private def different : Obj := .q [.a "COMP", .a "not", .a "eq"]

def predicate : Form :=
  .comp (.insert extend)
    (.comp (.prim "concat") (.pair (.sel 2) (.const (.q [different]))))

private def relation : Form :=
  let sameKey := compose (.const (.a "eq"))
    (construct (.const (.n 1)) (node "CONST" [.sel 1]))
  compose (.const (.q [.a "ALPHA",.a "tl"])) (keep sameKey)

def compiler : Form :=
  let pairs := compose (.const (.a "theta:flatten"))
    (compose (.const (.q [.a "ALPHA", .a "distl"]))
      (compose (.const (.a "distr")) (construct relation relation)))
  compose (keep predicate) pairs

def selectors (ks : List Nat) := ks.map fun k => Obj.n (k+1)
def payload (ft : String) (ks : List Nat) : Obj := .q [.a ft, .q (selectors ks)]

/-- The specification below is used only in the proof. The executable
compiler above contains no pattern match on keys or relation names. -/
def testCode : List Nat → Obj
  | [] => different
  | k :: ks =>
    .q [.a "COMP",.a "and",.q [.a "CONS",testCode ks,
      .q [.a "COMP",.a "eq",.q [.a "CONS", .q [.a "COMP",.n (k+1),.n 1],
        .q [.a "COMP",.n (k+1),.n 2]]]]]

theorem folded (ks : List Nat) :
    insO (evF extend) (selectors ks ++ [different]) = some (testCode ks) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have more (x : Obj) (xs : List Obj) (h : xs ≠ []) :
        insO (evF extend) (x :: xs) = (insO (evF extend) xs).bind
          (fun acc => evF extend (.q [x,acc])) := by cases xs <;> simp_all [insO]
    rw [show selectors (k::ks) ++ [different] = Obj.n (k+1) :: (selectors ks ++ [different]) from rfl,
      more _ _ (by simp), ih]
    rfl

theorem generatedTest (ft : String) (ks : List Nat) :
    evF predicate (payload ft ks) = some (testCode ks) := by
  change insO (evF extend) (selectors ks ++ [different]) = _
  exact folded ks

theorem testMeaning (ks : List Nat) : (testCode ks).toV = (testF ks).toV := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [testCode, toV_q, List.map_cons, List.map_nil, ih]
    rfl

/-- The program produced by the lambda compiler is exactly the object
of the independently specified compiler. No precompiled list of keys. -/
theorem generated (ft : String) (ks : List Nat) :
    (evF compiler (payload ft ks)).map Obj.toV = some (compileUC ft ks).toV := by
  let build (p : Obj) := evF (compose (keep (.const p)) (compose (.const (.a "theta:flatten"))
    (compose (.const (.q [.a "ALPHA", .a "distl"]))
      (compose (.const (.a "distr")) (construct relation relation))))) (payload ft ks)
  have same : evF compiler (payload ft ks) = build (testCode ks) := by
    simp only [build, compiler, compose, keep, node, evF_listF, List.mapM_cons, List.mapM_nil,
      generatedTest, evF_const]
  rw [same]
  have changeTest (p : Obj) : (build p).map Obj.toV = some
      (.q #[.s "COMP",
        .q #[.s "COMP",.s "theta:flatten",
          .q #[.s "ALPHA",.q #[.s "COND",p.toV,.q #[.s "CONS",.s "id"],.q #[.s "CONST",.q #[]]]]],
        (pairsF (rowsF ft)).toV]) := by rfl
  rw [changeTest, testMeaning]
  rfl


/-- The code cell is an ordinary sequence. The argument in its first role
is the object itself, including its payload. The other role is the operand.
Compile the payload, then use Backus's apply on the result and operand. -/
def evaluator (c : V) : V :=
  .q #[.s "COMP",.s "apply",.q #[.s "CONS",.q #[.s "COMP",c,
    .q #[.s "COMP",.n 2,.n 1]],.n 2]]

def instruction (c args : V) : V := .q #[evaluator c,args]

/-- Metacomposition for a sequence-valued head. This case does not need
a new entry in DEFS, an extra registration, or a reserved name. -/
theorem metacompose (defs : Defs) (reg : Reg) (c args x : V) :
    Den defs reg (instruction c args) x =
    Den defs reg (evaluator c) (.q #[instruction c args,x]) := by
  have step (n : Nat) : den defs reg (n+1) (instruction c args) x =
      den defs reg n (evaluator c) (.q #[instruction c args,x]) := by
    simp only [den, evE, instruction, evaluator]
    rw [ev.eq_4]
    rfl
  rw [Den_succ]
  simp only [step]
  rfl

/-- A successful compiler may produce *any* body. No operation on the
input data, and no knowledge of an ORM vocabulary, is hard-wired here. -/
theorem dispatch {defs : Defs} (hd : Base defs) {reg : Reg} {c args body : V}
    (compiled : Den defs reg c args = some body) (x : V) :
    Den defs reg (instruction c args) x = Den defs reg body x := by
  rw [metacompose, evaluator, Den_comp2 hd, KernelBasis.cons2 hd, Den_comp2 hd,
    Den_comp2 hd, Den_sel1, Option.bind_some, instruction, Den_sel2, Option.bind_some,
    compiled, Option.bind_some, Den_sel2, Option.map_some, Option.bind_some, Den_apply _ _ hd.apply]

theorem compiled {defs : Defs} (hd : CoreDefs defs) (reg : Reg) (ft : String) (ks : List Nat) :
    Den defs reg compiler.toV (payload ft ks).toV = some (compileUC ft ks).toV := by
  obtain ⟨out,h,eq⟩ := Option.map_eq_some_iff.mp (generated ft ks)
  rw [← eq]
  exact bridge_pure hd _ (by decide) _ _ h

def call (ft : String) (ks : List Nat) := instruction compiler.toV (payload ft ks).toV

/-- For well-sized rows the seed's definition of a violation agrees
with that of the executable compiler, including order and multiplicity. -/
theorem violations (P : List Fact) (ft : String) (ks : List Nat)
    (ha : ∀ k ∈ ks, Arity P ft k) : ucSpec P ft ks = ucViolations P ft ks := by
  rw [ucSpec, ucViolations, List.filter_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  have agree (y : List String) : (ks.all fun k => (x[k]?).isSome && x[k]? == y[k]?) =
      (ks.all fun k => x[k]? == y[k]?) := by
    apply all_mem_congr
    intro k hk
    simp [List.getElem?_eq_getElem (ha k hk x hx)]
  generalize ofType P ft = rows
  induction rows with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons, agree, ih]
    by_cases eq : x = y <;> simp [eq]
    split <;> rfl

def answer (P : List Fact) (ft : String) (ks : List Nat) : Obj :=
  .q ((ucViolations P ft ks).map pairObj)

/-- In particular, replacing the seed's native kind preserves its
actual answer, and the generated checker can run without any effects. -/
theorem run {defs : Defs} (hd : CoreDefs defs) (reg : Reg) (P : List Fact)
    (ft : String) (ks : List Nat) (ha : ∀ k ∈ ks, Arity P ft k) :
    Den defs reg (call ft ks) (popObj P).toV = some (answer P ft ks).toV := by
  rw [call, dispatch hd.base (compiled hd reg ft ks), answer, ← violations P ft ks ha]
  exact bridge_pure hd _ (by simp [compileUC, pairsF, Form.usesDedup, rowsF_noDedup,
    testF_noDedup]) _ _ (compileUC_correct P ft ks ha)

theorem replaces (P : List Fact) (ft : String) (ks : List Nat)
    (ha : ∀ k ∈ ks, Arity P ft k) (reg : Reg) :
    Den dedupTable reg (call ft ks) (popObj P).toV =
      (rho dSeed (ucObj ft ks) (popObj P)).map Obj.toV := by
  rw [run dedupTable_core reg P ft ks ha]
  simp [ucObj, rho, find, dSeed, ucKind, pop_obj, answer, pairObj, row]

/-! The first read needs neither extended-model definitions nor any
registered operation. Both the program builder and every checker it
emits run over the four library definitions in KernelBasis.table. -/

theorem fits_checker (ft : String) (ks : List Nat) : KernelBasis.fits (compileUC ft ks) := by
  have tests : KernelBasis.fits (testF ks) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change (KernelBasis.fits (testF ks) && _) = true
      rw [ih]
      rfl
  change (KernelBasis.fits (testF ks) && _) = true
  rw [tests]
  rfl

theorem builds (reg : Reg) (ft : String) (ks : List Nat) :
    Den KernelBasis.table reg compiler.toV (payload ft ks).toV = some (compileUC ft ks).toV := by
  obtain ⟨out,h,eq⟩ := Option.map_eq_some_iff.mp (generated ft ks)
  rw [← eq]
  exact KernelBasis.bridge reg _ (by decide) _ _ h

theorem small (reg : Reg) (P : List Fact) (ft : String) (ks : List Nat)
    (ha : ∀ k ∈ ks, Arity P ft k) :
    Den KernelBasis.table reg (call ft ks) (popObj P).toV = some (answer P ft ks).toV := by
  rw [call, dispatch KernelBasis.base (builds reg ft ks), answer, ← violations P ft ks ha]
  exact KernelBasis.bridge reg _ (fits_checker ft ks) _ _ (compileUC_correct P ft ks ha)

/-- Full and reduced libraries agree on the entire ordered list of
conflicts, including repetitions. The relation name is always data. -/
theorem same (reg : Reg) (P : List Fact) (ft : String) (ks : List Nat)
    (ha : ∀ k ∈ ks, Arity P ft k) :
    Den KernelBasis.table reg (call ft ks) (popObj P).toV =
      Den dedupTable reg (call ft ks) (popObj P).toV :=
  (small reg P ft ks ha).trans (run dedupTable_core reg P ft ks ha).symm

/-- A selector may only inspect a position present in every relevant row. -/
def shaped (s : Schema) : Bool :=
  s.ucs.all fun u => (positions s u).all fun k =>
    (ofType (describe s) u.ft).all fun r => decide (k < r.length)

theorem shape {s : Schema} (h : shaped s = true) (u : UC) (hu : u ∈ s.ucs) :
    ∀ k ∈ positions s u, Arity (describe s) u.ft k := by
  simp [shaped, List.all_eq_true] at h
  exact h u hu

private def clear : Option V → Bool
  | some (.q xs) => decide (xs.size = 0)
  | _ => false

private theorem clear_iff (P : List Fact) (ft : String) (ks : List Nat) :
    clear (some (answer P ft ks).toV) = true ↔ ucViolations P ft ks = [] := by
  simp [answer, clear]

/-- A missing result, including fuel exhaustion, never counts as an empty answer. -/
def check (fuel : Nat) (s : Schema) : Bool :=
  let rows := (popObj (describe s)).toV
  s.ucs.all fun u => clear (den KernelBasis.table (fun _ => none) fuel (call u.ft (positions s u)) rows)

/-- Check the supplied reconstruction against its rows. All uniqueness
checks are programs built and applied by the ordinary evaluator. -/
def admitRows (fuel : Nat) (P : List Fact) (s : Schema) : Option Schema :=
  if P.isPerm (describe s) && completeSeed s && shaped s && check fuel s then some s else none

def boot (fuel : Nat) (P : List Fact) : Option Schema :=
  admitRows fuel P (reflect P)

theorem boot_perm (fuel : Nat) {P Q : List Fact} (h : P.Perm Q) : boot fuel P = boot fuel Q := by
  have hp (xs : List Fact) : P.isPerm xs = Q.isPerm xs := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isPerm_iff, List.isPerm_iff]
    exact ⟨h.symm.trans, h.trans⟩
  unfold boot admitRows
  simp only [reflect_perm h, hp]

private def valid (s : Schema) : Bool :=
  (validate s (describe s)).all fun | some (.q []) => true | _ => false

private theorem valid_iff (s : Schema) :
    valid s = true ↔ ∀ u ∈ s.ucs, ucViolations (describe s) u.ft (positions s u) = [] := by
  rw [valid, validate_rho, List.all_map, List.all_eq_true]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  cases e : ucViolations (describe s) u.ft (positions s u) <;> simp [e]

private theorem check_sound {fuel : Nat} {s : Schema} (h : shaped s = true)
    (ok : check fuel s = true) : valid s = true := by
  rw [valid_iff]
  intro u hu
  have test := List.all_eq_true.mp ok u hu
  have result := small (fun _ => none) _ _ _ (shape h u hu)
  apply (clear_iff _ _ _).mp
  rw [← result]
  cases e : den KernelBasis.table (fun _ => none) fuel (call u.ft (positions s u)) (popObj (describe s)).toV with
  | none => simp [e, clear] at test
  | some v =>
    rw [(Den_eq_some _ _).mpr ⟨_, e⟩]
    simpa only [e] using test

theorem sound {fuel : Nat} {P : List Fact} {s : Schema} (h : boot fuel P = some s) :
    bootstrap P = some s := by
  unfold boot admitRows at h
  simp only [Bool.and_eq_true] at h
  split at h
  · rename_i good
    rw [← h]
    change (if _ && _ && valid (reflect P) then _ else _) = _
    rw [good.1.1.1, good.1.1.2, check_sound good.1.2 good.2]
    rfl
  · contradiction

private theorem bound {α : Type} (xs : List α) (ok : α → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ n, ∀ m ≥ n, ok x m) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ xs, ok x m := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨n, hn⟩ := h a (by simp)
    obtain ⟨l, hl⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨max n l, fun m hm x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn m (Nat.le_trans (Nat.le_max_left _ _) hm)
    · exact hl m (Nat.le_trans (Nat.le_max_right _ _) hm) x hx

/-- A common finite fuel suffices for the complete set of constraints. -/
private theorem eventual_check (s : Schema) (ha : shaped s = true) :
    ∃ n, ∀ m ≥ n, check m s = valid s := by
  let ok := fun (u : UC) m =>
    den KernelBasis.table (fun _ => none) m (call u.ft (positions s u)) (popObj (describe s)).toV =
      some (answer (describe s) u.ft (positions s u)).toV
  have ready : ∀ u ∈ s.ucs, ∃ n, ∀ m ≥ n, ok u m := by
    intro u hu
    obtain ⟨n, hn⟩ := (Den_eq_some _ _).mp (small (fun _ => none) _ _ _ (shape ha u hu))
    exact ⟨n, fun _ hm => den_le _ _ hm hn⟩
  obtain ⟨n, hn⟩ := bound s.ucs ok ready
  refine ⟨n, fun m hm => Bool.eq_iff_iff.mpr ?_⟩
  rw [check, List.all_eq_true, valid_iff]
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have e := hn m hm u hu
  unfold ok at e
  rw [e, clear_iff]

theorem eventual (P : List Fact) (ha : shaped (reflect P) = true) :
    ∃ n, ∀ m ≥ n, boot m P = bootstrap P := by
  obtain ⟨n, hn⟩ := eventual_check _ ha
  refine ⟨n, fun m hm => ?_⟩
  unfold boot admitRows
  simp only [ha, Bool.and_true, hn m hm]
  rfl

set_option maxHeartbeats 4000000 in
theorem sufficient : ∃ n, ∀ m ≥ n, ∀ P : List Fact, P.Perm seed → boot m P = some metaSchema := by
  obtain ⟨n, hn⟩ := eventual seed (by rw [seed_reflect]; decide)
  exact ⟨n, fun m hm P hp => (boot_perm m hp).trans ((hn m hm).trans (seed_boot (.refl _)))⟩

end Core.KernelCompiler
